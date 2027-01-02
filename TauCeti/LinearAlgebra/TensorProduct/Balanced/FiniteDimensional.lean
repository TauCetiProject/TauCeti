/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Dimensions of balanced tensor products

A balanced tensor product of two finite modules over the ground ring is finite.
If `M` is an `(S, D)`-bimodule, finitely generated over `S`, and `N` is a finitely
generated `D`-module, then `M ⊗[D] N` is finitely generated over `S`.
Over a division algebra, a right-module basis of the first factor identifies the
balanced tensor product with a direct sum of copies of the second factor. Thus its
ground-field dimension is the right dimension of the first factor times the
ground-field dimension of the second. When the second factor is nonzero and
finite-dimensional, finiteness of the tensor product detects finiteness of the
first factor over the division algebra.

These statements apply, in particular, to reconstruction of representations from
right modules over their endomorphism division algebras.
-/

public section

namespace TauCeti.BalancedTensorProduct

section Finite

variable {k D M N : Type*} [CommRing k] [Semiring D]
  [AddCommGroup M] [Module k M] [Module Dᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module D N]

/-- A balanced tensor product of finite ground-ring modules is finite. -/
instance [Module.Finite k M] [Module.Finite k N] :
    Module.Finite k (BalancedTensorProduct k D M N) :=
  Module.Finite.of_surjective (mkQ k D) (mkQ_surjective k D)

end Finite

section Bimodule

open MulOpposite Submodule

attribute [local instance 100] leftModule

variable (k S A M N : Type*) [CommRing k] [Semiring S] [Semiring A]
  [AddCommGroup M] [Module k M] [Module S M] [Module Aᵐᵒᵖ M] [SMulCommClass S k M]
  [SMulCommClass S Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module A N]

/-- The balanced tensor product of a bimodule, finitely generated on the left, and a finitely
generated module is finitely generated on the left. -/
theorem finite_left [Module.Finite S M] [Module.Finite A N] :
    Module.Finite S (BalancedTensorProduct k A M N) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := N)
  refine ⟨Submodule.fg_def.mpr ⟨_, s.finite_toSet.image2 (tmul k A) t.finite_toSet, ?_⟩⟩
  let P := span S (Set.image2 (tmul k A) (s : Set M) (t : Set N))
  have h₁ (n : N) (hn : n ∈ t) (m : M) : tmul k A m n ∈ P := by
    have hm : m ∈ span S (s : Set M) := hs ▸ mem_top
    induction hm using span_induction with
    | mem m hm => exact subset_span ⟨m, hm, n, hn, rfl⟩
    | zero => simp
    | add m m' _ _ h h' => exact add_tmul k A m m' n ▸ P.add_mem h h'
    | smul a m _ h => exact smul_tmul_left (k := k) (A := A) S a m n ▸ P.smul_mem a h
  have h₂ (n : N) : ∀ m : M, tmul k A m n ∈ P := by
    have hn : n ∈ span A (t : Set N) := ht ▸ mem_top
    induction hn using span_induction with
    | mem n hn => exact h₁ n hn
    | zero => simp
    | add n n' _ _ h h' => exact fun m ↦ tmul_add k A m n n' ▸ P.add_mem (h m) (h' m)
    | smul a n _ h => exact fun m ↦ balance k A a m n ▸ h (op a • m)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  induction z using induction_on with
  | ht m n => exact h₂ n m
  | ha z w hz hw => exact P.add_mem (hz mem_top) (hw mem_top)

end Bimodule

section DivisionRing

variable {k D M N : Type*} [Field k] [DivisionRing D] [Algebra k D]
  [AddCommGroup M] [Module k M] [Module Dᵐᵒᵖ M] [IsScalarTower k Dᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module D N] [IsScalarTower k D N]

/-- The ground-field dimension of a balanced tensor product is the right dimension
of the first factor over the division algebra times the ground-field dimension of
the second factor. Neither factor needs to be finite-dimensional. -/
@[simp]
theorem finrank_eq_mul :
    Module.finrank k (BalancedTensorProduct k D M N) =
      Module.finrank Dᵐᵒᵖ M * Module.finrank k N := by
  classical
  let b := Module.Free.chooseBasis Dᵐᵒᵖ M
  -- Use the cardinal rank formula because the basis and `N` may have different universes.
  rw [(b.balancedTensorProductEquiv (k := k) (N := N)).finrank_eq,
    Module.finrank_eq_nat_card_basis b]
  exact (congrArg Cardinal.toNat
    (rank_finsupp k N (Module.Free.ChooseBasisIndex Dᵐᵒᵖ M))).trans
      (by simp only [Module.finrank, Cardinal.toNat_mul, Cardinal.toNat_lift,
        Cardinal.toNat_mk])

/-- Tensoring with a nonzero finite-dimensional left module detects whether a
right module over a division algebra is finite-dimensional over that algebra.
No separate finiteness hypothesis on the division algebra is required. -/
@[simp]
theorem finite_iff [Nontrivial N] [Module.Finite k N] :
    Module.Finite k (BalancedTensorProduct k D M N) ↔ Module.Finite Dᵐᵒᵖ M := by
  classical
  let b := Module.Free.chooseBasis Dᵐᵒᵖ M
  constructor
  · intro h
    have : Module.Finite k (Module.Free.ChooseBasisIndex Dᵐᵒᵖ M →₀ N) :=
      Module.Finite.equiv b.balancedTensorProductEquiv
    have : Finite (Module.Free.ChooseBasisIndex Dᵐᵒᵖ M) := by
      rcases Module.finite_finsupp_iff.mp ‹Module.Finite k (_ →₀ N)› with h | h | h
      · infer_instance
      · exact (not_subsingleton N h).elim
      · exact h.2
    exact Module.Finite.of_basis b
  · intro h
    have : Finite (Module.Free.ChooseBasisIndex Dᵐᵒᵖ M) := Module.Finite.finite_basis b
    exact Module.Finite.equiv b.balancedTensorProductEquiv.symm

end DivisionRing

end TauCeti.BalancedTensorProduct
