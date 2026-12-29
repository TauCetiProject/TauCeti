/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The dimension of a base change

A module specified as a base change of a finite module is finite. If the module being extended is
free and the target semiring is nontrivial, then the two modules have the same
natural-number rank (`Module.finrank`), including when their rank is infinite and `finrank` is zero.
Both statements are about Mathlib's `IsBaseChange` predicate rather than about the concrete tensor
product `S ⊗[R] M`, so they apply to a model of the base change that is not literally a tensor
product — the situation the `IsBaseChange` interface exists to serve. The same holds for the span
of the image of a free complemented submodule (`IsBaseChange.finrank_span_image`).

Mathlib proves the corresponding facts for the concrete tensor product (`Module.finrank_baseChange`
and the `Module.Finite` instance on `S ⊗[R] M`); transporting them along
`IsBaseChange.equiv : S ⊗[R] M ≃ₗ[S] N` is all that is needed.

For commutative `R`-algebras `A` and `B` with `A` free over `R`, the tensor product `A ⊗[R] B` is
free over `B` acting on the right factor, of the same rank as `A` over `R`
(`Algebra.TensorProduct.free_right`, `Algebra.TensorProduct.finrank_right`).

The theorem `LinearEquiv.finrank_eq_of_baseChange` compares the original ranks of two free
modules with linearly equivalent scalar extensions.

We also record `Submodule.finrank_span_image_comp`: extending scalars of a subspace of `ι → K`
entrywise along any ring homomorphism `φ : K →+* L` into an integral domain preserves `finrank`.

For a summand `ℳ i` of an internal direct sum `M`, the submodule of `S ⊗[R] M` spanned by `ℳ i` has
the same `finrank` as `S ⊗[R] ℳ i` (`DirectSum.IsInternal.finrank_baseChange`).
-/

public section

namespace IsBaseChange

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
variable [IsScalarTower R S N] {f : M →ₗ[R] N}

/-- A base change of a finite module is a finite module. -/
theorem finite (hf : IsBaseChange S f) [Module.Finite R M] : Module.Finite S N :=
  Module.Finite.equiv hf.equiv

/-- A base change of a free module to a nontrivial semiring preserves `Module.finrank`. No
finite-generation assumption is needed. -/
theorem finrank_eq_of_free (hf : IsBaseChange S f) [Nontrivial S] [Module.Free R M] :
    Module.finrank S N = Module.finrank R M := by
  -- Nontrivial commutative semirings satisfy the strong rank condition
  -- (`CommSemiring.strongRankCondition_of_nontrivial`), and `R` is nontrivial because `S` is.
  have := (algebraMap R S).domain_nontrivial
  rw [← hf.equiv.finrank_eq, Module.finrank_baseChange]

end IsBaseChange

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommSemiring S] [Algebra R S]
variable [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
variable [IsScalarTower R S N] {f : M →ₗ[R] N}

/-- Let `f : M →ₗ[R] N` be a base change along `R → S` with `S` nontrivial, and `P` a free
complemented submodule of `M`. Then the `S`-span of `f(P)` has the same `Module.finrank` as `P`.
Over a field `R`, each submodule satisfies these conditions. -/
theorem finrank_span_image (hf : IsBaseChange S f) [Nontrivial S] (P : Submodule R M)
    [Module.Free R P] (hP : IsComplemented P) :
    Module.finrank S (Submodule.span S (f '' P)) = Module.finrank R P := by
  rw [hf.span_image_eq_map_baseChange, LinearEquiv.finrank_map_eq]
  exact P.finrank_baseChange_of_isComplemented hP

end IsBaseChange

namespace Algebra.TensorProduct

open scoped _root_.TensorProduct

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] [Module.Free R A]

attribute [local instance] rightAlgebra in
/-- If `A` is free over `R`, then `A ⊗[R] B` is free over `B` acting on the right factor. Unlike
`IsBaseChange.free`, this applies directly when `A` and `B` are the same algebra, where instance
search finds the action on the left factor. -/
theorem free_right : Module.Free B (A ⊗[R] B) :=
  (TensorProduct.isPushout' (R := R) (S := A) (T := B)).out.free

attribute [local instance] rightAlgebra in
/-- If `A` is free over `R`, then the rank of `A ⊗[R] B` over `B` acting on the right factor is the
rank of `A` over `R`. As for `free_right`, the algebras `A` and `B` may be the same. -/
theorem finrank_right [Nontrivial B] :
    Module.finrank B (A ⊗[R] B) = Module.finrank R A :=
  (TensorProduct.isPushout' (R := R) (S := A) (T := B)).out.finrank_eq_of_free

end Algebra.TensorProduct

namespace LinearEquiv

open scoped TensorProduct

variable {R S M N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [StrongRankCondition S] [AddCommMonoid M] [Module R M] [Module.Free R M]
  [AddCommMonoid N] [Module R N] [Module.Free R N]

/-- Free modules whose scalar extensions to an algebra satisfying the strong rank condition are
linearly equivalent have the same natural-number rank over the original semiring. -/
theorem finrank_eq_of_baseChange (e : S ⊗[R] M ≃ₗ[S] S ⊗[R] N) :
    Module.finrank R M = Module.finrank R N := by
  have := (algebraMap R S).domain_nontrivial
  simpa only [Module.finrank_baseChange] using e.finrank_eq

end LinearEquiv

namespace Submodule

/-- Extending scalars of a subspace `W` of `ι → K` entrywise along a ring homomorphism
`φ : K →+* L` into an integral domain `L` preserves its rank. -/
theorem finrank_span_image_comp {K L ι : Type*} [Field K] [CommRing L] [IsDomain L] [Finite ι]
    (W : Submodule K (ι → K)) (φ : K →+* L) :
    Module.finrank L (span L ((fun v : ι → K ↦ φ ∘ v) '' (W : Set (ι → K)))) =
      Module.finrank K W := by
  cases nonempty_fintype ι
  let _ : Algebra K L := φ.toAlgebra
  have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 φ.injective
  let b := Module.finBasis K W
  have hli : LinearIndependent L (fun j ↦ Pi.algebraMap ι K L (b j : ι → K)) :=
    linearIndependent_algebraMap_comp_iff.2 b.linearIndependent_coe_basis
  have himg : (fun v : ι → K ↦ φ ∘ v) '' (W : Set (ι → K)) =
      (Pi.algebraMap ι K L) '' (W : Set (ι → K)) := by
    ext; simp [Pi.algebraMap, Function.comp_def, RingHom.algebraMap_toAlgebra]
  rw [himg, b.span_image (Pi.algebraMap ι K L), finrank_span_eq_card hli, Fintype.card_fin]

end Submodule

open scoped TensorProduct in
/-- For a summand `ℳ i` of an internal direct sum `M`, the image of `S ⊗[R] ℳ i` in `S ⊗[R] M` has
the same `Module.finrank` as `S ⊗[R] ℳ i`, including when the ranks are infinite and `finrank` is
zero. No flatness is needed. -/
theorem DirectSum.IsInternal.finrank_baseChange {R M ι S : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [DecidableEq ι] {ℳ : ι → Submodule R M} [CommSemiring S]
    [Algebra R S] (hℳ : DirectSum.IsInternal ℳ) (i : ι) :
    Module.finrank S ((ℳ i).baseChange S) = Module.finrank S (S ⊗[R] ℳ i) :=
  (LinearEquiv.ofBijective ((ℳ i).toBaseChange S) (hℳ.toBaseChange_bijective ℳ i)).finrank_eq.symm
