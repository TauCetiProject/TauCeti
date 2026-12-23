/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice
public import TauCeti.Algebra.Module.GradedModule.BaseChange
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
import TauCeti.Algebra.Polynomial.Laurent.Height
import TauCeti.Algebra.Polynomial.Laurent.Noetherian
import TauCeti.LinearAlgebra.Dimension.HeightOne

/-!
# The rank of the weight pieces of the Weyl lattice

Let `A = ℤ[v, v⁻¹]`, let `K` be its field of fractions, and let `V_A(λ) = ⊕_μ V_A(λ)_μ` be the
Weyl lattice in the highest-weight module `V(λ)` over `K`. The `A`-module `V_A(λ)_μ` is finitely
generated and torsion-free, and spans `V(λ)_μ` over `K`, so its rank is `dim_K V(λ)_μ`
(`finrank_weylLatticeGrading_piece`). As `A` is regular of dimension two, it follows that

* the localization of `V_A(λ)_μ` at a prime of height at most one is free
  (`free_tensorProduct_weylLatticeGrading_piece`);
* for a field `k` over `A` such that the kernel of `A → k` is not maximal, the degree-`μ` piece of
  `k ⊗_A V_A(λ)` has dimension `dim_K V(λ)_μ` (`finrank_baseChange_weylLatticeGrading_piece`).

The kernel is not maximal when `k` has characteristic zero, with `v` specialized to any nonzero
element (`finrank_baseChange_weylLatticeGrading_piece_of_charZero`), and when `v` is specialized
to an element transcendental over a subfield of `k`
(`finrank_baseChange_weylLatticeGrading_piece_of_transcendental`).

These statements hold for every Cartan datum. The remaining fields are those of positive
characteristic with `v` specialized to a root of unity; there the statement amounts to the freeness
of `V_A(λ)_μ` near a maximal ideal of `A`, which is not proved here.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, §1.20 and Proposition 1.22.
-/

public section

open LaurentPolynomial Module
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam : X}

local notation "v" => laurentParameter K

section Piece

variable [DecidableEq X]

/-- The degree-`μ` piece of `V_A(λ)` is the submodule `V_A(λ)_μ` of `V(λ)`. -/
noncomputable def weylLatticeGradingPieceEquiv (hv : IsGenericQuantumParameter v) (mu : X) :
    (weylLatticeGrading (K := K) D lam hv).piece mu ≃ₗ[ℤ[T;T⁻¹]] weylLatticeWeight D K lam mu where
  toFun w := ⟨w.val,
    mem_weylLatticeWeight.mpr ⟨w.val.property, (mem_weylLatticeGrading_piece hv).mp w.property⟩⟩
  invFun w := ⟨⟨w.val, (mem_weylLatticeWeight.mp w.property).1⟩,
    (mem_weylLatticeGrading_piece hv).mpr (mem_weylLatticeWeight.mp w.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_weylLatticeGradingPieceEquiv (hv : IsGenericQuantumParameter v)
    (mu : X) (w : (weylLatticeGrading (K := K) D lam hv).piece mu) :
    ((weylLatticeGradingPieceEquiv hv mu w : weylLatticeWeight D K lam mu) :
      IrreducibleIntegrable D v lam) = (w : weylLattice D K lam) :=
  (rfl)

instance finite_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) (mu : X) :
    Module.Finite ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) :=
  have := Module.Finite.iff_fg.mpr (fg_weylLatticeWeight (D := D) (lam := lam) hv mu)
  .equiv (weylLatticeGradingPieceEquiv hv mu).symm

instance isTorsionFree_weylLatticeGrading_piece [FaithfulSMul ℤ[T;T⁻¹] K]
    (hv : IsGenericQuantumParameter v) (mu : X) :
    IsTorsionFree ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) :=
  (weylLatticeGradingPieceEquiv hv mu).injective.moduleIsTorsionFree _ (map_smul _)

end Piece

section FractionField

variable [IsFractionRing ℤ[T;T⁻¹] K]

/-- `V_A(λ)_μ` spans `V(λ)_μ` over the field of fractions `K` of `A = ℤ[v, v⁻¹]`. -/
theorem span_weylLatticeWeight (mu : X) :
    Submodule.span K (weylLatticeWeight D K lam mu : Set (IrreducibleIntegrable D v lam)) =
      weightSpace D v (IrreducibleIntegrable D v lam) mu := by
  have h : weylLatticeWeight D K lam mu = (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars ℤ[T;T⁻¹] :=
    Submodule.ext fun _ => mem_weylLatticeWeight
  rw [h, Submodule.span_inf_restrictScalars_of_isLocalization _ ℤ[T;T⁻¹]⁰,
    Submodule.coe_restrictScalars, span_weylLattice_eq_top fun i =>
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)).sub_inv_ne_zero,
    top_inf_eq]

/-- The `ℤ[v, v⁻¹]`-rank of `V_A(λ)_μ` is `dim_K V(λ)_μ`. -/
theorem finrank_weylLatticeWeight (mu : X) :
    finrank ℤ[T;T⁻¹] (weylLatticeWeight D K lam mu) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) := by
  have := isLocalizedModule_id ℤ[T;T⁻¹]⁰ (IrreducibleIntegrable D v lam) K
  rw [← span_weylLatticeWeight, IsLocalization.finrank_eq K ℤ[T;T⁻¹]⁰ le_rfl,
    ← IsLocalizedModule.finrank_eq ℤ[T;T⁻¹]⁰
      ((weylLatticeWeight D K lam mu).toLocalized' K ℤ[T;T⁻¹]⁰ LinearMap.id) le_rfl,
    Submodule.localized'_eq_span, LinearMap.id_coe, Set.image_id]

variable [DecidableEq X]

/-- The `ℤ[v, v⁻¹]`-rank of the degree-`μ` piece of `V_A(λ)` is `dim_K V(λ)_μ`. -/
theorem finrank_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) (mu : X) :
    finrank ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  (weylLatticeGradingPieceEquiv hv mu).finrank_eq.trans (finrank_weylLatticeWeight mu)

/-- The localization of `V_A(λ)_μ` at a prime of `ℤ[v, v⁻¹]` of height at most one is free. Its
rank is `dim_K V(λ)_μ`, by `Module.finrank_tensorProduct_atPrime` and
`finrank_weylLatticeGrading_piece`. -/
theorem free_tensorProduct_weylLatticeGrading_piece
    (hv : IsGenericQuantumParameter v) (mu : X) (p : Ideal ℤ[T;T⁻¹]) [p.IsPrime]
    (hp : p.height ≤ 1) (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S]
    [IsLocalization.AtPrime S p] :
    Module.Free S (S ⊗[ℤ[T;T⁻¹]] (weylLatticeGrading (K := K) D lam hv).piece mu) :=
  have := Module.Finite.iff_fg.mpr (fg_weylLatticeWeight (D := D) (lam := lam) hv mu)
  have := free_tensorProduct_of_height_le_one (weylLatticeWeight D K lam mu) S p hp
  .of_equiv ((weylLatticeGradingPieceEquiv hv mu).baseChange ℤ[T;T⁻¹] S _ _).symm

/-- **The weight multiplicities of `k ⊗_A V_A(λ)`**, for `A = ℤ[v, v⁻¹]`: if the kernel of `A → k`
is not maximal, the degree-`μ` piece has dimension `dim_K V(λ)_μ`. -/
theorem finrank_baseChange_weylLatticeGrading_piece
    (hv : IsGenericQuantumParameter v) (mu : X) (k : Type*) [Field k]
    [Algebra ℤ[T;T⁻¹] k] (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) := by
  have := RingHom.ker_isPrime (algebraMap ℤ[T;T⁻¹] k)
  have := Module.Finite.iff_fg.mpr (fg_weylLatticeWeight (D := D) (lam := lam) hv mu)
  rw [← finrank_weylLatticeWeight, ← finrank_tensorProduct_of_height_ker_le_one
    (weylLatticeWeight D K lam mu) k (height_le_one_of_not_isMaximal _ hk)]
  exact ((weylLatticeGrading (K := K) D lam hv).isInternal.finrank_baseChange mu).trans
    ((weylLatticeGradingPieceEquiv hv mu).baseChange ℤ[T;T⁻¹] k _ _).finrank_eq

/-- In characteristic zero, the weight multiplicities of `k ⊗_A V_A(λ)` are those of `V(λ)`, for
every specialization of `v`, roots of unity included. -/
theorem finrank_baseChange_weylLatticeGrading_piece_of_charZero
    (hv : IsGenericQuantumParameter v) (mu : X) (k : Type*) [Field k]
    [CharZero k] [Algebra ℤ[T;T⁻¹] k] :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  finrank_baseChange_weylLatticeGrading_piece hv mu k (not_isMaximal_ker_of_charZero k)

/-- In any characteristic, the weight multiplicities of `k ⊗_A V_A(λ)` are those of `V(λ)` when
`v` is specialized to an element transcendental over a subfield `F` of `k`. -/
theorem finrank_baseChange_weylLatticeGrading_piece_of_transcendental
    (hv : IsGenericQuantumParameter v) (mu : X) (F : Type*)
    [Field F] {k : Type*} [Field k] [Algebra F k] [Algebra ℤ[T;T⁻¹] k]
    (hq : Transcendental F (laurentParameter k)) :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  finrank_baseChange_weylLatticeGrading_piece hv mu k
    (not_isMaximal_ker_of_transcendental F (laurentParameter_def k ▸ hq))

end FractionField

end TauCeti.QuantizedEnvelopingAlgebra
