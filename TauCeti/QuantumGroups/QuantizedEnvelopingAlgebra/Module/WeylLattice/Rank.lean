/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic
public import TauCeti.Algebra.Module.GradedModule.BaseChange
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
import TauCeti.Algebra.Polynomial.Laurent.Height
import TauCeti.Algebra.Polynomial.Laurent.Noetherian
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.LinearAlgebra.Dimension.HeightOne
import TauCeti.RingTheory.Jacobson.Int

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

Two of the statements hold for larger fields `K` too: `V_A(λ)_μ` spans `V(λ)_μ` when `v` is not a
root of unity in `K` (`span_weylLatticeWeight`), and the localizations at the primes of height at
most one are free when moreover `A → K` is injective.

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

@[simp]
theorem coe_weylLatticeGradingPieceEquiv_symm (hv : IsGenericQuantumParameter v)
    (mu : X) (w : weylLatticeWeight D K lam mu) :
    ((((weylLatticeGradingPieceEquiv hv mu).symm w :
      (weylLatticeGrading (K := K) D lam hv).piece mu) : weylLattice D K lam) :
        IrreducibleIntegrable D v lam) = w :=
  (rfl)

instance finite_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) (mu : X) :
    Module.Finite ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) :=
  have := Module.Finite.iff_fg.mpr (fg_weylLatticeWeight (D := D) (lam := lam) hv mu)
  .equiv (weylLatticeGradingPieceEquiv hv mu).symm

instance isTorsionFree_weylLatticeGrading_piece [FaithfulSMul ℤ[T;T⁻¹] K]
    (hv : IsGenericQuantumParameter v) (mu : X) :
    IsTorsionFree ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) :=
  (weylLatticeGradingPieceEquiv hv mu).injective.moduleIsTorsionFree _ (map_smul _)

/-- The localization of `V_A(λ)_μ` at a prime of `ℤ[v, v⁻¹]` of height at most one is free, when
`ℤ[v, v⁻¹] → K` is injective. When `K` is the field of fractions its rank is `dim_K V(λ)_μ`, by
`IsBaseChange.finrank_eq` and `finrank_weylLatticeGrading_piece`. -/
theorem free_tensorProduct_weylLatticeGrading_piece [FaithfulSMul ℤ[T;T⁻¹] K]
    (hv : IsGenericQuantumParameter v) (mu : X) (p : Ideal ℤ[T;T⁻¹]) [p.IsPrime]
    (hp : p.height ≤ 1) (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S]
    [IsLocalization.AtPrime S p] :
    Module.Free S (S ⊗[ℤ[T;T⁻¹]] (weylLatticeGrading (K := K) D lam hv).piece mu) :=
  let _ := Module.addCommMonoidToAddCommGroup ℤ[T;T⁻¹]
    (M := (weylLatticeGrading (K := K) D lam hv).piece mu)
  free_tensorProduct_of_height_le_one _ S p hp

end Piece

/-- `V_A(λ)_μ` spans `V(λ)_μ` over `K`, when `v` is not a root of unity. The spans of the `V_A(λ)_μ`
sum to `V(λ)`, and the weight spaces are independent. -/
theorem span_weylLatticeWeight (hv : IsGenericQuantumParameter v) (mu : X) :
    Submodule.span K (weylLatticeWeight D K lam mu : Set (IrreducibleIntegrable D v lam)) =
      weightSpace D v (IrreducibleIntegrable D v lam) mu := by
  have hle : ⨆ nu, weylLatticeWeight D K lam nu ≤ (⨆ nu, Submodule.span K
      (weylLatticeWeight D K lam nu : Set (IrreducibleIntegrable D v lam))).restrictScalars _ :=
    iSup_le fun nu w hw => Submodule.mem_iSup_of_mem nu (Submodule.subset_span hw)
  have hsup : ⨆ nu, Submodule.span K
      (weylLatticeWeight D K lam nu : Set (IrreducibleIntegrable D v lam)) = ⊤ := by
    rw [iSup_weylLatticeWeight] at hle
    rw [eq_top_iff,
      ← span_weylLattice_eq_top fun i => (hv.pow (D.symmetrizer_pos i)).sub_inv_ne_zero]
    exact Submodule.span_le.mpr hle
  exact congrFun (((iSupIndep_weightSpace hv).le_iff_eq_of_iSup_eq_top hsup).mp fun nu =>
    Submodule.span_le.mpr fun w hw => (mem_weylLatticeWeight.mp hw).2) mu

section FractionField

variable [IsFractionRing ℤ[T;T⁻¹] K]

/-- The `ℤ[v, v⁻¹]`-rank of `V_A(λ)_μ` is `dim_K V(λ)_μ`. -/
theorem finrank_weylLatticeWeight (mu : X) :
    finrank ℤ[T;T⁻¹] (weylLatticeWeight D K lam mu) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) := by
  have hv := isGenericQuantumParameter_laurentParameter K
  have := Submodule.IsLattice.of_fg K (fg_weylLatticeWeight (D := D) (lam := lam) hv mu)
  rw [← span_weylLatticeWeight hv, Submodule.IsLattice.finrank_span_eq_finrank]

variable [DecidableEq X]

/-- The `ℤ[v, v⁻¹]`-rank of the degree-`μ` piece of `V_A(λ)` is `dim_K V(λ)_μ`. -/
theorem finrank_weylLatticeGrading_piece (hv : IsGenericQuantumParameter v) (mu : X) :
    finrank ℤ[T;T⁻¹] ((weylLatticeGrading (K := K) D lam hv).piece mu) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  (weylLatticeGradingPieceEquiv hv mu).finrank_eq.trans (finrank_weylLatticeWeight mu)

/-- **The weight multiplicities of `k ⊗_A V_A(λ)`**, for `A = ℤ[v, v⁻¹]`: if the kernel of `A → k`
is not maximal, the degree-`μ` piece has dimension `dim_K V(λ)_μ`. -/
theorem finrank_baseChange_weylLatticeGrading_piece
    (hv : IsGenericQuantumParameter v) (mu : X) (k : Type*) [Field k]
    [Algebra ℤ[T;T⁻¹] k] (hk : ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) := by
  have := RingHom.ker_isPrime (algebraMap ℤ[T;T⁻¹] k)
  let _ := Module.addCommMonoidToAddCommGroup ℤ[T;T⁻¹]
    (M := (weylLatticeGrading (K := K) D lam hv).piece mu)
  exact ((weylLatticeGrading (K := K) D lam hv).isInternal.finrank_baseChange mu).trans
    ((finrank_tensorProduct_of_height_ker_le_one _ k
      (Ideal.height_le_one_of_not_isMaximal_laurentPolynomial _ hk)).trans
        (finrank_weylLatticeGrading_piece hv mu))

/-- In characteristic zero, the weight multiplicities of `k ⊗_A V_A(λ)` are those of `V(λ)`, for
every specialization of `v`, roots of unity included. -/
theorem finrank_baseChange_weylLatticeGrading_piece_of_charZero
    (hv : IsGenericQuantumParameter v) (mu : X) (k : Type*) [Field k]
    [CharZero k] [Algebra ℤ[T;T⁻¹] k] :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  finrank_baseChange_weylLatticeGrading_piece hv mu k
    (RingHom.not_isMaximal_ker_algebraMap_of_charZero _ k)

/-- In any characteristic, the weight multiplicities of `k ⊗_A V_A(λ)` are those of `V(λ)` when
`v` is specialized to an element transcendental over a subfield `F` of `k`. -/
theorem finrank_baseChange_weylLatticeGrading_piece_of_transcendental
    (hv : IsGenericQuantumParameter v) (mu : X) (F : Type*)
    [Field F] {k : Type*} [Field k] [Algebra F k] [Algebra ℤ[T;T⁻¹] k]
    (hq : Transcendental F (laurentParameter k)) :
    finrank k (((weylLatticeGrading (K := K) D lam hv).piece mu).baseChange k) =
      finrank K (weightSpace D v (IrreducibleIntegrable D v lam) mu) :=
  finrank_baseChange_weylLatticeGrading_piece hv mu k
    (RingHom.not_isMaximal_ker_algebraMap_of_transcendental F (laurentParameter_def k ▸ hq))

end FractionField

end TauCeti.QuantizedEnvelopingAlgebra
