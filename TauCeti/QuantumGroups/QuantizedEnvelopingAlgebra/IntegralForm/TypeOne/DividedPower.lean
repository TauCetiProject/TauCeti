/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Module.Submodule.DegreeShift
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Torus
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.DividedPower

/-!
# Divided powers on the weight spaces of type-1 modules

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, at an arbitrary
`q = laurentParameter k ∈ kˣ`, and let `M` be a `U_k`-module with a family of subspaces `M_μ`
satisfying the type-1 weight laws. For `x ∈ M_μ`, `n = ⟨μ, hᵢ⟩` and `qᵢ = q^(dᵢ)`, this file proves
* `Eᵢ^(a) Fᵢ^(b) x = ∑_t [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`;
* `Fᵢ^(a) Eᵢ^(b) x = ∑_t [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`.
The coefficients are signed Gaussian binomials specialized at `qᵢ`, so the formulas hold at roots of
unity of every order and in every characteristic.

They are the case of a field of the formulas on weight vectors over a commutative ring
(`specializedDividedE_smul_specializedDividedF_smul` and
`specializedDividedF_smul_specializedDividedE_smul`), since the vectors of `M_μ` have weight `μ`
(`SatisfiesWeightLaws.le_toralWeightSpace`).

If only finitely many of the `M_μ` are nonzero, then `Eᵢ^(r)` and `Fᵢ^(r)` act locally nilpotently
on the sum of the `M_μ`, since they shift the weights by `±rαᵢ` and the multiples of the simple root
`αᵢ` are distinct.

## Main results

* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul`,
  `SatisfiesWeightLaws.dividedF_smul_dividedE_smul`: the two commutation formulas on `M_μ`.
* `SatisfiesWeightLaws.dividedE_smul_dividedF_smul_comm`: `Eᵢ^(a)` and `Fᵢ^(b)` commute on `M_μ`
  when `⟨μ, hᵢ⟩ = b - a`.
* `SatisfiesWeightLaws.exists_forall_dividedE_smul_eq_zero`,
  `SatisfiesWeightLaws.exists_forall_dividedF_smul_eq_zero`: with finitely many weights, the
  divided powers act locally nilpotently on the sum of the weight spaces.
* `SatisfiesWeightLaws.exists_forall_divided_smul_eq_zero_of_finite`: with finitely many weights,
  the divided powers of all `Eᵢ` and `Fᵢ` act locally nilpotently on a type-1 module.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open LaurentPolynomial Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- **Commutation of divided powers on a weight space.** For `x` of weight `μ` in a type-1 module
and `n = ⟨μ, hᵢ⟩`,
`Eᵢ^(a) Fᵢ^(b) x = ∑_{t ≤ min a b} [n + a - b choose t]_(qᵢ) Fᵢ^(b-t) Eᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedE D k i a • specializedDividedF D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedF D k i (b - t) • specializedDividedE D k i (a - t) • x := by
  simpa only [algebraMap_laurentEval_genericUnit_pow] using
    specializedDividedE_smul_specializedDividedF_smul (h.le_toralWeightSpace μ hx) i a b

/-- **Commutation of divided powers on a weight space**, in the other order. For `x` of weight `μ`
in a type-1 module and `n = ⟨μ, hᵢ⟩`,
`Fᵢ^(a) Eᵢ^(b) x = ∑_{t ≤ min a b} [-n + a - b choose t]_(qᵢ) Eᵢ^(b-t) Fᵢ^(a-t) x`. -/
theorem SatisfiesWeightLaws.dividedF_smul_dividedE_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) (i : ι) (a b : ℕ) :
    specializedDividedF D k i a • specializedDividedE D k i b • x =
      ∑ t ∈ range (min a b + 1), laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (-D.pairing μ (D.coroot i) + a - b) t) •
          specializedDividedE D k i (b - t) • specializedDividedF D k i (a - t) • x := by
  simpa only [algebraMap_laurentEval_genericUnit_pow] using
    specializedDividedF_smul_specializedDividedE_smul (h.le_toralWeightSpace μ hx) i a b

/-- In a type-1 module, `Eᵢ^(a)` and `Fᵢ^(b)` commute on vectors of weight `μ` with
`⟨μ, hᵢ⟩ = b - a`. -/
theorem SatisfiesWeightLaws.dividedE_smul_dividedF_smul_comm (h : SatisfiesWeightLaws D M w)
    {i : ι} {μ : X} {x : M} (hx : x ∈ w μ) {a b : ℕ}
    (hab : D.pairing μ (D.coroot i) = b - a) :
    specializedDividedE D k i a • specializedDividedF D k i b • x =
      specializedDividedF D k i b • specializedDividedE D k i a • x := by
  rw [h.dividedE_smul_dividedF_smul hx, hab, sum_range_succ',
    show (b : ℤ) - a + a - b = ((0 : ℕ) : ℤ) by push_cast; ring, sum_eq_zero fun t _ => by
      rw [signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_succ, map_zero,
        zero_smul]]
  rw [signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_zero_right]
  simp

/-- If a family of weight spaces has only finitely many weights, then the divided powers of `Eᵢ`
act locally nilpotently on the sum of the weight spaces. -/
theorem SatisfiesWeightLaws.exists_forall_dividedE_smul_eq_zero (h : SatisfiesWeightLaws D M w)
    (hfin : {μ | w μ ≠ ⊥}.Finite) (i : ι) {x : M} (hx : x ∈ ⨆ μ, w μ) :
    ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0 := by
  have hs := Submodule.hasFiniteSupport_smul_of_mem_iSup hfin (e := specializedDividedE D k i)
    (f := fun μ r => μ + r • D.root i) (fun μ r s hrs =>
      (D.linearIndependent_root.restrict_scalars' ℕ).smul_left_injective i (add_left_cancel hrs))
    (fun μ x hx r => h.dividedE_smul_mem hx i r) hx
  simpa only [Nat.cofinite_eq_atTop, Filter.eventually_atTop] using
    hasFiniteSupport_iff_eventually_eq_zero.mp hs

/-- If a family of weight spaces has only finitely many weights, then the divided powers of `Fᵢ`
act locally nilpotently on the sum of the weight spaces. -/
theorem SatisfiesWeightLaws.exists_forall_dividedF_smul_eq_zero (h : SatisfiesWeightLaws D M w)
    (hfin : {μ | w μ ≠ ⊥}.Finite) (i : ι) {x : M} (hx : x ∈ ⨆ μ, w μ) :
    ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0 := by
  have hs := Submodule.hasFiniteSupport_smul_of_mem_iSup hfin (e := specializedDividedF D k i)
    (f := fun μ r => μ - r • D.root i) (fun μ r s hrs =>
      (D.linearIndependent_root.restrict_scalars' ℕ).smul_left_injective i (sub_right_inj.mp hrs))
    (fun μ x hx r => h.dividedF_smul_mem hx i r) hx
  simpa only [Nat.cofinite_eq_atTop, Filter.eventually_atTop] using
    hasFiniteSupport_iff_eventually_eq_zero.mp hs

/-- On a type-1 module with only finitely many weights, the divided powers of all `Eᵢ` and `Fᵢ` act
locally nilpotently. -/
theorem SatisfiesWeightLaws.exists_forall_divided_smul_eq_zero_of_finite [DecidableEq X]
    {G : InternalGrading k M X} (h : SatisfiesWeightLaws D M G.piece)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) :
    (∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0) ∧
      ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0 := by
  have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  exact ⟨fun i x => h.exists_forall_dividedE_smul_eq_zero hfin i (hx x),
    fun i x => h.exists_forall_dividedF_smul_eq_zero hfin i (hx x)⟩

end QuantizedEnvelopingAlgebra

end TauCeti
