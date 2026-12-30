/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CapelliInvariant.HighestWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# The Capelli generators are diagonal on the Gelfand–Tsetlin lines

The Capelli generator `TauCeti.capelliGenerator` of level `k ≤ n` and degree `r` is the image in
`U(𝔤𝔩ₙ)` of the coefficient of `u ^ (k - r)` in the column-ordered determinant of `𝔤𝔩ₖ`, for the
upper-left corner `𝔤𝔩ₖ ⊆ 𝔤𝔩ₙ`. The rational Weyl module `V_λ` of `GL n ℂ` is a module over `U(𝔤𝔩ₙ)`
through the differential of its action. On the Gelfand–Tsetlin line of a pattern `P` with top
weight `λ` this generator acts by the elementary symmetric polynomial

`e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))`

of the shifted row of `P` of length `k` (`TauCeti.capelliEigenvalue`). The `n (n + 1) / 2`
generators with `1 ≤ r ≤ k ≤ n` separate the patterns, so the line of `P` is exactly their joint
eigenspace for the eigenvalues of `P`.

## Main results

* `TauCeti.lift_differential_rationalWeylRep_capelliInvariant_apply`: the action of the Capelli
  invariants of `𝔤𝔩ₙ` on `V_λ`.
* `TauCeti.lift_differential_capelliGenerator_apply_of_mem_gtLine` and
  `TauCeti.lift_differential_capelliGenerator_apply_gtBasis`: the Capelli generators are
  simultaneously diagonal on the Gelfand–Tsetlin lines, and in the Gelfand–Tsetlin basis.
* `TauCeti.GTPattern.eq_of_forall_capelliEigenvalue_eq`: the eigenvalues determine the pattern.
* `TauCeti.mem_gtLine_iff_forall_capelliGenerator`: the Gelfand–Tsetlin line of a pattern is the
  joint eigenspace of the Capelli generators.

## References

* A. Molev, *Gelfand-Tsetlin bases for classical Lie algebras*, in Handbook of Algebra, Vol. 4
  (2006), 109–170, (2.21)–(2.22) and Theorem 2.3.
-/

public section

open Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- **The Capelli eigencharacter separates patterns.** Over a commutative ring of characteristic
zero, two Gelfand–Tsetlin patterns are equal as soon as, at every level `k ≤ n`, their rows of
length `k` have the same highest-weight eigenvalues of the Capelli invariants of `gl k` in degrees
`1, …, k`. -/
theorem GTPattern.eq_of_forall_capelliEigenvalue_eq {n : ℕ} {K : Type*} [CommRing K] [CharZero K]
    {P Q : GTPattern n}
    (h : ∀ k ≤ n, ∀ r ∈ Finset.Icc 1 k,
      capelliEigenvalue (fun i : Fin k ↦ (P i k : K)) r =
        capelliEigenvalue (fun i : Fin k ↦ (Q i k : K)) r) :
    P = Q := by
  refine GTPattern.ext fun i k ↦ ?_
  by_cases hik : i < k ∧ k ≤ n
  · have hrow := TauCeti.eq_of_forall_capelliEigenvalue_eq (K := K)
      (μ := fun i : Fin k ↦ P i k) (μ' := fun i : Fin k ↦ Q i k)
      (fun a b hab ↦ P.entry_anti hab b.isLt) (fun a b hab ↦ Q.entry_anti hab b.isLt)
      (h k hik.2)
    exact congrFun hrow ⟨i, hik.1⟩
  · rw [P.entry_eq_zero (by omega), Q.entry_eq_zero (by omega)]

variable {n : ℕ} (l : DominantWeight n)

/-- **The Capelli invariants on a rational Weyl module.** The Capelli invariant `C_r` of `U(𝔤𝔩ₙ)`
acts on the rational Weyl module `V_λ`, through the differential of its action, by the scalar
`e_r(λ₀, λ₁ - 1, …, λₙ₋₁ - (n - 1))`. -/
theorem lift_differential_rationalWeylRep_capelliInvariant_apply (r : ℕ)
    (v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (capelliInvariant ℂ n r) v =
      capelliEigenvalue (fun i ↦ ((l : Fin n → ℤ) i : ℂ)) r • v :=
  lift_differential_rationalWeylRep_apply_of_mem_center l (capelliInvariant_mem_center ℂ n r)
    (fun hw ↦ capelliInvariant_smul_of_isGlHighestWeightVector hw r) v

/-- **The Gelfand–Tsetlin lines are joint eigenlines of the Capelli generators.** On the
Gelfand–Tsetlin line of a pattern `P` with top weight `λ`, inside the rational Weyl module `V_λ` of
`GL n ℂ`, the Capelli generator of degree `r` at level `k ≤ n` acts through the differential by
`e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))`. -/
theorem lift_differential_capelliGenerator_apply_of_mem_gtLine
    (P : {P : GTPattern n // P.topWeight = l}) {k : ℕ} (hk : k ≤ n) (r : ℕ)
    {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} (hv : v ∈ gtLine l P) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (capelliGenerator ℂ hk r) v =
      capelliEigenvalue (fun i : Fin k ↦ (P.val i k : ℂ)) r • v := by
  rw [capelliGenerator_def]
  exact lift_differential_map_glEmbedding_apply_of_mem_center_of_mem_gtLine l P hk
    (capelliInvariant_mem_center ℂ k r)
    (fun hw ↦ capelliInvariant_smul_of_isGlHighestWeightVector hw r) hv

/-- **The Capelli generators are diagonal in the Gelfand–Tsetlin basis.** The generator of degree
`r` at level `k ≤ n` acts on the basis vector of a pattern `P` by
`e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))`. -/
theorem lift_differential_capelliGenerator_apply_gtBasis
    (P : {P : GTPattern n // P.topWeight = l}) {k : ℕ} (hk : k ≤ n) (r : ℕ) :
    UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
        (capelliGenerator ℂ hk r) (gtBasis l P) =
      capelliEigenvalue (fun i : Fin k ↦ (P.val i k : ℂ)) r • gtBasis l P :=
  lift_differential_capelliGenerator_apply_of_mem_gtLine l P hk r (gtBasis_mem_gtLine l P)

/-- **The Gelfand–Tsetlin line of a pattern is a joint eigenspace of the Capelli generators.** A
vector of the rational Weyl module `V_λ` of `GL n ℂ` lies in the Gelfand–Tsetlin line of a pattern
`P` with top weight `λ` exactly when each Capelli generator of level `k` and degree `r`, with
`1 ≤ r ≤ k ≤ n`, acts on it by `e_r(P 0 k, P 1 k - 1, …, P (k - 1) k - (k - 1))`. -/
theorem mem_gtLine_iff_forall_capelliGenerator (P : {P : GTPattern n // P.topWeight = l})
    {v : (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule} :
    v ∈ gtLine l P ↔ ∀ (k : ℕ) (hk : k ≤ n), ∀ r ∈ Finset.Icc 1 k,
      UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
          (capelliGenerator ℂ hk r) v =
        capelliEigenvalue (fun i : Fin k ↦ (P.val i k : ℂ)) r • v := by
  classical
  refine ⟨fun hv k hk r _ ↦ lift_differential_capelliGenerator_apply_of_mem_gtLine l P hk r hv,
    fun h ↦ ?_⟩
  -- Index the generators by the pairs `(k, r)` with `k ≤ n` and `1 ≤ r ≤ k`.
  let I := {kr : ℕ × ℕ // kr.1 ≤ n ∧ kr.2 ∈ Finset.Icc 1 kr.1}
  let χ (Q : {P : GTPattern n // P.topWeight = l}) (x : I) : ℂ :=
    capelliEigenvalue (fun i : Fin x.val.1 ↦ (Q.val i x.val.1 : ℂ)) x.val.2
  have hle (Q : {P : GTPattern n // P.topWeight = l}) :
      gtLine l Q ≤ ⨅ x : I,
        Module.End.eigenspace (M := (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule)
          (UniversalEnvelopingAlgebra.lift ℂ (isRationalRep_rationalWeylRep n l).differential
            (capelliGenerator ℂ x.property.1 x.val.2)) (χ Q x) :=
    le_iInf fun x _ hw ↦ Module.End.mem_eigenspace_iff.mpr
      (lift_differential_capelliGenerator_apply_of_mem_gtLine l Q x.property.1 x.val.2 hw)
  have hχ : Function.Injective χ := fun Q Q' hQ ↦
    Subtype.ext (GTPattern.eq_of_forall_capelliEigenvalue_eq (K := ℂ)
      fun k hk r hr ↦ congrFun hQ ⟨(k, r), hk, hr⟩)
  have hline := iInf_eigenspace_eq_of_iSup_eq_top
    (V := (weylModuleOfShape ℂ n l.detShiftShape).toSubmodule) _ hle
    (isInternal_gtLine l).submodule_iSup_eq_top hχ P
  rw [← hline]
  exact (Submodule.mem_iInf _).mpr fun x ↦
    Module.End.mem_eigenspace_iff.mpr (h x.val.1 x.property.1 x.val.2 x.property.2)

end TauCeti
