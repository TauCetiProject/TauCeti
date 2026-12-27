/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Completion
public import TauCeti.RingTheory.FilteredAlgebra.PowerSeries
public import TauCeti.RingTheory.PowerSeries.PowOf
import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup.Exp
import TauCeti.RingTheory.Derivation.Exp
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The ray-series formula for the tropical vertex group

Fix a nonzero allowed degree `n` and a character `c` of the tangent lattice with `c (ρ n) = 0`.
For a power series `L`, the fields `(coeff j L) z^{j n} ∂_c` with `j ≥ 1` have degrees tending to
infinity, so their sum `L(z^n) ∂_c` has an exponential `TauCeti.TropicalVertex.rayElement` in the
tropical vertex group; the constant coefficient of `L` is discarded. The derivation `∂_c` kills the
monomials `z^{j n}` and multiplies a coefficient of degree `p` by `c (ρ p)`. Hence, when `L` has
no constant term, the completed action of this element multiplies such a coefficient by the value
of `exp (c (ρ p) L)` at `z^n`.

For `L = log f` with `f` of constant coefficient one, this is the ray-series formula
`exp (log f ∂_c) (z^p) = z^p f(z^n) ^ (c (ρ p))`, with the power `f ^ a = exp (a log f)` of
`PowerSeries.powOf`. For an integral normal `m`, whose character is its integer cast, the exponent
`m (ρ p)` is an integer and the power is taken in the group of units of power series.

## Main definitions

* `TauCeti.TropicalVertex.rayCharacter`: the character `c` in the degrees of the ray of `n`.
* `TauCeti.TropicalVertex.rayField`: the truncation of `L(z^n) ∂_c` to degrees at most `k • n`.
* `TauCeti.TropicalVertex.rayElement`: the exponential of `L(z^n) ∂_c` in the tropical vertex
  group.

## Main results

* `TauCeti.TropicalVertex.rayField_def`: the truncated field as a sum of fields
  `(coeff (j + 1) L) z^{(j + 1) n} ∂_c`.
* `TauCeti.TropicalVertex.action_rayField_apply_of_mem_gradeBy`: for `L` without constant term,
  the truncated field multiplies a coefficient of degree `p` by `c (ρ p)` times the truncation of
  `L(z^n)`.
* `TauCeti.TropicalVertex.completedAction_rayElement_toCompletion`: for `L` without constant term,
  the completed action multiplies a coefficient of degree `p` by `exp (c (ρ p) L)(z^n)`.
* `TauCeti.TropicalVertex.completedAction_rayElement_logOf_toCompletion`: the ray-series formula.
* `TauCeti.TropicalVertex.completedAction_rayElement_logOf_toCompletion_zpow`: the ray-series
  formula for an integral normal, with an integer power of a unit.

The construction parallels the quantum ray elements `TauCeti.QuantumTorus.rayBCHElement`.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(i), [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5).
* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*, §1.1,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2).
-/

public section

noncomputable section

open AddMonoidAlgebra PowerSeries
open scoped TauCeti.TropicalVertex

namespace TauCeti.PositiveDegrees

/-- A monomial whose exponent is a nonzero allowed degree has image in the first ideal of the
completion of the coefficient filtration. -/
theorem toCompletion_single_mem_completionIdeal_one {R Γ : Type*} [CommRing R] [AddCommMonoid Γ]
    (d : PositiveDegrees Γ) (Q : AddSubmonoid Γ) {n : Q} (hn : n.val ∈ d.monoid)
    (hn0 : n.val ≠ 0) :
    (d.coefficientFiltration Q R).toCompletion (single n 1) ∈
      (d.coefficientFiltration Q R).completionIdeal 1 :=
  ((d.coefficientFiltration Q R).toCompletion_mem_completionIdeal_iff 1 _).mpr
    (d.single_mem_coefficientFiltration_ideal_one Q hn hn0 1)

end TauCeti.PositiveDegrees

namespace TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]
variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) {n : Γ} (hn : n ∈ d.monoid) (hn0 : n ≠ 0)

section CommSemiring

variable [CommSemiring R] (c : Λ →+ R) (hc : c (ρ n) = 0)

/-- The tangent character `c`, which vanishes on `ρ n`, as a character in the degree `(j + 1) • n`
of the ray of `n`. -/
def rayCharacter (j : ℕ) : characters d ρ R ((j + 1) • n) :=
  ⟨c, (mem_characters_of_mem d ρ (d.monoid.nsmul_mem hn _)
    (d.nsmul_ne_zero hn hn0 j.succ_pos)).mpr (by rw [map_nsmul, map_nsmul, hc, smul_zero])⟩

/-- The character underlying `rayCharacter` is `c`. -/
@[simp]
theorem coe_rayCharacter (j : ℕ) :
    (rayCharacter d ρ hn hn0 c hc j : Λ →+ R) = c := (rfl)

end CommSemiring

variable [CommRing R] (c : Λ →+ R) (hc : c (ρ n) = 0)

/-- The truncation `∑_{1 ≤ j ≤ k} (coeff j L) z^{j n} ∂_c` of the field `L(z^n) ∂_c`. The constant
coefficient of `L` is discarded. -/
def rayField (k : ℕ) (L : R⟦X⟧) : tropicalVertexLieAlgebra R d ρ :=
  ∑ j ∈ Finset.range k,
    PowerSeries.coeff (j + 1) L • single d ρ ((j + 1) • n) (rayCharacter d ρ hn hn0 c hc j)

/-- The truncated ray field is the sum of the fields `(coeff (j + 1) L) z^{(j + 1) n} ∂_c` with
`j < k`. -/
theorem rayField_def (k : ℕ) (L : R⟦X⟧) :
    rayField d ρ hn hn0 c hc k L = ∑ j ∈ Finset.range k,
      PowerSeries.coeff (j + 1) L • single d ρ ((j + 1) • n) (rayCharacter d ρ hn hn0 c hc j) :=
  (rfl)

section Action

variable (Q : AddSubmonoid Γ) (hQ : d.monoid ≤ Q)

private theorem action_rayField_apply_of_mem_gradeBy_aux (k : ℕ) (L : R⟦X⟧) {p : Γ} {a : R[Q]}
    (ha : a ∈ AddMonoidAlgebra.gradeBy R Q.subtype p) :
    action d ρ Q hQ (rayField d ρ hn hn0 c hc k L) a =
      c (ρ p) • ((∑ j ∈ Finset.range k, PowerSeries.coeff (j + 1) L •
        AddMonoidAlgebra.single (⟨n, hQ hn⟩ : Q) (1 : R) ^ (j + 1)) * a) := by
  rw [rayField_def, map_sum, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
    LinearMap.sum_apply, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Derivation.coeFn_coe, map_smul, smul_apply,
    action_single_apply_of_mem_gradeBy d ρ Q hQ (hQ (d.monoid.nsmul_mem hn _)) _ ha, single_pow,
    one_pow, AddSubmonoidClass.mk_nsmul, coe_rayCharacter, smul_mul_assoc, smul_comm]

/-- The truncated ray field multiplies a coefficient of degree `p` by `c (ρ p)` times the truncation
of `L(z^n)` below `k + 1`, when `L` has no constant term. -/
theorem action_rayField_apply_of_mem_gradeBy (k : ℕ) {L : R⟦X⟧} (hL : constantCoeff L = 0)
    {p : Γ} {a : R[Q]} (ha : a ∈ AddMonoidAlgebra.gradeBy R Q.subtype p) :
    action d ρ Q hQ (rayField d ρ hn hn0 c hc k L) a =
      c (ρ p) • (Polynomial.aeval (AddMonoidAlgebra.single (⟨n, hQ hn⟩ : Q) (1 : R))
        (trunc (k + 1) L) * a) := by
  rw [action_rayField_apply_of_mem_gradeBy_aux d ρ hn hn0 c hc Q hQ k L ha, aeval_trunc,
    Finset.sum_range_succ', coeff_zero_eq_constantCoeff_apply, hL, zero_smul, add_zero]

/-- The truncated ray field annihilates every polynomial in `z^n`. It takes priority over
`Derivation.map_aeval`, which would expand the polynomial instead. -/
@[simp high]
theorem action_rayField_apply_aeval (k : ℕ) (L : R⟦X⟧) (P : Polynomial R) :
    action d ρ Q hQ (rayField d ρ hn hn0 c hc k L)
      (Polynomial.aeval (AddMonoidAlgebra.single (⟨n, hQ hn⟩ : Q) (1 : R)) P) = 0 := by
  rw [Derivation.map_aeval,
    action_rayField_apply_of_mem_gradeBy_aux d ρ hn hn0 c hc Q hQ k L (p := n)
      (AddMonoidAlgebra.single_mem_gradeBy (R := R) Q.subtype ⟨n, hQ hn⟩ 1), hc, zero_smul,
    smul_zero]

end Action

variable [DecidableEq Γ] [Algebra ℚ R]

local notation "ℒ" => fun m : Γ ↦ Submodule.restrictScalars ℚ (grading (R := R) d ρ m)

private theorem rayField_sub_mem_degreeIdeal {k l : ℕ} (h : k ≤ l) (L : R⟦X⟧) :
    rayField d ρ hn hn0 c hc l L - rayField d ρ hn hn0 c hc k L ∈ d.degreeIdeal ℒ k := by
  rw [← LieSubmodule.mem_toSubmodule, PositiveDegrees.degreeIdeal_toSubmodule, rayField_def,
    rayField_def, ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj ↦ d.le_degreeSubmodule _ (n := (j + 1) • n) ?_ ?_
  · exact (Int.ofNat_lt.mpr (Nat.lt_succ_of_le (Finset.mem_Ico.mp hj).1)).trans_le
      (d.le_degree_nsmul hn hn0 (j + 1))
  · exact (Submodule.restrictScalars_mem ℚ _ _).mpr
      (Submodule.smul_mem _ _ (single_mem_grading _ _))

/-- The exponential `exp (L(z^n) ∂_c)` in the tropical vertex group: at order `k` it is the BCH
exponential of the class of `rayField d ρ hn hn0 c hc k L`. The constant coefficient of `L` is
discarded. -/
def rayElement (L : R⟦X⟧) : tropicalVertexGroup (R := R) d ρ :=
  d.completedBCHExp ℒ <| LieIdeal.completionMk _ (d.degreeIdeal_antitone ℒ)
    (fun k ↦ (d.degreeIdeal ℒ k).mkQ (rayField d ρ hn hn0 c hc k L)) fun k ↦ by
      rw [LieIdeal.mkQ_apply, LieIdeal.mkQ_apply, LieIdeal.factor_apply]
      exact (Submodule.Quotient.eq _).mpr
        (rayField_sub_mem_degreeIdeal d ρ hn hn0 c hc (Nat.le_succ k) L)

/-- At order `k`, `rayElement` is the BCH exponential of the class of `rayField` at order `k`. -/
@[simp]
theorem projection_rayElement (L : R⟦X⟧) (k : ℕ) :
    CompletedGroup.projection k (rayElement d ρ hn hn0 c hc L) =
      BCHGroup.exp ((d.degreeIdeal ℒ k).mkQ (rayField d ρ hn hn0 c hc k L)) :=
  by rw [rayElement, PositiveDegrees.projection_completedBCHExp,
    LieIdeal.completionProjection_completionMk]

section Completed

variable (Q : AddSubmonoid Γ) (hQ : d.monoid ≤ Q)

/-- The completed action of `exp (L(z^n) ∂_c)` multiplies a coefficient `a` of degree `p` by the
value at `z^n` of `exp (c (ρ p) L)`, when `L` has no constant term. -/
theorem completedAction_rayElement_toCompletion {L : R⟦X⟧} (hL : constantCoeff L = 0) {p : Γ}
    {a : R[Q]} (ha : a ∈ AddMonoidAlgebra.gradeBy R Q.subtype p) :
    completedAction d ρ Q hQ (rayElement d ρ hn hn0 c hc L)
        ((d.coefficientFiltration Q R).toCompletion a) =
      (d.coefficientFiltration Q R).toCompletion a *
        (d.coefficientFiltration Q R).evalCompletion
          (d.toCompletion_single_mem_completionIdeal_one Q (n := ⟨n, hQ hn⟩) hn hn0)
          ((exp R).subst (c (ρ p) • L)) := by
  let : Fact (d.monoid ≤ Q) := ⟨hQ⟩
  set F := d.coefficientFiltration Q R
  have hx := d.toCompletion_single_mem_completionIdeal_one (R := R) Q (n := ⟨n, hQ hn⟩) hn hn0
  have hcL : constantCoeff (c (ρ p) • L) = 0 := by simp [hL]
  refine F.completion_ext fun k ↦ ?_
  rw [projection_completedAction, projection_rayElement, LieIdeal.mkQ_apply,
    truncatedAction_exp_mk, AlgFiltration.quotientExpLieAction_apply, map_mul,
    F.evalCompletion_subst_exp hx hcL, AlgFiltration.projection_completedExp,
    AlgFiltration.projection_toCompletion]
  -- Reduce the coercion of the anonymous subtype element produced by `projection_completedExp`.
  dsimp only
  rw [map_smul, ← AlgFiltration.projectionₐ_apply (R := R), map_smul,
    AlgFiltration.projectionₐ_apply, AlgFiltration.projection_evalCompletion_toCompletion]
  -- The order-`k` action of the truncated field is a nilpotent derivation `δ` of the quotient.
  set D := F.quotientLieAction d (grading (R := R) d ρ) k (rayField d ρ hn hn0 c hc k L)
  set Y := Polynomial.aeval (AddMonoidAlgebra.single (⟨n, hQ hn⟩ : Q) (1 : R)) (trunc (k + 1) L)
  let δ : Derivation R (R[Q] ⧸ F.ideal (k + 1)) (R[Q] ⧸ F.ideal (k + 1)) :=
    Derivation.mk' D fun u v ↦ by
      rw [F.quotientLieAction_mul, smul_eq_mul, smul_eq_mul, mul_comm (D u) v]
  have hδ : δ.toLinearMap = D := Derivation.coe_mk'_linearMap _ _
  have hmk (z : R[Q]) : δ (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (action d ρ Q hQ (rayField d ρ hn hn0 c hc k L) z) := by
    rw [Derivation.coe_mk', F.quotientLieAction_mk, lie_eq_action]
  -- It kills the truncation `Y` of `L(z^n)` and multiplies `a` by `c (ρ p) Y`.
  have hY : δ (Ideal.Quotient.mk _ Y) = 0 := by
    rw [hmk, action_rayField_apply_aeval, map_zero]
  have hYn : IsNilpotent (Ideal.Quotient.mk (F.ideal (k + 1)) Y) := by
    rw [← AlgFiltration.projection_evalCompletion_toCompletion F hx]
    exact F.isNilpotent_projection (F.evalCompletion_mem_completionIdeal_one hx hL) k
  have ha' : δ (Ideal.Quotient.mk _ a) =
      (c (ρ p) • Ideal.Quotient.mk _ Y) * Ideal.Quotient.mk (F.ideal (k + 1)) a := by
    rw [hmk, action_rayField_apply_of_mem_gradeBy d ρ hn hn0 c hc Q hQ k hL ha,
      ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, map_mul, smul_mul_assoc]
  have hδn : IsNilpotent δ.toLinearMap := by
    rw [hδ]
    exact F.isNilpotent_quotientLieAction d _ k _
  rw [← hδ, δ.exp_toLinearMap_apply_of_mul hδn (by rw [δ.map_smul, hY, smul_zero]) (hYn.smul _)
    ha', mul_comm]

/-- **The ray-series formula.** For a series `f` with constant coefficient one, the completed action
of `exp (log f (z^n) ∂_c)` multiplies a coefficient `a` of degree `p` by `f(z^n) ^ c (ρ p)`, the
value at `z^n` of the power `f ^ r = exp (r log f)` of `PowerSeries.powOf`. -/
theorem completedAction_rayElement_logOf_toCompletion {f : R⟦X⟧} (hf : constantCoeff f = 1)
    {p : Γ} {a : R[Q]} (ha : a ∈ AddMonoidAlgebra.gradeBy R Q.subtype p) :
    completedAction d ρ Q hQ (rayElement d ρ hn hn0 c hc (logOf f))
        ((d.coefficientFiltration Q R).toCompletion a) =
      (d.coefficientFiltration Q R).toCompletion a *
        (d.coefficientFiltration Q R).evalCompletion
          (d.toCompletion_single_mem_completionIdeal_one Q (n := ⟨n, hQ hn⟩) hn hn0)
          (powOf f (c (ρ p))) := by
  rw [powOf_def]
  exact completedAction_rayElement_toCompletion d ρ hn hn0 c hc Q hQ (constantCoeff_logOf hf) ha

/-- **The ray-series formula for an integral normal.** Let `m` be an integral normal with
`m (ρ n) = 0`, acting through its integer cast, and `u` a unit power series with constant
coefficient one. The completed action of `exp (log u (z^n) ∂_m)` multiplies a coefficient `a` of
degree `p` by the value at `z^n` of the integer power `u ^ m (ρ p)` in the group of units. -/
theorem completedAction_rayElement_logOf_toCompletion_zpow (m : Λ →+ ℤ) (hm : m (ρ n) = 0)
    {u : R⟦X⟧ˣ} (hu : constantCoeff (u : R⟦X⟧) = 1) {p : Γ} {a : R[Q]}
    (ha : a ∈ AddMonoidAlgebra.gradeBy R Q.subtype p) :
    completedAction d ρ Q hQ
        (rayElement d ρ hn hn0 ((Int.castAddHom R).comp m) (by simp [hm]) (logOf (u : R⟦X⟧)))
        ((d.coefficientFiltration Q R).toCompletion a) =
      (d.coefficientFiltration Q R).toCompletion a *
        (d.coefficientFiltration Q R).evalCompletion
          (d.toCompletion_single_mem_completionIdeal_one Q (n := ⟨n, hQ hn⟩) hn hn0)
          ((u ^ m (ρ p) : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [completedAction_rayElement_logOf_toCompletion d ρ hn hn0 _ _ Q hQ hu ha,
    AddMonoidHom.comp_apply, Int.coe_castAddHom, powOf_intCast hu]

end Completed

end TauCeti.TropicalVertex
