/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap

/-!
# Theta coordinates of a polarized period map and the theta law

Let `x = (β_Y, Q, B)` be a polarized period map for `g ∈ GL_n(𝔸_f)` and PEL data `D`
(`TauCeti.PolarizedPeriodMap`), with Riemann form `E_B`, lattices `Λ_S` over subgroups
`S ⊆ T_n = (𝔸_f/Ô)ⁿ`, the subgroups `Λ ⊆ T` of `D`, and `β₁ = #T β - ⌊#T / 2⌋` acting on `V` as
`b = x.scalarAction β₁`. Let `(B, χ_D)` be the Appell–Humbert datum of `x` for the period lattice
`Λ_0` (`TauCeti.PolarizedPeriodMap.appellHumbertData`), with twisted translations `T_u` and
normalised translations `N_u = exp (πi E_B (u, b u))⁻¹ T_u`.

For `t ∈ T_n` let `a_t = Q y_t` (`TauCeti.PolarizedPeriodMap.liftPoint`) for a chosen `y_t ∈ Eⁿ`
with class `[y_t]_g = t`. Two period points `Q y`, `Q z` differ by a vector of `Λ_0` exactly when
`[y]_g = [z]_g`. The dual of `Λ_0` for `E_B` is `Λ_T`, so `E_B (a, l)` is an integer for `a ∈ Λ_T`
and `l ∈ Λ_0`, and `exp (2πi E_B (a, w))` for `w ∈ Λ_T` only depends on `a` modulo `Λ_0`.

**The character `c_u`.** For `u ∈ Λ_T`, `t ↦ c_u (t) = exp (2πi E_B (a_t, b u))` is a character of
`T` (`TauCeti.PolarizedPeriodMap.bicharacter`), since `b u ∈ Λ_T`. Writing
`b u = β (#T u) - ⌊#T / 2⌋ u` with `β (#T u) ∈ Λ_0` shows `E_B (a, b u) ≡ -⌊#T / 2⌋ E_B (a, u)`
modulo `ℤ` for `a ∈ Λ_T`, which gives the symmetry `c_{a_s} (-t) = c_{a_t} (s)`. As `#T Λ_T ⊆ Λ_0`,
the values of `c_u` and `exp (πi E_B (u, b u))` are roots of unity.

**Theta coordinates.** Let `ϑ` be a theta function of `(B, χ_D)` for `Λ_0`, for instance a
generator of the line of theta functions for `Λ_Λ`
(`TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`). The *theta
coordinate* at `t ∈ T` is `θ_t = N_{a_t} ϑ` (`TauCeti.PolarizedPeriodMap.thetaCoord`). By the
Heisenberg law `N_u N_v = exp (2πi E_B (v, b u)) N_{u + v}` and the integrality above:

* `θ_t = N_{Q y} ϑ` for every `y ∈ Eⁿ` representing `t`, so `θ_t` does not depend on the choice
  of `y_t`;
* `θ_t` is again a theta function of `(B, χ_D)` for `Λ_0`, nonzero if `ϑ` is;
* if `ϑ` is a theta function for `Λ_Λ`, then `θ_s = ϑ = θ_0` for `s ∈ Λ`;
* (*theta law*) for `y ∈ Eⁿ` with `[y]_g = s ∈ T` and `u = Q y`,
  `N_u θ_t = c_u (t) θ_{s + t}`, that is `T_u θ_t = exp (πi E_B (u, b u)) c_u (t) θ_{s + t}`.
  On `Λ_Λ` the factor `exp (πi E_B (u, b u))` is the multiplier `χ_D (u)`.

## Main definitions

* `TauCeti.PolarizedPeriodMap.liftPoint`: the point `a_t = Q y_t` over `t ∈ T_n`.
* `TauCeti.PolarizedPeriodMap.bicharacter`: the character `c_u` of `T`, for `u ∈ Λ_T`.
* `TauCeti.PolarizedPeriodMap.thetaCoord`: the theta coordinate `θ_t = N_{a_t} ϑ`.

## Main results

* `TauCeti.PolarizedPeriodMap.bicharacter_apply_neg`: `c_{a_s} (-t) = c_{a_t} (s)`.
* `TauCeti.PolarizedPeriodMap.bicharacter_apply_pow_natCard_eq_one`,
  `TauCeti.PolarizedPeriodMap.circleExp_pi_mul_riemannForm_pow_eq_one`: the factors of the theta
  law are roots of unity.
* `TauCeti.PolarizedPeriodMap.thetaCoord_eq_normalizedTranslate`: `θ_t = N_{Q y} ϑ` for every
  representative `y` of `t`.
* `TauCeti.PolarizedPeriodMap.thetaCoord_mem_thetaSpace`,
  `TauCeti.PolarizedPeriodMap.thetaCoord_ne_zero`: `θ_t` is a theta function for `Λ_0`, nonzero
  if `ϑ` is.
* `TauCeti.PolarizedPeriodMap.thetaCoord_eq_self_of_mem_lagrangian`: `θ_s = ϑ` for `s ∈ Λ`.
* `TauCeti.PolarizedPeriodMap.normalizedTranslate_thetaCoord`,
  `TauCeti.PolarizedPeriodMap.twistedTranslate_thetaCoord`: the theta law.

## References

* Ported from `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean): `New.ThetaTori.PeriodMap.bicharacter`,
  `New.ThetaTori.PeriodMap.riemannPhase_rescaledBeta_eq`,
  `New.ThetaTori.PeriodMap.bicharacter_neg_eq_swap`, `New.ThetaTori.PeriodMap.thetaCoord`,
  `New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace`, `New.ThetaTori.PeriodMap.thetaCoord_ne_zero`,
  `New.ThetaTori.PeriodMap.thetaCoord_eq_of_mem_lagrangian`,
  `New.ThetaTori.PeriodMap.thetaCoord_eq_normalizedShift`,
  `New.ThetaTori.PeriodMap.thetaShift_thetaCoord`,
  `New.ThetaTori.PeriodMap.valuation_multiplier_mul_bicharacter_eq_one`. Here the theta
  coordinates are attached to any theta function `ϑ` for `Λ_0` rather than to a chosen generator
  of the line for `Λ_Λ`, and the roots of unity are stated by their orders.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-! ### Period points modulo the period lattice -/

/-- Two period points `Q y` and `Q z` differ by a vector of the period lattice `Λ_0` exactly when
`[y]_g = [z]_g`. -/
theorem periodPoint_sub_periodPoint_mem_periodLattice_iff {y z : n → E} :
    x.periodPoint y - x.periodPoint z ∈ x.periodLattice ↔ g.torsionClass y = g.torsionClass z := by
  rw [← map_sub, periodPoint_mem_latticeOver, AddSubgroup.mem_bot, map_sub, sub_eq_zero]

/-- The **point over** `t ∈ T_n`: the period point `a_t = Q y_t` of a chosen `y_t ∈ Eⁿ` with
`[y_t]_g = t`. -/
def liftPoint (t : n → AdeleQuotient (𝓞 E) E) : V :=
  x.periodPoint (Function.surjInv g.torsionClass_surjective t)

/-- `Q y - a_t ∈ Λ_0` for every `y ∈ Eⁿ` with `[y]_g = t`. -/
theorem periodPoint_sub_liftPoint_mem_periodLattice {y : n → E}
    {t : n → AdeleQuotient (𝓞 E) E} (hy : g.torsionClass y = t) :
    x.periodPoint y - x.liftPoint t ∈ x.periodLattice := by
  rw [liftPoint, periodPoint_sub_periodPoint_mem_periodLattice_iff,
    Function.surjInv_eq g.torsionClass_surjective, hy]

/-- `a_t ∈ Λ_S` exactly when `t ∈ S`. -/
@[simp]
theorem liftPoint_mem_latticeOver {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    {t : n → AdeleQuotient (𝓞 E) E} : x.liftPoint t ∈ x.latticeOver S ↔ t ∈ S := by
  rw [liftPoint, periodPoint_mem_latticeOver, Function.surjInv_eq g.torsionClass_surjective]

/-! ### Integrality of the Riemann form between `Λ_T` and `Λ_0` -/

variable {x} in
/-- `E_B (a, l)` is an integer for `a ∈ Λ_T` and `l ∈ Λ_0`, as `Λ_T` is the dual of `Λ_0`. -/
theorem exists_riemannForm_eq_intCast_of_mem {a l : V} (ha : a ∈ x.latticeOver D.dualTorsion)
    (hl : l ∈ x.periodLattice) : ∃ k : ℤ, x.form.riemannForm a l = k := by
  rw [← x.dualSubmodule_periodLattice, LinearMap.BilinForm.mem_dualSubmodule] at ha
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (ha l hl)
  exact ⟨k, by simpa using hk.symm⟩

variable {x} in
/-- For `w ∈ Λ_T`, `exp (2πi E_B (a, w))` only depends on `a` modulo `Λ_0`. -/
theorem circleExp_riemannForm_eq_of_sub_mem {a a' w : V} (hw : w ∈ x.latticeOver D.dualTorsion)
    (h : a - a' ∈ x.periodLattice) :
    Circle.exp (2 * π * x.form.riemannForm a w) = Circle.exp (2 * π * x.form.riemannForm a' w) := by
  obtain ⟨k, hk⟩ := exists_riemannForm_eq_intCast_of_mem hw h
  have h' : x.form.riemannForm a w = x.form.riemannForm a' w + ↑(-k) := by
    rw [Int.cast_neg, ← hk, ContinuousLinearMap.riemannForm_swap x.form (a - a') w, neg_neg,
      map_sub, LinearMap.sub_apply]
    ring
  rw [h', mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]

variable {x} in
/-- **The congruence of `E_B (a, β₁ u)`**: for `a, u ∈ Λ_T`, `E_B (a, β₁ u)` is congruent to
`-⌊#T / 2⌋ E_B (a, u)` modulo `ℤ`. -/
theorem exists_riemannForm_scalarAction_rescaledBeta_eq {a u : V}
    (ha : a ∈ x.latticeOver D.dualTorsion) (hu : u ∈ x.latticeOver D.dualTorsion) :
    ∃ k : ℤ, x.form.riemannForm a (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) =
      k - (Nat.card D.dualTorsion / 2 : ℕ) * x.form.riemannForm a u := by
  have h0 : x.scalarAction (algebraMap (𝓞 E) E D.beta) (Nat.card D.dualTorsion • u) ∈
      x.periodLattice :=
    x.scalarAction_mem_latticeOver D.beta
      (fun s hs ↦ by rw [AddSubgroup.mem_bot.mp hs, smul_zero]; exact zero_mem _)
      (x.natCard_nsmul_mem_periodLattice hu)
  obtain ⟨k, hk⟩ := exists_riemannForm_eq_intCast_of_mem ha h0
  refine ⟨k, ?_⟩
  have h : x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u =
      x.scalarAction (algebraMap (𝓞 E) E D.beta) (Nat.card D.dualTorsion • u) -
        (Nat.card D.dualTorsion / 2) • u := by
    simp [D.rescaledBeta_def, map_nsmul]
  rw [h, map_sub, hk, map_nsmul, nsmul_eq_mul]

/-! ### The character `c_u` of `T` -/

/-- **The character `c_u` of `T`** for `u ∈ Λ_T`: `c_u (t) = exp (2πi E_B (a_t, β₁ u))`, where
`a_t` is the point over `t`. It is a character since `β₁ u ∈ Λ_T` and `a_{s + t} - a_s - a_t` lies
in `Λ_0`. -/
def bicharacter (u : x.latticeOver D.dualTorsion) : AddChar D.dualTorsion Circle where
  toFun t := Circle.exp (2 * π *
    x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u))
  map_zero_eq_one' := by
    rw [circleExp_riemannForm_eq_of_sub_mem (a' := 0)
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property)
      (by simp)]
    simp
  map_add_eq_mul' s t := by
    have h : x.liftPoint ↑(s + t) - (x.liftPoint s + x.liftPoint t) ∈ x.periodLattice := by
      rw [liftPoint, liftPoint, liftPoint, ← map_add,
        periodPoint_sub_periodPoint_mem_periodLattice_iff, map_add]
      simp only [Function.surjInv_eq g.torsionClass_surjective, AddSubgroup.coe_add]
    rw [circleExp_riemannForm_eq_of_sub_mem
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property) h, map_add,
      LinearMap.add_apply, mul_add, Circle.exp_add]

/-- The defining formula of `TauCeti.PolarizedPeriodMap.bicharacter`. -/
theorem bicharacter_apply (u : x.latticeOver D.dualTorsion) (t : D.dualTorsion) :
    x.bicharacter u t = Circle.exp (2 * π *
      x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) :=
  -- the definition of `bicharacter`
  (rfl)

/-- **Symmetry of the characters**: `c_{a_s} (-t) = c_{a_t} (s)` for `s, t ∈ T`. -/
theorem bicharacter_apply_neg (s t : D.dualTorsion) :
    x.bicharacter ⟨x.liftPoint s, (x.liftPoint_mem_latticeOver).mpr s.property⟩ (-t) =
      x.bicharacter ⟨x.liftPoint t, (x.liftPoint_mem_latticeOver).mpr t.property⟩ s := by
  have hs : x.liftPoint s ∈ x.latticeOver D.dualTorsion :=
    (x.liftPoint_mem_latticeOver).mpr s.property
  have ht : x.liftPoint t ∈ x.latticeOver D.dualTorsion :=
    (x.liftPoint_mem_latticeOver).mpr t.property
  -- `a_{-t}` may be replaced by `-a_t`, as the two differ by a vector of `Λ_0`
  have hneg : x.liftPoint ↑(-t) - -x.liftPoint t ∈ x.periodLattice := by
    rw [liftPoint, liftPoint, ← map_neg, periodPoint_sub_periodPoint_mem_periodLattice_iff, map_neg,
      Function.surjInv_eq g.torsionClass_surjective, Function.surjInv_eq g.torsionClass_surjective,
      AddSubgroup.coe_neg]
  obtain ⟨k₁, hk₁⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq (neg_mem ht) hs
  obtain ⟨k₂, hk₂⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq hs ht
  rw [bicharacter_apply, bicharacter_apply, circleExp_riemannForm_eq_of_sub_mem
    (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hs) hneg, hk₁, hk₂, map_neg,
    LinearMap.neg_apply, ContinuousLinearMap.riemannForm_swap _ (x.liftPoint t)]
  -- both sides are `exp (2πi ⌊#T / 2⌋ E_B (a_t, a_s))` up to integers
  rw [sub_eq_add_neg (k₁ : ℝ), sub_eq_add_neg (k₂ : ℝ), mul_add, mul_add, Circle.exp_add,
    Circle.exp_add, Circle.exp_two_pi_mul_int, Circle.exp_two_pi_mul_int]

/-- The values of `c_u` are `#T`-th roots of unity, as `#T a_t ∈ Λ_0`. -/
theorem bicharacter_apply_pow_natCard_eq_one (u : x.latticeOver D.dualTorsion)
    (t : D.dualTorsion) : x.bicharacter u t ^ Nat.card D.dualTorsion = 1 := by
  obtain ⟨k, hk⟩ := exists_riemannForm_eq_intCast_of_mem
    (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property)
    (x.natCard_nsmul_mem_periodLattice ((x.liftPoint_mem_latticeOver).mpr t.property))
  rw [bicharacter_apply, ← Circle.exp_nsmul, nsmul_eq_mul, ← mul_assoc, mul_comm _ (2 * π),
    mul_assoc, ← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
    ContinuousLinearMap.riemannForm_swap, hk, ← Int.cast_neg, Circle.exp_two_pi_mul_int]

/-- For `u ∈ Λ_T`, `exp (πi E_B (u, β₁ u))` is a `2 #T`-th root of unity, as `#T u ∈ Λ_0`. -/
theorem circleExp_pi_mul_riemannForm_pow_eq_one {u : V} (hu : u ∈ x.latticeOver D.dualTorsion) :
    Circle.exp (π * x.form.riemannForm u (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) ^
      (2 * Nat.card D.dualTorsion) = 1 := by
  obtain ⟨k, hk⟩ := exists_riemannForm_eq_intCast_of_mem
    (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hu) (x.natCard_nsmul_mem_periodLattice hu)
  have h : Circle.exp (π * x.form.riemannForm u
      (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) ^ (2 * Nat.card D.dualTorsion) =
      Circle.exp (2 * π * x.form.riemannForm (Nat.card D.dualTorsion • u)
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) := by
    rw [← Circle.exp_nsmul]
    congr 1
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    ring
  rw [h, ContinuousLinearMap.riemannForm_swap, hk, ← Int.cast_neg, Circle.exp_two_pi_mul_int]

/-! ### Theta coordinates -/

/-- The adjoint-half law `E_B (β₁ u, w) + E_B (u, β₁ w) = E_B (u, w)`, for the Riemann form of
`(B, χ_D)` on any subgroup `L ⊆ Λ_Λ`. -/
theorem riemannForm_appellHumbertData_rescaledBeta_add_eq_self {L : Submodule ℤ V}
    (hL : L ≤ x.latticeOver D.lagrangian) (u w : V) :
    (x.appellHumbertData L hL).riemannForm
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) w +
      (x.appellHumbertData L hL).riemannForm u
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) w) =
      (x.appellHumbertData L hL).riemannForm u w := by
  simpa using x.riemannForm_scalarAction_rescaledBeta_add_eq_self u w

/-- The **theta coordinate** `θ_t = N_{a_t} ϑ` at `t ∈ T` of a function `ϑ`: the normalised
translate of `ϑ` for `(B, χ_D)` and `β₁` by the point `a_t` over `t`. -/
def thetaCoord (ϑ : V → ℂ) (t : D.dualTorsion) : V → ℂ :=
  (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
    (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.liftPoint t) ϑ

variable {x} {ϑ : V → ℂ}

/-- **Independence of the representative**: if `ϑ` is a theta function of `(B, χ_D)` for `Λ_0`,
then `θ_t = N_{Q y} ϑ` for every `y ∈ Eⁿ` with `[y]_g = t`. -/
theorem thetaCoord_eq_normalizedTranslate
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {t : D.dualTorsion} (hy : g.torsionClass y = t) :
    x.thetaCoord ϑ t =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.periodPoint y) ϑ := by
  have hl := x.periodPoint_sub_liftPoint_mem_periodLattice hy
  have hfix := ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2 ⟨_, hl⟩
  -- `N_{a_t} ϑ = N_{a_t} N_l ϑ = exp (2πi E_B (l, β₁ a_t)) N_{a_t + l} ϑ` for `l = Q y - a_t`
  rw [thetaCoord]
  conv_lhs => rw [← hfix]
  rw [AppellHumbertData.normalizedTranslate_normalizedTranslate
    (x.riemannForm_appellHumbertData_rescaledBeta_add_eq_self _), riemannForm_appellHumbertData,
    circleExp_riemannForm_eq_of_sub_mem (a' := 0)
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl
        ((x.liftPoint_mem_latticeOver).mpr t.property)) (by simpa using hl),
    map_zero, LinearMap.zero_apply, mul_zero, Circle.exp_zero, Circle.coe_one, one_smul,
    add_sub_cancel]

/-- **Theta coordinates are theta functions**: if `ϑ` is a theta function of `(B, χ_D)` for
`Λ_0`, so is `θ_t`, as `a_t ∈ Λ_T` lies in the dual of `Λ_0`. -/
theorem thetaCoord_mem_thetaSpace
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (t : D.dualTorsion) :
    x.thetaCoord ϑ t ∈
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace := by
  obtain ⟨hd, hfix⟩ := (mem_thetaSpace_appellHumbertData_iff _).mp hϑ
  refine (mem_thetaSpace_appellHumbertData_iff _).mpr
    ⟨AppellHumbertData.differentiable_normalizedTranslate _ _ hd, fun l ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_riemannForm_eq_intCast_of_mem
    ((x.liftPoint_mem_latticeOver).mpr t.property) l.property
  rw [thetaCoord, AppellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one _
    (by rw [riemannForm_appellHumbertData, hk]; exact Circle.exp_two_pi_mul_int k), hfix l]

/-- The theta coordinates of a nonzero function are nonzero, as normalised translations are
injective. -/
theorem thetaCoord_ne_zero (hϑ : ϑ ≠ 0) (t : D.dualTorsion) : x.thetaCoord ϑ t ≠ 0 :=
  fun h ↦ hϑ (AppellHumbertData.normalizedTranslate_injective _ _ (h.trans (map_zero _).symm))

/-- A theta function of `(B, χ_D)` for a subgroup `L ⊆ Λ_Λ` is a theta function of `(B, χ_D)`
for every subgroup `K ⊆ L`; for instance a theta function for `Λ_Λ` is one for `Λ_0`. -/
theorem thetaSpace_appellHumbertData_le {L K : Submodule ℤ V}
    (hL : L ≤ x.latticeOver D.lagrangian) (h : K ≤ L) :
    (x.appellHumbertData L hL).thetaSpace ≤ (x.appellHumbertData K (h.trans hL)).thetaSpace := by
  rw [← x.restrict_appellHumbertData hL h]
  exact AppellHumbertData.thetaSpace_le_thetaSpace_restrict _ h

/-- If `ϑ` is a theta function of `(B, χ_D)` for `Λ_Λ`, then `θ_s = ϑ` for `s ∈ Λ`, as `a_s ∈ Λ_Λ`;
in particular `θ_s = θ_0`. -/
theorem thetaCoord_eq_self_of_mem_lagrangian
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    {s : D.dualTorsion} (hs : (s : n → AdeleQuotient (𝓞 E) E) ∈ D.lagrangian) :
    x.thetaCoord ϑ s = ϑ := by
  rw [thetaCoord, ← x.restrict_appellHumbertData le_rfl (x.latticeOver_mono bot_le),
    AppellHumbertData.normalizedTranslate_restrict]
  exact ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
    ⟨_, (x.liftPoint_mem_latticeOver).mpr hs⟩

/-- **The theta law for normalised translations.** Let `ϑ` be a theta function of `(B, χ_D)` for
`Λ_0`, `y ∈ Eⁿ` with `[y]_g = s ∈ T` and `u = Q y`. Then `N_u θ_t = c_u (t) θ_{s + t}`. -/
theorem normalizedTranslate_thetaCoord
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (t : D.dualTorsion) :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.periodPoint y)
        (x.thetaCoord ϑ t) =
      (x.bicharacter ⟨x.periodPoint y, by simp [hy]⟩ t : ℂ) •
        x.thetaCoord ϑ (s + t) := by
  -- `Q y + a_t = Q (y + y_t)` and `y + y_t` represents `s + t`
  have hsum : x.periodPoint y + x.liftPoint t =
      x.periodPoint (y + Function.surjInv g.torsionClass_surjective t) := by
    rw [map_add, liftPoint]
  rw [thetaCoord, AppellHumbertData.normalizedTranslate_normalizedTranslate
    (x.riemannForm_appellHumbertData_rescaledBeta_add_eq_self _), riemannForm_appellHumbertData,
    hsum, ← thetaCoord_eq_normalizedTranslate hϑ (t := s + t)
      (by rw [map_add, hy, Function.surjInv_eq g.torsionClass_surjective, AddSubgroup.coe_add]),
    bicharacter_apply]

/-- **The theta law.** Let `ϑ` be a theta function of `(B, χ_D)` for `Λ_0`, `y ∈ Eⁿ` with
`[y]_g = s ∈ T` and `u = Q y`. Then the twisted translation by `u` sends `θ_t` to
`exp (πi E_B (u, β₁ u)) c_u (t) θ_{s + t}`. Both factors are roots of unity
(`TauCeti.PolarizedPeriodMap.circleExp_pi_mul_riemannForm_pow_eq_one`,
`TauCeti.PolarizedPeriodMap.bicharacter_apply_pow_natCard_eq_one`). -/
theorem twistedTranslate_thetaCoord
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (t : D.dualTorsion) :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).twistedTranslate
        (x.periodPoint y) (x.thetaCoord ϑ t) =
      ((Circle.exp (π * x.form.riemannForm (x.periodPoint y)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) : ℂ) *
        x.bicharacter ⟨x.periodPoint y, by simp [hy]⟩ t) •
        x.thetaCoord ϑ (s + t) := by
  have h := normalizedTranslate_thetaCoord hϑ hy t
  rw [AppellHumbertData.normalizedTranslate_apply, riemannForm_appellHumbertData] at h
  rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]

end TauCeti.PolarizedPeriodMap
