/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.Algebra.Group.AddChar.Order
import TauCeti.Analysis.Complex.AppellHumbert.SelfDual
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.NumberField.CMField.Basic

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
`[y]_g = [z]_g`, so `Q y - a_t ∈ Λ_0` whenever `[y]_g = t`, and `t ↦ a_t` is additive modulo `Λ_0`.
The dual of `Λ_0` for `E_B` is `Λ_T`, so `E_B (a, l)` is an integer for `a ∈ Λ_T` and `l ∈ Λ_0`,
and `exp (2πi E_B (a, w))` for `w ∈ Λ_T` only depends on `a` modulo `Λ_0`
(`ContinuousLinearMap.circleExp_riemannForm_eq_of_sub_mem`).

**The character `c_u`.** For `u ∈ Λ_T`, `t ↦ c_u (t) = exp (2πi E_B (a_t, b u))` is a character of
`T` (`TauCeti.PolarizedPeriodMap.bicharacter`), since `b u ∈ Λ_T`. Writing
`b u = β (#T u) - ⌊#T / 2⌋ u` with `β (#T u) ∈ Λ_0` shows `E_B (a, b u) ≡ -⌊#T / 2⌋ E_B (a, u)`
modulo `ℤ` for `a ∈ Λ_T`
(`TauCeti.PolarizedPeriodMap.exists_riemannForm_scalarAction_rescaledBeta_eq`), which gives the
symmetry `c_{a_s} (-t) = c_{a_t} (s)`. In `u`, `c_u` only depends on `u` modulo `Λ_0` and is
multiplicative. The values of `c_u` are `#T`-th roots of unity, as for every character of `T`, and
`exp (πi E_B (u, b u))` is a `2 #T`-th root of unity, as `#T Λ_T ⊆ Λ_0`.

**Theta coordinates.** Let `ϑ` be a theta function of `(B, χ_D)` for `Λ_0`, for instance a
generator of the line of theta functions for `Λ_Λ`
(`TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`), which is a theta
function for `Λ_0` (`TauCeti.AppellHumbertData.thetaSpace_le_thetaSpace_restrict`). The *theta
coordinate* at `t ∈ T` is `θ_t = N_{a_t} ϑ` (`TauCeti.PolarizedPeriodMap.thetaCoord`). By the
Heisenberg law `N_u N_v = exp (2πi E_B (v, b u)) N_{u + v}` and the integrality above:

* `θ_t = N_{Q y} ϑ` for every `y ∈ Eⁿ` representing `t`, so `θ_t` does not depend on the choice
  of `y_t`, and `θ_0 = ϑ`;
* `θ_t` is again a theta function of `(B, χ_D)` for `Λ_0`, nonzero if `ϑ` is;
* if `ϑ` is a theta function for `Λ_Λ`, then `θ_s = ϑ = θ_0` for `s ∈ Λ`;
* (*theta law*) for `y ∈ Eⁿ` with `[y]_g = s ∈ T` and `u = Q y`,
  `N_u θ_t = c_u (t) θ_{s + t}`, that is `T_u θ_t = exp (πi E_B (u, b u)) c_u (t) θ_{s + t}`.
  On `Λ_Λ` the factor `exp (πi E_B (u, b u))` is the multiplier `χ_D (u)`;
* if `ϑ` is a theta function for `Λ_Λ`, then `θ_t (-z) = ε θ_{-t} (z)` for a sign `ε` that only
  depends on `x`, as `χ_D² = 1` and the theta functions for the self-dual lattice `Λ_Λ` form a line.

## Main definitions

* `TauCeti.PolarizedPeriodMap.liftPoint`: the point `a_t = Q y_t` over `t ∈ T_n`.
* `TauCeti.PolarizedPeriodMap.bicharacter`: the character `c_u` of `T`, for `u ∈ Λ_T`.
* `TauCeti.PolarizedPeriodMap.thetaCoord`: the theta coordinate `θ_t = N_{a_t} ϑ`.

## Main results

* `TauCeti.PolarizedPeriodMap.exists_liftPoint_levelTorsion_sub_mem_periodLattice`: up to the
  exponent bound of `D`, the points `a_l` over the level classes meet every class of the dual of
  `Λ_0` for `r ^ j E_B` modulo `Λ_0`.
* `TauCeti.PolarizedPeriodMap.exists_perm_add_liftPoint_sub_liftPoint_mem`: translations by `Λ_S`
  permute the points over `S` modulo `Λ_0`, for every subgroup `S`.
* `TauCeti.PolarizedPeriodMap.liftPoint_sum_smul_sub_mem_periodLattice`: `a_t` is `𝓞_E`-linear
  modulo `Λ_0`.
* `TauCeti.PolarizedPeriodMap.prod_circleExp_riemannForm_liftPoint`: the twist of a product of
  `exp (2πi E_B (a_{μ_k}, a_k v))` is `exp (2πi E_B (a_t, v))`.
* `TauCeti.PolarizedPeriodMap.bicharacter_apply_neg`: `c_{a_s} (-t) = c_{a_t} (s)`.
* `TauCeti.PolarizedPeriodMap.bicharacter_congr`, `TauCeti.PolarizedPeriodMap.bicharacter_zero`,
  `TauCeti.PolarizedPeriodMap.bicharacter_add`: `c_u` depends on `u` modulo `Λ_0`, `c_0 = 1` and
  `c_{u + v} = c_u c_v`.
* `TauCeti.PolarizedPeriodMap.bicharacter_apply_pow_natCard_eq_one`,
  `TauCeti.PolarizedPeriodMap.circleExp_pi_mul_riemannForm_pow_eq_one`: the factors of the theta
  law are roots of unity.
* `TauCeti.PolarizedPeriodMap.thetaCoord_smul`: `θ_t` is linear in `ϑ`.
* `TauCeti.PolarizedPeriodMap.thetaCoord_eq_normalizedTranslate`: `θ_t = N_{Q y} ϑ` for every
  representative `y` of `t`; `TauCeti.PolarizedPeriodMap.thetaCoord_zero`: `θ_0 = ϑ`.
* `TauCeti.PolarizedPeriodMap.thetaCoord_mem_thetaSpace`,
  `TauCeti.PolarizedPeriodMap.thetaCoord_ne_zero`: `θ_t` is a theta function for `Λ_0`, nonzero
  if `ϑ` is.
* `TauCeti.PolarizedPeriodMap.thetaCoord_mem_thetaSpace_add_ofAddChar`: for `ϑ` for `Λ_S`, `θ_t`
  is a theta function for `Λ_S` twisted by `a_t`.
* `TauCeti.PolarizedPeriodMap.span_thetaCoord_eq_thetaSpace`: if `ϑ ≠ 0`, the `θ_t` span the theta
  functions for `Λ_0`.
* `TauCeti.PolarizedPeriodMap.thetaCoord_eq_self_of_mem_lagrangian`: `θ_s = ϑ` for `s ∈ Λ`.
* `TauCeti.PolarizedPeriodMap.normalizedTranslate_thetaCoord`,
  `TauCeti.PolarizedPeriodMap.twistedTranslate_thetaCoord`: the theta law.
* `TauCeti.PolarizedPeriodMap.exists_sq_eq_one_and_forall_thetaCoord_apply_neg`: a sign `ε` with
  `θ_t (-z) = ε θ_{-t} (z)` for every theta function `ϑ` for `Λ_Λ`.

## References

* Ported from `src/Lib/Shimura/ThetaModuli/PELThetaTori.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean): `New.ThetaTori.PeriodMap.bicharacter`,
  `New.ThetaTori.PeriodMap.bicharacter_neg_eq_swap`, `New.ThetaTori.PeriodMap.thetaCoord`,
  `New.ThetaTori.PeriodMap.thetaCoord_mem_thetaSpace`, `New.ThetaTori.PeriodMap.thetaCoord_ne_zero`,
  `New.ThetaTori.PeriodMap.thetaCoord_eq_of_mem_lagrangian`,
  `New.ThetaTori.PeriodMap.thetaCoord_eq_normalizedShift`,
  `New.ThetaTori.PeriodMap.thetaShift_thetaCoord`,
  `New.ThetaTori.PeriodMap.valuation_multiplier_mul_bicharacter_eq_one`,
  `New.ThetaTori.PeriodMap.exists_thetaCoord_sign_smul`. Here the theta
  coordinates are attached to any theta function `ϑ` for `Λ_0` rather than to a chosen generator
  of the line for `Λ_Λ`, and the roots of unity are stated by their orders.
* `TauCeti.PolarizedPeriodMap.exists_perm_add_liftPoint_sub_liftPoint_mem` is adapted from the
  proof of `New.ThetaTori.ThetaTorus.riemann_relation` in
  `src/Lib/Shimura/ThetaNormality/RiemannRelation.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead1` (Apache 2.0, Copyright 2026
  Anthropic, PBC).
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

/-! ### Points over torsion classes -/

/-- The **point over** `t ∈ T_n`: the period point `a_t = Q y_t` of a chosen `y_t ∈ Eⁿ` with
`[y_t]_g = t`. -/
def liftPoint (t : n → AdeleQuotient (𝓞 E) E) : V :=
  x.periodPoint (Function.surjInv g.torsionClass_surjective t)

/-- `a_t` is the period point `Q y` of some `y ∈ Eⁿ` with `[y]_g = t`. -/
theorem exists_periodPoint_eq_liftPoint (t : n → AdeleQuotient (𝓞 E) E) :
    ∃ y, g.torsionClass y = t ∧ x.periodPoint y = x.liftPoint t :=
  ⟨_, Function.surjInv_eq g.torsionClass_surjective t, rfl⟩

/-- `Q y - a_t ∈ Λ_0` for every `y ∈ Eⁿ` with `[y]_g = t`. -/
theorem periodPoint_sub_liftPoint_mem_periodLattice {y : n → E}
    {t : n → AdeleQuotient (𝓞 E) E} (hy : g.torsionClass y = t) :
    x.periodPoint y - x.liftPoint t ∈ x.periodLattice := by
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [← hza, periodPoint_sub_periodPoint_mem_periodLattice_iff, hy, hz]

/-- For `j` at most the exponent bound `i₀` of `D`, the points `a_l` over the level classes `l`
meet every class of the dual of `Λ_0` for `r ^ j E_B` modulo `Λ_0`. -/
theorem exists_liftPoint_levelTorsion_sub_mem_periodLattice {j : ℕ} (hj : j ≤ D.exponentBound)
    {u : V} (hu : u ∈ (D.paddedNorm ^ j • x.form.riemannForm).dualSubmodule x.periodLattice) :
    ∃ l : D.levelTorsion, x.liftPoint l - u ∈ x.periodLattice := by
  rw [x.dualSubmodule_nsmul_periodLattice (pow_ne_zero j D.paddedNorm_ne_zero)] at hu
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
  refine ⟨⟨g.torsionClass y, D.mem_levelTorsion_iff.mpr (D.level_smul_eq_zero j _ hj hy)⟩, ?_⟩
  rw [← neg_mem_iff, neg_sub]
  exact x.periodPoint_sub_liftPoint_mem_periodLattice rfl

/-- `a_t ∈ Λ_S` exactly when `t ∈ S`. -/
@[simp]
theorem liftPoint_mem_latticeOver {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    {t : n → AdeleQuotient (𝓞 E) E} : x.liftPoint t ∈ x.latticeOver S ↔ t ∈ S := by
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [← hza, periodPoint_mem_latticeOver, hz]

/-- `a_t ∈ Λ_T` for `t ∈ T`. -/
theorem liftPoint_mem_dualTorsion (t : D.dualTorsion) :
    x.liftPoint t ∈ x.latticeOver D.dualTorsion :=
  x.liftPoint_mem_latticeOver.mpr t.property

/-- The points over torsion classes are additive modulo `Λ_0`: `a_{s + t} - (a_s + a_t) ∈ Λ_0`. -/
theorem liftPoint_add_sub_mem_periodLattice (s t : n → AdeleQuotient (𝓞 E) E) :
    x.liftPoint (s + t) - (x.liftPoint s + x.liftPoint t) ∈ x.periodLattice := by
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint s
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  have h := x.periodPoint_sub_liftPoint_mem_periodLattice (y := y + z) (t := s + t)
    (by rw [map_add, hy, hz])
  rw [map_add, hya, hza, ← neg_sub] at h
  exact neg_mem_iff.mp h

/-- `𝓞_E`-linearity modulo `Λ_0`: if `Σ_k c_k μ_k = t`, then `Σ_k c_k a_{μ_k} - a_t ∈ Λ_0`. -/
theorem liftPoint_sum_smul_sub_mem_periodLattice {K : Type*} [Fintype K] (c : K → 𝓞 E)
    (μ : K → n → AdeleQuotient (𝓞 E) E) {t : n → AdeleQuotient (𝓞 E) E} (ht : ∑ k, c k • μ k = t) :
    ∑ k, x.scalarAction (algebraMap (𝓞 E) E (c k)) (x.liftPoint (μ k)) - x.liftPoint t ∈
      x.periodLattice := by
  choose y hy hya using fun k ↦ x.exists_periodPoint_eq_liftPoint (μ k)
  simp only [← hya, scalarAction_periodPoint, algebraMap_smul, ← map_sum]
  exact x.periodPoint_sub_liftPoint_mem_periodLattice (by simp [map_sum, map_smul, hy, ht])

variable {x} in
/-- **The twist of a theta product.** If `v` is dual to `Λ_0` and `Σ_k conj (a_k) μ_k = t`, then
`Π_k exp (2πi E_B (a_{μ_k}, a_k v)) = exp (2πi E_B (a_t, v))`, as `Σ_k conj (a_k) a_{μ_k}` is
congruent to `a_t` modulo `Λ_0`. -/
theorem prod_circleExp_riemannForm_liftPoint {K : Type*} [Fintype K] {a : K → 𝓞 E}
    {μ : K → n → AdeleQuotient (𝓞 E) E} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • μ k = t)
    {v : V} (hv : v ∈ x.form.riemannForm.dualSubmodule x.periodLattice) :
    ∏ k, Circle.exp (2 * π * x.form.riemannForm (x.liftPoint (μ k))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) v)) =
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t) v) := by
  rw [← x.form.circleExp_riemannForm_eq_of_sub_mem hv
    (x.liftPoint_sum_smul_sub_mem_periodLattice _ _ ht), ← Circle.exp_sum]
  -- `E_B (conj a_k a_{μ_k}, v) = E_B (a_{μ_k}, a_k v)`
  have h (k : K) : x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E
      (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k))) v =
        x.form.riemannForm (x.liftPoint (μ k)) (x.scalarAction (algebraMap (𝓞 E) E (a k)) v) := by
    simpa only [← RingOfIntegers.coe_eq_algebraMap, IsCMField.star_eq_complexConj,
      IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply] using
      riemannForm_scalarAction_left x
        (algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k)) v
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, h]

/-- `a_{-t} + a_t ∈ Λ_0`. -/
theorem liftPoint_neg_add_mem_periodLattice (t : n → AdeleQuotient (𝓞 E) E) :
    x.liftPoint (-t) + x.liftPoint t ∈ x.periodLattice := by
  have h := x.liftPoint_add_sub_mem_periodLattice (-t) t
  rw [neg_add_cancel] at h
  simpa using sub_mem (x.liftPoint_mem_latticeOver.mpr (zero_mem _)) h

/-- **Translations permute the points over `S` modulo `Λ_0`.** For a subgroup `S` and `u ∈ Λ_S`
there is a permutation `e` of `S` with `u + a_s - a_{e s} ∈ Λ_0` for every `s ∈ S`. -/
theorem exists_perm_add_liftPoint_sub_liftPoint_mem
    {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} {u : V} (hu : u ∈ x.latticeOver S) :
    ∃ e : Equiv.Perm S, ∀ s : S, u + x.liftPoint s - x.liftPoint (e s) ∈ x.periodLattice := by
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
  refine ⟨Equiv.addLeft ⟨_, hy⟩, fun s ↦ ?_⟩
  -- `Q y - a_t ∈ Λ_0` for `t = [y]_g`, and `a_{t + s} - (a_t + a_s) ∈ Λ_0`
  have h := sub_mem (x.periodPoint_sub_liftPoint_mem_periodLattice (y := y) rfl)
    (x.liftPoint_add_sub_mem_periodLattice (g.torsionClass y) s)
  convert h using 1
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
  abel

/-! ### The character `c_u` of `T` -/

/-- **The character `c_u` of `T`** for `u ∈ Λ_T`: `c_u (t) = exp (2πi E_B (a_t, β₁ u))`, where
`a_t` is the point over `t`. It is a character since `β₁ u ∈ Λ_T` and `a_{s + t} - a_s - a_t` lies
in `Λ_0`. -/
def bicharacter (u : x.latticeOver D.dualTorsion) : AddChar D.dualTorsion Circle where
  toFun t := Circle.exp (2 * π *
    x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u))
  map_zero_eq_one' := by
    rw [x.form.circleExp_riemannForm_eq_of_sub_mem (a' := 0)
      (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
        (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property)) (by simp)]
    simp
  map_add_eq_mul' s t := by
    rw [x.form.circleExp_riemannForm_eq_of_sub_mem (x.latticeOver_le_dualSubmodule_periodLattice
      le_rfl (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property))
      (by simpa using x.liftPoint_add_sub_mem_periodLattice s t), map_add,
      LinearMap.add_apply, mul_add, Circle.exp_add]

/-- The defining formula of `TauCeti.PolarizedPeriodMap.bicharacter`. -/
theorem bicharacter_apply (u : x.latticeOver D.dualTorsion) (t : D.dualTorsion) :
    x.bicharacter u t = Circle.exp (2 * π *
      x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) :=
  -- the definition of `bicharacter`
  (rfl)

/-- **Symmetry of the characters**: `c_{a_s} (-t) = c_{a_t} (s)` for `s, t ∈ T`. -/
theorem bicharacter_apply_neg (s t : D.dualTorsion) :
    x.bicharacter ⟨x.liftPoint s, x.liftPoint_mem_dualTorsion s⟩ (-t) =
      x.bicharacter ⟨x.liftPoint t, x.liftPoint_mem_dualTorsion t⟩ s := by
  have hs := x.liftPoint_mem_dualTorsion s
  have ht := x.liftPoint_mem_dualTorsion t
  -- `a_{-t}` may be replaced by `-a_t`, as the two differ by a vector of `Λ_0`
  have hneg : x.liftPoint ↑(-t) - -x.liftPoint t ∈ x.periodLattice := by
    simpa using x.liftPoint_neg_add_mem_periodLattice t
  obtain ⟨k₁, hk₁⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq (neg_mem ht) hs
  obtain ⟨k₂, hk₂⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq hs ht
  rw [bicharacter_apply, bicharacter_apply, x.form.circleExp_riemannForm_eq_of_sub_mem
    (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hs)) hneg]
  -- both phases are `-⌊#T / 2⌋ E_B (a_s, a_t)` modulo `ℤ`, as `E_B (-a_t, a_s) = E_B (a_s, a_t)`
  have hswap : x.form.riemannForm (-x.liftPoint t) (x.liftPoint s) =
      x.form.riemannForm (x.liftPoint s) (x.liftPoint t) := by
    rw [map_neg, LinearMap.neg_apply, ContinuousLinearMap.riemannForm_swap, neg_neg]
  refine Circle.exp_eq_exp.mpr ⟨k₁ - k₂, ?_⟩
  rw [hk₁, hk₂, hswap]
  push_cast
  ring

/-- The values of `c_u` are `#T`-th roots of unity, as for every character of `T`. -/
theorem bicharacter_apply_pow_natCard_eq_one (u : x.latticeOver D.dualTorsion)
    (t : D.dualTorsion) : x.bicharacter u t ^ Nat.card D.dualTorsion = 1 :=
  (x.bicharacter u).pow_natCard_eq_one t

/-- For `u ∈ Λ_T`, `exp (πi E_B (u, β₁ u))` is a `2 #T`-th root of unity, as `#T u ∈ Λ_0` and
`β₁ u ∈ Λ_T` is dual to `Λ_0`. -/
theorem circleExp_pi_mul_riemannForm_pow_eq_one {u : V} (hu : u ∈ x.latticeOver D.dualTorsion) :
    Circle.exp (π * x.form.riemannForm u (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) ^
      (2 * Nat.card D.dualTorsion) = 1 := by
  rw [pow_mul, ← Circle.exp_nsmul, two_nsmul, ← two_mul, ← mul_assoc]
  exact x.form.circleExp_riemannForm_pow_eq_one_of_nsmul_mem
    (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hu))
    (x.natCard_nsmul_mem_periodLattice hu)

/-- `c_u` only depends on `u` modulo `Λ_0`, as `β₁ Λ_0 ⊆ Λ_0` and `a_t ∈ Λ_T` is dual to `Λ_0`. -/
theorem bicharacter_congr {u u' : x.latticeOver D.dualTorsion}
    (h : (u : V) - u' ∈ x.periodLattice) : x.bicharacter u = x.bicharacter u' := by
  ext t
  -- `E_B (a_t, β₁ u) = E_B (a_t, β₁ u') + E_B (a_t, β₁ (u - u'))`, an integer
  have hsplit : x.form.riemannForm (x.liftPoint t)
      (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) =
      x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u') +
        x.form.riemannForm (x.liftPoint t)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) ((u : V) - u')) := by
    rw [map_sub, map_sub]
    ring
  rw [bicharacter_apply, bicharacter_apply, hsplit, mul_add, Circle.exp_add,
    x.form.circleExp_riemannForm_eq_one_of_mem_dualSubmodule
      (x.latticeOver_le_dualSubmodule_periodLattice le_rfl (x.liftPoint_mem_dualTorsion t))
      (x.scalarAction_mem_periodLattice D.rescaledBeta h), mul_one]

/-- `c_0` is the trivial character. -/
@[simp]
theorem bicharacter_zero : x.bicharacter 0 = 1 := by
  ext t
  simp [bicharacter_apply]

/-- `c_{u + v} = c_u c_v`. -/
theorem bicharacter_add (u v : x.latticeOver D.dualTorsion) :
    x.bicharacter (u + v) = x.bicharacter u * x.bicharacter v := by
  ext t
  simp only [bicharacter_apply, _root_.mul_apply, Submodule.coe_add, map_add, mul_add,
    Circle.exp_add]

/-! ### Theta coordinates -/

/-- The **theta coordinate** `θ_t = N_{a_t} ϑ` at `t ∈ T` of a function `ϑ`: the normalised
translate of `ϑ` for `(B, χ_D)` and `β₁` by the point `a_t` over `t`. -/
def thetaCoord (ϑ : V → ℂ) (t : D.dualTorsion) : V → ℂ :=
  (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
    (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.liftPoint t) ϑ

/-- The defining formula of `TauCeti.PolarizedPeriodMap.thetaCoord`. -/
theorem thetaCoord_def (ϑ : V → ℂ) (t : D.dualTorsion) :
    x.thetaCoord ϑ t =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.liftPoint t) ϑ :=
  -- the definition of `thetaCoord`
  (rfl)

/-- The theta coordinates are linear in `ϑ`: `θ_t (c ϑ) = c θ_t (ϑ)`. -/
@[simp]
theorem thetaCoord_smul (c : ℂ) (ϑ : V → ℂ) (t : D.dualTorsion) :
    x.thetaCoord (c • ϑ) t = c • x.thetaCoord ϑ t := by
  simp only [thetaCoord_def, map_smul]

variable {x} {ϑ : V → ℂ}

/-- **Independence of the representative**: if `ϑ` is a theta function of `(B, χ_D)` for `Λ_0`,
then `θ_t = N_{Q y} ϑ` for every `y ∈ Eⁿ` with `[y]_g = t`. -/
theorem thetaCoord_eq_normalizedTranslate
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {t : D.dualTorsion} (hy : g.torsionClass y = t) :
    x.thetaCoord ϑ t =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.periodPoint y) ϑ := by
  -- `Q y - a_t ∈ Λ_0` and `β₁ a_t ∈ Λ_T` is dual to `Λ_0`
  rw [thetaCoord_def]
  refine (AppellHumbertData.normalizedTranslate_eq_of_sub_mem
    (riemannForm_appellHumbertData_scalarAction_rescaledBeta_add_eq_self _) ?_
    (x.periodPoint_sub_liftPoint_mem_periodLattice hy)
    (((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
      ⟨_, x.periodPoint_sub_liftPoint_mem_periodLattice hy⟩)).symm
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice]
  exact x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (x.liftPoint_mem_dualTorsion t)

/-- If `ϑ` is a theta function of `(B, χ_D)` for `Λ_0`, then `θ_0 = ϑ`, as `a_0 ∈ Λ_0`. -/
@[simp]
theorem thetaCoord_zero
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace) :
    x.thetaCoord ϑ 0 = ϑ := by
  rw [thetaCoord_def]
  exact ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
    ⟨_, x.liftPoint_mem_latticeOver.mpr (zero_mem _)⟩

/-- **Theta coordinates are theta functions**: if `ϑ` is a theta function of `(B, χ_D)` for
`Λ_0`, so is `θ_t`, as `a_t ∈ Λ_T` lies in the dual of `Λ_0`. -/
theorem thetaCoord_mem_thetaSpace
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (t : D.dualTorsion) :
    x.thetaCoord ϑ t ∈
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace := by
  rw [thetaCoord_def, AppellHumbertData.normalizedTranslate_apply]
  refine Submodule.smul_mem _ _
    (AppellHumbertData.twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule ?_ hϑ)
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice]
  exact x.liftPoint_mem_dualTorsion t

/-- **Twisted theta coordinates.** For `S ⊆ Λ`, if `ϑ` is a theta function of `(B, χ_D)` for
`Λ_S`, then `θ_t` is a theta function for `Λ_S` twisted by `l ↦ exp (2πi E_B (a_t, l))`. -/
theorem thetaCoord_mem_thetaSpace_add_ofAddChar {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    (hS : S ≤ D.lagrangian)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver S) (x.latticeOver_mono hS)).thetaSpace)
    (t : D.dualTorsion) :
    x.thetaCoord ϑ t ∈ (x.appellHumbertData (x.latticeOver S) (x.latticeOver_mono hS) +
      AppellHumbertData.ofAddChar ((x.appellHumbertData (x.latticeOver S)
        (x.latticeOver_mono hS)).riemannChar (x.liftPoint t))).thetaSpace := by
  rw [thetaCoord_def, normalizedTranslate_appellHumbertData_of_le (x.latticeOver_mono hS)
    (x.latticeOver_mono bot_le), AppellHumbertData.normalizedTranslate_apply]
  exact Submodule.smul_mem _ _ (AppellHumbertData.twistedTranslate_mem_thetaSpace hϑ _)

/-- The theta coordinates of a nonzero function are nonzero, as normalised translations are
injective. -/
theorem thetaCoord_ne_zero (hϑ : ϑ ≠ 0) (t : D.dualTorsion) : x.thetaCoord ϑ t ≠ 0 :=
  fun h ↦ hϑ (AppellHumbertData.normalizedTranslate_injective _ _ (h.trans (map_zero _).symm))

/-- **The theta coordinates span**: if `ϑ ≠ 0` is a theta function of `(B, χ_D)` for `Λ_0`, the
`θ_t`, `t ∈ T`, span the theta functions of `(B, χ_D)` for `Λ_0` over `ℂ`. -/
theorem span_thetaCoord_eq_thetaSpace
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (hϑ0 : ϑ ≠ 0) :
    Submodule.span ℂ (Set.range (x.thetaCoord ϑ)) =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (thetaCoord_mem_thetaSpace hϑ))) ((x.isPositive_appellHumbertData
      (x.latticeOver_mono bot_le)).thetaSpace_le_of_twistedTranslate_mem hϑ hϑ0 _ fun a ha ↦ ?_)
  -- by irreducibility it suffices that the translate of `ϑ` by `a = Q y ∈ Λ_T` is a multiple of
  -- `θ_{[y]_g} = N_a ϑ`
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice] at ha
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp ha
  have h := thetaCoord_eq_normalizedTranslate hϑ (t := ⟨_, hy⟩) rfl
  rw [AppellHumbertData.normalizedTranslate_apply, riemannForm_appellHumbertData] at h
  rw [eq_inv_smul_iff₀ (Circle.coe_ne_zero _)] at h
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- If `ϑ` is a theta function of `(B, χ_D)` for `Λ_Λ`, then `θ_s = ϑ` for `s ∈ Λ`, as `a_s ∈ Λ_Λ`;
in particular `θ_s = θ_0`. -/
theorem thetaCoord_eq_self_of_mem_lagrangian
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    {s : D.dualTorsion} (hs : (s : n → AdeleQuotient (𝓞 E) E) ∈ D.lagrangian) :
    x.thetaCoord ϑ s = ϑ := by
  rw [thetaCoord_def, ← x.restrict_appellHumbertData le_rfl (x.latticeOver_mono bot_le),
    AppellHumbertData.normalizedTranslate_restrict]
  exact ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
    ⟨_, x.liftPoint_mem_latticeOver.mpr hs⟩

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
  -- `Q y + a_t = Q (y + z)` for `a_t = Q z`, and `y + z` represents `s + t`
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_def, bicharacter_apply, AppellHumbertData.normalizedTranslate_normalizedTranslate
    (riemannForm_appellHumbertData_scalarAction_rescaledBeta_add_eq_self _),
    riemannForm_appellHumbertData, ← hza, ← map_add,
    ← thetaCoord_eq_normalizedTranslate hϑ (t := s + t)
      (by rw [map_add, hy, hz, AddSubgroup.coe_add])]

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

/-! ### Symmetry -/

variable (x) in
/-- **The theta coordinates under `z ↦ -z`.** There is a sign `ε` such that the theta coordinates
of every theta function `ϑ` of `(B, χ_D)` for `Λ_Λ` satisfy `θ_t (-z) = ε θ_{-t} (z)`. -/
theorem exists_sq_eq_one_and_forall_thetaCoord_apply_neg :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧
      ∀ ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace,
        ∀ (t : D.dualTorsion) (z : V), x.thetaCoord ϑ t (-z) = ε * x.thetaCoord ϑ (-t) z := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := x.isZLattice_latticeOver D.lagrangian_le_dualTorsion
  -- the sign of the self-dual lattice `Λ_Λ`
  have hD := x.isPositive_appellHumbertData (le_refl (x.latticeOver D.lagrangian))
  obtain ⟨ε, hε, h⟩ := hD.exists_sq_eq_one_and_forall_normalizedTranslate_apply_neg
      (by rw [riemannForm_appellHumbertData, x.dualSubmodule_latticeOver_lagrangian])
      (x.semichar_appellHumbertData_apply_sq_eq_one le_rfl)
  refine ⟨ε, hε, fun ϑ hϑ t z ↦ ?_⟩
  -- `θ_t = N_{a_t} ϑ` and `θ_{-t} = N_{-a_t} ϑ`, with `a_t = Q y`, and `-y` represents `-t`
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_eq_normalizedTranslate
    (x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ) (y := -y)
    (t := -t) (by rw [map_neg, hy, AddSubgroup.coe_neg]), map_neg, hya, thetaCoord_def,
    x.normalizedTranslate_appellHumbertData_of_le le_rfl (x.latticeOver_mono bot_le),
    x.normalizedTranslate_appellHumbertData_of_le le_rfl (x.latticeOver_mono bot_le)]
  exact h ϑ hϑ _ _ z

end TauCeti.PolarizedPeriodMap
