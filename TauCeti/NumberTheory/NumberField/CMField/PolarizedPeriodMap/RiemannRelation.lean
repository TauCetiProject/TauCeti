/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.Theta.Product
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Translation

/-!
# Riemann's theta relation for theta tori

For a theta torus `x` with `T = D.dualTorsion` and theta products
`P(a, b, μ; w, z) = Π_k θ_{μ_k} (a_k z + b_k w)`, the twisted translation of the factors by `a_k u`,
with `u = a_s` a point over `s ∈ T`, shifts the indices by `a_k s` up to a phase
(`TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`). For products with the same
weighted index `t` the phases for `s` and `-s` cancel within each summand, so Riemann's theta
relation follows from Riemann's relation for products along Riemann tuples,
`AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod`.

## Main results

* `TauCeti.PolarizedPeriodMap.circleExp_riemannForm_rescaledBeta_mul_neg_eq_one`: the phases of
  the twisted translations by `u` and `-u` cancel.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.sqrt_relIndex_mul_finsum_thetaProduct_mul_thetaProduct`:
  Riemann's theta relation.

## Attribution

Adapted from `New.ThetaTori.ThetaTorus.riemann_relation` in grh-lean (Apache 2.0, Copyright 2026
Anthropic, PBC),
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean
Here the relation follows from that for products along Riemann tuples.
-/

public section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {x : PolarizedPeriodMap D g ℓ V} {K : Type*} [Fintype K]

/-- **The phases at `u` and `-u` cancel.** For `u ∈ Λ_T`, the phases of the twisted translations
of theta products (`TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`) by `-u` and by
`u` multiply to `1`, as `E_B (u, β₁ u)` is an integer. -/
theorem circleExp_riemannForm_rescaledBeta_mul_neg_eq_one {u : V}
    (hu : u ∈ x.latticeOver D.dualTorsion) (m : ℕ) (v : V) :
    Circle.exp (π * x.form.riemannForm (-u)
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (-u))) ^ m *
      Circle.exp (2 * π * x.form.riemannForm v
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (-u))) *
    (Circle.exp (π * x.form.riemannForm u
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) ^ m *
      Circle.exp (2 * π * x.form.riemannForm v
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u))) = 1 := by
  obtain ⟨k, hk⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq (x := x) hu hu
  simp only [map_neg, LinearMap.neg_apply, neg_neg, mul_neg, Circle.exp_neg, hk,
    ContinuousLinearMap.riemannForm_self, mul_zero, sub_zero]
  rw [mul_mul_mul_comm, ← mul_pow, ← Circle.exp_add, ← two_mul, ← mul_assoc 2,
    Circle.exp_two_pi_mul_int, one_pow, one_mul, inv_mul_cancel]

/-- **Riemann's theta relation.** Let `x` be a theta torus, `ϑ` and `ϑ'` theta functions of
`(B, χ_D)` for `Λ_{T[r]}`, `Σ_k conj (a_k) a_k = Σ_j conj (a'_j) a'_j = r`,
`Σ_k conj (a_k) b_k = Σ_j conj (a'_j) b'_j = 0` and `Σ_k conj (a_k) μ_k = Σ_j conj (a'_j) μ'_j = t`.
For the theta products `P` of `ϑ` and `P'` of `ϑ'`,
`√[T : T[r]] Σ_{s ∈ T} P'(a', b', a' (-s) + μ'; w', z) P(a, b, a s + μ; w, z')` is
`|T| P(a, b, μ; w, z) P'(a', b', μ'; w', z')`. -/
theorem IsThetaTorus.sqrt_relIndex_mul_finsum_thetaProduct_mul_thetaProduct (hx : x.IsThetaTorus)
    {ϑ ϑ' : V → ℂ} (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
      (x.latticeOver_mono D.rTorsion_le_lagrangian)).thetaSpace)
    (hϑ' : ϑ' ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
      (x.latticeOver_mono D.rTorsion_le_lagrangian)).thetaSpace)
    {K' : Type*} [Fintype K'] {a b : K → 𝓞 E} {a' b' : K' → 𝓞 E}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (hb : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * b k = 0)
    (ha' : ∑ j, IsCMField.ringOfIntegersComplexConj E (a' j) * a' j = D.paddedNorm)
    (hb' : ∑ j, IsCMField.ringOfIntegersComplexConj E (a' j) * b' j = 0)
    {μ : K → D.dualTorsion} {μ' : K' → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • (μ k : n → AdeleQuotient (𝓞 E) E) = t)
    (ht' : ∑ j, IsCMField.ringOfIntegersComplexConj E (a' j) •
      (μ' j : n → AdeleQuotient (𝓞 E) E) = t) (w w' z z' : V) :
    ((D.rTorsion.relIndex D.dualTorsion).sqrt : ℂ) * ∑ᶠ s : D.dualTorsion,
        x.thetaProduct ϑ' a' b' (fun j ↦ a' j • -s + μ' j) w' z *
          x.thetaProduct ϑ a b (fun k ↦ a k • s + μ k) w z' =
      Nat.card D.dualTorsion * x.thetaProduct ϑ a b μ w z * x.thetaProduct ϑ' a' b' μ' w' z' := by
  have := Fintype.ofFinite D.dualTorsion
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have := x.finiteDimensional
  have hT := D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion
  have := x.discreteTopology_latticeOver hT
  have := x.isZLattice_latticeOver hT
  set ψ := (x.appellHumbertData (x.latticeOver D.rTorsion)
    (x.latticeOver_mono D.rTorsion_le_lagrangian)).riemannChar (x.liftPoint t)
  set D' := x.paddedAppellHumbertData + AppellHumbertData.ofAddChar ψ
  have hϑ₀ := x.thetaSpace_appellHumbertData_le _ (x.latticeOver_mono bot_le) hϑ
  have hϑ₀' := x.thetaSpace_appellHumbertData_le _ (x.latticeOver_mono bot_le) hϑ'
  -- the dual of `Λ_{T[r]}` for `D'` is `Λ_T`; translation permutes the classes of the `a_s`
  -- modulo `Λ_0`
  have hdual : D'.riemannForm.dualSubmodule (x.latticeOver D.rTorsion) =
      x.latticeOver D.dualTorsion := by
    rw [map_add, AppellHumbertData.riemannForm_ofAddChar, add_zero,
      dualSubmodule_riemannForm_paddedAppellHumbertData]
  let pt (s : D.dualTorsion) : D'.riemannForm.dualSubmodule (x.latticeOver D.rTorsion) :=
    ⟨x.liftPoint s, hdual.ge (x.liftPoint_mem_dualTorsion s)⟩
  have hperm (u : D'.riemannForm.dualSubmodule (x.latticeOver D.rTorsion)) :
      ∃ e : Equiv.Perm D.dualTorsion, ∀ s, (u : V) + pt s - pt (e s) ∈ x.latticeOver D.rTorsion :=
    let ⟨e, he⟩ := x.exists_perm_add_liftPoint_sub_liftPoint_mem (hdual.le u.property)
    ⟨e, fun s ↦ x.latticeOver_mono bot_le (he s)⟩
  have hrel := AppellHumbertData.IsPositive.finrank_mul_sum_prod_twistedTranslate_mul_prod
    (x.isPositive_paddedAppellHumbertData.add_ofAddChar ψ)
    (D := fun _ ↦ x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le))
    (E := fun _ ↦ x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le))
    (A := fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (a k)))
    (c := fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (b k)) w)
    (A' := fun j ↦ x.scalarAction (algebraMap (𝓞 E) E (a' j)))
    (c' := fun j ↦ x.scalarAction (algebraMap (𝓞 E) E (b' j)) w')
    (f := fun k ↦ x.thetaCoord ϑ (μ k)) (g := fun j ↦ x.thetaCoord ϑ' (μ' j)) pt hperm
    (by simpa [D'] using hx.isRiemannTuple ha hb w)
    (by simpa [D'] using hx.isRiemannTuple ha' hb' w')
    (by simpa only [thetaProduct_def] using hx.thetaProduct_mem_thetaSpace hϑ ha hb ht w)
    (by simpa only [thetaProduct_def] using hx.thetaProduct_mem_thetaSpace hϑ' ha' hb' ht' w') z z'
  simp only [thetaProduct_def] at hrel ⊢
  rw [← x.finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq ψ, Nat.sqrt_eq', ← hrel]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  -- translation by `a_s = Q y` and by `-a_s = Q (-y)` shifts the indices
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint s
  have h₁ := prod_twistedTranslate_thetaCoord hϑ₀ ha b ht hy w z'
  have h₂ := prod_twistedTranslate_thetaCoord hϑ₀' ha' b' ht' (y := -y) (s := -s)
    (by rw [map_neg, hy, AddSubgroup.coe_neg]) w' z
  simp only [thetaProduct_def] at h₁ h₂
  simp only [pt, ← hya, ← map_neg, h₁, h₂]
  -- the phases for `s` and `-s` cancel
  have hc := circleExp_riemannForm_rescaledBeta_mul_neg_eq_one
    (hya ▸ x.liftPoint_mem_dualTorsion s) D.paddedNorm (x.liftPoint t)
  rw [← map_neg] at hc
  rw [mul_mul_mul_comm, ← Circle.coe_mul, hc, Circle.coe_one, one_mul, mul_comm]

end TauCeti.PolarizedPeriodMap
