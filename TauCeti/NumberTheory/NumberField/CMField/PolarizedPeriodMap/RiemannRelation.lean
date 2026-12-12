/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.ThetaProduct
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Translation
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# Riemann's theta relation for theta tori

For a theta torus `x` with `T = D.dualTorsion` and theta products
`P(a, b, μ; w, z) = Π_k θ_{μ_k} (a_k z + b_k w)`, translating the factors by `a_k u`, `u` over
`s ∈ T`, shifts the indices by `a_k s` up to roots of unity, which cancel between `s` and `-s`. So
Riemann's relation for products along Riemann tuples becomes Riemann's theta relation.

## Main results

* `TauCeti.PolarizedPeriodMap.smul_mem_dualTorsion`: `T` is stable under `𝓞_E`.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.prod_twistedTranslate_thetaCoord`: translating the
  factors of a theta product shifts its indices.
* `TauCeti.PolarizedPeriodMap.IsThetaTorus.sqrt_relIndex_mul_sum_thetaProduct_mul_thetaProduct`:
  Riemann's theta relation.

## Attribution

Adapted from `New.ThetaTori.ThetaTorus.thetaShift_periodPoint_thetaProduct` and
`New.ThetaTori.ThetaTorus.riemann_relation` in grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC),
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
  (x : PolarizedPeriodMap D g ℓ V) {K : Type*} [Fintype K]

include x in
/-- **`T` is stable under `𝓞_E`**, as `Λ_T` is the dual of `Λ_0` and `conj c Λ_0 ⊆ Λ_0`. -/
theorem smul_mem_dualTorsion (c : 𝓞 E) {s : n → AdeleQuotient (𝓞 E) E}
    (hs : s ∈ D.dualTorsion) : c • s ∈ D.dualTorsion := by
  obtain ⟨y, rfl, -⟩ := x.exists_periodPoint_eq_liftPoint s
  rw [← map_smul, ← periodPoint_mem_latticeOver (x := x), ← algebraMap_smul E,
    ← scalarAction_periodPoint, ← x.dualSubmodule_periodLattice]
  rw [← periodPoint_mem_latticeOver (x := x), ← x.dualSubmodule_periodLattice] at hs
  intro l hl
  rw [riemannForm_scalarAction_left, IsCMField.star_eq_complexConj,
    ← RingOfIntegers.coe_eq_algebraMap, ← IsCMField.coe_ringOfIntegersComplexConj]
  exact hs _ (x.scalarAction_mem_periodLattice _ hl)

variable {x} {ϑ : V → ℂ}

/-- **Translating the factors of a theta product.** Let `ϑ` be a theta function of `(B, χ_D)` for
`Λ_0`, `Σ conj (a) a = r`, `Σ conj (a) μ = t`, and `u = Q y` with `[y]_g = s ∈ T`. Translating the
factors by the `a_k u` gives `exp (πi E_B (u, β₁ u)) ^ r exp (2πi E_B (a_t, β₁ u))` times the theta
product for the indices `a_k s + μ_k`. -/
theorem IsThetaTorus.prod_twistedTranslate_thetaCoord (hx : x.IsThetaTorus)
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {a : K → 𝓞 E} (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (b : K → 𝓞 E) {μ : K → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • (μ k : n → AdeleQuotient (𝓞 E) E) = t)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (w z : V) :
    ∏ k, (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).twistedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) (x.periodPoint y)) (x.thetaCoord ϑ (μ k))
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) z +
          x.scalarAction (algebraMap (𝓞 E) E (b k)) w) =
      ((Circle.exp (π * x.form.riemannForm (x.periodPoint y)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) ^ D.paddedNorm *
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) : Circle) : ℂ) *
        x.thetaProduct ϑ a b
          (fun k ↦ ⟨a k • (s : n → AdeleQuotient (𝓞 E) E), x.smul_mem_dualTorsion _ s.property⟩ +
            μ k) w z := by
  -- the theta law for each factor, at the point `a_k Q y = Q (a_k y)` over `a_k s`
  have hk (k : K) := twistedTranslate_thetaCoord hϑ
    (y := algebraMap (𝓞 E) E (a k) • y) (s := ⟨_, x.smul_mem_dualTorsion (a k) s.property⟩)
    (by rw [algebraMap_smul, map_smul, hy]) (μ k)
  simp only [← scalarAction_periodPoint, bicharacter_apply] at hk
  set β := x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
  set u := x.periodPoint y
  -- multiplication by `a_k` commutes with `β₁`
  have hβ (k : K) (v : V) : β (x.scalarAction (algebraMap (𝓞 E) E (a k)) v) =
      x.scalarAction (algebraMap (𝓞 E) E (a k)) (β v) := by
    simp only [β, ← mul_apply_eq_comp, ← map_mul, mul_comm]
  -- `Σ_k E_B (a_k u, β₁ a_k u) = r E_B (u, β₁ u)`
  have h₁ : ∏ k, Circle.exp (π * x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E (a k)) u)
      (β (x.scalarAction (algebraMap (𝓞 E) E (a k)) u))) =
        Circle.exp (π * x.form.riemannForm u (β u)) ^ D.paddedNorm := by
    have h := (hx.isRiemannTuple (b := 0) ha (by simp) 0).riemannForm_eq_sum u (β u)
    simp only [ContinuousLinearMap.riemannForm_nsmul, LinearMap.smul_apply, nsmul_eq_mul, ← hβ] at h
    rw [← Circle.exp_natCast_mul, ← Circle.exp_sum, ← Finset.mul_sum, ← h]
    ring_nf
  -- `Σ_k E_B (a_{μ_k}, a_k β₁ u) = E_B (Σ_k conj (a_k) a_{μ_k}, β₁ u)`, and that sum is `a_t`
  -- modulo `Λ_0`, which is dual to `β₁ u ∈ Λ_T`
  have h₂ : ∏ k, Circle.exp (2 * π * x.form.riemannForm (x.liftPoint (μ k))
      (β (x.scalarAction (algebraMap (𝓞 E) E (a k)) u))) =
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t) (β u)) := by
    have hu : β u ∈ x.form.riemannForm.dualSubmodule x.periodLattice := by
      rw [x.dualSubmodule_periodLattice]
      exact x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (by simp [u, hy])
    rw [← x.form.circleExp_riemannForm_eq_of_sub_mem hu
      (x.liftPoint_sum_smul_sub_mem_periodLattice _ _ ht), ← Circle.exp_sum]
    simp only [hβ, map_sum, LinearMap.sum_apply, Finset.mul_sum, riemannForm_scalarAction_left,
      IsCMField.star_eq_complexConj, ← RingOfIntegers.coe_eq_algebraMap,
      ← IsCMField.coe_ringOfIntegersComplexConj, IsCMField.ringOfIntegersComplexConj_apply_apply]
  rw [thetaProduct_def]
  simp only [hk, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ← Circle.coe_prod, h₁, h₂,
    Circle.coe_mul]

/-- **Riemann's theta relation.** Let `ϑ` be a theta function of `(B, χ_D)` for `Λ_{T[r]}`,
`Σ conj (a) a = Σ conj (a') a' = r`, `Σ conj (a) b = Σ conj (a') b' = 0` and
`Σ conj (a) μ = Σ conj (a') μ' = t`. Then `√[T : T[r]] Σ_{s ∈ T} P(a', b', a' (-s) + μ'; w', z)`
`P(a, b, a s + μ; w, z')` is `|T| P(a, b, μ; w, z) P(a', b', μ'; w', z')`. -/
theorem IsThetaTorus.sqrt_relIndex_mul_sum_thetaProduct_mul_thetaProduct (hx : x.IsThetaTorus)
    [Fintype D.dualTorsion] (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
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
    ((D.rTorsion.relIndex D.dualTorsion).sqrt : ℂ) * ∑ s : D.dualTorsion,
        x.thetaProduct ϑ a' b' (fun j ↦ ⟨a' j • ((-s : D.dualTorsion) : n → AdeleQuotient (𝓞 E) E),
          x.smul_mem_dualTorsion _ (-s).property⟩ + μ' j) w' z *
        x.thetaProduct ϑ a b (fun k ↦ ⟨a k • (s : n → AdeleQuotient (𝓞 E) E),
          x.smul_mem_dualTorsion _ s.property⟩ + μ k) w z' =
      Fintype.card D.dualTorsion * x.thetaProduct ϑ a b μ w z *
        x.thetaProduct ϑ a' b' μ' w' z' := by
  have := x.finiteDimensional
  have hT := D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion
  have := x.discreteTopology_latticeOver hT
  have := x.isZLattice_latticeOver hT
  set ψ := (x.appellHumbertData (x.latticeOver D.rTorsion)
    (x.latticeOver_mono D.rTorsion_le_lagrangian)).riemannChar (x.liftPoint t)
  set D' := x.paddedAppellHumbertData + AppellHumbertData.ofAddChar ψ
  have hϑ₀ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace :=
    x.thetaSpace_appellHumbertData_le _ (x.latticeOver_mono bot_le) hϑ
  -- the dual of `Λ_{T[r]}` for `D'` is `Λ_T`, whose points `a_s` are permuted by translations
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
    (f := fun k ↦ x.thetaCoord ϑ (μ k)) (g := fun j ↦ x.thetaCoord ϑ (μ' j)) pt hperm
    (by simpa [D'] using hx.isRiemannTuple ha hb w)
    (by simpa [D'] using hx.isRiemannTuple ha' hb' w')
    (by simpa only [thetaProduct_def] using hx.thetaProduct_mem_thetaSpace hϑ ha hb ht w)
    (by simpa only [thetaProduct_def] using hx.thetaProduct_mem_thetaSpace hϑ ha' hb' ht' w') z z'
  have hn : (D.rTorsion.relIndex D.dualTorsion).sqrt = finrank ℂ D'.thetaSpace := by
    rw [← x.finrank_thetaSpace_paddedAppellHumbertData_add_ofAddChar_sq ψ, Nat.sqrt_eq']
  simp only [thetaProduct_def] at hrel ⊢
  rw [hn, ← hrel]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  -- translation by `a_s = Q y` and by `-a_s = Q (-y)` shifts the indices
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint s
  have h₁ := hx.prod_twistedTranslate_thetaCoord hϑ₀ ha b ht hy w z'
  have h₂ := hx.prod_twistedTranslate_thetaCoord hϑ₀ ha' b' ht' (y := -y) (s := -s)
    (by rw [map_neg, hy, AddSubgroup.coe_neg]) w' z
  simp only [thetaProduct_def] at h₁ h₂
  simp only [pt, ← hya, ← map_neg, h₁, h₂]
  -- the roots of unity for `s` and `-s` cancel, as `E_B (a_s, β₁ a_s)` is an integer
  obtain ⟨m, hm⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq (x := x)
    (x.liftPoint_mem_dualTorsion s) (x.liftPoint_mem_dualTorsion s)
  have hA : Circle.exp (π * m) * Circle.exp (π * m) = 1 := by
    rw [← Circle.exp_add, ← two_mul, ← mul_assoc, Circle.exp_two_pi_mul_int]
  simp only [map_neg, LinearMap.neg_apply, neg_neg, mul_neg, Circle.exp_neg, hya, hm,
    ContinuousLinearMap.riemannForm_self, mul_zero, sub_zero]
  rw [mul_mul_mul_comm, ← Circle.coe_mul, mul_mul_mul_comm, ← mul_pow, hA, one_pow, one_mul,
    inv_mul_cancel, Circle.coe_one, one_mul]

end TauCeti.PolarizedPeriodMap
