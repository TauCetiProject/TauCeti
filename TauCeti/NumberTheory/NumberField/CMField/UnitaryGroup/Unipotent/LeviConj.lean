/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Haar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.ConjTranspose
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.Haar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# Conjugation by Levi elements and the Haar measure of the unipotent radical

Let `E` be a CM field and `D` a rational isotropic splitting of `V` over `V₀` along `p`, with adelic
Levi elements `m(a, g₀)` and unipotent radical `N` in the adelic unitary group `G(s)`. Conjugation
by `m(a, g₀)` maps `n(c, b)` to `n(g₀ c aᴴ, a b aᴴ)`, so it scales the Haar measure `dc db` of `N`.
The unitary matrix `g₀` contributes nothing, and `a` contributes `|det a| ^ (|n₀| + |p|)`: one
factor `|det a|` for each row of `c`, and `|det a| ^ |p|` for the hermitian matrix `b`.

## Main results

* `TauCeti.IsotropicSplitting.lintegral_adelicUnipotentRadical_conj_adelicLevi`: conjugation by
  `m(a, g₀)` multiplies integrals over `N` by `|det a| ^ (-(|n₀| + |p|))`.

## Attribution

Adapted from `New.Exchange.lintegral_radicalHaar_conj_lineLevi` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), where `p` is one point.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField Topology
open scoped ENNReal NNReal NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

-- `a • h = a h aᴴ` for `a ∈ GL_p` and a hermitian matrix `h`
attribute [local instance] selfAdjoint.conjugateAction
  selfAdjoint.continuousConstSMul_conjugateAction

/-- Conjugation by the Levi element `m(a, g₀)`, in the coordinates `(c, b)`. -/
private def leviConj
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    AdelicUnipotentCoord E n₀ p → AdelicUnipotentCoord E n₀ p :=
  Prod.map
    (Prod.map
      (fun c ↦ ((adelicUnitaryGroup.infinitePart E s₀ x.2 : GL n₀ (InfiniteAdeleRing E)) :
        Matrix n₀ n₀ (InfiniteAdeleRing E)) * c * (x.1.1 : Matrix p p (InfiniteAdeleRing E))ᴴ)
      (fun c ↦ ((adelicUnitaryGroup.finitePart E s₀ x.2 : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) * c *
        (x.1.2 : Matrix p p 𝔸ᶠ[E])ᴴ))
    (Prod.map (x.1.1 • ·) (x.1.2 • ·))

private theorem coe_leviConj
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (y : AdelicUnipotentCoord E n₀ p) :
    (D.adelicUnipotentHomeomorph hj (leviConj x y) : adelicUnitaryGroup E s) =
      D.adelicLevi x * D.adelicUnipotentHomeomorph hj y * (D.adelicLevi x)⁻¹ := by
  simp only [coe_adelicUnipotentHomeomorph, adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi,
    leviConj, Prod.map, adelicUnitaryGroup.coe_infinitePart, adelicUnitaryGroup.coe_finitePart,
    Units.smul_def, selfAdjoint.coe_conjugateAction_smul, star_eq_conjTranspose]

omit [IsCMField E] in
/-- The idele `(det a_∞, det a_f)` scales Haar measure by the product of the factors by which `a_∞`
and `a_f` scale the Haar measure of column vectors. -/
private theorem coe_ideleNorm_det (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    (GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det a.2)) : ℝ≥0) =
      distribHaarChar (p → InfiniteAdeleRing E) a.1 * distribHaarChar (p → 𝔸ᶠ[E]) a.2 := by
  rw [← GlobalNumberFields.distribHaarChar_adeleRing,
    GlobalNumberFields.distribHaarChar_adeleRing_eq_mul,
    GeneralLinearGroup.distribHaarChar_pi_infiniteAdeleRing,
    ← GlobalNumberFields.distribHaarChar_infiniteAdeleRing,
    GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det]
  congr 2
  · exact Units.ext (by simp)
  · simp

/-- Conjugation by a Levi element scales the coordinate measure. -/
private theorem map_leviConj
    (η₁₁ : Measure (Matrix n₀ p (InfiniteAdeleRing E))) [η₁₁.IsAddHaarMeasure]
    (η₁₂ : Measure (Matrix n₀ p 𝔸ᶠ[E])) [η₁₂.IsAddHaarMeasure]
    (η₂₁ : Measure (selfAdjoint (Matrix p p (InfiniteAdeleRing E)))) [η₂₁.IsAddHaarMeasure]
    (η₂₂ : Measure (selfAdjoint (Matrix p p 𝔸ᶠ[E]))) [η₂₂.IsAddHaarMeasure]
    {j : Eˣ} (hj : star (j : E) = -j)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ((η₁₁.prod η₁₂).prod (η₂₁.prod η₂₂)).map (leviConj x) =
      ((GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det x.1.1) * IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det x.1.2)) : ℝ≥0)⁻¹ ^ (Fintype.card n₀ + Fintype.card p)) •
            (η₁₁.prod η₁₂).prod (η₂₁.prod η₂₂) := by
  have h₁₁ := Measure.map_mul_mul_conjTranspose_addHaar_eq_smul η₁₁
    (adelicUnitaryGroup.infinitePart E s₀ x.2 : GL n₀ (InfiniteAdeleRing E)) x.1.1
  have h₁₂ := Measure.map_mul_mul_conjTranspose_addHaar_eq_smul η₁₂
    (adelicUnitaryGroup.finitePart E s₀ x.2 : GL n₀ 𝔸ᶠ[E]) x.1.2
  have h₂₁ := Measure.map_smul_eq_inv_distribHaarChar_smul η₂₁ x.1.1
  have h₂₂ := Measure.map_smul_eq_inv_distribHaarChar_smul η₂₂ x.1.2
  rw [distribHaarChar_selfAdjoint_conjugateAction
    (Units.star_coe_map_eq_neg (S := InfiniteAdeleRing E) algebraMap_star_comm hj)] at h₂₁
  rw [distribHaarChar_selfAdjoint_conjugateAction
    (Units.star_coe_map_eq_neg (S := 𝔸ᶠ[E]) algebraMap_star_comm hj)] at h₂₂
  rw [infiniteAdelicUnitaryGroup.distribHaarChar_eq_one, one_pow, one_mul] at h₁₁
  rw [finiteAdelicUnitaryGroup.distribHaarChar_eq_one, one_pow, one_mul] at h₁₂
  have key := ((MeasurePreserving.mk (Continuous.measurable (by fun_prop)) h₁₁).prod
    (MeasurePreserving.mk (Continuous.measurable (by fun_prop)) h₁₂)).prod
      ((MeasurePreserving.mk (continuous_const_smul x.1.1).measurable h₂₁).prod
        (MeasurePreserving.mk (continuous_const_smul x.1.2).measurable h₂₂))
  rw [leviConj, key.map_eq, coe_ideleNorm_det]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  congr 1
  simp only [pow_add, mul_inv, mul_pow, inv_pow]
  ring

/-- Conjugation by a Levi element is continuous in coordinates. -/
private theorem continuous_leviConj
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    Continuous (leviConj (n₀ := n₀) x) :=
  (Continuous.prodMap (by fun_prop) (by fun_prop)).prodMap
    ((continuous_const_smul x.1.1).prodMap (continuous_const_smul x.1.2))

/-- **Conjugation by a Levi element scales the Haar measure of the unipotent radical.** For a Haar
measure `λ` on the unipotent radical `N` and a Levi element `m = m(a, g₀)`,
`∫ f(m n m⁻¹) dλ(n) = |det a| ^ (-(|n₀| + |p|)) ∫ f dλ`, where `|det a|` is the idele norm of
`(det a_∞, det a_f)`. -/
theorem lintegral_adelicUnipotentRadical_conj_adelicLevi
    (lam : Measure (adelicUnipotentRadical s D.adelicK)) [lam.IsHaarMeasure]
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    {f : adelicUnitaryGroup E s → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ n : adelicUnipotentRadical s D.adelicK,
        f (D.adelicLevi x * n * (D.adelicLevi x)⁻¹) ∂lam =
      ((GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E
        (GeneralLinearGroup.det x.1.1) * IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det x.1.2)) : ℝ≥0)⁻¹ ^ (Fintype.card n₀ + Fintype.card p) : ℝ≥0) *
        ∫⁻ n : adelicUnipotentRadical s D.adelicK, f n ∂lam := by
  -- The coordinates are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  let e := D.adelicUnipotentHomeomorph hj
  let η : Measure (AdelicUnipotentCoord E n₀ p) :=
    (Measure.addHaar.prod Measure.addHaar).prod (Measure.addHaar.prod Measure.addHaar)
  have : LocallyCompactSpace (adelicUnipotentRadical s D.adelicK) :=
    isClosed_adelicUnipotentRadical.locallyCompactSpace
  have : SecondCountableTopology (adelicUnipotentRadical s D.adelicK) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : (η.map e).IsHaarMeasure := D.isHaarMeasure_map_adelicUnipotentHomeomorph hj _ _
  -- By uniqueness it is enough to treat the Haar measure `dc db`.
  rw [Measure.isMulLeftInvariant_eq_smul lam (η.map e)]
  simp only [lintegral_smul_measure]
  have h_int : Measurable fun n : adelicUnipotentRadical s D.adelicK ↦
      f (D.adelicLevi x * n * (D.adelicLevi x)⁻¹) := by fun_prop
  have h_val : Measurable fun n : adelicUnipotentRadical s D.adelicK ↦ f n :=
    hf.comp measurable_subtypeVal
  rw [lintegral_map h_int e.measurable, lintegral_map h_val e.measurable,
    mul_smul_comm]
  congr 1
  calc ∫⁻ y, f (D.adelicLevi x * e y * (D.adelicLevi x)⁻¹) ∂η
    _ = ∫⁻ y, f (e (leviConj x y)) ∂η := by simp only [e, coe_leviConj]
    _ = ∫⁻ y, f (e y) ∂η.map (leviConj x) :=
      (lintegral_map (hf.comp (measurable_subtypeVal.comp e.measurable))
        (continuous_leviConj x).measurable).symm
    _ = _ := by rw [map_leviConj _ _ _ _ hj, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

end IsotropicSplitting

end TauCeti
