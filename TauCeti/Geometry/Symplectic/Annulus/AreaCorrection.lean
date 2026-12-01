/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.MoserFlow
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# The area of a lift of an annulus map and the area-preserving correction of an isotopy

Let `S = ℝ × [0, 1]` be the strip covering the closed annulus `(ℝ / ℤ) × [0, 1]` under the deck
translation `T(x, y) = (x + 1, y)`, and let `D = [0, 1) × [0, 1]`, a fundamental domain of `T`
in `S`. This file proves that a lift `h` of a homeomorphism of the annulus does not change the
total area of the annulus: if `h` maps `S` bijectively onto itself, is continuous on `S` and
commutes there with `T`, then

`vol (h '' D) = 1`

(`TauCeti.volume_image_Ico_prod_Icc_eq_one`). Indeed `h '' D` is again a fundamental domain of the
translations `(n, 0)`, `n ∈ ℤ`, acting on `S`, and any two fundamental domains have the same
measure (`MeasureTheory.IsAddFundamentalDomain.measure_eq`). When `h` is differentiable on `S`,
the change of variables formula turns this into

`∫_D |det Dh| = 1`

(`TauCeti.setIntegral_abs_det_fderiv_Ico_prod_Icc_eq_one`). For an orientation-preserving `h`,
`det Dh ≥ 0`, this says that `g = det Dh - 1` has total integral `∫₀¹ ∫₀¹ g(x, y) dx dy = 0`
over the annulus (`TauCeti.integral_stripRowMean_det_fderiv_sub_one_eq_zero`). This is exactly
the hypothesis under which the Moser flow of the density `1 + g` exists on the strip
(`TauCeti.exists_stripMoserFlow_family`).

This makes a smooth isotopy of the annulus area preserving. Let `h u`, `u ∈ [0, 1]`, be the lifts
to the strip of the maps of an isotopy of the annulus through orientation-preserving
diffeomorphisms: jointly `C^(r+1)` maps of the plane commuting with `T`, each mapping `S`
bijectively onto itself with positive Jacobian determinant there. Then there are `C^r`
diffeomorphisms `ψ u` of the plane, jointly `C^r` in `u` and the point together with their
inverses, commuting with `T` and preserving both boundary lines and the strip, such that every
`h u ∘ ψ u` preserves `dx ∧ dy` on the strip
(`TauCeti.exists_det_fderiv_comp_eq_one_of_bijOn`). The correction leaves `h u` unchanged on the
strip whenever `h u` already preserves area there: then `ψ u` is the identity on `S`. In
particular an isotopy from the identity to an area-preserving map stays an isotopy between the
same two maps on the strip after the correction, without assuming that it is a Hamiltonian
isotopy or that its maps are area preserving off the strip. The correction `ψ u` is the time-one
map of the Moser flow of the density `det D(h u)`, and it is the identity on `S` in that case
because the Moser vector field only reads its density on the strip
(`TauCeti.stripMoserVectorField_eq_zero_of_eqOn`).

## Main results

* `TauCeti.volume_image_Ico_prod_Icc_eq_one`: a continuous bijection of the strip commuting with
  the deck translation maps the fundamental domain `[0, 1) × [0, 1]` to a set of area one.
* `TauCeti.setIntegral_abs_det_fderiv_Ico_prod_Icc_eq_one`: for a differentiable one,
  `∫_D |det Dh| = 1`.
* `TauCeti.integral_stripRowMean_det_fderiv_sub_one_eq_zero`: for an orientation-preserving one,
  `∫₀¹ ∫₀¹ (det Dh - 1) dx dy = 0`.
* `TauCeti.exists_det_fderiv_comp_eq_one_of_bijOn`: the area-preserving correction of a smooth
  isotopy of the annulus, lifted to the strip.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965),
  286–294.
* Charles Conley and Eduard Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set MeasureTheory Function intervalIntegral
open scoped Manifold ContDiff

namespace TauCeti

variable {h : ℝ × ℝ → ℝ × ℝ}

/-! ### The deck group of the strip -/

/-- The strip is invariant under the integer translations `(n, 0)`. -/
private theorem add_intCast_mem_strip {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (n : ℤ) :
    p + ((n : ℝ), 0) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
  ⟨mem_univ _, by simpa using hp.2⟩

/-- A map commuting on the strip with the deck translation commutes there with its integer
powers. -/
private theorem apply_add_intCast
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (n : ℤ) : h (p + ((n : ℝ), 0)) = h p + ((n : ℝ), 0) := by
  induction n using Int.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | succ n ih =>
    have h₁ := hdeck _ (add_intCast_mem_strip hp n)
    rw [show p + (((n + 1 : ℤ) : ℝ), (0 : ℝ)) = p + (((n : ℤ) : ℝ), (0 : ℝ)) + (1, 0) by
      ext <;> simp [add_assoc], h₁, ih]
    ext <;> simp [add_assoc]
  | pred n ih =>
    have h₁ := hdeck _ (add_intCast_mem_strip hp (-(n : ℤ) - 1))
    have hshift : p + (((-(n : ℤ) - 1 : ℤ) : ℝ), (0 : ℝ)) + (1, 0) =
        p + (((-(n : ℤ) : ℤ) : ℝ), (0 : ℝ)) := by
      ext
      · simp only [Prod.fst_add]
        push_cast
        ring
      · simp
    rw [hshift, ih] at h₁
    rw [eq_sub_of_add_eq h₁.symm]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub]
      push_cast
      ring
    · simp

/-- The translations by elements of the deck group `ℤ (1, 0)` preserve the area of the strip. -/
private theorem measurePreserving_vadd_restrict (g : AddSubgroup.zmultiples ((1, 0) : ℝ × ℝ)) :
    MeasurePreserving (fun x : ℝ × ℝ ↦ g +ᵥ x) (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1))
      (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) := by
  have hpre : (fun x : ℝ × ℝ ↦ (g : ℝ × ℝ) + x) ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) =
      univ ×ˢ Icc (0 : ℝ) 1 := by
    obtain ⟨_, n, rfl⟩ := g
    ext p
    simp
  have h := (measurePreserving_add_left volume (g : ℝ × ℝ)).restrict_preimage
    ((MeasurableSet.univ (α := ℝ)).prod (measurableSet_Icc (a := (0 : ℝ)) (b := 1)))
  rw [hpre] at h
  exact h

/-- The image of `[0, 1) × [0, 1]` under a continuous bijection of the strip commuting with the
deck translation is a fundamental domain of the deck group acting on the strip. -/
private theorem isAddFundamentalDomain_image
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hcont : ContinuousOn h (univ ×ˢ Icc 0 1)) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples ((1, 0) : ℝ × ℝ))
      (h '' (Ico 0 1 ×ˢ Icc 0 1)) (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) := by
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  refine .mk'' ?_ ?_ ?_ fun g ↦ (measurePreserving_vadd_restrict g).quasiMeasurePreserving
  · exact ((measurableSet_Ico.prod measurableSet_Icc).image_of_continuousOn_injOn
      (hcont.mono hDS) (hbij.injOn.mono hDS)).nullMeasurableSet
  · -- A point `h q` of the strip is the translate of `h (q - (⌊q.1⌋, 0))` by `(⌊q.1⌋, 0)`.
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) fun x hx ↦ ?_
    obtain ⟨q, hq, rfl⟩ := hbij.surjOn hx
    have hfst : (q + (((-⌊q.1⌋ : ℤ) : ℝ), (0 : ℝ))).1 = Int.fract q.1 := by
      simp [Int.fract, sub_eq_add_neg]
    have hmem : q + (((-⌊q.1⌋ : ℤ) : ℝ), (0 : ℝ)) ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨?_, by simpa using hq.2⟩
      rw [mem_Ico, hfst]
      exact ⟨Int.fract_nonneg q.1, Int.fract_lt_one q.1⟩
    refine ⟨⟨(((-⌊q.1⌋ : ℤ) : ℝ), 0), -⌊q.1⌋, by ext <;> simp⟩, _, hmem, ?_⟩
    rw [apply_add_intCast hdeck hq, AddSubgroup.vadd_def, vadd_eq_add, add_comm]
  · -- If `(n, 0) + h q₁ = h q₂`, then `q₁ + (n, 0) = q₂` by injectivity, so `n = 0`.
    intro g hg
    refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩ ⟨q₂, hq₂, he⟩
    obtain ⟨_, n, rfl⟩ := g
    have hn : (n • ((1, 0) : ℝ × ℝ)) = ((n : ℝ), 0) := by ext <;> simp
    simp only [AddSubgroup.vadd_def, vadd_eq_add, hn] at he
    rw [add_comm, ← apply_add_intCast hdeck (hDS hq₁)] at he
    have hq := hbij.injOn (hDS hq₂) (add_intCast_mem_strip (hDS hq₁) n) he
    have h₁ := congrArg Prod.fst hq
    simp only [Prod.fst_add] at h₁
    have : n = 0 := by
      have hlt : (n : ℝ) < 1 := by linarith [hq₂.1.2, hq₁.1.1]
      have hgt : (-1 : ℝ) < n := by linarith [hq₂.1.1, hq₁.1.2]
      have : n < 1 := by exact_mod_cast hlt
      have : -1 < n := by exact_mod_cast hgt
      omega
    exact hg (by subst this; ext <;> simp)

/-! ### The area of the image of a fundamental domain -/

/-- **A lift of a homeomorphism of the annulus preserves its total area.** If `h` maps the strip
`ℝ × [0, 1]` bijectively onto itself, is continuous on it and commutes there with the deck
translation `(x, y) ↦ (x + 1, y)`, then the image of the fundamental domain `[0, 1) × [0, 1]` has
area one. -/
theorem volume_image_Ico_prod_Icc_eq_one
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hcont : ContinuousOn h (univ ×ˢ Icc 0 1)) :
    volume (h '' (Ico 0 1 ×ˢ Icc 0 1)) = 1 := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples ((1, 0) : ℝ × ℝ)) (ℝ × ℝ)
      (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) :=
    ⟨fun g _ hA ↦ (measurePreserving_vadd_restrict g).measure_preimage hA.nullMeasurableSet⟩
  have hS : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have heq := (isAddFundamentalDomain_image hdeck hbij hcont).measure_eq
    (isAddFundamentalDomain_image (h := (id : ℝ × ℝ → ℝ × ℝ)) (fun _ _ ↦ rfl) (bijOn_id _)
      continuousOn_id)
  rw [image_id, Measure.restrict_apply' hS, Measure.restrict_apply' hS,
    inter_eq_left.2 (hbij.mapsTo.mono_left (prod_mono (subset_univ _) subset_rfl)).image_subset,
    inter_eq_left.2 (prod_mono (subset_univ _) subset_rfl)] at heq
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  simp

/-- **Change of variables over a fundamental domain.** If `h` is differentiable at every point of
the strip `ℝ × [0, 1]`, maps it bijectively onto itself and commutes there with the deck
translation `(x, y) ↦ (x + 1, y)`, then `∫_D |det Dh| = 1` over `D = [0, 1) × [0, 1]`. -/
theorem setIntegral_abs_det_fderiv_Ico_prod_Icc_eq_one
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ h p) :
    ∫ p in Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |(fderiv ℝ h p).det| = 1 := by
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  have h' := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Ico.prod measurableSet_Icc)
    (fun p hp ↦ (hd p (hDS hp)).hasFDerivAt.hasFDerivWithinAt) (hbij.injOn.mono hDS)
    (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, setIntegral_const] at h'
  rw [← h', measureReal_def, volume_image_Ico_prod_Icc_eq_one hdeck hbij
    fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt]
  simp

/-- `|det Dh|` is integrable over the fundamental domain `[0, 1) × [0, 1]`. -/
private theorem integrableOn_abs_det_fderiv
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ h p) :
    IntegrableOn (fun p ↦ |(fderiv ℝ h p).det|) (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  have h' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_Ico.prod measurableSet_Icc)
    (fun p hp ↦ (hd p (hDS hp)).hasFDerivAt.hasFDerivWithinAt) (hbij.injOn.mono hDS)
    (fun _ ↦ (1 : ℝ))).1
  simp only [smul_eq_mul, mul_one] at h'
  refine h' (integrableOn_const ?_)
  rw [volume_image_Ico_prod_Icc_eq_one hdeck hbij
    fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt]
  exact ENNReal.one_ne_top

/-- **The Jacobian defect of a lift of an annulus map has total integral zero.** If `h` is
differentiable at every point of the strip `ℝ × [0, 1]` with `det Dh ≥ 0` there, maps the strip
bijectively onto itself and commutes there with the deck translation `(x, y) ↦ (x + 1, y)`, then
`∫₀¹ ∫₀¹ (det Dh(x, y) - 1) dx dy = 0`. This is the total-area hypothesis of the Moser flow
`TauCeti.exists_stripMoserFlow_family` for the density `det Dh`. -/
theorem integral_stripRowMean_det_fderiv_sub_one_eq_zero
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ h p)
    (hnonneg : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ (fderiv ℝ h p).det) :
    ∫ y in (0 : ℝ)..1, stripRowMean (fun p ↦ (fderiv ℝ h p).det - 1) y = 0 := by
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  have hD : MeasurableSet (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Icc
  -- On the fundamental domain `det Dh = |det Dh|`, which has integral one.
  have habs : EqOn (fun p ↦ |(fderiv ℝ h p).det|) (fun p ↦ (fderiv ℝ h p).det)
      (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp ↦ abs_of_nonneg (hnonneg p (hDS hp))
  have hint : IntegrableOn (fun p ↦ (fderiv ℝ h p).det) (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (integrableOn_abs_det_fderiv hdeck hbij hd).congr_fun habs hD
  have hint₁ : IntegrableOn (fun p ↦ (fderiv ℝ h p).det - 1)
      (Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hint.sub (integrableOn_const (by simp [Measure.volume_eq_prod, Measure.prod_prod]))
  have hzero : ∫ p in Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ((fderiv ℝ h p).det - 1) = 0 := by
    rw [integral_sub hint (integrableOn_const (by simp [Measure.volume_eq_prod,
      Measure.prod_prod])), ← setIntegral_congr_fun hD habs,
      setIntegral_abs_det_fderiv_Ico_prod_Icc_eq_one hdeck hbij hd, setIntegral_const]
    simp [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod]
  -- Fubini, integrating first in `x`.
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint₁
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hzero
  rw [integral_prod_symm _ hint₁] at hzero
  simp only [stripRowMean_def, integral_of_le zero_le_one]
  simpa only [integral_Icc_eq_integral_Ioc, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo] using hzero

/-! ### The area-preserving correction of an isotopy -/

/-- The derivative of a map of the plane commuting with the deck translation is invariant under
it. -/
private theorem fderiv_add_one_zero (hdeck : ∀ p, h (p + (1, 0)) = h p + (1, 0)) (p : ℝ × ℝ) :
    fderiv ℝ h (p + (1, 0)) = fderiv ℝ h p := by
  have := congrArg (fun F ↦ fderiv ℝ F p) (funext hdeck : (fun q ↦ h (q + (1, 0))) = _)
  simpa only [fderiv_comp_add_right, fderiv_add_const] using this

/-- The Jacobian determinant of a jointly `C^(r+1)` family of maps is jointly `C^r`. -/
private theorem contDiff_det_fderiv {r : ℕ∞} {h : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (r + 1) (uncurry h)) :
    ContDiff ℝ r fun q : ℝ × (ℝ × ℝ) ↦ (fderiv ℝ (h q.1) q.2).det :=
  ContinuousLinearMap.contDiff_det.comp <|
    ContDiff.fderiv (f := fun (q : ℝ × (ℝ × ℝ)) (y : ℝ × ℝ) ↦ h q.1 y)
      (hh.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_cast)

/-- **The area-preserving correction of an isotopy of the annulus.** Let `h u`, `u ∈ [0, 1]`, be
maps of the plane, jointly `C^(r+1)` in `u` and the point (`r ≥ 1`), commuting with the deck
translation `(x, y) ↦ (x + 1, y)`, and for `u ∈ [0, 1]` mapping the strip `ℝ × [0, 1]` bijectively
onto itself with positive Jacobian determinant there, as do the lifts of an isotopy of the closed
annulus through orientation-preserving diffeomorphisms. Then there are `C^r` diffeomorphisms
`ψ u` of the plane, jointly `C^r` in `u` and the point together with their inverses, commuting
with the deck translation, such that for `u ∈ [0, 1]`:

* `ψ u` maps each of the boundary lines `y = 0` and `y = 1` into itself and the strip
  bijectively onto itself;
* `h u ∘ ψ u` preserves `dx ∧ dy` on the strip: `det D(h u ∘ ψ u) = 1` there;
* if `h u` already preserves `dx ∧ dy` on the strip, then `ψ u` is the identity on the strip.

The map `ψ u` is the time-one map of the Moser flow of the density `det D(h u)`
(`TauCeti.exists_stripMoserFlow_family`), whose total-area hypothesis holds by
`TauCeti.integral_stripRowMean_det_fderiv_sub_one_eq_zero`. -/
theorem exists_det_fderiv_comp_eq_one_of_bijOn {r : ℕ∞} (hr : 1 ≤ r) {h : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (r + 1) (uncurry h)) (hdeck : ∀ u p, h u (p + (1, 0)) = h u p + (1, 0))
    (hbij : ∀ u ∈ Icc (0 : ℝ) 1, BijOn (h u) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h u) p).det) :
    ∃ ψ : ℝ → (ℝ × ℝ) ≃ₘ^r⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ ψ q.1 q.2) ∧
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ (ψ q.1).symm q.2) ∧
      (∀ u p, ψ u (p + (1, 0)) = ψ u p + (1, 0)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (∀ x, (ψ u (x, 0)).2 = 0) ∧ (∀ x, (ψ u (x, 1)).2 = 1) ∧
        BijOn (ψ u) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) ∧
        (∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h u ∘ ψ u) p).det = 1) ∧
        ((∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h u) p).det = 1) →
          EqOn (ψ u) id (univ ×ˢ Icc 0 1)) := by
  -- Each `h u` is `C^(r+1)`, hence differentiable.
  have hhu (u : ℝ) : Differentiable ℝ (h u) :=
    ((hh.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable
      (by simp))
  -- The densities `1 + g u = det D(h u)`.
  set g : ℝ → ℝ × ℝ → ℝ := fun u p ↦ (fderiv ℝ (h u) p).det - 1 with hg_def
  have hg : ContDiff ℝ r (uncurry g) := (contDiff_det_fderiv hh).sub contDiff_const
  have hper (u x y : ℝ) : g u (x + 1, y) = g u (x, y) := by
    simpa only [hg_def, Prod.mk_add_mk, add_zero] using
      congrArg (fun L ↦ L.det - 1) (fderiv_add_one_zero (hdeck u) (x, y))
  have hpos' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (x y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 < 1 + g u (x, y) := by
    simpa [hg_def] using hpos u hu (x, y) ⟨mem_univ _, hy⟩
  have harea (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ∫ y in (0 : ℝ)..1, stripRowMean (g u) y = 0 :=
    integral_stripRowMean_det_fderiv_sub_one_eq_zero (fun p _ ↦ hdeck u p) (hbij u hu)
      (fun p _ ↦ hhu u p) fun p hp ↦ (hpos u hu p hp).le
  obtain ⟨ψ, hψ, hψsymm, hψ₀, -, hdeckψ, hbot, hfam⟩ :=
    exists_stripMoserFlow_family hr hg hper (fun u hu x y hy ↦ hpos' u hu x y hy) harea
  refine ⟨fun u ↦ ψ u 1, hψ 1, hψsymm 1, fun u ↦ hdeckψ u 1, fun u hu ↦ ?_⟩
  obtain ⟨horbit, htop, hbijψ, hdet₁⟩ := hfam u hu
  refine ⟨hbot u 1, htop 1, hbijψ 1, fun p hp ↦ ?_, fun h₁ p hp ↦ ?_⟩
  · -- The chain rule and the multiplicativity of the determinant.
    have hψd : DifferentiableAt ℝ (ψ u 1) p :=
      ((ψ u 1).contMDiff.contDiff.of_le (by exact_mod_cast hr)).differentiable one_ne_zero p
    have hcomp : (fderiv ℝ (h u ∘ ψ u 1) p).det =
        (fderiv ℝ (h u) (ψ u 1 p)).det * (fderiv ℝ (ψ u 1) p).det := by
      rw [fderiv_comp p (hhu u _) hψd, ContinuousLinearMap.det_comp]
    have := hdet₁ p hp
    simp only [hg_def, add_sub_cancel] at this
    simpa [hcomp] using this
  · -- If `g u` vanishes on the strip, so does its Moser field, and the orbit of `p` is constant.
    have hzero : EqOn (g u) 0 (univ ×ˢ Icc 0 1) := fun q hq ↦ by
      simp [hg_def, h₁ q hq]
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s ↦ ψ u s p) 0 t := by
      have := horbit t ht p hp
      rwa [stripMoserVectorField_eq_zero_of_eqOn hzero t ((hbijψ t).mapsTo hp).2] at this
    have hconst := constant_of_has_deriv_right_zero
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
      ⟨zero_le_one, le_rfl⟩
    simpa [hψ₀ u p] using hconst

end TauCeti
