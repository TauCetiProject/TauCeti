/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Geometry.Symplectic.Annulus.MoserFlow
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# The total area of a self-map of the annulus strip

Let `h` be a map of the plane `ℝ × ℝ` which commutes with the deck translation
`(x, y) ↦ (x + 1, y)` on the strip `S = ℝ × [0, 1]` and maps `S` bijectively onto itself, so that
it descends to a bijection of the closed annulus `(ℝ / ℤ) × [0, 1]`. This file shows that `h`
preserves the total area of the annulus.

* **Fundamental domains.** The integer translates of the square `D = (0, 1] × [0, 1]` tile the
  strip, so `D` is a fundamental domain for the translations by `ℤ × {0}` acting on `S`. Since `h`
  is a bijection of `S` commuting with these translations, `h(D)` is again such a fundamental
  domain, and two fundamental domains have the same measure. So, when `h` is continuous on `D`,
  `h(D)` has area one (`TauCeti.volume_image_Ioc_prod_Icc_eq_one`).
* **Total area.** By the change of variables formula, the area of `h(D)` is the integral of the
  absolute Jacobian determinant of `h` over `D`
  (`TauCeti.lintegral_abs_det_Ioc_prod_Icc_eq_one`). When `h` is `C¹` with nonnegative Jacobian
  determinant on the strip, this reads `∫₀¹ ∫₀¹ det Dh(x, y) dx dy = 1`
  (`TauCeti.integral_stripRowMean_det_fderiv_eq_one`): the area form `h^* (dx ∧ dy)` gives the
  annulus the same area as `dx ∧ dy`.

This is the identity that makes the Moser correction of an isotopy of the annulus possible. Let
`h u`, `u ∈ [0, 1]`, be a `C^(r+1)` family of orientation-preserving maps of the plane, each
commuting with the deck translation and mapping the strip bijectively onto itself. The densities
`det D(h u) = 1 + g u` then satisfy every hypothesis of the Moser flow of
`TauCeti.Geometry.Symplectic.Annulus.MoserFlow`, the total area condition by the identity above.
So the time-one maps `ψ u` of their Moser flows correct `h u` to the maps `h u ∘ ψ u`, which
preserve `dx ∧ dy` on the strip, commute with the deck translation and preserve both boundary
lines, depend jointly `C^r` on `u` and the point, and equal `h u` whenever `h u` already preserves
`dx ∧ dy` on the whole plane, as at the endpoints of an isotopy from the identity to an
area-preserving map (`TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn`). No
Hamiltonian isotopy is assumed.

## Main results

* `TauCeti.volume_image_Ioc_prod_Icc_eq_one`: a deck-equivariant bijection of the strip, continuous
  on the square `(0, 1] × [0, 1]`, maps it onto a set of area one.
* `TauCeti.lintegral_abs_det_Ioc_prod_Icc_eq_one`: its absolute Jacobian determinant has integral
  one over the square.
* `TauCeti.integral_stripRowMean_det_fderiv_eq_one`: for a `C¹` map with nonnegative Jacobian
  determinant, `∫₀¹ ∫₀¹ det Dh(x, y) dx dy = 1`.
* `TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn`: the area-preserving
  correction of a family of orientation-preserving self-maps of the strip.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965),
  286–294.
* Charles Conley and Eduard Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Integer translations of the strip -/

/-- The strip `ℝ × [0, 1]` is invariant under horizontal translations. -/
private theorem add_mk_mem_strip_iff {p : ℝ × ℝ} (a : ℝ) :
    p + (a, 0) ∈ univ ×ˢ Icc (0 : ℝ) 1 ↔ p ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
  simp [mem_prod]

private theorem measurableSet_strip : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  MeasurableSet.univ.prod measurableSet_Icc

private theorem measurableSet_Ioc_prod_Icc : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  measurableSet_Ioc.prod measurableSet_Icc

private theorem Ioc_prod_Icc_subset_strip :
    Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
  prod_mono (subset_univ _) le_rfl

/-- A map commuting with the deck translation on the strip commutes there with its iterates. -/
private theorem map_add_natCast_of_mem_strip {h : ℝ × ℝ → ℝ × ℝ}
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (k : ℕ) : h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0) := by
  induction k with
  | zero => simp only [Nat.cast_zero, Prod.mk_zero_zero, add_zero]
  | succ k ih =>
    have e (q : ℝ × ℝ) : q + (((k + 1 : ℕ) : ℝ), 0) = q + ((k : ℝ), 0) + (1, 0) := by
      ext <;> simp [add_assoc]
    rw [e, e, hdeck _ ((add_mk_mem_strip_iff _).2 hp), ih]

/-- A map commuting with the deck translation on the strip commutes there with all its integer
powers. -/
private theorem map_add_intCast_of_mem_strip {h : ℝ × ℝ → ℝ × ℝ}
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (n : ℤ) : h (p + ((n : ℝ), 0)) = h p + ((n : ℝ), 0) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using map_add_natCast_of_mem_strip hdeck hp k
  · have hk := map_add_natCast_of_mem_strip hdeck ((add_mk_mem_strip_iff (-(k : ℝ))).2 hp) k
    rw [show p + (-(k : ℝ), 0) + ((k : ℝ), 0) = p by ext <;> simp] at hk
    rw [Int.cast_neg, Int.cast_natCast, hk]
    ext <;> simp

/-- The deck group `ℤ × {0}` of the strip, the subgroup of the plane generated by `(1, 0)`, acting
by translation. -/
private abbrev stripDeckGroup : AddSubgroup (ℝ × ℝ) := AddSubgroup.zmultiples (1, 0)

private theorem exists_coe_eq_mk (g : stripDeckGroup) : ∃ n : ℤ, (g : ℝ × ℝ) = ((n : ℝ), 0) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
  exact ⟨n, by rw [← hn]; ext <;> simp⟩

private theorem deck_vadd_eq (g : stripDeckGroup) (p : ℝ × ℝ) : g +ᵥ p = p + (g : ℝ × ℝ) := by
  rw [AddSubgroup.vadd_def, _root_.vadd_eq_add, add_comm]

/-- The restriction of Lebesgue measure to the strip is invariant under its deck group. -/
private instance :
    VAddInvariantMeasure stripDeckGroup (ℝ × ℝ) (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) where
  measure_preimage_vadd g s hs := by
    obtain ⟨n, hn⟩ := exists_coe_eq_mk g
    have e : (fun x ↦ g +ᵥ x) ⁻¹' s ∩ univ ×ˢ Icc (0 : ℝ) 1 =
        (fun x ↦ ((n : ℝ), (0 : ℝ)) + x) ⁻¹' (s ∩ univ ×ˢ Icc (0 : ℝ) 1) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, deck_vadd_eq, hn]
      rw [add_comm ((n : ℝ), (0 : ℝ)) x, add_mk_mem_strip_iff]
    rw [Measure.restrict_apply (measurable_const_vadd g hs), Measure.restrict_apply hs, e,
      Measure.volume_eq_prod, measure_preimage_add]

/-- A null measurable subset `T` of the strip meeting every orbit of the deck group exactly once
is a fundamental domain for the deck group acting on the strip. -/
private theorem isAddFundamentalDomain_of_existsUnique {T : Set (ℝ × ℝ)}
    (hT : NullMeasurableSet T (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)))
    (hex : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, ∃ n : ℤ, p + ((n : ℝ), 0) ∈ T)
    (huniq : ∀ p ∈ T, ∀ n : ℤ, p + ((n : ℝ), 0) ∈ T → n = 0) :
    IsAddFundamentalDomain stripDeckGroup T (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) where
  nullMeasurableSet := hT
  ae_covers := by
    refine (ae_restrict_iff' measurableSet_strip).2
      (Filter.Eventually.of_forall fun p hp ↦ ?_)
    obtain ⟨n, hn⟩ := hex p hp
    refine ⟨⟨((n : ℝ), 0), AddSubgroup.mem_zmultiples_iff.2 ⟨n, by ext <;> simp⟩⟩, ?_⟩
    rwa [deck_vadd_eq]
  aedisjoint g g' hgg' := by
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
    obtain ⟨m, hm⟩ := exists_coe_eq_mk g
    obtain ⟨m', hm'⟩ := exists_coe_eq_mk g'
    simp only [deck_vadd_eq, hm, hm'] at he
    have h' : t' + (((m' - m : ℤ) : ℝ), 0) = t := by
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at h₁ h₂
      ext
      · simp only [Prod.fst_add, Int.cast_sub]
        linarith
      · simpa using h₂
    have := huniq t' ht' (m' - m) (h' ▸ ht)
    apply hgg'
    ext1
    rw [hm, hm', sub_eq_zero.1 this]

/-- Every point of the strip has an integer translate in the square `(0, 1] × [0, 1]`. -/
private theorem exists_add_mem_Ioc_prod_Icc {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
    ∃ n : ℤ, p + ((n : ℝ), 0) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨1 - ⌈p.1⌉, ⟨⟨?_, ?_⟩, by simpa [mem_prod] using hp⟩⟩
  · simp only [Prod.fst_add, Int.cast_sub, Int.cast_one]
    linarith [Int.ceil_lt_add_one p.1]
  · simp only [Prod.fst_add, Int.cast_sub, Int.cast_one]
    linarith [Int.le_ceil p.1]

/-- No nonzero integer translate of a point of the square `(0, 1] × [0, 1]` lies in it. -/
private theorem eq_zero_of_add_mem_Ioc_prod_Icc {p : ℝ × ℝ}
    (hp : p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) {n : ℤ}
    (hn : p + ((n : ℝ), 0) ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) : n = 0 := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hp
  obtain ⟨⟨h₂, h₃⟩, -⟩ := hn
  simp only [Prod.fst_add] at h₂ h₃
  have hlt : (n : ℝ) < 1 := by linarith
  have hgt : (-1 : ℝ) < n := by linarith
  have : n < 1 := by exact_mod_cast hlt
  have : -1 < n := by exact_mod_cast hgt
  omega

/-! ### The area of the image of the fundamental square -/

/-- **A deck-equivariant bijection of the strip preserves the area of its fundamental square.**
Let `h` map the strip `ℝ × [0, 1]` bijectively onto itself, commute there with the deck
translation `(x, y) ↦ (x + 1, y)`, and be continuous on the square `(0, 1] × [0, 1]`. Then the
image of the square has area one. -/
theorem volume_image_Ioc_prod_Icc_eq_one {h : ℝ × ℝ → ℝ × ℝ}
    (hc : ContinuousOn h (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1)) :
    volume (h '' (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) = 1 := by
  have hDS := Ioc_prod_Icc_subset_strip
  have hD : IsAddFundamentalDomain stripDeckGroup (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) :=
    isAddFundamentalDomain_of_existsUnique
      measurableSet_Ioc_prod_Icc.nullMeasurableSet
      (fun _ ↦ exists_add_mem_Ioc_prod_Icc) (fun _ hp _ ↦ eq_zero_of_add_mem_Ioc_prod_Icc hp)
  have hinj : InjOn h (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hbij.injOn.mono hDS
  have hES : h '' (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    (hbij.mapsTo.mono_left hDS).image_subset
  -- The image of the square is again a fundamental domain.
  have hE : IsAddFundamentalDomain stripDeckGroup (h '' (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) := by
    refine isAddFundamentalDomain_of_existsUnique
      (measurableSet_Ioc_prod_Icc.image_of_continuousOn_injOn hc
        hinj).nullMeasurableSet (fun p hp ↦ ?_) ?_
    · obtain ⟨q, hq, rfl⟩ := hbij.surjOn hp
      obtain ⟨n, hn⟩ := exists_add_mem_Ioc_prod_Icc hq
      exact ⟨n, ⟨_, hn, map_add_intCast_of_mem_strip hdeck hq n⟩⟩
    · rintro _ ⟨d, hd, rfl⟩ n ⟨d', hd', he⟩
      rw [← map_add_intCast_of_mem_strip hdeck (hDS hd) n] at he
      have := hbij.injOn (hDS hd') ((add_mk_mem_strip_iff _).2 (hDS hd)) he
      exact eq_zero_of_add_mem_Ioc_prod_Icc hd (this ▸ hd')
  have := hD.measure_eq hE
  rw [Measure.restrict_apply' measurableSet_strip, Measure.restrict_apply' measurableSet_strip,
    inter_eq_left.2 hDS, inter_eq_left.2 hES] at this
  rw [← this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
  simp

/-! ### The total area -/

/-- The Jacobian determinant of a `C¹` map of the plane is continuous. -/
private theorem continuous_det_fderiv {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous fun p ↦ (fderiv ℝ h p).det :=
  (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp (hh.continuous_fderiv one_ne_zero)

/-- **A deck-equivariant bijection of the strip preserves the area of the annulus.** Let `h` map
the strip `ℝ × [0, 1]` bijectively onto itself and commute there with the deck translation
`(x, y) ↦ (x + 1, y)`, with derivative `h' p` within the square `(0, 1] × [0, 1]` at every point
`p` of the square. Then the absolute Jacobian determinant of `h` has integral one over the
square. -/
theorem lintegral_abs_det_Ioc_prod_Icc_eq_one {h : ℝ × ℝ → ℝ × ℝ}
    {h' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ × ℝ}
    (hh' : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      HasFDerivWithinAt h (h' p) (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) p)
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal |(h' p).det| = 1 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_Ioc_prod_Icc
    hh' (hbij.injOn.mono Ioc_prod_Icc_subset_strip)]
  exact volume_image_Ioc_prod_Icc_eq_one (fun p hp ↦ (hh' p hp).continuousWithinAt) hdeck hbij

/-- **The total area of an orientation-preserving self-map of the annulus.** Let `h` be a `C¹` map
of the plane which maps the strip `ℝ × [0, 1]` bijectively onto itself, commutes there with the
deck translation `(x, y) ↦ (x + 1, y)`, and has nonnegative Jacobian determinant on it. Then

`∫₀¹ ∫₀¹ det Dh(x, y) dx dy = 1`,

that is, `h^* (dx ∧ dy)` gives the annulus `(ℝ / ℤ) × [0, 1]` the same area as `dx ∧ dy`. -/
theorem integral_stripRowMean_det_fderiv_eq_one {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ 1 h)
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hbij : BijOn h (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1))
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ (fderiv ℝ h p).det) :
    ∫ y in (0 : ℝ)..1, stripRowMean (fun p ↦ (fderiv ℝ h p).det) y = 1 := by
  have hf := continuous_det_fderiv hh
  have hD := Ioc_prod_Icc_subset_strip
  have hl := lintegral_abs_det_Ioc_prod_Icc_eq_one
    (fun p _ ↦ (hh.differentiable one_ne_zero p).hasFDerivAt.hasFDerivWithinAt) hdeck hbij
  -- The Bochner integral of the Jacobian determinant over the square is one.
  have hsq : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).det = 1 := by
    have e : ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (fderiv ℝ h p).det =
        ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal |(fderiv ℝ h p).det| :=
      setLIntegral_congr_fun measurableSet_Ioc_prod_Icc fun p hp ↦ by
        rw [abs_of_nonneg (hdet p (hD hp))]
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc_prod_Icc).2
        (Filter.Eventually.of_forall fun p hp ↦ hdet p (hD hp)))
      hf.aestronglyMeasurable, e, hl, ENNReal.toReal_one]
  -- Fubini, integrating first in `x`.
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ (fderiv ℝ h q.swap).det) (Icc (0 : ℝ) 1 ×ˢ Ioc 0 1)
      (volume.prod volume) :=
    ((hf.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono le_rfl (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
  have hfub : ∫ p in Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).det =
      ∫ y in (0 : ℝ)..1, stripRowMean (fun p ↦ (fderiv ℝ h p).det) y := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hint,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    simp only [Prod.swap_prod_mk]
    rw [stripRowMean_def, intervalIntegral.integral_of_le zero_le_one]
  rw [← hfub, hsq]

/-! ### The area-preserving correction of a family of self-maps of the strip -/

/-- **Area-preserving correction of an isotopy of the annulus.** Let `h u`, `u ∈ ℝ`, be maps of
the plane, jointly `C^(r+1)` in `u` and the point (`r ≥ 1`), each commuting with the deck
translation `(x, y) ↦ (x + 1, y)`, and for `u ∈ [0, 1]` mapping the strip `ℝ × [0, 1]` bijectively
onto itself with positive Jacobian determinant there. Then there are `C^r` diffeomorphisms `ψ u`
of the plane, jointly `C^r` in `u` and the point together with their inverses, such that every
`h u ∘ ψ u`, `u ∈ [0, 1]`, preserves `dx ∧ dy` on the strip. Each `ψ u` commutes with the deck
translation; for `u ∈ [0, 1]` it maps each of the boundary lines `y = 0` and `y = 1` into itself
and the strip bijectively onto itself; and `ψ u = id` whenever `h u` preserves `dx ∧ dy` on the
whole plane, for example at the endpoints of an isotopy from `id` to an area-preserving map.

The maps `ψ u` are the time-one maps of the Moser flows of the densities `det D(h u)`
(`TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one`); these give the annulus area one by
`TauCeti.integral_stripRowMean_det_fderiv_eq_one`. -/
theorem exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn {r : ℕ∞} (hr : 1 ≤ r)
    {h : ℝ → ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (r + 1) (uncurry h))
    (hdeck : ∀ u p, h u (p + (1, 0)) = h u p + (1, 0))
    (hbij : ∀ u ∈ Icc (0 : ℝ) 1, BijOn (h u) (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1))
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h u) p).det) :
    ∃ ψ : ℝ → (ℝ × ℝ) ≃ₘ^r⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ ψ q.1 q.2) ∧
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ (ψ q.1).symm q.2) ∧
      (∀ u, (∀ p, (fderiv ℝ (h u) p).det = 1) → ⇑(ψ u) = id) ∧
      (∀ u p, ψ u (p + (1, 0)) = ψ u p + (1, 0)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (∀ x, (ψ u (x, 0)).2 = 0) ∧ (∀ x, (ψ u (x, 1)).2 = 1) ∧
        BijOn (ψ u) (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h u ∘ ψ u) p).det = 1 := by
  -- The density defects `g u = det D(h u) - 1`.
  have hfd : ContDiff ℝ r fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (h q.1) q.2 :=
    ContDiff.fderiv (f := fun q : ℝ × (ℝ × ℝ) ↦ h q.1)
      (hh.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
  have hg : ContDiff ℝ r (uncurry fun u p ↦ (fderiv ℝ (h u) p).det - 1) :=
    (ContinuousLinearMap.contDiff_det.comp hfd).sub contDiff_const
  have hhu (u : ℝ) : ContDiff ℝ 1 (h u) :=
    (hh.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_add_self)
  have hper (u x y : ℝ) :
      (fderiv ℝ (h u) (x + 1, y)).det - 1 = (fderiv ℝ (h u) (x, y)).det - 1 := by
    have e := congrArg (fun F : ℝ × ℝ → ℝ × ℝ ↦ fderiv ℝ F (x, y)) (funext (hdeck u))
    simp only [fderiv_comp_add_right, fderiv_add_const, Prod.mk_add_mk, add_zero] at e
    rw [e]
  have harea (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∫ y in (0 : ℝ)..1, stripRowMean (fun p ↦ (fderiv ℝ (h u) p).det - 1) y = 0 := by
    have hf := continuous_det_fderiv (hhu u)
    have e (y : ℝ) : stripRowMean (fun p ↦ (fderiv ℝ (h u) p).det - 1) y =
        stripRowMean (fun p ↦ (fderiv ℝ (h u) p).det) y - 1 := by
      have hc : Continuous fun x : ℝ ↦ (fderiv ℝ (h u) (x, y)).det := hf.comp (by fun_prop)
      rw [stripRowMean_def, stripRowMean_def, intervalIntegral.integral_sub
        (hc.intervalIntegrable _ _) intervalIntegrable_const]
      simp
    simp_rw [e]
    rw [intervalIntegral.integral_sub ((continuous_stripRowMean hf).intervalIntegrable _ _)
      intervalIntegrable_const, integral_stripRowMean_det_fderiv_eq_one (hhu u)
      (fun p _ ↦ hdeck u p) (hbij u hu) fun p hp ↦ (hpos u hu p hp).le]
    simp
  obtain ⟨ψ, hψ, hψsymm, hid, hψdeck, hψu⟩ := exists_det_fderiv_comp_stripMoserFlow_eq_one hr hg
    hper (fun u hu x y hy ↦ by simpa using hpos u hu (x, y) ⟨mem_univ x, hy⟩) harea (h := h)
    (fun u _ p _ ↦ by ring)
  exact ⟨ψ, hψ, hψsymm, fun u hu ↦ hid u fun p ↦ by simp [hu p], hψdeck, hψu⟩

end TauCeti
