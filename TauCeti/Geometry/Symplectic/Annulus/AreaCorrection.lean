/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Geometry.Symplectic.Annulus.MoserFlow
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Area-preserving correction of an isotopy of the annulus strip

The closed annulus `(ℝ / ℤ) × [0, 1]` is the quotient of the strip `ℝ × [0, 1]` by the deck
translation `T (x, y) = (x + 1, y)`, and `[0, 1) × [0, 1]` is a fundamental domain. This file
shows that a map `h` of the strip onto itself which is bijective there and commutes with `T`
preserves the total area of the annulus: the image `h([0, 1) × [0, 1])` is again a fundamental
domain for the action of the integer translations on the strip, so it has area one
(`TauCeti.volume_image_Ico_prod_Icc_of_bijOn`). With the change of variables formula, the
Jacobian determinant of such a map has integral one over `[0, 1) × [0, 1]`
(`TauCeti.setLIntegral_abs_det_eq_one_of_bijOn`). So if `h` is differentiable and orientation
preserving on the strip, with Jacobian determinant `1 + g`, then

`∫₀¹ ∫₀¹ g(x, y) dx dy = 0`

(`TauCeti.integral_stripRowMean_eq_zero_of_bijOn`). This is the total-area hypothesis of the Moser
flow on the strip (`TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one`). It no longer needs to
be assumed: every jointly `C^(r + 1)` path `h_u`, `u ∈ [0, 1]`, of orientation-preserving
bijections of the strip commuting with `T` becomes area preserving after precomposing each `h_u`
with the time-one map `ψ_u` of the Moser flow of its density
(`TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn`). The maps `ψ_u` are `C^r`
diffeomorphisms of the plane, jointly `C^r` in `u` together with their inverses; they commute with
`T`, preserve both boundary lines and the strip, and are the identity on the strip whenever `h_u`
already preserves `dx ∧ dy` there. In particular the corrected path `h_u ∘ ψ_u` keeps the
endpoints of an isotopy from the identity to an area-preserving map. This is the step that turns a
smooth isotopy of the closed annulus into an area-preserving one without assuming that the
isotopy is Hamiltonian.

## Main results

* `TauCeti.volume_image_Ico_prod_Icc_of_bijOn`: a bijection of the strip which is continuous on
  `[0, 1) × [0, 1]` and commutes with `T` maps `[0, 1) × [0, 1]` to a set of area one.
* `TauCeti.setLIntegral_abs_det_eq_one_of_bijOn`: the absolute value of its Jacobian determinant has
  integral one over `[0, 1) × [0, 1]`.
* `TauCeti.integral_stripRowMean_eq_zero_of_bijOn`: the total-area identity
  `∫₀¹ ∫₀¹ g(x, y) dx dy = 0` for an orientation-preserving such map with Jacobian determinant
  `1 + g`.
* `TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn`: the area-preserving
  correction of a smooth path of such maps.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965),
  286–294.
* Charles Conley and Eduard Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The area of the annulus is invariant -/

section TotalArea

variable {h : ℝ × ℝ → ℝ × ℝ}

/-- A map of the strip commuting with the deck translation commutes with its integer powers. -/
private theorem add_intCast_of_add_one
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) (n : ℤ) : h (p + ((n : ℝ), 0)) = h p + ((n : ℝ), 0) := by
  have hmem (q : ℝ × ℝ) (c : ℝ) : q + (c, 0) ∈ univ ×ˢ Icc (0 : ℝ) 1 ↔
      q ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    simp
  induction n using Int.induction_on with
  | zero => simp only [Int.cast_zero, Prod.mk_zero_zero, add_zero]
  | succ k ih =>
    rw [show p + (((k + 1 : ℤ) : ℝ), (0 : ℝ)) = p + (((k : ℤ) : ℝ), 0) + (1, 0) by
      ext <;> simp [add_assoc], hdeck _ ((hmem p ((k : ℤ) : ℝ)).2 hp), ih]
    ext <;> simp [add_assoc]
  | pred k ih =>
    have hq := hdeck _ ((hmem p ((-k - 1 : ℤ) : ℝ)).2 hp)
    have hk : p + (((-k - 1 : ℤ) : ℝ), (0 : ℝ)) + (1, 0) = p + (((-k : ℤ) : ℝ), 0) := by
      ext
      · simp only [Prod.fst_add]
        push_cast
        ring
      · simp
    rw [hk, ih] at hq
    rw [eq_sub_of_add_eq hq.symm]
    ext <;> simp [sub_eq_add_neg, add_assoc]

/-- A set meeting the orbit of every point under the integer translations `(x, y) ↦ (x + n, y)`
in exactly one point is a fundamental domain for these translations. -/
private theorem isAddFundamentalDomain_of_existsUnique {μ : Measure (ℝ × ℝ)} {t : Set (ℝ × ℝ)}
    (ht : NullMeasurableSet t μ) (h : ∀ p : ℝ × ℝ, ∃! n : ℤ, p + ((n : ℝ), 0) ∈ t) :
    IsAddFundamentalDomain (AddSubgroup.zmultiples ((1 : ℝ), (0 : ℝ))) t μ := by
  have hsmul (n : ℤ) : n • ((1 : ℝ), (0 : ℝ)) = ((n : ℝ), 0) := by simp
  refine .mk' ht fun p ↦ ?_
  obtain ⟨n, hn, huniq⟩ := h p
  refine ⟨⟨n • (1, 0), AddSubgroup.zsmul_mem_zmultiples _ n⟩, ?_, fun g hg ↦ ?_⟩
  · simp only [AddSubgroup.vadd_def, vadd_eq_add, hsmul]
    rwa [add_comm]
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 g.property
    have hg' : (g : ℝ × ℝ) + p ∈ t := hg
    rw [← hm, hsmul, add_comm] at hg'
    exact Subtype.ext (by rw [← hm, huniq m hg'])

/-- Every real number has exactly one integer translate in `[0, 1)`. -/
private theorem existsUnique_add_intCast_mem_Ico (a : ℝ) : ∃! n : ℤ, a + n ∈ Ico (0 : ℝ) 1 := by
  simpa using existsUnique_add_zsmul_mem_Ico zero_lt_one a 0

/-- For a bijection `h` of the strip commuting with the deck translation, the set equal to the
image `h([0, 1) × [0, 1])` on the strip and to `[0, 1) × ℝ` off the strip meets every orbit of the
integer translations of the plane in exactly one point. -/
private theorem existsUnique_add_mem_image_union
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) (p : ℝ × ℝ) :
    ∃! n : ℤ, p + ((n : ℝ), 0) ∈ h '' (Ico 0 1 ×ˢ Icc 0 1) ∪ Ico 0 1 ×ˢ (Icc 0 1)ᶜ := by
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  suffices ∃ a : ℝ, ∀ n : ℤ, p + ((n : ℝ), 0) ∈ h '' (Ico 0 1 ×ˢ Icc 0 1) ∪
      Ico 0 1 ×ˢ (Icc 0 1)ᶜ ↔ a + n ∈ Ico (0 : ℝ) 1 by
    obtain ⟨a, ha⟩ := this
    simpa only [ha] using existsUnique_add_intCast_mem_Ico a
  by_cases hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1
  · -- On the strip, `p = h q`, and `p + (n, 0) = h (q + (n, 0))` lies in the image exactly when
    -- `q + (n, 0)` lies in `[0, 1) × [0, 1]`.
    obtain ⟨q, hq, rfl⟩ := hbij.surjOn hp
    refine ⟨q.1, fun n ↦ ?_⟩
    have hqn : q + ((n : ℝ), 0) ∈ univ ×ˢ Icc (0 : ℝ) 1 := by simpa using hq
    rw [← add_intCast_of_add_one hdeck hq n]
    constructor
    · rintro (⟨d, hd, hdq⟩ | ⟨-, hy⟩)
      · rw [hbij.injOn (hDS hd) hqn hdq] at hd
        simpa using hd.1
      · exact absurd (hbij.mapsTo hqn).2 hy
    · intro hn
      exact Or.inl ⟨_, ⟨hn, by simpa using hq.2⟩, rfl⟩
  · -- Off the strip, the set is `[0, 1) × ℝ`.
    refine ⟨p.1, fun n ↦ ?_⟩
    have hpn : p + ((n : ℝ), 0) ∉ univ ×ˢ Icc (0 : ℝ) 1 := by simpa using hp
    constructor
    · rintro (⟨d, hd, hdp⟩ | ⟨hx, -⟩)
      · exact absurd (hdp ▸ hbij.mapsTo (hDS hd)) hpn
      · exact hx
    · intro hn
      exact Or.inr ⟨hn, by simpa using hp⟩

/-- **A deck-commuting bijection of the strip preserves area.** Let `h` map the strip
`ℝ × [0, 1]` bijectively onto itself, commute there with the deck translation
`(x, y) ↦ (x + 1, y)`, and be continuous on the fundamental domain `[0, 1) × [0, 1]`. Then the
image of `[0, 1) × [0, 1]` under `h` is again a fundamental domain for the integer translations of
the strip, so it has area one. -/
theorem volume_image_Ico_prod_Icc_of_bijOn (hc : ContinuousOn h (Ico 0 1 ×ˢ Icc 0 1))
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) :
    volume (h '' (Ico 0 1 ×ˢ Icc 0 1)) = 1 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  set D : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Icc 0 1
  have hDS : D ⊆ S := prod_mono (subset_univ _) subset_rfl
  -- Both `[0, 1) × ℝ` and the set `t`, equal to `h '' D` on the strip and to `[0, 1) × ℝ` off it,
  -- are fundamental domains for the integer translations of the plane.
  have hs : IsAddFundamentalDomain (AddSubgroup.zmultiples ((1 : ℝ), (0 : ℝ)))
      (Ico (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) volume :=
    isAddFundamentalDomain_of_existsUnique (measurableSet_Ico.prod .univ).nullMeasurableSet
      fun p ↦ by simpa using existsUnique_add_intCast_mem_Ico p.1
  set t : Set (ℝ × ℝ) := h '' D ∪ Ico 0 1 ×ˢ (Icc 0 1)ᶜ
  have htm : MeasurableSet t :=
    ((measurableSet_Ico.prod measurableSet_Icc).image_of_continuousOn_injOn hc
      (hbij.injOn.mono hDS)).union (measurableSet_Ico.prod measurableSet_Icc.compl)
  have ht : IsAddFundamentalDomain (AddSubgroup.zmultiples ((1 : ℝ), (0 : ℝ))) t volume :=
    isAddFundamentalDomain_of_existsUnique htm.nullMeasurableSet
      (existsUnique_add_mem_image_union hbij hdeck)
  -- The strip is invariant under these translations, so it meets both in the same area.
  have hS : ∀ g : AddSubgroup.zmultiples ((1 : ℝ), (0 : ℝ)), (fun p ↦ g +ᵥ p) ⁻¹' S = S := by
    rintro ⟨g, hg⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
    ext p
    simp [S, AddSubgroup.vadd_def]
  have heq := hs.measure_set_eq ht (MeasurableSet.univ.prod measurableSet_Icc) hS
  have hSs : S ∩ Ico 0 1 ×ˢ univ = D := by
    ext p
    simp only [S, D, mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    exact and_comm
  have hSt : S ∩ t = h '' D := by
    rw [inter_union_distrib_left,
      inter_eq_right.2 ((image_mono hDS).trans hbij.mapsTo.image_subset)]
    exact union_eq_left.2 fun p hp ↦ absurd hp.1.2 hp.2.2
  rw [← hSt, ← heq, hSs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico,
    Real.volume_Icc]
  norm_num

/-- **The Jacobian of a deck-commuting bijection of the strip has total integral one.** Let `h`
map the strip `ℝ × [0, 1]` bijectively onto itself and commute there with the deck translation
`(x, y) ↦ (x + 1, y)`. If `h` has derivative `h' p` within `[0, 1) × [0, 1]` at every point of
this fundamental domain, then `∫_{[0, 1) × [0, 1]} |det h'| = 1`. -/
theorem setLIntegral_abs_det_eq_one_of_bijOn {h' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hd : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, HasFDerivWithinAt h (h' p) (Ico 0 1 ×ˢ Icc 0 1) p)
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0)) :
    ∫⁻ p in Ico 0 1 ×ˢ Icc 0 1, ENNReal.ofReal |(h' p).det| = 1 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hDS : Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) subset_rfl
  rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (measurableSet_Ico.prod measurableSet_Icc)
    hd (hbij.injOn.mono hDS)]
  exact volume_image_Ico_prod_Icc_of_bijOn
    (fun p hp ↦ (hd p hp).differentiableWithinAt.continuousWithinAt) hbij hdeck

/-- **Total area.** Let `h` map the strip `ℝ × [0, 1]` bijectively onto itself, commute there with
the deck translation `(x, y) ↦ (x + 1, y)`, and be differentiable at every point of the strip,
with nonnegative Jacobian determinant `det Dh = 1 + g` there for a function `g` continuous on the
strip. Then `∫₀¹ ∫₀¹ g(x, y) dx dy = 0`: the density `1 + g` gives the annulus its standard area.
This is the total-area hypothesis of the Moser flow on the strip
(`TauCeti.exists_stripMoserFlow_family`). -/
theorem integral_stripRowMean_eq_zero_of_bijOn {g : ℝ × ℝ → ℝ}
    (hd : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, DifferentiableAt ℝ h p)
    (hbij : BijOn h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hdeck : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, h (p + (1, 0)) = h p + (1, 0))
    (hg : ContinuousOn g (univ ×ˢ Icc 0 1))
    (hdet : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ h p).det = 1 + g p)
    (hpos : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 ≤ 1 + g p) :
    ∫ y in (0 : ℝ)..1, stripRowMean g y = 0 := by
  set D : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Icc 0 1 with hD
  have hDS : D ⊆ univ ×ˢ Icc 0 1 := prod_mono (subset_univ _) subset_rfl
  have hDm : MeasurableSet D := measurableSet_Ico.prod measurableSet_Icc
  have hvol : volume D = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
    norm_num
  -- `g` is integrable on the compact square `[0, 1] × [0, 1]`, hence on `D`.
  have hK : IntegrableOn g (Icc 0 1 ×ˢ Icc 0 1) :=
    (hg.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hgD : IntegrableOn g D := hK.mono_set (prod_mono Ico_subset_Icc_self subset_rfl)
  -- The Jacobian `1 + g` has integral one over `D`, so `g` has integral zero there.
  have hlin := setLIntegral_abs_det_eq_one_of_bijOn
    (fun p hp ↦ (hd p (hDS hp)).hasFDerivAt.hasFDerivWithinAt) hbij hdeck
  have h1g : IntegrableOn (fun p ↦ 1 + g p) D := (integrableOn_const (by simp [hvol])).add hgD
  rw [setLIntegral_congr_fun hDm fun p hp ↦ by
      rw [hdet p (hDS hp), abs_of_nonneg (hpos p (hDS hp))],
    ← ofReal_integral_eq_lintegral_ofReal h1g
      ((ae_restrict_iff' hDm).2 (.of_forall fun p hp ↦ hpos p (hDS hp))),
    ENNReal.ofReal_eq_one, integral_add (integrableOn_const (by simp [hvol])) hgD] at hlin
  have hD0 : ∫ p in D, g p = 0 := by
    simpa [measureReal_def, hvol] using hlin
  -- Fubini on `D`, which agrees with `(0, 1] × (0, 1]` up to a null set.
  set ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ : volume.restrict D = ν.prod ν := by
    rw [hD, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hint : Integrable g (ν.prod ν) := by
    rw [← hμ]
    exact hgD
  have hfub : ∫ p in D, g p = ∫ y in (0 : ℝ)..1, stripRowMean g y := by
    rw [hμ, integral_prod_symm g hint, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    rw [stripRowMean_def, intervalIntegral.integral_of_le zero_le_one]
  rw [← hfub, hD0]

end TotalArea

/-! ### Area-preserving correction of a path of maps of the strip -/

/-- **Area-preserving correction of an isotopy of the strip.** Let `h u`, `u ∈ ℝ`, be maps of the
plane, jointly `C^(r + 1)` in `u` and the point (`r ≥ 1`), commuting with the deck translation
`(x, y) ↦ (x + 1, y)`, and for `u ∈ [0, 1]` mapping the strip `ℝ × [0, 1]` bijectively onto itself
with positive Jacobian determinant there. Then there are `C^r` diffeomorphisms `ψ u` of the plane,
jointly `C^r` in `u` and the point together with their inverses, such that every `h u ∘ ψ u`,
`u ∈ [0, 1]`, preserves `dx ∧ dy` on the strip. Each `ψ u` commutes with the deck translation;
for `u ∈ [0, 1]` it maps each of the boundary lines `y = 0` and `y = 1` into itself and the strip
bijectively onto itself, and it is the identity on the strip whenever `h u` already preserves
`dx ∧ dy` on the strip. The maps `ψ u` are the time-one maps of the Moser flows of the densities
`det D(h u)` (`TauCeti.exists_det_fderiv_comp_stripMoserFlow_eq_one`), whose total-area hypothesis
holds by `TauCeti.integral_stripRowMean_eq_zero_of_bijOn`. -/
theorem exists_det_fderiv_comp_stripMoserFlow_eq_one_of_bijOn {r : ℕ∞} (hr : 1 ≤ r)
    {h : ℝ → ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (r + 1) (uncurry h))
    (hdeck : ∀ u p, h u (p + (1, 0)) = h u p + (1, 0))
    (hbij : ∀ u ∈ Icc (0 : ℝ) 1, BijOn (h u) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (h u) p).det) :
    ∃ ψ : ℝ → (ℝ × ℝ) ≃ₘ^r⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ ψ q.1 q.2) ∧
      ContDiff ℝ r (fun q : ℝ × (ℝ × ℝ) ↦ (ψ q.1).symm q.2) ∧
      (∀ u p, ψ u (p + (1, 0)) = ψ u p + (1, 0)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (∀ x, (ψ u (x, 0)).2 = 0) ∧ (∀ x, (ψ u (x, 1)).2 = 1) ∧
        BijOn (ψ u) (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc (0 : ℝ) 1) ∧
        ((∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h u) p).det = 1) →
          EqOn (ψ u) id (univ ×ˢ Icc 0 1)) ∧
        ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (fderiv ℝ (h u ∘ ψ u) p).det = 1 := by
  -- The density defects `g u = det D(h u) - 1`, jointly `C^r`.
  set g : ℝ → ℝ × ℝ → ℝ := fun u p ↦ (fderiv ℝ (h u) p).det - 1 with hgdef
  have hfd : ContDiff ℝ r fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (h q.1) q.2 :=
    ContDiff.fderiv (f := fun q : ℝ × (ℝ × ℝ) ↦ h q.1)
      (hh.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl
  have hg : ContDiff ℝ r (uncurry g) :=
    (ContinuousLinearMap.contDiff_det.comp hfd).sub contDiff_const
  have hhu (u : ℝ) : Differentiable ℝ (h u) :=
    ((hh.comp (contDiff_const.prodMk contDiff_id)).of_le le_add_self).differentiable one_ne_zero
  -- The deck translation preserves the derivative, so the defects are periodic.
  have hper (u x y : ℝ) : g u (x + 1, y) = g u (x, y) := by
    have hfun : (fun p ↦ h u (p + (1, 0))) = fun p ↦ h u p + (1, 0) := funext (hdeck u)
    have hfd' : fderiv ℝ (h u) ((x, y) + (1, 0)) = fderiv ℝ (h u) (x, y) := by
      rw [← fderiv_comp_add_right, hfun, fderiv_add_const]
    simp only [hgdef, ← hfd', Prod.mk_add_mk, add_zero]
  have hdet (u : ℝ) (p : ℝ × ℝ) : (fderiv ℝ (h u) p).det = 1 + g u p := by
    simp [hgdef]
  obtain ⟨ψ, hψ, hψsymm, -, hdeckψ, hfam⟩ := exists_det_fderiv_comp_stripMoserFlow_eq_one hr hg
    hper (fun u hu x y hy ↦ hdet u (x, y) ▸ hpos u hu (x, y) ⟨mem_univ x, hy⟩)
    (fun u hu ↦ integral_stripRowMean_eq_zero_of_bijOn (fun p _ ↦ hhu u p) (hbij u hu)
      (fun p _ ↦ hdeck u p)
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun p _ ↦ hdet u p) fun p hp ↦ (hdet u p ▸ hpos u hu p hp).le)
    (fun u _ p _ ↦ hdet u p)
  refine ⟨ψ, hψ, hψsymm, hdeckψ, fun u hu ↦ ?_⟩
  obtain ⟨hbot, htop, hbijψ, hid, hdetψ⟩ := hfam u hu
  exact ⟨hbot, htop, hbijψ, fun h₁ ↦ hid fun p hp ↦ by simp [hgdef, h₁ p hp], hdetψ⟩

end TauCeti
