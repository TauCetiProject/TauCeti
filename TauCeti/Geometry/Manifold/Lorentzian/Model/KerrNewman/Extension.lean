/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.Region
public import TauCeti.Geometry.Manifold.Lorentzian.Model.KerrNewman.TimeOrientation
public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The Kerr-star extension of the Kerr–Newman–(anti-)de Sitter metric

Let `I` be an open set of radii on which `Δ_r` has no zero. Functions `T` and `P` with

`T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r` on `I`

define the change of coordinates `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))`. It is a diffeomorphism
of the region `{r ∈ I, 0 < θ < π, ρ² ≠ 0}` onto itself, which carries the Boyer–Lindquist metric and
its time orientation to the Kerr-star ones. The Kerr-star metric is defined on the region over any
open set `J ⊇ I`, whether or not `Δ_r` vanishes in `J`. So when `J` is larger than `I` the region
over `J` is an extension of the region over `I`, across the zeros of `Δ_r` in `J`. These regions
avoid the axis `sin θ = 0`.

## Main definitions

* `TauCeti.Manifold.IsKerrStarPrimitive`: `Δ_r` has no zero on `I`, and `T` and `P` have the
  derivatives above.
* `TauCeti.Manifold.kerrStarRegionMap`: the change of coordinates from the region over `I` to the
  region over `J`.
* `TauCeti.Manifold.IsKerrStarPrimitive.diffeomorph`: the diffeomorphism of the region over `I`.

## Main results

* `TauCeti.Manifold.exists_isKerrStarPrimitive`: `T` and `P` exist on every open set without
  zeros of `Δ_r`, and `TauCeti.Manifold.IsKerrStarPrimitive.exists_eqOn_add_const`: on an interval
  they are unique up to constants.
* `TauCeti.Manifold.IsKerrStarPrimitive.isLocalIsometry`: the change of coordinates is a local
  isometry. Its image is the region over `I` (`TauCeti.Manifold.range_kerrStarRegionMap`), whose
  boundary is `{r ∈ ∂I}` (`TauCeti.Manifold.frontier_range_kerrStarRegionMap`).
* `TauCeti.Manifold.IsKerrStarPrimitive.isExtension`: **the Kerr-star metric extends the
  Boyer–Lindquist metric**, and `TauCeti.Manifold.IsKerrStarPrimitive.not_isInextendible`: the
  latter is not inextendible.
* `TauCeti.Manifold.IsKerrStarPrimitive.pullback_kerrStarTimeOrientation`: the time orientations
  agree.

## References

* P. Hintz, *Non-linear stability of the Kerr–Newman–de Sitter family of charged black holes*,
  Ann. PDE **4** (2018), §3.2.
* R. H. Boyer, R. W. Lindquist, *Maximal analytic extension of the Kerr metric*,
  J. Math. Phys. **8** (1967), 265–281.
* B. O'Neill, *The Geometry of Kerr Black Holes*, A K Peters (1995), Ch. 2.
-/

public section

noncomputable section

open Real Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {M a e Λ : ℝ} {T P : ℝ → ℝ}

/-! ### The primitives -/

/-- **Kerr-star primitives** on a set `s` of radii: `Δ_r` has no zero on `s`, and there
`T' = Ξ(r² + a²)/Δ_r` and `P' = Ξa/Δ_r`. These are the functions for which
`(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))` takes Boyer–Lindquist to Kerr-star coordinates. -/
structure IsKerrStarPrimitive (M a e Λ : ℝ) (s : Set ℝ) (T P : ℝ → ℝ) : Prop where
  /-- The function `Δ_r` has no zero. -/
  knadsDeltaR_ne_zero : ∀ r ∈ s, knadsDeltaR M a e Λ r ≠ 0
  /-- The shift of the time coordinate has derivative `Ξ(r² + a²)/Δ_r`. -/
  hasDerivAt_time : ∀ r ∈ s,
    HasDerivAt T (knadsXi a Λ * (r ^ 2 + a ^ 2) / knadsDeltaR M a e Λ r) r
  /-- The shift of the angle has derivative `Ξa/Δ_r`. -/
  hasDerivAt_angle : ∀ r ∈ s, HasDerivAt P (knadsXi a Λ * a / knadsDeltaR M a e Λ r) r

/-- **Kerr-star primitives exist** on every open set of radii on which `Δ_r` has no zero. -/
theorem exists_isKerrStarPrimitive {s : Set ℝ} (hs : IsOpen s)
    (hΔ : ∀ r ∈ s, knadsDeltaR M a e Λ r ≠ 0) : ∃ T P, IsKerrStarPrimitive M a e Λ s T P := by
  have hc : ContinuousOn (knadsDeltaR M a e Λ) s :=
    (contDiff_knadsDeltaR (k := 0) M e Λ).continuous.continuousOn
  have hn : ContinuousOn (fun r ↦ knadsXi a Λ * (r ^ 2 + a ^ 2)) s := by fun_prop
  obtain ⟨T, hT⟩ := (hn.div hc hΔ).exists_hasDerivAt_of_isOpen hs
  obtain ⟨P, hP⟩ := ((continuousOn_const (c := knadsXi a Λ * a)).div hc
    hΔ).exists_hasDerivAt_of_isOpen hs
  exact ⟨T, P, hΔ, hT, hP⟩

/-- A function with a smooth derivative on an open set is smooth there. -/
private theorem contDiffOn_infty_of_hasDerivAt {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ∀ r ∈ s, HasDerivAt f (g r) r) (hg : ContDiffOn ℝ ∞ g s) : ContDiffOn ℝ ∞ f s :=
  (contDiffOn_infty_iff_deriv_of_isOpen hs).mpr
    ⟨fun r hr ↦ (hf r hr).differentiableAt.differentiableWithinAt,
      hg.congr fun r hr ↦ (hf r hr).deriv⟩

/-- Two functions with the same derivative on an open interval differ by a constant there. -/
private theorem exists_eqOn_add_const_of_hasDerivAt {f₁ f₂ g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : ∀ r ∈ s, HasDerivAt f₁ (g r) r)
    (h₂ : ∀ r ∈ s, HasDerivAt f₂ (g r) r) : ∃ c, EqOn f₂ (f₁ · + c) s :=
  hs.exists_eq_add_of_deriv_eq hs'
    (fun r hr ↦ (h₂ r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (h₁ r hr).differentiableAt.differentiableWithinAt)
    fun r hr ↦ (h₂ r hr).deriv.trans (h₁ r hr).deriv.symm

namespace IsKerrStarPrimitive

variable {s : Set ℝ}

/-- Kerr-star primitives restrict to smaller sets of radii. -/
theorem mono {s' : Set ℝ} (h : IsKerrStarPrimitive M a e Λ s T P) (hs : s' ⊆ s) :
    IsKerrStarPrimitive M a e Λ s' T P :=
  ⟨fun r hr ↦ h.knadsDeltaR_ne_zero r (hs hr), fun r hr ↦ h.hasDerivAt_time r (hs hr),
    fun r hr ↦ h.hasDerivAt_angle r (hs hr)⟩

/-- Adding constants to Kerr-star primitives, which translates `v` and `φ_*`, gives Kerr-star
primitives. -/
theorem add_const (h : IsKerrStarPrimitive M a e Λ s T P) (c d : ℝ) :
    IsKerrStarPrimitive M a e Λ s (T · + c) (P · + d) :=
  ⟨h.knadsDeltaR_ne_zero, fun r hr ↦ (h.hasDerivAt_time r hr).add_const c,
    fun r hr ↦ (h.hasDerivAt_angle r hr).add_const d⟩

/-- On an open interval, Kerr-star primitives are unique up to constants. -/
theorem exists_eqOn_add_const {T' P' : ℝ → ℝ} (h : IsKerrStarPrimitive M a e Λ s T P)
    (h' : IsKerrStarPrimitive M a e Λ s T' P') (hs : IsOpen s) (hs' : IsPreconnected s) :
    ∃ c d, EqOn T' (T · + c) s ∧ EqOn P' (P · + d) s := by
  obtain ⟨c, hc⟩ := exists_eqOn_add_const_of_hasDerivAt hs hs' h.hasDerivAt_time h'.hasDerivAt_time
  obtain ⟨d, hd⟩ :=
    exists_eqOn_add_const_of_hasDerivAt hs hs' h.hasDerivAt_angle h'.hasDerivAt_angle
  exact ⟨c, d, hc, hd⟩

/-- The time shift of Kerr-star primitives on an open set is smooth. -/
theorem contDiffOn_time (h : IsKerrStarPrimitive M a e Λ s T P) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ T s :=
  contDiffOn_infty_of_hasDerivAt hs h.hasDerivAt_time <|
    ContDiffOn.div (by fun_prop) (contDiff_knadsDeltaR M e Λ).contDiffOn h.knadsDeltaR_ne_zero

/-- The angle shift of Kerr-star primitives on an open set is smooth. -/
theorem contDiffOn_angle (h : IsKerrStarPrimitive M a e Λ s T P) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ P s :=
  contDiffOn_infty_of_hasDerivAt hs h.hasDerivAt_angle <|
    contDiffOn_const.div (contDiff_knadsDeltaR M e Λ).contDiffOn h.knadsDeltaR_ne_zero

/-- Where Kerr-star primitives exist, the Boyer–Lindquist metric is defined on the region. -/
theorem knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion {I : Opens ℝ}
    (h : IsKerrStarPrimitive M a e Λ I T P) :
    ∀ x ∈ knadsRegion a I, knadsRhoSq a (x 1) (x 2) ≠ 0 ∧ knadsDeltaR M a e Λ (x 1) ≠ 0 ∧
      sin (x 2) ≠ 0 :=
  Manifold.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion h.knadsDeltaR_ne_zero

end IsKerrStarPrimitive

/-! ### The change of coordinates on a region -/

variable {I J : Opens ℝ}

/-- The change of coordinates preserves the region over a set of radii. -/
theorem kerrStarChart_mem_knadsRegion_iff {x : EuclideanSpace ℝ (Fin 4)} :
    kerrStarChart T P x ∈ knadsRegion a I ↔ x ∈ knadsRegion a I := by
  simp only [mem_knadsRegion, kerrStarChart_one, kerrStarChart_two]

/-- The change of coordinates `(t, r, θ, φ) ↦ (t + T(r), r, θ, φ + P(r))` from the region over `I`
to the region over a larger set `J` of radii. -/
def kerrStarRegionMap (a : ℝ) (T P : ℝ → ℝ) (hIJ : I ≤ J) (x : knadsRegion a I) :
    knadsRegion a J :=
  ⟨kerrStarChart T P x, knadsRegion_mono hIJ (kerrStarChart_mem_knadsRegion_iff.mpr x.property)⟩

@[simp]
theorem coe_kerrStarRegionMap (hIJ : I ≤ J) (x : knadsRegion a I) :
    (kerrStarRegionMap a T P hIJ x : EuclideanSpace ℝ (Fin 4)) = kerrStarChart T P x :=
  (rfl)

/-- The image of the change of coordinates is the part of the larger region with radius in `I`. -/
theorem range_kerrStarRegionMap (hIJ : I ≤ J) :
    range (kerrStarRegionMap a T P hIJ) =
      {y : knadsRegion a J | (y : EuclideanSpace ℝ (Fin 4)) 1 ∈ I} := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨⟨kerrStarChart (-T) (-P) y, kerrStarChart_mem_knadsRegion_iff.mpr
    (mem_knadsRegion.mpr ⟨hy, (mem_knadsRegion.mp y.property).2⟩)⟩, Subtype.ext (by simp)⟩⟩
  rintro ⟨x, rfl⟩
  simpa using (mem_knadsRegion.mp x.property).1

/-- The boundary of the region over `I` in the region over `J` consists of the points with radius in
the boundary of `I`. -/
theorem frontier_range_kerrStarRegionMap (hIJ : I ≤ J) :
    frontier (range (kerrStarRegionMap a T P hIJ)) =
      {y : knadsRegion a J | (y : EuclideanSpace ℝ (Fin 4)) 1 ∈ frontier (I : Set ℝ)} := by
  have hopen : IsOpenMap fun y : knadsRegion a J ↦ (y : EuclideanSpace ℝ (Fin 4)) 1 :=
    ((isOpenMap_eval 1).comp (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isOpenMap).comp
      (knadsRegion a J).isOpen.isOpenMap_subtypeVal
  rw [range_kerrStarRegionMap]
  exact (hopen.preimage_frontier_eq_frontier_preimage (by fun_prop) I).symm

/-- The change of coordinates is of class `C^k` when `T` and `P` are of class `C^k` on `I`. -/
theorem contMDiff_kerrStarRegionMap {k : ℕ∞ω} (hT : ContDiffOn ℝ k T I) (hP : ContDiffOn ℝ k P I)
    (hIJ : I ≤ J) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) k
      (kerrStarRegionMap a T P hIJ) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contDiffOn_kerrStarChart hT hP fun _ hx ↦ (mem_knadsRegion.mp hx).1).contMDiff_comp_subtypeVal

namespace IsKerrStarPrimitive

/-- **The change of coordinates to Kerr-star coordinates** as a diffeomorphism of the region over
`I`. -/
def diffeomorph (h : IsKerrStarPrimitive M a e Λ I T P) :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (knadsRegion a I) (knadsRegion a I) ∞ where
  toFun := kerrStarRegionMap a T P le_rfl
  invFun := kerrStarRegionMap a (-T) (-P) le_rfl
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  contMDiff_toFun := contMDiff_kerrStarRegionMap (h.contDiffOn_time I.isOpen)
    (h.contDiffOn_angle I.isOpen) le_rfl
  contMDiff_invFun := contMDiff_kerrStarRegionMap (h.contDiffOn_time I.isOpen).neg
    (h.contDiffOn_angle I.isOpen).neg le_rfl

@[simp]
theorem coe_diffeomorph (h : IsKerrStarPrimitive M a e Λ I T P) :
    ⇑h.diffeomorph = kerrStarRegionMap a T P le_rfl :=
  (rfl)

@[simp]
theorem coe_diffeomorph_symm (h : IsKerrStarPrimitive M a e Λ I T P) :
    ⇑h.diffeomorph.symm = kerrStarRegionMap a (-T) (-P) le_rfl :=
  (rfl)

variable (h : IsKerrStarPrimitive M a e Λ I T P) (hIJ : I ≤ J)
include h

/-- The change of coordinates is a smooth map between the regions. -/
theorem contMDiff_kerrStarRegionMap :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (kerrStarRegionMap a T P hIJ) :=
  Manifold.contMDiff_kerrStarRegionMap (h.contDiffOn_time I.isOpen) (h.contDiffOn_angle I.isOpen)
    hIJ

/-- The change of coordinates is a smooth embedding of the region over `I` in the region over
`J`. -/
theorem isSmoothEmbedding_kerrStarRegionMap :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (kerrStarRegionMap a T P hIJ) :=
  isSmoothEmbedding_comp_diffeomorph h.diffeomorph <|
    (Manifold.IsSmoothEmbedding.of_opens (knadsRegion a I)).codRestrict (knadsRegion a J)
      fun x ↦ knadsRegion_mono hIJ x.property

/-- The differential of the change of coordinates is
`v ↦ v + (Ξ/Δ_r) dr(v) ((r² + a²) ∂_v + a ∂_{φ_*})`. -/
theorem mfderiv_kerrStarRegionMap_apply (x : knadsRegion a I) (v : EuclideanSpace ℝ (Fin 4)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (kerrStarRegionMap a T P hIJ) x v = v + v 1 • (knadsXi a Λ /
        knadsDeltaR M a e Λ ((x : EuclideanSpace ℝ (Fin 4)) 1)) • knadsCarterVector a x := by
  have hx := (mem_knadsRegion.mp x.property).1
  -- The tangent space at a point of the region is the model space by definition.
  exact (mfderiv_apply_of_subtype_val_comp_eq (A := kerrStarChart T P)
    (funext fun y ↦ coe_kerrStarRegionMap hIJ y) v).trans <|
    (DFunLike.congr_fun mfderiv_eq_fderiv v).trans <|
      fderiv_kerrStarChart_apply (h.hasDerivAt_time _ hx) (h.hasDerivAt_angle _ hx) v

variable (hΞ : 0 < knadsXi a Λ) {k l : ℕ∞ω}

/-- **The change of coordinates is isometric**: it pulls the Kerr-star metric back to the
Boyer–Lindquist metric. -/
theorem apply_mfderiv_kerrStarRegionMap (x : knadsRegion a I)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    kerrStarLorentzianMetric (knadsRegion a J) M a e Λ hΞ
        (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l
        (kerrStarRegionMap a T P hIJ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (kerrStarRegionMap a T P hIJ) x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (kerrStarRegionMap a T P hIJ) x w) =
      knadsLorentzianMetric (knadsRegion a I) M a e Λ hΞ
        h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k x v w := by
  have hx := h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion x x.property
  rw [kerrStarLorentzianMetric_apply, knadsLorentzianMetric_apply,
    h.mfderiv_kerrStarRegionMap_apply hIJ x v, h.mfderiv_kerrStarRegionMap_apply hIJ x w,
    coe_kerrStarRegionMap, kerrStarMetric_congr (kerrStarChart_one T P x) (kerrStarChart_two T P x)]
  exact kerrStarMetric_add_smul_knadsCarterVector hΞ.ne' hx.1 hx.2.1 v w

omit h in
/-- The differential of the change of coordinates is invertible. -/
theorem isInvertible_mfderiv_kerrStarRegionMap (h : IsKerrStarPrimitive M a e Λ I T P)
    (x : knadsRegion a I) :
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (kerrStarRegionMap a T P hIJ) x).IsInvertible :=
  (isInvertible_mfderiv_iff_injective rfl).mpr <|
    (h.isSmoothEmbedding_kerrStarRegionMap hIJ).isImmersion.mfderiv_injective (by simp) x

/-- **The change of coordinates is a local isometry** from the Boyer–Lindquist metric to the
Kerr-star metric. -/
theorem isLocalIsometry :
    (knadsLorentzianMetric (knadsRegion a I) M a e Λ hΞ
      h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion).val.IsLocalIsometry
        (kerrStarLorentzianMetric (knadsRegion a J) M a e Λ hΞ
          fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion).val
        (kerrStarRegionMap a T P hIJ) where
  contMDiff := h.contMDiff_kerrStarRegionMap hIJ
  isInvertible_mfderiv := h.isInvertible_mfderiv_kerrStarRegionMap hIJ
  apply_mfderiv := by
    simpa only [LorentzianMetric.val_apply] using h.apply_mfderiv_kerrStarRegionMap hIJ hΞ

/-- **The Kerr-star metric extends the Boyer–Lindquist metric.** Let `T` and `P` be Kerr-star
primitives on `I`, and let `J ⊇ I` contain a further radius `r`, with `r ≠ 0` if `a = 0`. Then the
change of coordinates embeds the region over `I` isometrically in the region over `J`, and its image
is not everything. There is no condition on `Δ_r` in `J`. -/
theorem isExtension {r : ℝ} (hrJ : r ∈ J) (hrI : r ∉ I) (hr : a ≠ 0 ∨ r ≠ 0) :
    (knadsLorentzianMetric (knadsRegion a I) M a e Λ hΞ
      h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k).val.IsExtension
        (kerrStarLorentzianMetric (knadsRegion a J) M a e Λ hΞ
          (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l).val
        (kerrStarRegionMap a T P hIJ) where
  isSmoothEmbedding := h.isSmoothEmbedding_kerrStarRegionMap hIJ
  apply_mfderiv := by
    simpa only [LorentzianMetric.val_apply] using h.apply_mfderiv_kerrStarRegionMap hIJ hΞ
  range_ne_univ hrange := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_knadsRegion hrJ hr
    have hmem := mem_univ (⟨x, hx⟩ : knadsRegion a J)
    rw [← hrange, range_kerrStarRegionMap] at hmem
    exact hrI hmem

include hIJ in
/-- The Boyer–Lindquist metric on the region over `I` is not inextendible, in any class `C^l`, when
`I` lies in an open interval `J` with a further radius. For `a = 0` the interval must not contain
`0`. -/
theorem not_isInextendible (hJ : IsPreconnected (J : Set ℝ)) (h0 : a ≠ 0 ∨ (0 : ℝ) ∉ J) {r : ℝ}
    (hrJ : r ∈ J) (hrI : r ∉ I) :
    ¬ (knadsLorentzianMetric (knadsRegion a I) M a e Λ hΞ
      h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k).val.IsInextendible l := by
  have hr : a ≠ 0 ∨ r ≠ 0 := h0.imp_right fun h0 hr ↦ h0 (hr ▸ hrJ)
  obtain ⟨x, hx, -⟩ := exists_mem_knadsRegion hrJ hr
  have : ConnectedSpace (knadsRegion a J) :=
    isConnected_iff_connectedSpace.mp ⟨⟨x, hx⟩, isPreconnected_knadsRegion hJ h0⟩
  exact (h.isExtension hIJ hΞ hrJ hrI hr).not_isInextendible

/-- **The time orientations agree**: the time orientation of the Kerr-star metric pulls back to the
one of the Boyer–Lindquist metric. -/
theorem pullback_kerrStarTimeOrientation :
    (kerrStarTimeOrientation (knadsRegion a J) M a e Λ hΞ
      (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l).pullback
        ((h.contMDiff_kerrStarRegionMap hIJ).of_le (by simp))
        (h.isInvertible_mfderiv_kerrStarRegionMap hIJ)
        (h.apply_mfderiv_kerrStarRegionMap hIJ hΞ) =
      knadsTimeOrientation (knadsRegion a I) M a e Λ hΞ
        h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k := by
  have key (x : knadsRegion a I) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (kerrStarRegionMap a T P hIJ) x
          (knadsTimeField (knadsRegion a I) M a e Λ hΞ
            h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion k x) =
        kerrStarTimeField (knadsRegion a J) M a e Λ hΞ
          (fun _ ↦ knadsRhoSq_ne_zero_and_sin_ne_zero_of_mem_knadsRegion) l
            (kerrStarRegionMap a T P hIJ x) := by
    have hx := h.knadsRhoSq_knadsDeltaR_sin_ne_zero_of_mem_knadsRegion x x.property
    rw [knadsTimeField_apply, kerrStarTimeField_apply, h.mfderiv_kerrStarRegionMap_apply hIJ x,
      knadsTimeVector_add_smul_knadsCarterVector hΞ.ne' hx.2.1, coe_kerrStarRegionMap,
      kerrStarTimeVector_congr (kerrStarChart_one T P x)]
  rw [kerrStarTimeOrientation_eq_mk, LorentzianMetric.TimeOrientation.pullback_mk,
    knadsTimeOrientation_eq_mk, LorentzianMetric.TimeOrientation.mk_eq_mk_iff]
  intro x
  rw [LorentzianMetric.apply_comm, LorentzianMetric.TimelikeVectorField.apply_pullback, key]
  exact LorentzianMetric.TimelikeVectorField.apply_self_neg _ _

end IsKerrStarPrimitive

end TauCeti.Manifold
