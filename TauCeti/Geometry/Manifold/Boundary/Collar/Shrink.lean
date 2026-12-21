/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Shrinking a smooth collar

A smooth collar `c : ∂M × [0, 1) → M` can be made thinner: for `0 < ε ≤ 1`, restricting `c` to
`∂M × [0, ε)` and precomposing with `(x, t) ↦ (x, ε t)` gives again a smooth collar, whose image
is the part of the image of `c` of depth less than `ε`. When the boundary is compact, gluing
constructions shrink collars this way to fit them inside a prescribed neighbourhood of the
boundary.

The depth rescaling is the restriction of the scaling diffeomorphism
`TauCeti.EuclideanHalfSpace.smulDiffeomorph` of the half-space model, and the shrunk collar is
the reparametrization `TauCeti.SmoothCollar.reparam` along it.

Shrinking does not change a collar up to diffeotopy relative to the boundary: when the boundary
is compact, there is a diffeotopy of `M` fixing the boundary, supported in the part of the collar
of depth at most `3 / 4`, whose final diffeomorphism carries `c` to its shrinking on the part of
depth less than `1 / 2`. In the collar coordinates `∂M × [0, 1)` the motion only changes the
depth: at time `τ` it replaces the depth `t` by `(1 - w) t + w ψ(t)`, where
`w = (1 - ε) σ(τ)` for the smooth transition `σ`, and `ψ` is a smooth monotone ramp vanishing up
to depth `1 / 2` and equal to the identity from depth `3 / 4` on. Each slice is an increasing
bijection of `ℝ` with derivative at least `ε`, so its inverse is jointly smooth in time and depth
by the parametric inverse function theorem. This is the step of the uniqueness of collars that
allows replacing a collar by a thinner one.

## Main definitions

* `TauCeti.EuclideanHalfSpace.normalIioOpensScale`: multiplication by `ε ∈ (0, 1]`, as a self-map
  of the depth parameter `[0, 1)`.
* `TauCeti.SmoothCollar.shrink`: the collar `(x, t) ↦ c (x, ε t)`.

## Main results

* `TauCeti.EuclideanHalfSpace.isLocalDiffeomorph_normalIioOpensScale`: the depth rescaling is a
  local diffeomorphism.
* `TauCeti.EuclideanHalfSpace.range_normalIioOpensScale`: its image is `[0, ε)`.
* `TauCeti.SmoothCollar.range_shrink`: the image of the shrunk collar is the image of `∂M × [0, ε)`.
* `TauCeti.SmoothCollar.shrink_one`: shrinking by `1` does nothing.
* `TauCeti.SmoothCollar.shrink_shrink`: shrinking by `ε` and then by `δ` is shrinking by `ε δ`.
* `TauCeti.EuclideanHalfSpace.exists_diffeotopy_final_apply_eq_normalIioOpensScale`: a diffeotopy
  of `B × [0, 1)` along the depth segments whose final map multiplies the depth by `ε` up to
  depth `1 / 2`, fixing the zero slice and the depths from `3 / 4` on.
* `TauCeti.SmoothCollar.exists_diffeotopy_final_apply_eq_shrink`: a collar and its shrinking are
  diffeotopic relative to the boundary.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 4, §6.
-/

public section

noncomputable section

open Function Set Topology

open scoped Manifold ContDiff

namespace TauCeti

namespace EuclideanHalfSpace

variable {m : ℕ} [NeZero m] {k : WithTop ℕ∞} {ε : ℝ}

private theorem smul_mem_normalIio (hε : 0 < ε) (hε1 : ε ≤ 1) (t : normalIioOpens 1) :
    smulDiffeomorph 1 ⊤ hε (t : EuclideanHalfSpace 1) ∈ normalIioOpens 1 := by
  rw [mem_normalIioOpens, coe_smulDiffeomorph_apply, PiLp.smul_apply, smul_eq_mul]
  exact (mul_le_of_le_one_left t.val.property hε1).trans_lt (mem_normalIioOpens.1 t.property)

/-- **Rescaling the depth of a collar.** For `0 < ε ≤ 1`, multiplication by `ε` maps the depth
parameter `[0, 1)` into itself. -/
def normalIioOpensScale (hε : 0 < ε) (hε1 : ε ≤ 1) : normalIioOpens 1 → normalIioOpens 1 :=
  fun t ↦
    ⟨smulDiffeomorph 1 ⊤ hε (t : EuclideanHalfSpace 1), smul_mem_normalIio hε hε1 t⟩

variable (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- The depth rescaling multiplies the depth by `ε`. -/
@[simp]
theorem coe_normalIioOpensScale_apply (t : normalIioOpens 1) :
    ((normalIioOpensScale hε hε1 t : EuclideanHalfSpace 1).val : EuclideanSpace ℝ (Fin 1)) =
      ε • (t : EuclideanHalfSpace 1).val :=
  coe_smulDiffeomorph_apply (k := ⊤) hε _

/-- The depth rescaling multiplies the normal coordinate by `ε`. -/
theorem normalCoord_normalIioOpensScale (t : normalIioOpens 1) :
    (normalIioOpensScale hε hε1 t : EuclideanHalfSpace 1).val 0 =
      ε * (t : EuclideanHalfSpace 1).val 0 := by
  rw [coe_normalIioOpensScale_apply, PiLp.smul_apply, smul_eq_mul]

variable (k) in
/-- Read in the ambient half-space, the depth rescaling is the `C^k` scaling diffeomorphism, for
every `k`. -/
theorem val_comp_normalIioOpensScale :
    Subtype.val ∘ normalIioOpensScale hε hε1 = smulDiffeomorph 1 k hε ∘ Subtype.val :=
  funext fun t ↦ Subtype.ext
    ((coe_normalIioOpensScale_apply hε hε1 t).trans (coe_smulDiffeomorph_apply hε _).symm)

/-- The depth rescaling is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_normalIioOpensScale :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) k (normalIioOpensScale hε hε1) := fun t ↦ by
  have hval : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) k
      (Subtype.val ∘ normalIioOpensScale hε hε1) t := by
    rw [val_comp_normalIioOpensScale k]
    exact (isLocalDiffeomorph_subtype_val t).comp _ _
      ((smulDiffeomorph 1 k hε).isLocalDiffeomorph _)
  exact hval.of_comp_left (isLocalDiffeomorph_subtype_val _)
    (((smulDiffeomorph 1 ⊤ hε).continuous.comp continuous_subtypeVal).subtype_mk
      (smul_mem_normalIio hε hε1)).continuousAt

/-- The depth rescaling is injective. -/
theorem normalIioOpensScale_injective : Injective (normalIioOpensScale hε hε1) := fun _ _ h ↦
  Subtype.ext ((smulDiffeomorph 1 ⊤ hε).injective (congrArg Subtype.val h))

/-- The depth rescaling fixes depth zero. -/
@[simp]
theorem normalIioOpensScale_zero :
    normalIioOpensScale hε hε1 (normalIioOpensZero one_pos) = normalIioOpensZero one_pos := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_normalIioOpensScale_apply, coe_normalIioOpensZero]
  ext i
  fin_cases i
  simp [val_zero_apply]

/-- The image of the depth rescaling is the segment `[0, ε)`. -/
theorem range_normalIioOpensScale :
    range (normalIioOpensScale hε hε1) =
      {t : normalIioOpens 1 | (t : EuclideanHalfSpace 1).val 0 < ε} := by
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    rw [mem_ofPred_eq, coe_normalIioOpensScale_apply, PiLp.smul_apply, smul_eq_mul]
    exact mul_lt_of_lt_one_right hε (mem_normalIioOpens.1 s.property)
  · let s := (smulDiffeomorph 1 ⊤ hε).symm t
    have hs : s ∈ normalIioOpens 1 := by
      rw [mem_normalIioOpens, coe_smulDiffeomorph_symm_apply, PiLp.smul_apply, smul_eq_mul,
        inv_mul_lt_one₀ hε]
      exact ht
    refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
    exact (smulDiffeomorph 1 ⊤ hε).apply_symm_apply t

/-- Rescaling the depth by `1` is the identity. -/
@[simp]
theorem normalIioOpensScale_one : normalIioOpensScale one_pos le_rfl = id :=
  funext fun t ↦
    Subtype.ext (Subtype.ext ((coe_normalIioOpensScale_apply _ _ t).trans (one_smul ℝ _)))

variable {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)

/-- Rescaling the depth by `δ` and then by `ε` is rescaling it by `ε δ`. -/
theorem normalIioOpensScale_comp :
    normalIioOpensScale hε hε1 ∘ normalIioOpensScale hδ hδ1 =
      normalIioOpensScale (mul_pos hε hδ) ((mul_le_of_le_one_left hδ.le hε1).trans hδ1) :=
  funext fun t ↦ Subtype.ext (Subtype.ext (by simp only [comp_apply, coe_normalIioOpensScale_apply,
    smul_smul]))

end EuclideanHalfSpace

open _root_.TauCeti.EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (c : SmoothCollar n k M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **Shrinking a smooth collar.** For `0 < ε ≤ 1`, the restriction of a smooth collar `c` to
`∂M × [0, ε)`, precomposed with `(x, t) ↦ (x, ε t)`, is a smooth collar. -/
def shrink : SmoothCollar n k M :=
  c.reparam (normalIioOpensScale hε hε1) (isLocalDiffeomorph_normalIioOpensScale hε hε1)
    (normalIioOpensScale_injective hε hε1) (normalIioOpensScale_zero hε hε1)

/-- The shrunk collar evaluates the collar at `ε` times the depth. -/
@[simp]
theorem shrink_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    c.shrink hε hε1 p = c (p.1, normalIioOpensScale hε hε1 p.2) :=
  c.reparam_apply _ _ _ p

/-- The image of the shrunk collar is the image of `∂M × [0, ε)` under the collar. -/
theorem range_shrink :
    range (c.shrink hε hε1) = c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 < ε} := by
  rw [shrink, range_reparam, range_normalIioOpensScale, univ_prod, preimage_ofPred_eq]

/-- The image of the shrunk collar is contained in the image of the collar. -/
theorem opensRange_shrink_le : (c.shrink hε hε1).opensRange ≤ c.opensRange :=
  c.opensRange_reparam_le _ _ _

/-- Shrinking a collar by `1` gives the same collar. -/
@[simp]
theorem shrink_one : c.shrink one_pos le_rfl = c :=
  ext fun p ↦ by simp

/-- Shrinking a collar by `ε` and then by `δ` is shrinking it by `ε δ`. -/
@[simp]
theorem shrink_shrink {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (c.shrink hε hε1).shrink hδ hδ1 =
      c.shrink (mul_pos hε hδ) ((mul_le_of_le_one_left hδ.le hε1).trans hδ1) :=
  ext fun p ↦ by
    simp only [shrink_apply]
    rw [← normalIioOpensScale_comp hε hε1 hδ hδ1, comp_apply]

end SmoothCollar

/-! ### Shrinking is realized by a diffeotopy -/

namespace EuclideanHalfSpace

section ShrinkFamily

variable {ε : ℝ}

/-- The ramp `t ↦ t σ(4 t - 2)`, for the smooth transition `σ`: zero up to `1 / 2`, the identity
from `3 / 4` on, and monotone. -/
private def shrinkRamp (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t - 2)

private theorem contDiff_shrinkRamp : ContDiff ℝ ∞ shrinkRamp := by
  unfold shrinkRamp
  fun_prop (disch := exact Real.smoothTransition.contDiff)

private theorem shrinkRamp_of_le {t : ℝ} (ht : t ≤ 1 / 2) : shrinkRamp t = 0 := by
  rw [shrinkRamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem shrinkRamp_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : shrinkRamp t = t := by
  rw [shrinkRamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem monotone_shrinkRamp : Monotone shrinkRamp := by
  intro a b hab
  rcases le_or_gt a (1 / 2) with ha | ha
  · rw [shrinkRamp_of_le ha]
    rcases le_or_gt b (1 / 2) with hb | hb
    · rw [shrinkRamp_of_le hb]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · exact mul_le_mul hab (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

/-- The depth profile of the shrinking motion at time `s`: with the weight
`w = (1 - ε) σ(s) ∈ [0, 1 - ε]`, it is `t ↦ (1 - w) t + w · shrinkRamp t`. It is the identity for
`s ≤ 0` and from depth `3 / 4` on, and multiplication by `ε` up to depth `1 / 2` for `s ≥ 1`. -/
private def shrinkFamily (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  (1 - (1 - ε) * Real.smoothTransition q.1) * q.2 +
    (1 - ε) * Real.smoothTransition q.1 * shrinkRamp q.2

private theorem contDiff_shrinkFamily : ContDiff ℝ ∞ (shrinkFamily ε) := by
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub (contDiff_const.mul hσ)).mul contDiff_snd).add
    ((contDiff_const.mul hσ).mul (contDiff_shrinkRamp.comp contDiff_snd))

private theorem shrinkFamily_of_ge (s : ℝ) {t : ℝ} (ht : 3 / 4 ≤ t) :
    shrinkFamily ε (s, t) = t := by
  rw [shrinkFamily, shrinkRamp_of_ge ht]
  ring

private theorem shrinkFamily_of_le (s : ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkFamily ε (s, t) = (1 - (1 - ε) * Real.smoothTransition s) * t := by
  rw [shrinkFamily, shrinkRamp_of_le ht, mul_zero, add_zero]

private theorem shrinkFamily_zero_right (s : ℝ) : shrinkFamily ε (s, 0) = 0 := by
  rw [shrinkFamily_of_le s (by norm_num), mul_zero]

private theorem shrinkFamily_of_nonpos {s : ℝ} (hs : s ≤ 0) (t : ℝ) :
    shrinkFamily ε (s, t) = t := by
  rw [shrinkFamily, Real.smoothTransition.zero_of_nonpos hs]
  ring

private theorem shrinkFamily_of_one_le {s : ℝ} (hs : 1 ≤ s) {t : ℝ} (ht : t ≤ 1 / 2) :
    shrinkFamily ε (s, t) = ε * t := by
  rw [shrinkFamily_of_le s ht, Real.smoothTransition.one_of_one_le hs]
  ring

variable (hε : 0 < ε) (hε1 : ε ≤ 1)
include hε hε1

/-- Each slice of the shrinking profile has positive derivative. -/
private theorem deriv_shrinkFamily_pos (s t : ℝ) :
    0 < deriv (fun t ↦ shrinkFamily ε (s, t)) t := by
  set w := (1 - ε) * Real.smoothTransition s
  have hw0 : 0 ≤ w := mul_nonneg (by linarith) (Real.smoothTransition.nonneg s)
  have hw1 : w ≤ 1 - ε :=
    mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one s)
  have hd : HasDerivAt (fun t ↦ shrinkFamily ε (s, t)) ((1 - w) * 1 + w * deriv shrinkRamp t) t :=
    ((hasDerivAt_id t).const_mul (1 - w)).add
      ((contDiff_shrinkRamp.differentiable (by simp) t).hasDerivAt.const_mul w)
  rw [hd.deriv]
  nlinarith [monotone_shrinkRamp.deriv_nonneg (x := t)]

private theorem strictMono_shrinkFamily (s : ℝ) : StrictMono fun t ↦ shrinkFamily ε (s, t) :=
  strictMono_of_deriv_pos (deriv_shrinkFamily_pos hε hε1 s)

private theorem surjective_shrinkFamily (s : ℝ) : Surjective fun t ↦ shrinkFamily ε (s, t) := by
  have hpos : 0 < 1 - (1 - ε) * Real.smoothTransition s := by
    nlinarith [Real.smoothTransition.le_one s, Real.smoothTransition.nonneg s]
  refine Continuous.surjective
    (contDiff_shrinkFamily.continuous.comp (continuous_const.prodMk continuous_id)) ?_ ?_
  · exact Filter.tendsto_id.congr' ((Filter.eventually_ge_atTop (3 / 4)).mono
      fun t ht ↦ (shrinkFamily_of_ge s ht).symm)
  · exact (Filter.tendsto_id.const_mul_atBot hpos).congr'
      ((Filter.eventually_le_atBot (1 / 2)).mono fun t ht ↦ (shrinkFamily_of_le s ht).symm)

/-- Each slice of the shrinking profile maps `[0, 1)` into itself. -/
private theorem shrinkFamily_mem {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ shrinkFamily ε (s, t) ∧ shrinkFamily ε (s, t) < 1 := by
  have hm := strictMono_shrinkFamily hε hε1 s
  refine ⟨(shrinkFamily_zero_right (ε := ε) s).symm.trans_le (hm.monotone ht0), ?_⟩
  rcases le_or_gt (3 / 4) t with h | h
  · rw [shrinkFamily_of_ge s h]
    exact ht1
  · refine (hm h).trans_le ?_
    simp only [shrinkFamily_of_ge s le_rfl]
    norm_num

omit hε hε1 in
/-- The inverses of the slices of the shrinking profile. -/
private def shrinkFamilyInv (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  invFun (fun t ↦ shrinkFamily ε (q.1, t)) q.2

private theorem shrinkFamily_shrinkFamilyInv (s y : ℝ) :
    shrinkFamily ε (s, shrinkFamilyInv ε (s, y)) = y :=
  rightInverse_invFun (surjective_shrinkFamily hε hε1 s) y

private theorem shrinkFamilyInv_shrinkFamily (s t : ℝ) :
    shrinkFamilyInv ε (s, shrinkFamily ε (s, t)) = t :=
  leftInverse_invFun (strictMono_shrinkFamily hε hε1 s).injective t

/-- The inverses of the slices are jointly smooth. -/
private theorem contDiff_shrinkFamilyInv : ContDiff ℝ ∞ (shrinkFamilyInv ε) := by
  have h := (contDiff_shrinkFamily (ε := ε)).contDiffOn
    (s := univ ×ˢ univ) |>.parametric_invFun_of_injective_fderiv isOpen_univ
      (by simp) (fun s _ ↦ ⟨(strictMono_shrinkFamily hε hε1 s).injective,
        surjective_shrinkFamily hε hε1 s⟩)
      (fun s _ t u v huv ↦ by
        have hpos := deriv_shrinkFamily_pos hε hε1 s t
        have hd := (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
        rw [hd.hasFDerivAt.fderiv] at huv
        simpa [hpos.ne'] using huv) rfl
  rwa [univ_prod_univ, contDiffOn_univ] at h

/-- The inverse slices map `[0, 1)` into itself. -/
private theorem shrinkFamilyInv_mem {s y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 ≤ shrinkFamilyInv ε (s, y) ∧ shrinkFamilyInv ε (s, y) < 1 := by
  have hm := strictMono_shrinkFamily hε hε1 s
  have hy := shrinkFamily_shrinkFamilyInv hε hε1 s y
  constructor
  · by_contra h
    have := hm (not_le.1 h)
    simp only [hy, shrinkFamily_zero_right] at this
    linarith
  · by_contra h
    have := hm.monotone (not_lt.1 h)
    simp only [hy, shrinkFamily_of_ge s (show (3 / 4 : ℝ) ≤ 1 by norm_num)] at this
    linarith

end ShrinkFamily

section ShrinkDiffeotopy

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {k : WithTop ℕ∞}

/-- The level-preserving map `(τ, x, t) ↦ (τ, x, f (τ, t))` of `[0, 1] × (B × [0, 1)`), for a
real family `f` whose slices map `[0, 1)` into itself. -/
private def depthMotion (f : ℝ × ℝ → ℝ)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (p : unitInterval × (B × normalIioOpens 1)) : unitInterval × (B × normalIioOpens 1) :=
  (p.1, p.2.1, ⟨normalRay (f (p.1, (p.2.2 : EuclideanHalfSpace 1).val 0)), by
    have h := hf p.1 _ (p.2.2 : EuclideanHalfSpace 1).property (mem_normalIioOpens.1 p.2.2.property)
    rw [mem_normalIioOpens, normalRay_coe_apply_of_nonneg h.1]
    exact h.2⟩)

omit [TopologicalSpace B] in
private theorem depthMotion_fst (f : ℝ × ℝ → ℝ)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (p : unitInterval × (B × normalIioOpens 1)) : (depthMotion f hf p).1 = p.1 :=
  (rfl)

omit [TopologicalSpace B] in
private theorem depthMotion_snd_fst (f : ℝ × ℝ → ℝ)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (p : unitInterval × (B × normalIioOpens 1)) : (depthMotion f hf p).2.1 = p.2.1 :=
  (rfl)

omit [TopologicalSpace B] in
private theorem val_depthMotion_snd_snd (f : ℝ × ℝ → ℝ)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (p : unitInterval × (B × normalIioOpens 1)) :
    ((depthMotion f hf p).2.2 : EuclideanHalfSpace 1) =
      normalRay (f (p.1, (p.2.2 : EuclideanHalfSpace 1).val 0)) :=
  (rfl)

omit [TopologicalSpace B] in
private theorem coe_depthMotion_snd_snd (f : ℝ × ℝ → ℝ)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (p : unitInterval × (B × normalIioOpens 1)) :
    ((depthMotion f hf p).2.2 : EuclideanHalfSpace 1).val 0 =
      f (p.1, (p.2.2 : EuclideanHalfSpace 1).val 0) := by
  rw [val_depthMotion_snd_snd]
  exact normalRay_coe_apply_of_nonneg
    (hf _ _ (p.2.2 : EuclideanHalfSpace 1).property (mem_normalIioOpens.1 p.2.2.property)).1

private theorem contMDiff_depthMotion {f : ℝ × ℝ → ℝ} (hfd : ContDiff ℝ ∞ f)
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1) :
    ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) ∞
      (depthMotion (B := B) f hf) := by
  have htime : ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) 𝓘(ℝ) ∞
      fun p : unitInterval × (B × normalIioOpens 1) ↦ (p.1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hdepth : ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) 𝓘(ℝ) ∞
      fun p : unitInterval × (B × normalIioOpens 1) ↦ (p.2.2 : EuclideanHalfSpace 1).val 0 :=
    ((EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff).comp
      (contMDiff_subtypeVal.comp contMDiff_snd.snd)
  have hray : ContMDiff ((𝓡∂ 1).prod (I.prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      fun p : unitInterval × (B × normalIioOpens 1) ↦
        normalRay (f (p.1, (p.2.2 : EuclideanHalfSpace 1).val 0)) :=
    (hfd.contMDiff.comp (htime.prodMk_space hdepth)).normalRay fun p ↦
      (hf _ _ (p.2.2 : EuclideanHalfSpace 1).property (mem_normalIioOpens.1 p.2.2.property)).1
  exact contMDiff_fst.prodMk (contMDiff_snd.fst.prodMk
    ((ContMDiff.subtypeVal_comp_iff (normalIioOpens 1) _).1 hray))

omit [TopologicalSpace B] in
private theorem depthMotion_depthMotion {f g : ℝ × ℝ → ℝ}
    (hf : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ f (s, t) ∧ f (s, t) < 1)
    (hg : ∀ s t : ℝ, 0 ≤ t → t < 1 → 0 ≤ g (s, t) ∧ g (s, t) < 1)
    (hfg : ∀ s t, f (s, g (s, t)) = t) (p : unitInterval × (B × normalIioOpens 1)) :
    depthMotion f hf (depthMotion g hg p) = p := by
  refine Prod.ext (rfl) (Prod.ext (rfl) (Subtype.ext ?_))
  rw [val_depthMotion_snd_snd, coe_depthMotion_snd_snd, depthMotion_fst, hfg,
    normalRay_normalCoord]

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **Shrinking the depth by a diffeotopy.** For `0 < ε ≤ 1` there is a diffeotopy of
`B × [0, 1)` which moves each point along its depth segment, fixes the zero slice and every point
of depth at least `3 / 4`, and whose final map multiplies the depth by `ε` up to depth `1 / 2`. -/
theorem exists_diffeotopy_final_apply_eq_normalIioOpensScale (hk : k ≤ ∞) :
    ∃ Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1),
      (∀ t p, (Λ (t, p)).1 = p.1) ∧
      (∀ t x, Λ (t, (x, normalIioOpensZero one_pos)) = (x, normalIioOpensZero one_pos)) ∧
      (∀ t p, 3 / 4 ≤ (p.2 : EuclideanHalfSpace 1).val 0 → Λ (t, p) = p) ∧
      ∀ p, (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 →
        Λ.final p = (p.1, normalIioOpensScale hε hε1 p.2) := by
  have hL := fun s t (ht0 : (0 : ℝ) ≤ t) (ht1 : t < 1) ↦ shrinkFamily_mem (s := s) hε hε1 ht0 ht1
  have hL' := fun s y (hy0 : (0 : ℝ) ≤ y) (hy1 : y < 1) ↦
    shrinkFamilyInv_mem (s := s) hε hε1 hy0 hy1
  let Ψ : (unitInterval × (B × normalIioOpens 1)) ≃ₘ^k⟮(𝓡∂ 1).prod (I.prod (𝓡∂ 1)),
      (𝓡∂ 1).prod (I.prod (𝓡∂ 1))⟯ unitInterval × (B × normalIioOpens 1) :=
    { toFun := depthMotion (shrinkFamily ε) hL
      invFun := depthMotion (shrinkFamilyInv ε) hL'
      left_inv := depthMotion_depthMotion _ _ (shrinkFamilyInv_shrinkFamily hε hε1)
      right_inv := depthMotion_depthMotion _ _ (shrinkFamily_shrinkFamilyInv hε hε1)
      contMDiff_toFun := (contMDiff_depthMotion contDiff_shrinkFamily hL).of_le hk
      contMDiff_invFun := (contMDiff_depthMotion (contDiff_shrinkFamilyInv hε hε1) hL').of_le hk }
  have hΨ (q : unitInterval × (B × normalIioOpens 1)) :
      Ψ q = depthMotion (shrinkFamily ε) hL q := (rfl)
  -- At time `τ` the motion replaces the depth `t` by `shrinkFamily ε (τ, t)`, and keeps `(x, t)`
  -- whenever this does not change the depth.
  have hfix (t : unitInterval) (p : B × normalIioOpens 1)
      (hr : shrinkFamily ε (t, (p.2 : EuclideanHalfSpace 1).val 0) =
        (p.2 : EuclideanHalfSpace 1).val 0) : (Ψ (t, p)).2 = p :=
    Prod.ext (rfl) (Subtype.ext (by
      rw [hΨ, val_depthMotion_snd_snd, hr, normalRay_normalCoord]))
  let Λ : Diffeotopy (I.prod (𝓡∂ 1)) k (B × normalIioOpens 1) :=
    ⟨Ψ, fun q ↦ by rw [hΨ, depthMotion_fst],
      fun p ↦ hfix 0 p (shrinkFamily_of_nonpos le_rfl _)⟩
  have hΛ (t : unitInterval) (p : B × normalIioOpens 1) : Λ (t, p) = (Ψ (t, p)).2 := (rfl)
  refine ⟨Λ, fun t p ↦ by rw [hΛ, hΨ, depthMotion_snd_fst], fun t x ↦ ?_, fun t p hp ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [hΛ, hfix]
    simp [shrinkFamily_zero_right]
  · rw [hΛ, hfix t p (shrinkFamily_of_ge _ hp)]
  · rw [Diffeotopy.final_apply, hΛ]
    refine Prod.ext (by rw [hΨ, depthMotion_snd_fst]) (Subtype.ext ?_)
    rw [hΨ, val_depthMotion_snd_snd, Set.Icc.coe_one, shrinkFamily_of_one_le le_rfl hp.le,
      ← normalCoord_normalIioOpensScale hε hε1, normalRay_normalCoord]

end ShrinkDiffeotopy

end EuclideanHalfSpace

namespace SmoothCollar

variable {n : ℕ} {k : WithTop ℕ∞} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (c : SmoothCollar n k M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)

/-- **A collar and its shrinking are diffeotopic relative to the boundary.** Let `c` be a `C^k`
collar, `k ≤ ∞`, of a Hausdorff manifold with compact boundary, and `0 < ε ≤ 1`. There is a `C^k`
diffeotopy of `M` which moves each point of the collar along its collar segment, fixes the
boundary pointwise and every point outside the part `c (∂M × [0, 3 / 4])` of the collar at all
times, and whose final diffeomorphism carries `c` to the shrunk collar `c.shrink hε hε1` on
`∂M × [0, 1 / 2)`. -/
theorem exists_diffeotopy_final_apply_eq_shrink [T2Space M]
    [CompactSpace ↥((𝓡∂ (n + 1)).boundary M)] (hk : k ≤ ∞) :
    ∃ Φ : Diffeotopy (𝓡∂ (n + 1)) k M,
      (∀ t p, ∃ s, Φ (t, c p) = c (p.1, s)) ∧
      (∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary M, Φ (t, x) = x) ∧
      (∀ t, ∀ y ∉ c '' {p | (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4}, Φ (t, y) = y) ∧
      ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
        (p.2 : EuclideanHalfSpace 1).val 0 < 1 / 2 → Φ.final (c p) = c.shrink hε hε1 p := by
  obtain ⟨Λ, hΛ₁, hΛ₀, hΛfix, hΛfinal⟩ :=
    exists_diffeotopy_final_apply_eq_normalIioOpensScale (B := ↥((𝓡∂ (n + 1)).boundary M))
      (I := 𝓡 n) hε hε1 hk
  have hK : IsCompact {p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1 |
      (p.2 : EuclideanHalfSpace 1).val 0 ≤ 3 / 4} := by
    convert (isCompact_univ (X := ↥((𝓡∂ (n + 1)).boundary M))).prod
      (isCompact_setOf_normalCoord_le (t := 3 / 4) (by norm_num)) using 1
    ext p
    simp
  obtain ⟨Φ, hΦc, hΦK⟩ := Diffeotopy.exists_extend_of_isCompact c.isLocalDiffeomorph
    c.isOpenEmbedding Λ hK fun t p hp ↦ hΛfix t p (not_le.1 hp).le
  refine ⟨Φ, fun t p ↦ ⟨(Λ (t, p)).2, ?_⟩, fun t x hx ↦ ?_, hΦK, fun p hp ↦ ?_⟩
  · rw [hΦc, ← hΛ₁ t p]
  · simpa only [hΛ₀, c.apply_zero] using hΦc t (⟨x, hx⟩, normalIioOpensZero one_pos)
  · rw [Diffeotopy.final_apply, hΦc, ← Diffeotopy.final_apply, hΛfinal p hp, shrink_apply]

end SmoothCollar

end TauCeti
