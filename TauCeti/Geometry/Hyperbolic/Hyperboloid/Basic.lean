/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.AlgebraicTopology.Singular.Straightening
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski

/-!
# The hyperboloid model and straight simplices

Equip `ℝ × E`, for a real normed space `E`, with the Minkowski square norm
`TauCeti.minkowskiNormSq (t, x) = t² - ‖x‖²`. The upper sheet of the unit hyperboloid,
`TauCeti.hyperboloid E = {(t, x) | t > 0, t² - ‖x‖² = 1}`, lies in the open future light cone
`TauCeti.futureCone E = {(t, x) | ‖x‖ < t}`, which is convex, and the radial projection
`v ↦ v / √(t² - ‖x‖²)` (`TauCeti.hyperboloidNormalize`) retracts the cone onto the hyperboloid.
When `E` is an inner product space of dimension `n`, the hyperboloid with the metric induced by
the Minkowski form is hyperbolic `n`-space, its geodesics are its intersections with planes
through the origin, and its isometries are the linear maps of `ℝ × E` preserving the Minkowski
form and the future cone. By `Prod.mem_futureCone_iff_isTimelike_and_minkowskiForm_neg`, the
future cone consists of the timelike vectors that pair negatively with the standard time vector
`(1, 0)` under `TauCeti.minkowskiForm`.

Spatial projection is a global homeomorphism from this hyperboloid to `E`, with inverse
`x ↦ (√(1 + ‖x‖²), x)` (`Hyperboloid.parametrization`). These coordinates use the existing
subspace topology and allow the Lorentz-orthogonal tangent hyperplanes to be identified with
the model space when constructing the hyperboloid metric.

This presents the hyperboloid as a retract of a convex set
(`TauCeti.hyperboloidConvexRetract`), so `TauCeti.ConvexRetract.straighten` straightens its
singular simplices: a singular simplex with vertices `v₀, …, vₖ` becomes the straight simplex
`t ↦ (∑ tᵢ vᵢ) / √(minkowskiNormSq (∑ tᵢ vᵢ))`, the radial projection of the linear simplex in the
cone, whose image is the geodesic simplex spanned by the vertices. The straight-line homotopy
`TauCeti.ConvexRetract.straightenHomotopy` joins every singular simplex to its straightening.

A continuous linear map `L` of `ℝ × E` preserving the Minkowski square norm and the future cone
restricts to a self-map `TauCeti.hyperboloidMap` of the hyperboloid and commutes with the radial
projection, so straightening and its homotopy commute with it
(`TauCeti.straighten_comp_toSSet_map_hyperboloidMap`,
`TauCeti.cylinderMap_comp_toSSet_map_hyperboloidMap`). This equivariance under isometries is the
property of straightening that the Gromov–Thurston proportionality theorem uses, to make the
straightening descend to singular chains of a closed hyperbolic manifold, the quotient of the
hyperboloid by a discrete group of isometries; neither that descent nor the identification of
the hyperboloid with other models of hyperbolic space is carried out here.

For inner product spaces, `TauCeti.neg_minkowskiForm_pos_of_mem_futureCone` gives positivity of
the negative Minkowski pairing on the open future cone, and
`TauCeti.mem_hyperboloid_iff_neg_minkowskiForm_pos` singles out the upper sheet among the vectors
of Minkowski square norm `1`.
`Hyperboloid.one_le_neg_minkowskiForm` and `Hyperboloid.neg_minkowskiForm_eq_one_iff` give the
reverse Cauchy–Schwarz inequality and its equality criterion.

## References

* W. P. Thurston, *The Geometry and Topology of Three-Manifolds*, Princeton lecture notes
  (1978–1980), Sections 2.2 (the hyperboloid model) and 6.1 (straight simplices).
* R. Benedetti, C. Petronio, *Lectures on Hyperbolic Geometry*, Springer Universitext (1992),
  Section A.2 (the hyperboloid model) and Chapter C (straightening).
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer GTM 149, 3rd ed. (2019),
  Sections 3.2 (the hyperboloid model) and 4.1 (Lorentz transformations).
-/

public section

noncomputable section

open Set CategoryTheory MonoidalCategory

open scoped Simplicial

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E]

/-- The **Minkowski square norm** `t² - ‖x‖²` of a vector `(t, x)` of `ℝ × E`. -/
def minkowskiNormSq (v : ℝ × E) : ℝ :=
  v.1 ^ 2 - ‖v.2‖ ^ 2

lemma minkowskiNormSq_def (v : ℝ × E) : minkowskiNormSq v = v.1 ^ 2 - ‖v.2‖ ^ 2 :=
  (rfl)

@[fun_prop]
lemma continuous_minkowskiNormSq : Continuous (minkowskiNormSq : ℝ × E → ℝ) := by
  unfold minkowskiNormSq
  fun_prop

variable (E) in
/-- The **open future light cone** `{(t, x) | ‖x‖ < t}` of `ℝ × E`. -/
def futureCone : Set (ℝ × E) :=
  {v | ‖v.2‖ < v.1}

@[simp]
lemma mem_futureCone {v : ℝ × E} : v ∈ futureCone E ↔ ‖v.2‖ < v.1 :=
  Iff.rfl

/-- The future cone is open in the ambient product space. -/
lemma isOpen_futureCone : IsOpen (futureCone E) :=
  isOpen_lt continuous_snd.norm continuous_fst

/-- Vectors of the future cone have positive Minkowski square norm. -/
lemma minkowskiNormSq_pos {v : ℝ × E} (hv : v ∈ futureCone E) : 0 < minkowskiNormSq v := by
  rw [minkowskiNormSq_def, sub_pos]
  exact pow_lt_pow_left₀ hv (norm_nonneg _) two_ne_zero

-- Not a `simp` lemma: `mem_futureCone` already gives the normal form for cone membership.
/-- A vector belongs to `futureCone` exactly when it is timelike for `minkowskiForm` and pairs
negatively with the standard time vector `(1, 0)`. -/
theorem _root_.Prod.mem_futureCone_iff_isTimelike_and_minkowskiForm_neg
    [InnerProductSpace ℝ E] (v : ℝ × E) :
    v ∈ futureCone E ↔
      (minkowskiForm E).IsTimelike v ∧ minkowskiForm E v (1, 0) < 0 := by
  rw [mem_futureCone, ← v.isTimelike_minkowskiForm_and_fst_pos_iff]
  simp

variable (E) in
/-- The upper sheet `{(t, x) | t > 0, t² - ‖x‖² = 1}` of the unit hyperboloid in `ℝ × E`: for an
inner product space `E`, the hyperboloid model of hyperbolic space. -/
def hyperboloid : Set (ℝ × E) :=
  {v | 0 < v.1 ∧ minkowskiNormSq v = 1}

@[simp]
lemma mem_hyperboloid {v : ℝ × E} : v ∈ hyperboloid E ↔ 0 < v.1 ∧ minkowskiNormSq v = 1 :=
  Iff.rfl

lemma hyperboloid_subset_futureCone : hyperboloid E ⊆ futureCone E := by
  rintro v ⟨hv, hq⟩
  rw [minkowskiNormSq_def] at hq
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hv.le two_ne_zero).1 (by linarith)

/-- A map preserving the Minkowski square norm and the future cone maps the hyperboloid to
itself. -/
lemma map_mem_hyperboloid {f : ℝ × E → ℝ × E}
    (hq : ∀ v, minkowskiNormSq (f v) = minkowskiNormSq v)
    (hf : MapsTo f (futureCone E) (futureCone E)) {v : ℝ × E} (hv : v ∈ hyperboloid E) :
    f v ∈ hyperboloid E :=
  ⟨(norm_nonneg _).trans_lt (hf (hyperboloid_subset_futureCone hv)), (hq v).trans hv.2⟩

namespace Hyperboloid

/-- The time coordinate of a point of the upper hyperboloid is positive. -/
theorem time_pos (p : hyperboloid E) : 0 < (p : ℝ × E).1 :=
  (mem_hyperboloid.mp p.property).1

/-- The hyperboloid equation expressed as a square of the time coordinate. -/
theorem time_sq (p : hyperboloid E) : (p : ℝ × E).1 ^ 2 = 1 + ‖(p : ℝ × E).2‖ ^ 2 := by
  have h := (mem_hyperboloid.mp p.property).2
  rw [minkowskiNormSq_def] at h
  linarith

private theorem graph_mem (x : E) : (Real.sqrt (1 + ‖x‖ ^ 2), x) ∈ hyperboloid E := by
  rw [mem_hyperboloid, minkowskiNormSq_def]
  exact ⟨Real.sqrt_pos.mpr (by positivity), by rw [Real.sq_sqrt (by positivity)]; ring⟩

/-- The global graph parametrization `x ↦ (√(1 + ‖x‖²), x)` of the upper hyperboloid,
with inverse spatial projection. -/
def parametrization : E ≃ₜ hyperboloid E where
  toFun x := ⟨(Real.sqrt (1 + ‖x‖ ^ 2), x), graph_mem x⟩
  invFun p := (p : ℝ × E).2
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      rw [← time_sq p, Real.sqrt_sq (time_pos p).le]
    · rfl
  continuous_toFun :=
    ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).prodMk
      continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtypeVal

/-- The ambient formula for the global parametrization. -/
@[simp] theorem coe_parametrization (x : E) :
    (parametrization x : ℝ × E) = (Real.sqrt (1 + ‖x‖ ^ 2), x) := (rfl)

/-- The inverse global parametrization is spatial projection. -/
@[simp] theorem parametrization_symm_apply (p : hyperboloid E) :
    parametrization.symm p = (p : ℝ × E).2 := (rfl)

end Hyperboloid

/-! ### The reverse Cauchy–Schwarz inequality -/

section InnerProduct

variable [InnerProductSpace ℝ E] {v w : ℝ × E}

/-- The negative Minkowski pairing of two vectors of the open future cone is positive. -/
theorem neg_minkowskiForm_pos_of_mem_futureCone (hv : v ∈ futureCone E)
    (hw : w ∈ futureCone E) : 0 < -minkowskiForm E v w := by
  have hvc := mem_futureCone.mp hv
  have hwc := mem_futureCone.mp hw
  rw [minkowskiForm_apply]
  linarith [real_inner_le_norm v.2 w.2,
    mul_lt_mul'' hvc hwc (norm_nonneg _) (norm_nonneg _)]

/-- A vector is on the upper hyperboloid exactly when it has Minkowski square norm `1` and
strictly negative Minkowski pairing with a given vector of the open future cone, equivalently
`0 < -minkowskiForm E v w`. -/
theorem mem_hyperboloid_iff_neg_minkowskiForm_pos (hv : v ∈ futureCone E) :
    w ∈ hyperboloid E ↔ minkowskiNormSq w = 1 ∧ 0 < -minkowskiForm E v w := by
  refine ⟨fun hw ↦ ⟨(mem_hyperboloid.mp hw).2,
    neg_minkowskiForm_pos_of_mem_futureCone hv (hyperboloid_subset_futureCone hw)⟩,
    fun ⟨hw, hvw⟩ ↦ mem_hyperboloid.mpr ⟨?_, hw⟩⟩
  -- Otherwise `-w` lies on the upper sheet and pairs with `v` with the opposite sign.
  by_contra! h
  have hw0 : w.1 ≠ 0 := by
    rw [minkowskiNormSq_def] at hw
    exact fun h0 ↦ by rw [h0] at hw; nlinarith [sq_nonneg ‖w.2‖]
  have hneg : -w ∈ hyperboloid E := by
    refine mem_hyperboloid.mpr ⟨by simpa using lt_of_le_of_ne h hw0, ?_⟩
    simpa [minkowskiNormSq_def] using hw
  have := neg_minkowskiForm_pos_of_mem_futureCone hv (hyperboloid_subset_futureCone hneg)
  simp only [map_neg] at this
  linarith

/-- Points of the upper hyperboloid satisfy the reverse Cauchy–Schwarz inequality. -/
theorem Hyperboloid.one_le_neg_minkowskiForm (hv : v ∈ hyperboloid E)
    (hw : w ∈ hyperboloid E) : 1 ≤ -minkowskiForm E v w := by
  obtain ⟨hv0, hv1⟩ := mem_hyperboloid.mp hv
  obtain ⟨hw0, hw1⟩ := mem_hyperboloid.mp hw
  rw [minkowskiNormSq_def] at hv1 hw1
  rw [minkowskiForm_apply]
  -- `(v₁ w₁)² = (1 + ‖v₂‖²)(1 + ‖w₂‖²) ≥ (1 + ‖v₂‖ ‖w₂‖)²` and `⟪v₂, w₂⟫ ≤ ‖v₂‖ ‖w₂‖`
  nlinarith [real_inner_le_norm v.2 w.2, mul_pos hv0 hw0, sq_nonneg (‖v.2‖ - ‖w.2‖),
    mul_nonneg (norm_nonneg v.2) (norm_nonneg w.2)]

/-- On the upper hyperboloid, the negative Minkowski pairing is `1` exactly at equal points. -/
theorem Hyperboloid.neg_minkowskiForm_eq_one_iff (hv : v ∈ hyperboloid E)
    (hw : w ∈ hyperboloid E) : -minkowskiForm E v w = 1 ↔ v = w := by
  obtain ⟨hv0, hv1⟩ := mem_hyperboloid.mp hv
  obtain ⟨hw0, hw1⟩ := mem_hyperboloid.mp hw
  rw [minkowskiNormSq_def] at hv1 hw1
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, minkowskiForm_apply_self]; linarith⟩
  rw [minkowskiForm_apply] at h
  have hcs := real_inner_le_norm v.2 w.2
  have hab := mul_nonneg (norm_nonneg v.2) (norm_nonneg w.2)
  -- Equality forces `v₁ w₁ = 1 + ‖v₂‖ ‖w₂‖`, hence `‖v₂‖ = ‖w₂‖` and `v₁ = w₁`.
  have htw : v.1 * w.1 = 1 + ‖v.2‖ * ‖w.2‖ := by
    nlinarith [mul_pos hv0 hw0, sq_nonneg (‖v.2‖ - ‖w.2‖)]
  have hnorm : ‖v.2‖ = ‖w.2‖ := by nlinarith [sq_nonneg (‖v.2‖ - ‖w.2‖)]
  have h1 : v.1 = w.1 := by nlinarith [hnorm]
  -- and then equality in Cauchy–Schwarz gives `‖v₂ - w₂‖ = 0`
  have h2 : ‖v.2 - w.2‖ ^ 2 = 0 := by rw [norm_sub_sq_real]; nlinarith [hnorm]
  exact Prod.ext h1 (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)))

end InnerProduct

variable [NormedSpace ℝ E]

@[simp]
lemma minkowskiNormSq_smul (c : ℝ) (v : ℝ × E) :
    minkowskiNormSq (c • v) = c ^ 2 * minkowskiNormSq v := by
  simp only [minkowskiNormSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma convex_futureCone : Convex ℝ (futureCone E) := by
  simpa [futureCone] using
    (convexOn_univ_norm (E := E)).convex_strict_epigraph.linear_preimage
      (LinearEquiv.prodComm ℝ ℝ E).toLinearMap

/-- The **radial projection** `v ↦ v / √(minkowskiNormSq v)`, which retracts the future cone onto
the hyperboloid. -/
def hyperboloidNormalize (v : ℝ × E) : ℝ × E :=
  (√(minkowskiNormSq v))⁻¹ • v

/-- The formula for radial projection onto the unit hyperboloid. -/
lemma hyperboloidNormalize_def (v : ℝ × E) :
    hyperboloidNormalize v = (√(minkowskiNormSq v))⁻¹ • v :=
  (rfl)

lemma hyperboloidNormalize_mem {v : ℝ × E} (hv : v ∈ futureCone E) :
    hyperboloidNormalize v ∈ hyperboloid E := by
  have hq := minkowskiNormSq_pos hv
  have hs : 0 < √(minkowskiNormSq v) := Real.sqrt_pos.2 hq
  refine ⟨?_, ?_⟩
  · simp only [hyperboloidNormalize, Prod.smul_fst, smul_eq_mul]
    exact mul_pos (inv_pos.2 hs) ((norm_nonneg _).trans_lt hv)
  · rw [hyperboloidNormalize, minkowskiNormSq_smul, inv_pow, Real.sq_sqrt hq.le,
      inv_mul_cancel₀ hq.ne']

/-- Radial projection lands on the upper sheet exactly on the future cone. -/
@[simp high]
lemma hyperboloidNormalize_mem_iff {v : ℝ × E} :
    hyperboloidNormalize v ∈ hyperboloid E ↔ v ∈ futureCone E := by
  refine ⟨fun hv ↦ ?_, hyperboloidNormalize_mem⟩
  have hc := mem_futureCone.mp (hyperboloid_subset_futureCone hv)
  have hr := inv_nonneg.mpr (Real.sqrt_nonneg (minkowskiNormSq v))
  rw [hyperboloidNormalize_def, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Prod.smul_fst, smul_eq_mul] at hc
  exact mem_futureCone.mpr (lt_of_mul_lt_mul_left hc hr)

@[simp]
lemma hyperboloidNormalize_of_mem {v : ℝ × E} (hv : v ∈ hyperboloid E) :
    hyperboloidNormalize v = v := by
  rw [hyperboloidNormalize, hv.2, Real.sqrt_one, inv_one, one_smul]

lemma continuousOn_hyperboloidNormalize :
    ContinuousOn (hyperboloidNormalize : ℝ × E → ℝ × E) (futureCone E) :=
  ((Real.continuous_sqrt.comp continuous_minkowskiNormSq).continuousOn.inv₀
    fun _ hv ↦ (Real.sqrt_pos.2 (minkowskiNormSq_pos hv)).ne').smul continuousOn_id

variable (E) in
-- Expose the carrier so the retraction accepts points of `futureCone E` without transport.
/-- The hyperboloid as a retract of the future cone, along the radial projection. -/
@[expose]
def hyperboloidConvexRetract : ConvexRetract (hyperboloid E) (ℝ × E) where
  carrier := futureCone E
  convex := convex_futureCone
  embed := ⟨Subtype.val, continuous_subtypeVal⟩
  embed_mem v := hyperboloid_subset_futureCone v.property
  retraction := ⟨fun v ↦ ⟨hyperboloidNormalize v, hyperboloidNormalize_mem v.property⟩,
    (continuousOn_hyperboloidNormalize.comp_continuous continuous_subtypeVal
      Subtype.prop).subtype_mk _⟩
  retraction_embed v := Subtype.ext (hyperboloidNormalize_of_mem v.property)

lemma hyperboloidConvexRetract_carrier : (hyperboloidConvexRetract E).carrier = futureCone E :=
  (rfl)

@[simp]
lemma hyperboloidConvexRetract_embed_apply (v : hyperboloid E) :
    (hyperboloidConvexRetract E).embed v = v :=
  (rfl)

@[simp]
lemma coe_hyperboloidConvexRetract_retraction_apply (v : futureCone E) :
    ((hyperboloidConvexRetract E).retraction v : ℝ × E) = hyperboloidNormalize (v : ℝ × E) :=
  (rfl)

/-! ### Lorentz transformations -/

section Lorentz

variable {L : (ℝ × E) →L[ℝ] ℝ × E} (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
  (hL : MapsTo L (futureCone E) (futureCone E))
include hq

/-- A linear map preserving the Minkowski square norm commutes with the radial projection. -/
lemma hyperboloidNormalize_map (v : ℝ × E) :
    hyperboloidNormalize (L v) = L (hyperboloidNormalize v) := by
  rw [hyperboloidNormalize, hyperboloidNormalize, hq, map_smul]

include hL

/-- The self-map of the hyperboloid induced by a continuous linear map of `ℝ × E` preserving the
Minkowski square norm and the future cone. -/
def hyperboloidMap : C(hyperboloid E, hyperboloid E) :=
  ⟨fun v ↦ ⟨L v, map_mem_hyperboloid hq hL v.property⟩,
    (L.continuous.comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_hyperboloidMap_apply (v : hyperboloid E) : (hyperboloidMap hq hL v : ℝ × E) = L v :=
  (rfl)

/-- **Straightening in hyperbolic space commutes with isometries**: a continuous linear map of
`ℝ × E` preserving the Minkowski square norm and the future cone commutes with straightening of
singular simplices of the hyperboloid. -/
theorem straighten_comp_toSSet_map_hyperboloidMap :
    (hyperboloidConvexRetract E).straighten ≫
        TopCat.toSSet.map (TopCat.ofHom (hyperboloidMap hq hL)) =
      TopCat.toSSet.map (TopCat.ofHom (hyperboloidMap hq hL)) ≫
        (hyperboloidConvexRetract E).straighten :=
  ConvexRetract.straighten_comp_toSSet_map _ (L := L.toLinearMap.toAffineMap) (fun _ ↦ rfl) hL
    fun v _ ↦ Subtype.ext (hyperboloidNormalize_map hq v)

/-- A continuous linear map of `ℝ × E` preserving the Minkowski square norm and the future cone
commutes with the straight-line homotopy from singular simplices of the hyperboloid to their
straightenings. -/
theorem cylinderMap_comp_toSSet_map_hyperboloidMap :
    (hyperboloidConvexRetract E).cylinderMap ≫
        TopCat.toSSet.map (TopCat.ofHom (hyperboloidMap hq hL)) =
      TopCat.toSSet.map (TopCat.ofHom (hyperboloidMap hq hL)) ▷ Δ[1] ≫
        (hyperboloidConvexRetract E).cylinderMap :=
  ConvexRetract.cylinderMap_comp_toSSet_map _ (L := L.toLinearMap.toAffineMap) (fun _ ↦ rfl) hL
    fun v _ ↦ Subtype.ext (hyperboloidNormalize_map hq v)

end Lorentz

end TauCeti
