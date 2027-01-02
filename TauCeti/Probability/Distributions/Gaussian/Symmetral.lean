/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian symmetrals

Let `F` be a finite-dimensional subspace of a real inner product space `E`, with standard Gaussian
measure `γ_F`, and let `u ∈ F` be a unit vector. Write `Φ` for the standard normal distribution
function. A set `U ⊆ E` is cut into its *sections* `U_z = {y ∈ F | z + y ∈ U}` parallel to `F`, one
for each `z ∈ Fᗮ`. The **Gaussian symmetral** of `U` is

`S_{F,u}(U) = {z + y | z ∈ Fᗮ, y ∈ F, Φ ⟪y, u⟫ < γ_F(U_z)}`.

It replaces every section by a half-space `{y ∈ F | ⟪y, u⟫ < s}` of the same Gaussian measure, where
a section of measure zero becomes empty and one of full measure becomes `F`. For `F = ℝ e` and
`u = e` the sections lie on lines, and `S_{F,u}(U)` is the Ehrhard symmetral, which is used to prove
the Gaussian isoperimetric inequality. Symmetrals for larger `F` lead to Ehrhard's inequality for
the Gaussian measure of convex combinations of convex sets.

The symmetral is defined for every set `U`, through the outer measure of its sections. The identity
`γ_F(S_{F,u}(U)_z) = γ_F(U_z)` then holds for every `U` and every `z`, without measurability. If `E`
is finite-dimensional, with standard Gaussian measure `γ`, then `γ(S_{F,u}(U)) = γ(U)` for every
Lebesgue measurable `U`. Gaussian and Lebesgue null measurability agree, by
`TauCeti.Probability.nullMeasurableSet_stdGaussian_iff`.

## Main declarations

* `Submodule.gaussianSymmetral`: the symmetral `S_{F,u}(U)`.
* `Submodule.add_mem_gaussianSymmetral_iff`: membership of `z + y` for `z ∈ Fᗮ` and `y ∈ F`, and
  `Submodule.setOf_add_mem_gaussianSymmetral`: the sections are half-spaces.
* `Submodule.measureReal_stdGaussian_section_gaussianSymmetral`: sections keep their measure.
* `Submodule.gaussianSymmetral_gaussianSymmetral`, `Submodule.gaussianSymmetral_mono`: the symmetral
  is idempotent and monotone.
* `Submodule.gaussianSymmetral_setOf_inner_lt`: the half-spaces `{x | ⟪x, u⟫ < a}` are fixed.
* `LinearIsometryEquiv.gaussianSymmetral_image`: linear isometries carry symmetrals to symmetrals.
* `Submodule.gaussianSymmetral_ae_eq`: sets that agree up to a null set have symmetrals that agree
  up to a null set.
* `Submodule.stdGaussian_gaussianSymmetral`: the symmetral preserves Gaussian measure.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Définition 1.1. Ehrhard uses superlevel half-spaces, which corresponds to `-u` in place of `u`.
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  Amer. J. Math. 133 (2011), 131–186, Section 4.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

namespace Submodule

section Sections

variable {F : Submodule ℝ E} [FiniteDimensional ℝ F] {u z : E} {U V : Set E}

/-- The **Gaussian symmetral** `S_{F,u}(U)` of a set `U ⊆ E`, for a finite-dimensional subspace `F`
and a vector `u`, which is a unit vector of `F` in the applications: the points `x` with
`Φ ⟪x, u⟫ < γ_F {y ∈ F | x - P_F x + y ∈ U}`, where `P_F` is the orthogonal projection onto `F`.
Each section of `U` parallel to `F` is replaced by the half-space `{y ∈ F | ⟪y, u⟫ < s}` of the same
Gaussian measure, which is empty for measure zero and all of `F` for measure one. For `F = ℝ u` this
is the Ehrhard symmetral. -/
def gaussianSymmetral (F : Submodule ℝ E) [FiniteDimensional ℝ F] (u : E) (U : Set E) : Set E :=
  {x | cdf (gaussianReal 0 1) ⟪x, u⟫ <
    (stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ U}}

/-- A point belongs to the Gaussian symmetral when its level `Φ ⟪x, u⟫` is below the Gaussian
measure of the section of `U` through it. -/
theorem mem_gaussianSymmetral {x : E} :
    x ∈ F.gaussianSymmetral u U ↔ cdf (gaussianReal 0 1) ⟪x, u⟫ <
      (stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ U} :=
  Iff.rfl

/-- Membership in the Gaussian symmetral in the coordinates of `E = Fᗮ ⊕ F`: for `z ∈ Fᗮ` and
`y ∈ F`, the point `z + y` belongs to `S_{F,u}(U)` exactly when `Φ ⟪y, u⟫ < γ_F(U_z)`. -/
theorem add_mem_gaussianSymmetral_iff (hu : u ∈ F) (hz : z ∈ Fᗮ) (y : F) :
    z + y ∈ F.gaussianSymmetral u U ↔ cdf (gaussianReal 0 1) ⟪(y : E), u⟫ <
      (stdGaussian F).real {w : F | z + (w : E) ∈ U} := by
  rw [mem_gaussianSymmetral, map_add, F.starProjection_apply_eq_zero_iff.2 hz,
    F.starProjection_mem_subspace_eq_self, zero_add, add_sub_cancel_right, inner_add_left,
    F.inner_left_of_mem_orthogonal hu hz, zero_add]

/-- A section of `U` whose Gaussian measure `v` lies strictly between zero and one becomes the open
half-space `{y ∈ F | ⟪y, u⟫ < Φ⁻¹(v)}`. -/
theorem setOf_add_mem_gaussianSymmetral (hu : u ∈ F) (hz : z ∈ Fᗮ)
    (hv : (stdGaussian F).real {y : F | z + (y : E) ∈ U} ∈ Ioo 0 1) :
    {y : F | z + (y : E) ∈ F.gaussianSymmetral u U} = {y : F | ⟪(y : E), u⟫ <
      (gaussianReal 0 1).quantile ((stdGaussian F).real {y : F | z + (y : E) ∈ U})} := by
  simp_rw [add_mem_gaussianSymmetral_iff hu hz]
  ext y
  rw [mem_ofPred_eq, mem_ofPred_eq,
    ← (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt (a := ⟪(y : E), u⟫),
    cdf_quantile_gaussianReal 0 one_ne_zero hv]

/-- The Ehrhard symmetral. For a unit vector `e` and `z` orthogonal to `e`, the point `z + t e`
belongs to `S_{ℝ e, e}(U)` exactly when `Φ(t)` is below the standard normal measure of
`{s | z + s e ∈ U}`. -/
theorem add_smul_mem_gaussianSymmetral_span_singleton_iff [BorelSpace E] {e : E} (he : ‖e‖ = 1)
    (hz : ⟪z, e⟫ = 0) (t : ℝ) :
    z + t • e ∈ (ℝ ∙ e).gaussianSymmetral e U ↔
      cdf (gaussianReal 0 1) t < (gaussianReal 0 1).real {s : ℝ | z + s • e ∈ U} := by
  let L := LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) e he
  have hsec : (gaussianReal 0 1).real {s : ℝ | z + s • e ∈ U} =
      (stdGaussian (ℝ ∙ e)).real {w : ℝ ∙ e | z + (w : E) ∈ U} := by
    rw [← stdGaussian_real, measureReal_def, measureReal_def, ← L.symm.stdGaussian_image,
      L.symm.image_eq_preimage_symm]
    simp [L, preimage]
  have h := add_mem_gaussianSymmetral_iff (U := U) (mem_span_singleton_self e)
    (mem_orthogonal_singleton_iff_inner_left.2 hz) (L t)
  simpa [L, real_inner_smul_left, he, hsec] using h

/-- **The Gaussian symmetral preserves the measures of the sections.** For a unit vector `u ∈ F` and
every `z ∈ Fᗮ`, the sections of `S_{F,u}(U)` and of `U` over `z` have the same Gaussian measure. No
measurability of `U` is needed. -/
@[simp]
theorem measureReal_stdGaussian_section_gaussianSymmetral [BorelSpace E] (hu : u ∈ F)
    (hu₁ : ‖u‖ = 1) (hz : z ∈ Fᗮ) :
    (stdGaussian F).real {y : F | z + (y : E) ∈ F.gaussianSymmetral u U} =
      (stdGaussian F).real {y : F | z + (y : E) ∈ U} := by
  simp_rw [add_mem_gaussianSymmetral_iff hu hz]
  simpa only [coe_inner] using measureReal_stdGaussian_setOf_cdf_inner_lt
    (ν := (⟨u, hu⟩ : F)) hu₁ measureReal_nonneg measureReal_le_one

/-- **The Gaussian symmetral is idempotent.** -/
@[simp]
theorem gaussianSymmetral_gaussianSymmetral [BorelSpace E] (hu : u ∈ F) (hu₁ : ‖u‖ = 1)
    (U : Set E) :
    F.gaussianSymmetral u (F.gaussianSymmetral u U) = F.gaussianSymmetral u U := by
  ext x
  rw [mem_gaussianSymmetral, mem_gaussianSymmetral,
    measureReal_stdGaussian_section_gaussianSymmetral hu hu₁
      (F.sub_starProjection_mem_orthogonal x)]

variable (F u) in
/-- **The Gaussian symmetral is monotone.** -/
@[gcongr]
theorem gaussianSymmetral_mono (h : U ⊆ V) :
    F.gaussianSymmetral u U ⊆ F.gaussianSymmetral u V :=
  fun _ hx ↦ mem_gaussianSymmetral.2 <| (mem_gaussianSymmetral.1 hx).trans_le <|
    measureReal_mono fun _ hy ↦ h hy

/-- **Half-spaces are fixed.** For a unit vector `u ∈ F`, the half-space `{x | ⟪x, u⟫ < a}` is its
own Gaussian symmetral. -/
@[simp]
theorem gaussianSymmetral_setOf_inner_lt [BorelSpace E] (hu : u ∈ F) (hu₁ : ‖u‖ = 1) (a : ℝ) :
    F.gaussianSymmetral u {x | ⟪x, u⟫ < a} = {x | ⟪x, u⟫ < a} := by
  ext x
  have hsec : (stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ {x | ⟪x, u⟫ < a}} =
      cdf (gaussianReal 0 1) a := by
    simpa only [mem_ofPred_eq, inner_add_left, F.starProjection_inner_eq_zero x u hu, zero_add,
      coe_inner] using measureReal_stdGaussian_setOf_inner_lt (ν := (⟨u, hu⟩ : F)) hu₁ a
  rw [mem_gaussianSymmetral, hsec, (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
    mem_ofPred_eq]

variable (u) in
/-- A set that is invariant under translation by the vectors of `F` is its own Gaussian symmetral:
each of its sections is empty or all of `F`. For example `F` itself is fixed, although it is a null
set when `F ≠ ⊤`, so the symmetral of a null set need not be empty. -/
theorem gaussianSymmetral_eq_self (hU : ∀ x ∈ U, ∀ y ∈ F, x + y ∈ U) :
    F.gaussianSymmetral u U = U := by
  ext x
  have hsec (y : F) : x - F.starProjection x + (y : E) ∈ U ↔ x ∈ U := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using hU _ h _ (F.sub_mem (F.starProjection_apply_mem x) y.property)
    · simpa [sub_add_eq_add_sub, add_sub_assoc] using
        hU _ h _ (F.sub_mem y.property (F.starProjection_apply_mem x))
  by_cases hx : x ∈ U
  · simp [mem_gaussianSymmetral, hsec, hx, cdf_gaussianReal_lt_one 0 one_ne_zero]
  · simp [mem_gaussianSymmetral, hsec, hx, cdf_nonneg]

variable (F u) in
/-- The Gaussian symmetral of the empty set is empty. -/
@[simp]
theorem gaussianSymmetral_empty : F.gaussianSymmetral u ∅ = ∅ :=
  gaussianSymmetral_eq_self u (by simp)

variable (F u) in
/-- The Gaussian symmetral of the whole space is the whole space. -/
@[simp]
theorem gaussianSymmetral_univ : F.gaussianSymmetral u univ = univ :=
  gaussianSymmetral_eq_self u (by simp)

/-- For a unit vector `u ∈ F`, the Gaussian symmetral of `U` is empty exactly when every section of
`U` parallel to `F` is a null set. -/
theorem gaussianSymmetral_eq_empty_iff [BorelSpace E] (hu : u ∈ F) (hu₁ : ‖u‖ = 1) :
    F.gaussianSymmetral u U = ∅ ↔ ∀ z ∈ Fᗮ, stdGaussian F {y : F | z + (y : E) ∈ U} = 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · rw [← measureReal_eq_zero_iff, ← measureReal_stdGaussian_section_gaussianSymmetral hu hu₁ hz, h]
    simp
  · rw [mem_gaussianSymmetral, measureReal_def, h _ (F.sub_starProjection_mem_orthogonal x),
      ENNReal.toReal_zero] at hx
    exact (cdf_nonneg _ _).not_gt hx

/-- For a unit vector `u ∈ F`, the Gaussian symmetral of `U` is the whole space exactly when every
section of `U` parallel to `F` has full Gaussian measure. -/
theorem gaussianSymmetral_eq_univ_iff [BorelSpace E] (hu : u ∈ F) (hu₁ : ‖u‖ = 1) :
    F.gaussianSymmetral u U = univ ↔ ∀ z ∈ Fᗮ, stdGaussian F {y : F | z + (y : E) ∈ U} = 1 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ eq_univ_of_forall fun x ↦ ?_⟩
  · rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def,
      ← measureReal_stdGaussian_section_gaussianSymmetral hu hu₁ hz, h]
    simp
  · rw [mem_gaussianSymmetral, measureReal_def, h _ (F.sub_starProjection_mem_orthogonal x),
      ENNReal.toReal_one]
    exact cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- The Gaussian symmetral of a measurable set is measurable. -/
theorem measurableSet_gaussianSymmetral [BorelSpace E] [SecondCountableTopology E]
    (F : Submodule ℝ E) [FiniteDimensional ℝ F] (u : E) (hU : MeasurableSet U) :
    MeasurableSet (F.gaussianSymmetral u U) := by
  have hs : MeasurableSet {p : E × F | p.1 - F.starProjection p.1 + (p.2 : E) ∈ U} :=
    hU.preimage (by fun_prop)
  exact measurableSet_lt ((cdf (gaussianReal 0 1)).mono.measurable.comp (by fun_prop))
    (measurable_measure_prodMk_left hs).ennreal_toReal

end Sections

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E] (F : Submodule ℝ E) (u : E) {U V : Set E}

/-- **Sets that agree up to a Gaussian null set have Gaussian symmetrals that agree up to a Gaussian
null set.** -/
theorem gaussianSymmetral_ae_eq (h : U =ᵐ[stdGaussian E] V) :
    F.gaussianSymmetral u U =ᵐ[stdGaussian E] F.gaussianSymmetral u V := by
  have hsec := F.ae_ae_add_of_ae_stdGaussian h.mem_iff
  rw [← Fᗮ.map_orthogonalProjectionOnto_stdGaussian] at hsec
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_of_ae_map (by fun_prop) hsec] with x hx
  rw [coe_orthogonalProjectionOnto_apply, starProjection_orthogonal_val] at hx
  have hae : {y : F | x - F.starProjection x + (y : E) ∈ U} =ᵐ[stdGaussian F]
      {y : F | x - F.starProjection x + (y : E) ∈ V} := Filter.eventuallyEqSet_iff.2 hx
  rw [mem_gaussianSymmetral, mem_gaussianSymmetral, measureReal_congr hae]

/-- The Gaussian symmetral of a null measurable set is null measurable. By
`TauCeti.Probability.nullMeasurableSet_stdGaussian_iff` this says that the Gaussian symmetral of a
Lebesgue measurable set is Lebesgue measurable. -/
theorem nullMeasurableSet_gaussianSymmetral (hU : NullMeasurableSet U (stdGaussian E)) :
    NullMeasurableSet (F.gaussianSymmetral u U) (stdGaussian E) :=
  (F.measurableSet_gaussianSymmetral u (measurableSet_toMeasurable _ U)).nullMeasurableSet.congr
    (F.gaussianSymmetral_ae_eq u hU.toMeasurable_ae_eq)

/-- The Gaussian symmetral of a Gaussian null set is a Gaussian null set. -/
theorem stdGaussian_gaussianSymmetral_eq_zero (h : stdGaussian E U = 0) :
    stdGaussian E (F.gaussianSymmetral u U) = 0 :=
  ae_eq_empty.1 (by simpa using F.gaussianSymmetral_ae_eq u (ae_eq_empty.2 h))

/-- If the complement of `U` is a Gaussian null set, then so is the complement of the Gaussian
symmetral of `U`. For a null measurable `U` the hypothesis says that `U` has full measure. -/
theorem stdGaussian_compl_gaussianSymmetral_eq_zero (h : stdGaussian E Uᶜ = 0) :
    stdGaussian E (F.gaussianSymmetral u U)ᶜ = 0 :=
  ae_eq_univ.1 (by simpa using F.gaussianSymmetral_ae_eq u (ae_eq_univ.2 h))

variable {F u} in
/-- **The Gaussian symmetral preserves Gaussian measure.** For a unit vector `u ∈ F` and a null
measurable, equivalently Lebesgue measurable, set `U`, `γ(S_{F,u}(U)) = γ(U)`. -/
@[simp]
theorem stdGaussian_gaussianSymmetral (hu : u ∈ F) (hu₁ : ‖u‖ = 1)
    (hU : NullMeasurableSet U (stdGaussian E)) :
    stdGaussian E (F.gaussianSymmetral u U) = stdGaussian E U := by
  rw [F.stdGaussian_eq_lintegral_stdGaussian_section (F.nullMeasurableSet_gaussianSymmetral u hU),
    F.stdGaussian_eq_lintegral_stdGaussian_section hU]
  exact lintegral_congr fun z ↦ (measureReal_eq_measureReal_iff).1 <|
    measureReal_stdGaussian_section_gaussianSymmetral hu hu₁ z.property

end FiniteDimensional

end Submodule

namespace LinearIsometryEquiv

variable [BorelSpace E]

/-- **Linear isometries carry Gaussian symmetrals to Gaussian symmetrals:**
`S_{T(F),T(u)}(T(U)) = T(S_{F,u}(U))`. -/
theorem gaussianSymmetral_image {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] (T : E ≃ₗᵢ[ℝ] E') (F : Submodule ℝ E)
    [FiniteDimensional ℝ F] (u : E) (U : Set E) :
    (F.map (T.toLinearEquiv : E →ₗ[ℝ] E')).gaussianSymmetral (T u) (T '' U) =
      T '' F.gaussianSymmetral u U := by
  ext x
  obtain ⟨x, rfl⟩ := T.surjective x
  -- `submoduleMap` coerces `T` to a linear map in another way than `starProjection_map_apply`, so
  -- the type of its codomain is fixed here to the spelling of the statement.
  let S : F ≃ₗᵢ[ℝ] F.map (T.toLinearEquiv : E →ₗ[ℝ] E') := T.submoduleMap F
  have hS (y : F) : (S y : E') = T y := submoduleMap_apply_coe F T y
  -- The sections of `T(U)` are the images of the sections of `U`.
  have hsec : {y : F.map (T.toLinearEquiv : E →ₗ[ℝ] E') |
      T x - (F.map (T.toLinearEquiv : E →ₗ[ℝ] E')).starProjection (T x) + (y : E') ∈ T '' U} =
      S '' {y : F | x - F.starProjection x + (y : E) ∈ U} := by
    ext y
    obtain ⟨y, rfl⟩ := S.surjective y
    simp only [mem_ofPred_eq, S.injective.mem_set_image, hS, Submodule.starProjection_map_apply,
      T.symm_apply_apply, ← map_sub, ← map_add, T.injective.mem_set_image]
  simp only [T.injective.mem_set_image, Submodule.mem_gaussianSymmetral, T.inner_map_map, hsec,
    measureReal_def, S.stdGaussian_image]

/-- The Gaussian symmetral commutes with every linear isometry `T` that maps `F` onto itself and
fixes `u`: `S_{F,u}(T(U)) = T(S_{F,u}(U))`. -/
theorem gaussianSymmetral_image_of_map_eq (T : E ≃ₗᵢ[ℝ] E) {F : Submodule ℝ E}
    [FiniteDimensional ℝ F] {u : E} (hF : F.map (T.toLinearEquiv : E →ₗ[ℝ] E) = F) (hu : T u = u)
    (U : Set E) : F.gaussianSymmetral u (T '' U) = T '' F.gaussianSymmetral u U := by
  simpa only [hF, hu] using T.gaussianSymmetral_image F u U

end LinearIsometryEquiv
