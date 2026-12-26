/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian symmetrals

Let `E` be a finite-dimensional real inner product space with standard Gaussian measure
`γ = stdGaussian E`, let `F ⊆ E` be a subspace with standard Gaussian measure `γ_F`, and let
`u ∈ F` be a unit vector. Write `Φ = cdf (gaussianReal 0 1)` and `P_F = F.starProjection`. For
`U ⊆ E` and `x ∈ E`, the *section* of `U` over `x` is `U_x = {y ∈ F | x - P_F x + y ∈ U}`; it
depends only on the projection `x - P_F x` of `x` to `Fᗮ`, and `v_U(x) = γ_F(U_x)` is its Gaussian
measure (an outer measure when `U_x` is not measurable).

The **Gaussian symmetral** `S_{F,u}(U) = {x | Φ ⟪x, u⟫ < v_U(x)}` replaces every section of `U` by
the sublevel half-space `{y ∈ F | Φ ⟪y, u⟫ < v_U(x)}` of the same Gaussian measure: a section of
measure `v` with `0 < v < 1` becomes `{⟪y, u⟫ < Φ⁻¹(v)}`, a null section becomes empty and a full
one becomes all of `F`. For `F = ℝ e` and `u = e` this is the Ehrhard symmetral `S_e(U)`, the
symmetrisation used to prove the Gaussian isoperimetric theorem; for general `F` it is the
symmetrisation behind Ehrhard's inequality.

This file proves the basic properties of `S_{F,u}`:

* each section of `S_{F,u}(U)` has the Gaussian measure of the corresponding section of `U`, for
  every `U` and at every point, so `S_{F,u}` is idempotent;
* `S_{F,u}(U)` is measurable for measurable `U`, Lebesgue measurable for Lebesgue measurable `U`,
  and then has the Gaussian measure of `U`;
* `S_{F,u}` is monotone, and sets that agree up to a null set have symmetrals that agree up to a
  null set; in particular the symmetral of a null set is null and that of a conull set is conull;
* `S_{F,u}` commutes with every linear isometry of `E` that maps `F` onto `F` and fixes `u`;
* the half-spaces `{⟪x, u⟫ < a}` are fixed, `S_{F,u}(∅) = ∅` and `S_{F,u}(E) = E`, and the
  symmetral is empty (resp. everything) when every section is null (resp. of full measure).

Null sets of `γ` and of Lebesgue measure coincide
(`TauCeti.Probability.stdGaussian_absolutelyContinuous_volume`,
`TauCeti.Probability.volume_absolutelyContinuous_stdGaussian`), so "null" may be read for either.

## Main declarations

* `TauCeti.Probability.gaussianSymmetral` — the symmetral `S_{F,u}(U)`;
* `TauCeti.Probability.stdGaussian_section_gaussianSymmetral` — `v_{S_{F,u}(U)} = v_U`;
* `TauCeti.Probability.gaussianSymmetral_gaussianSymmetral` — idempotence;
* `TauCeti.Probability.measurableSet_gaussianSymmetral`,
  `TauCeti.Probability.nullMeasurableSet_gaussianSymmetral` — measurability;
* `TauCeti.Probability.stdGaussian_gaussianSymmetral` — `γ(S_{F,u}(U)) = γ(U)`;
* `TauCeti.Probability.gaussianSymmetral_mono`,
  `TauCeti.Probability.gaussianSymmetral_ae_eq` — monotonicity and invariance under null
  modifications;
* `TauCeti.Probability.gaussianSymmetral_image_linearIsometryEquiv` — equivariance;
* `TauCeti.Probability.gaussianSymmetral_setOf_inner_lt` — half-spaces are fixed.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Définition 1.1.
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  Amer. J. Math. 133 (2011), Section 4.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Gaussian symmetral** `S_{F,u}(U)` of a set `U ⊆ E`, for a subspace `F` and a vector `u`
(a unit vector of `F` in all applications): the points `x` with `Φ ⟪x, u⟫ < γ_F(U_x)`, where
`U_x = {y ∈ F | x - P_F x + y ∈ U}` is the section of `U` over the projection of `x` to `Fᗮ`.
Each section of Gaussian measure `v` is replaced by the sublevel half-space `{Φ ⟪y, u⟫ < v}`,
which has the same measure. For `F = ℝ e` and `u = e` this is the Ehrhard symmetral. -/
def gaussianSymmetral (F : Submodule ℝ E) (u : E) (U : Set E) : Set E :=
  {x | cdf (gaussianReal 0 1) ⟪x, u⟫ <
    (stdGaussian F {y : F | x - F.starProjection x + (y : E) ∈ U}).toReal}

variable {F : Submodule ℝ E} {u : E} {U V : Set E}

omit [BorelSpace E] in
theorem mem_gaussianSymmetral {x : E} :
    x ∈ gaussianSymmetral F u U ↔ cdf (gaussianReal 0 1) ⟪x, u⟫ <
      (stdGaussian F {y : F | x - F.starProjection x + (y : E) ∈ U}).toReal :=
  Iff.rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Moving a point by a vector of `F` does not change the section it determines. -/
private theorem sub_starProjection_add_sub_starProjection (x : E) (y : F) :
    x - F.starProjection x + y - F.starProjection (x - F.starProjection x + y) =
      x - F.starProjection x := by
  rw [map_add, map_sub, Submodule.starProjection_mem_subspace_eq_self,
    F.starProjection_eq_self_iff.2 (F.starProjection_apply_mem x)]
  abel

omit [MeasurableSpace E] [BorelSpace E] in
/-- The point `x - P_F x + y` has the coordinate `⟪y, u⟫` along a vector `u ∈ F`. -/
private theorem inner_sub_starProjection_add (hu : u ∈ F) (x : E) (y : F) :
    ⟪x - F.starProjection x + y, u⟫ = ⟪(y : E), u⟫ := by
  rw [inner_add_left, F.inner_left_of_mem_orthogonal hu (F.sub_starProjection_mem_orthogonal x),
    zero_add]

/-- **The symmetral preserves the measures of the sections.** For a unit vector `u ∈ F`, every
section of `S_{F,u}(U)` has the Gaussian measure of the section of `U` over the same point. No
measurability of `U` is needed: the section of `S_{F,u}(U)` over `x` is the sublevel set
`{Φ ⟪y, u⟫ < γ_F(U_x)}`, and the level `Φ ⟪y, u⟫` is uniformly distributed on `[0, 1]`. -/
@[simp]
theorem stdGaussian_section_gaussianSymmetral (hu : u ∈ F) (hu1 : ‖u‖ = 1) (U : Set E) (x : E) :
    stdGaussian F {y : F | x - F.starProjection x + (y : E) ∈ gaussianSymmetral F u U} =
      stdGaussian F {y : F | x - F.starProjection x + (y : E) ∈ U} := by
  set v := (stdGaussian F {y : F | x - F.starProjection x + (y : E) ∈ U}).toReal
  have hsec : {y : F | x - F.starProjection x + (y : E) ∈ gaussianSymmetral F u U} =
      {y : F | cdf (gaussianReal 0 1) ⟪y, (⟨u, hu⟩ : F)⟫ < v} := by
    ext y
    simp only [mem_ofPred_eq, mem_gaussianSymmetral, inner_sub_starProjection_add hu,
      sub_starProjection_add_sub_starProjection, Submodule.coe_inner]
    -- the right-hand side is `v` by definition
    rfl
  have hv : v ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [hsec, stdGaussian_setOf_cdf_inner_lt (by simpa using hu1) hv,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The Gaussian symmetral is idempotent.** -/
@[simp]
theorem gaussianSymmetral_gaussianSymmetral (hu : u ∈ F) (hu1 : ‖u‖ = 1) (U : Set E) :
    gaussianSymmetral F u (gaussianSymmetral F u U) = gaussianSymmetral F u U := by
  ext x
  rw [mem_gaussianSymmetral, mem_gaussianSymmetral, stdGaussian_section_gaussianSymmetral hu hu1]

omit [BorelSpace E] in
/-- **The Gaussian symmetral is monotone.** -/
theorem gaussianSymmetral_mono (h : U ⊆ V) : gaussianSymmetral F u U ⊆ gaussianSymmetral F u V :=
  fun _ hx ↦ mem_gaussianSymmetral.2 <| (mem_gaussianSymmetral.1 hx).trans_le <|
    ENNReal.toReal_mono (measure_ne_top _ _) <| measure_mono fun _ hy ↦ h hy

/-- The Gaussian symmetral of a measurable set is measurable. -/
theorem measurableSet_gaussianSymmetral (F : Submodule ℝ E) (u : E) (hU : MeasurableSet U) :
    MeasurableSet (gaussianSymmetral F u U) := by
  have hs : MeasurableSet {p : E × F | p.1 - F.starProjection p.1 + (p.2 : E) ∈ U} :=
    hU.preimage (by fun_prop)
  exact measurableSet_lt ((cdf (gaussianReal 0 1)).mono.measurable.comp (by fun_prop))
    (measurable_measure_prodMk_left hs).ennreal_toReal

omit [MeasurableSpace E] [BorelSpace E] in
/-- On `Fᗮ` the section of a set over `z` is its translate by `-z`, read in `F`. -/
private theorem setOf_add_mem_eq (z : Fᗮ) (A : Set E) :
    {y : F | (y : E) + z ∈ A} = {y : F | (z : E) - F.starProjection z + (y : E) ∈ A} := by
  rw [F.starProjection_apply_eq_zero_iff.2 z.property, sub_zero]
  simp_rw [add_comm]

/-- **Sets that agree up to a Gaussian null set have Gaussian symmetrals that agree up to a
Gaussian null set.** Almost every section of the two sets differs only on a null set. -/
theorem gaussianSymmetral_ae_eq (h : U =ᵐ[stdGaussian E] V) (F : Submodule ℝ E) (u : E) :
    gaussianSymmetral F u U =ᵐ[stdGaussian E] gaussianSymmetral F u V := by
  -- A measurable null set `N` containing the points where `U` and `V` differ.
  set N := toMeasurable (stdGaussian E) {x | ¬(x ∈ U ↔ x ∈ V)}
  have hN : stdGaussian E N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  -- By Fubini along `E = F ⊕ Fᗮ`, almost every section of `N` is null.
  have hsec : ∀ᵐ (z : Fᗮ) ∂(stdGaussian Fᗮ), stdGaussian F {y : F | (y : E) + z ∈ N} = 0 := by
    have hmeas : Measurable fun z : Fᗮ ↦ stdGaussian F {y : F | (y : E) + z ∈ N} :=
      measurable_measure_prodMk_right
        (hNm.preimage (f := fun p : F × Fᗮ ↦ (p.1 : E) + p.2) (by fun_prop))
    rw [F.stdGaussian_eq_lintegral_stdGaussian_section hNm, lintegral_eq_zero_iff hmeas] at hN
    exact hN
  -- Over such a point the sections of `U` and `V` agree up to a null set.
  refine ae_iff.2 <| measure_mono_null (fun x hx ↦ ?_) <|
    (Fᗮ.stdGaussian_preimage_orthogonalProjectionOnto _).trans (ae_iff.1 hsec)
  by_contra hx'
  simp only [mem_preimage, mem_ofPred_eq, not_not] at hx'
  have hz : (Fᗮ.orthogonalProjectionOnto x : E) = x - F.starProjection x := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val]
  have hae : {y : F | x - F.starProjection x + (y : E) ∈ U} =ᵐ[stdGaussian F]
      {y : F | x - F.starProjection x + (y : E) ∈ V} := by
    refine measure_mono_null (fun y hy ↦ ?_) hx'
    rw [mem_ofPred_eq, hz, add_comm]
    exact subset_toMeasurable _ _ hy
  exact hx (by rw [mem_gaussianSymmetral, mem_gaussianSymmetral, measure_congr hae])

/-- The Gaussian symmetral of a Lebesgue measurable set is Lebesgue measurable. -/
theorem nullMeasurableSet_gaussianSymmetral (F : Submodule ℝ E) (u : E)
    (hU : NullMeasurableSet U volume) : NullMeasurableSet (gaussianSymmetral F u U) volume := by
  have hUγ := hU.mono_ac stdGaussian_absolutelyContinuous_volume
  exact ((measurableSet_gaussianSymmetral F u (measurableSet_toMeasurable _ U)).nullMeasurableSet
    |>.congr (gaussianSymmetral_ae_eq hUγ.toMeasurable_ae_eq F u)).mono_ac
    volume_absolutelyContinuous_stdGaussian

/-- **The Gaussian symmetral preserves Gaussian measure.** For a unit vector `u ∈ F` and a
Lebesgue measurable set `U`, `γ(S_{F,u}(U)) = γ(U)`: integrate the section identity
`stdGaussian_section_gaussianSymmetral` over `Fᗮ`. -/
theorem stdGaussian_gaussianSymmetral (hu : u ∈ F) (hu1 : ‖u‖ = 1)
    (hU : NullMeasurableSet U volume) :
    stdGaussian E (gaussianSymmetral F u U) = stdGaussian E U := by
  have hUγ := hU.mono_ac stdGaussian_absolutelyContinuous_volume
  set U' := toMeasurable (stdGaussian E) U
  have hU' : MeasurableSet U' := measurableSet_toMeasurable _ U
  rw [← measure_congr hUγ.toMeasurable_ae_eq,
    ← measure_congr (gaussianSymmetral_ae_eq hUγ.toMeasurable_ae_eq F u),
    F.stdGaussian_eq_lintegral_stdGaussian_section (measurableSet_gaussianSymmetral F u hU'),
    F.stdGaussian_eq_lintegral_stdGaussian_section hU']
  refine lintegral_congr fun z ↦ ?_
  rw [setOf_add_mem_eq, setOf_add_mem_eq, stdGaussian_section_gaussianSymmetral hu hu1]

omit [BorelSpace E] in
/-- If every section of `U` over `Fᗮ` is Gaussian null, the Gaussian symmetral of `U` is empty. -/
theorem gaussianSymmetral_eq_empty (h : ∀ z : Fᗮ, stdGaussian F {y : F | (z : E) + y ∈ U} = 0)
    (u : E) : gaussianSymmetral F u U = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hz := h (Fᗮ.orthogonalProjectionOnto x)
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val] at hz
  rw [mem_gaussianSymmetral, hz, ENNReal.toReal_zero] at hx
  exact (cdf_nonneg _ _).not_gt hx

omit [BorelSpace E] in
/-- If every section of `U` over `Fᗮ` has full Gaussian measure, the Gaussian symmetral of `U` is
the whole space. -/
theorem gaussianSymmetral_eq_univ (h : ∀ z : Fᗮ, stdGaussian F {y : F | (z : E) + y ∈ U} = 1)
    (u : E) : gaussianSymmetral F u U = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  have hz := h (Fᗮ.orthogonalProjectionOnto x)
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val] at hz
  rw [mem_gaussianSymmetral, hz, ENNReal.toReal_one]
  exact cdf_gaussianReal_lt_one 0 one_ne_zero _

omit [BorelSpace E] in
/-- The Gaussian symmetral of the empty set is empty. -/
@[simp]
theorem gaussianSymmetral_empty (F : Submodule ℝ E) (u : E) :
    gaussianSymmetral F u (∅ : Set E) = ∅ :=
  gaussianSymmetral_eq_empty (fun _ ↦ by simp) u

omit [BorelSpace E] in
/-- The Gaussian symmetral of the whole space is the whole space. -/
@[simp]
theorem gaussianSymmetral_univ (F : Submodule ℝ E) (u : E) :
    gaussianSymmetral F u (univ : Set E) = univ :=
  gaussianSymmetral_eq_univ (fun _ ↦ by simp) u

/-- The Gaussian symmetral of a Gaussian null set is a Gaussian null set. -/
theorem stdGaussian_gaussianSymmetral_eq_zero (h : stdGaussian E U = 0) (F : Submodule ℝ E)
    (u : E) : stdGaussian E (gaussianSymmetral F u U) = 0 := by
  have hae := gaussianSymmetral_ae_eq (ae_eq_empty.2 h) F u
  rw [gaussianSymmetral_empty] at hae
  exact ae_eq_empty.1 hae

/-- The Gaussian symmetral of a set of full Gaussian measure has full Gaussian measure: if `Uᶜ`
is null then so is the complement of `S_{F,u}(U)`. For a Lebesgue measurable `U` the hypothesis
is `γ(U) = 1`. -/
theorem stdGaussian_compl_gaussianSymmetral_eq_zero (h : stdGaussian E Uᶜ = 0)
    (F : Submodule ℝ E) (u : E) : stdGaussian E (gaussianSymmetral F u U)ᶜ = 0 := by
  have hae := gaussianSymmetral_ae_eq (ae_eq_univ.2 h) F u
  rw [gaussianSymmetral_univ] at hae
  exact ae_eq_univ.1 hae

/-- **Half-spaces are fixed.** For a unit vector `u ∈ F`, the half-space `{⟪x, u⟫ < a}` is its
own Gaussian symmetral: each of its sections is the half-space `{⟪y, u⟫ < a}` of `F`, of Gaussian
measure `Φ(a)`. -/
@[simp]
theorem gaussianSymmetral_setOf_inner_lt (hu : u ∈ F) (hu1 : ‖u‖ = 1) (a : ℝ) :
    gaussianSymmetral F u {x | ⟪x, u⟫ < a} = {x | ⟪x, u⟫ < a} := by
  ext x
  have hsec : {y : F | x - F.starProjection x + (y : E) ∈ {x : E | ⟪x, u⟫ < a}} =
      {y : F | ⟪y, (⟨u, hu⟩ : F)⟫ < a} := by
    ext y
    simp only [mem_ofPred_eq, inner_sub_starProjection_add hu, Submodule.coe_inner]
  rw [mem_gaussianSymmetral, hsec, ← measureReal_def,
    measureReal_stdGaussian_setOf_inner_lt (by simpa using hu1),
    (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt, mem_ofPred_eq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear isometry `T` of `E` with `T(F) = F` commutes with the orthogonal projection onto
`F`. -/
private theorem starProjection_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E)
    (hF : F.map (T.toLinearEquiv : E →ₗ[ℝ] E) = F) (x : E) :
    F.starProjection (T x) = T (F.starProjection x) := by
  conv_lhs => rw [← hF]
  rw [Submodule.starProjection_map_apply, T.symm_apply_apply]

/-- **Equivariance.** A linear isometry `T` of `E` that maps `F` onto `F` and fixes `u`
commutes with the Gaussian symmetral: `S_{F,u}(T(U)) = T(S_{F,u}(U))`. -/
theorem gaussianSymmetral_image_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E)
    (hF : F.map (T.toLinearEquiv : E →ₗ[ℝ] E) = F) (hTu : T u = u) (U : Set E) :
    gaussianSymmetral F u (T '' U) = T '' gaussianSymmetral F u U := by
  -- `T⁻¹` restricts to a linear isometry of `F`, which preserves `γ_F`.
  have hF' : F.map (T.symm.toLinearEquiv : E →ₗ[ℝ] E) = F :=
    (Submodule.map_symm_eq_iff T.toLinearEquiv).2 hF
  let S : F ≃ₗᵢ[ℝ] F := (T.symm.submoduleMap F).trans (LinearIsometryEquiv.ofEq _ _ hF')
  have hS (y : F) : (S y : E) = T.symm y := rfl
  have hpre (A : Set F) : stdGaussian F (S ⁻¹' A) = stdGaussian F A := by
    conv_rhs => rw [← stdGaussian_map S]
    exact (S.toHomeomorph.toMeasurableEquiv.map_apply A).symm
  have hsec (x : E) : {y : F | T x - F.starProjection (T x) + (y : E) ∈ T '' U} =
      S ⁻¹' {y : F | x - F.starProjection x + (y : E) ∈ U} := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, hS, T.image_eq_preimage_symm,
      starProjection_linearIsometryEquiv T hF, ← map_sub, map_add, T.symm_apply_apply]
  ext x
  obtain ⟨x, rfl⟩ := T.surjective x
  rw [T.image_eq_preimage_symm (gaussianSymmetral F u U), mem_preimage, T.symm_apply_apply,
    mem_gaussianSymmetral, mem_gaussianSymmetral, hsec, hpre, ← hTu, T.inner_map_map, hTu]

end TauCeti.Probability
