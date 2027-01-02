/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature.Fiber
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The canonical variation of a Riemannian submersion

For a Riemannian submersion `f : M → N`, the canonical variation multiplies the metric
on the fibres by a positive constant `c` and keeps both the horizontal distribution and
its metric fixed. In particular, shrinking lengths in the fibres by `ε` means taking
`c = ε²`. This is the deformation used to produce positive scalar curvature on bundles
with fibres of positive scalar curvature.

The bracket identity `starProjection_ker_mlieBracket` determines O'Neill's tensor `A` on
horizontal pairs. The sum in `oneillANormSq_eq_sum` thus scales by `c`. The Koszul
formula controls the second fundamental form `T` of the fibres, so total geodesicity persists.
For a local isometric fibre parametrization with `T` vanishing near the evaluation point,
`scalarCurvature_canonicalVariation` combines the submersion formula
`scalarCurvature_eq_add_scalarCurvature_sub_oneillANormSq` with
`Bundle.ContMDiffRiemannianMetric.scalarCurvature_rescale_const` on the fibre.

We use the affine expression `c g + (1 - c) f* g_N` for the metric. Its positivity for
`c > 1` uses the fact that the differential of a Riemannian submersion decreases norms.

## References

* A. L. Besse, *Einstein Manifolds*, Chapter 9, The canonical variation.
* B. O'Neill, *The fundamental equations of a submersion*, Michigan Math. J. 13 (1966),
  459–469.
-/

public section

open Bundle ContMDiffRiemannianMetric Filter Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f) {c : ℝ} (hc : 0 < c)

private def variationForm (c : ℝ) :
    Manifold.BilinearSection I E (TangentSpace I : M → Type _) ℝ ∞ :=
  let g := ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let b := ofIsContMDiffRiemannianBundle (IB := J) (n := ∞) (F := F)
    (V := fun y : N ↦ TangentSpace J y)
  c • g.toBilinearSection + (1 - c) •
    (⟨fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((b.inner (f x)).comp (mfderiv I J f x)),
      fun x ↦ b.contMDiffAt_pullback ((h.isSubmersion.contMDiff x).of_le (by simp))⟩ :
      Manifold.BilinearSection I E (TangentSpace I : M → Type _) ℝ ∞)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem variationForm_apply (c : ℝ) (x : M) (u v : TangentSpace I x) :
    h.variationForm c x u v =
      c * ⟪u, v⟫_ℝ + (1 - c) * ⟪mfderiv I J f x u, mfderiv I J f x v⟫_ℝ := by
  let g := ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  -- Section addition, scalar multiplication and precomposition evaluate pointwise.
  exact congrArg₂ (· + ·)
    (congrArg (c * ·) ((g.toBilinearSection_apply x u v).trans
      (ofIsContMDiffRiemannianBundle_inner_eq_inner x u v)))
    (congrArg ((1 - c) * ·) (ofIsContMDiffRiemannianBundle_inner_eq_inner
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
      _ (mfderiv I J f x u) (mfderiv I J f x v)))

/-- The canonical variation of a Riemannian submersion, with the vertical metric scaled by
`c > 0` and the horizontal metric unchanged. -/
def canonicalVariation : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  ofPositiveDefiniteSection (h.variationForm c) (by
    refine (Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(Manifold.mem_symmetricBilinearSections _).2 fun x u v ↦ ?_, fun x v hv ↦ ?_⟩
    · rw [variationForm_apply, variationForm_apply, real_inner_comm u v,
        real_inner_comm (mfderiv I J f x u)]
    · rw [variationForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hle := pow_le_pow_left₀ (norm_nonneg _) (h.norm_mfderiv_le x v) 2
      rcases hle.eq_or_lt with he | hl
      · rw [he]
        nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
      · nlinarith [mul_pos hc (sub_pos.mpr hl), sq_nonneg ‖mfderiv I J f x v‖])

omit [FiniteDimensional ℝ F] in
/-- The canonical variation as an affine combination of the original and pulled-back forms. -/
@[simp]
theorem canonicalVariation_inner (x : M) (u v : TangentSpace I x) :
    (h.canonicalVariation hc).inner x u v =
      c * ⟪u, v⟫_ℝ + (1 - c) * ⟪mfderiv I J f x u, mfderiv I J f x v⟫_ℝ := by
  rw [canonicalVariation, ofPositiveDefiniteSection_inner, variationForm_apply]

omit [FiniteDimensional ℝ F] in
/-- For a positive `C^n` scale function with `n ≤ ∞`, the canonical variation is jointly
`C^n` in the parameter and the point, including for models with corners. -/
theorem contMDiff_canonicalVariation
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace K Q]
    {n : ℕ∞ω} (hn : n ≤ ∞) {a : Q → ℝ} (ha : ContMDiff L 𝓘(ℝ) n a) (ha₀ : ∀ q, 0 < a q) :
    ContMDiff (L.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      fun z : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) z.2
        ((h.canonicalVariation (ha₀ z.1)).inner z.2) := by
  have hs : ContMDiff (L.prod I) I n (Prod.snd : Q × M → M) := contMDiff_snd
  have ht : ContMDiff (L.prod I) 𝓘(ℝ) n (fun z : Q × M ↦ a z.1) :=
    ha.comp contMDiff_fst
  have h₁ := ht.smul_totalSpace (((h.variationForm 1).contMDiff.of_le hn).comp hs)
  have h₀ := (contMDiff_const (c := (1 : ℝ)) |>.sub ht).smul_totalSpace
    (((h.variationForm 0).contMDiff.of_le hn).comp hs)
  refine (h₁.add_sectionAlong h₀).congr fun z ↦ ?_
  congr 1
  let : ∀ y : M, ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  let : ∀ y : M, ContinuousConstSMul ℝ (TangentSpace I y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  ext u v
  simp [variationForm_apply]

omit [FiniteDimensional ℝ F] in
/-- On a boundaryless manifold the canonical variation depends continuously on the positive
vertical scale for the chart C∞ topology. -/
theorem continuous_canonicalVariation [I.Boundaryless] :
    letI := chartCInftyTopology (I := I) (M := M)
    Continuous fun c : Set.Ioi (0 : ℝ) ↦ h.canonicalVariation c.property := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
  exact continuous_chartCInftyTopology_of_contMDiff (P := U) (I' := 𝓘(ℝ))
    (g := fun c ↦ h.canonicalVariation c.property)
    (h.contMDiff_canonicalVariation le_rfl contMDiff_subtypeVal fun c ↦ c.property)

omit [FiniteDimensional ℝ F] in
/-- At scale one the canonical variation is the original metric. -/
@[simp]
theorem canonicalVariation_one :
    h.canonicalVariation one_pos = ofIsContMDiffRiemannianBundle := by
  ext x u v
  rw [canonicalVariation_inner, ofIsContMDiffRiemannianBundle_inner_eq_inner]
  ring

omit [FiniteDimensional ℝ F] in
/-- A pairing with a vertical vector scales by the vertical metric factor. -/
theorem canonicalVariation_inner_of_mem_ker {x : M} {u : TangentSpace I x}
    (hu : u ∈ (mfderiv I J f x).ker) (v : TangentSpace I x) :
    (h.canonicalVariation hc).inner x u v = c * ⟪u, v⟫_ℝ := by
  have hz : mfderiv I J f x u = 0 := LinearMap.mem_ker.mp hu
  simp [hz]

omit [FiniteDimensional ℝ F] in
/-- A pairing with a horizontal vector is unchanged. -/
theorem canonicalVariation_inner_of_mem_orthogonal_ker {x : M} {u : TangentSpace I x}
    (hu : u ∈ (mfderiv I J f x).kerᗮ) (v : TangentSpace I x) :
    (h.canonicalVariation hc).inner x u v = ⟪u, v⟫_ℝ := by
  have : FiniteDimensional ℝ F := .of_surjective (mfderiv I J f x).toLinearMap
    (h.isSubmersion.surjective_mfderiv (by simp) x)
  rw [canonicalVariation_inner, ← h.inner_horizontalLift_left,
    h.horizontalLift_mfderiv_of_mem x hu]
  ring

omit [FiniteDimensional ℝ F] in
/-- The canonical variation preserves the horizontal spaces. -/
@[simp]
theorem mem_orthogonal_ker_canonicalVariation_iff (x : M) (v : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(h.canonicalVariation hc).toRiemannianMetric⟩;
      v ∈ (mfderiv I J f x).kerᗮ) ↔ v ∈ (mfderiv I J f x).kerᗮ := by
  simp only [Submodule.mem_orthogonal]
  refine forall_congr' fun u ↦ forall_congr' fun hu ↦ ?_
  rw [(h.canonicalVariation hc).inner_eq, h.canonicalVariation_inner_of_mem_ker hc hu,
    mul_eq_zero, or_iff_right hc.ne']

omit [FiniteDimensional ℝ F] in
/-- The projection is a Riemannian submersion at every positive vertical scale. -/
theorem isRiemannianSubmersion_canonicalVariation :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
    IsRiemannianSubmersion I J f := by
  have hs := h.isSubmersion
  have he := h.mem_orthogonal_ker_canonicalVariation_iff hc
  have hi (x : M) (v : TangentSpace I x) (hv : v ∈ (mfderiv I J f x).kerᗮ) :=
    (h.canonicalVariation_inner_of_mem_orthogonal_ker hc hv v).trans (real_inner_self_eq_norm_sq v)
  have hn := h.norm_mfderiv
  let g := h.canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  refine ⟨hs, fun x v hv ↦ ?_⟩
  have hor := (he x v).mp hv
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [g.norm_sq, hi x v hor, hn x v hor]

/-- Horizontal lifting is independent of the vertical scale. -/
@[simp]
theorem horizontalLift_canonicalVariation (x : M) (v : TangentSpace J (f x)) :
    (let h' := h.isRiemannianSubmersion_canonicalVariation hc
     letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
       ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
     h'.horizontalLift x v) = h.horizontalLift x v := by
  rw [h.eq_horizontalLift_iff, ← h.mem_orthogonal_ker_canonicalVariation_iff hc]
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
  exact ⟨h'.horizontalLift_mem_orthogonal_ker x v, h'.mfderiv_horizontalLift x v⟩

omit [FiniteDimensional ℝ F] in
/-- The vertical projection does not depend on the scale. -/
@[simp]
theorem starProjection_ker_canonicalVariation (x : M) (v : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(h.canonicalVariation hc).toRiemannianMetric⟩;
      (mfderiv I J f x).ker.starProjection v) = (mfderiv I J f x).ker.starProjection v := by
  have : FiniteDimensional ℝ F := .of_surjective (mfderiv I J f x).toLinearMap
    (h.isSubmersion.surjective_mfderiv (by simp) x)
  have he := h.starProjection_ker_add_horizontalLift_mfderiv x v
  have hl := h.horizontalLift_canonicalVariation hc x (mfderiv I J f x v)
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
  have he' := h'.starProjection_ker_add_horizontalLift_mfderiv x v
  rw [hl] at he'
  exact add_right_cancel (he'.trans he.symm)

/-- The canonical variation preserves O'Neill's tensor `A` whenever its second argument
is horizontal. Only the horizontal component of the first argument contributes. -/
theorem oneillA_canonicalVariation_of_mem_orthogonal_ker {x : M} (u : TangentSpace I x)
    {v : TangentSpace I x} (hv : v ∈ (mfderiv I J f x).kerᗮ) :
    (let h' := h.isRiemannianSubmersion_canonicalVariation hc
     letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
       ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
     h'.oneillA x u v) = h.oneillA x u v := by
  obtain ⟨X, hX, hXx, hXh⟩ := h.exists_mdifferentiableAt_mem_orthogonal_ker
    (h.horizontalLift_mem_orthogonal_ker x (mfderiv I J f x u))
  obtain ⟨Y, hY, rfl, hYh⟩ := h.exists_mdifferentiableAt_mem_orthogonal_ker hv
  have hX' y := (h.mem_orthogonal_ker_canonicalVariation_iff hc y _).mpr (hXh y)
  have hY' y := (h.mem_orthogonal_ker_canonicalVariation_iff hc y _).mpr (hYh y)
  have he := (h.starProjection_ker_canonicalVariation hc x _).trans
    (h.starProjection_ker_mlieBracket hX hY (.of_forall hXh) (.of_forall hYh))
  rw [hXx, h.horizontalLift_mfderiv, h.oneillA_starProjection_orthogonal_ker] at he
  have hl := h.horizontalLift_canonicalVariation hc x (mfderiv I J f x u)
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
  have he' := h'.starProjection_ker_mlieBracket hX hY (.of_forall hX') (.of_forall hY')
  rw [hXx, ← hl, h'.horizontalLift_mfderiv, h'.oneillA_starProjection_orthogonal_ker] at he'
  exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) (he'.symm.trans he)

/-- The squared norm of O'Neill's horizontal tensor scales by the vertical metric factor. -/
@[simp]
theorem oneillANormSq_canonicalVariation (x : M) :
    (let h' := h.isRiemannianSubmersion_canonicalVariation hc
     letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
       ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
     h'.oneillANormSq x) = c * h.oneillANormSq x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace J (f x))
  have hm i := h.horizontalLift_mem_orthogonal_ker x (b i)
  have ha i j := h.oneillA_canonicalVariation_of_mem_orthogonal_ker hc
    (h.horizontalLift x (b i)) (hm j)
  have hv i j := h.canonicalVariation_inner_of_mem_ker hc
    (h.oneillA_apply_mem_ker (h.horizontalLift x (b i)) (hm j))
    (h.oneillA x (h.horizontalLift x (b i)) (h.horizontalLift x (b j)))
  have hn (v : TangentSpace I x) := real_inner_self_eq_norm_sq v
  have hl := h.horizontalLift_canonicalVariation hc x
  rw [h.oneillANormSq_eq_sum x b]
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let g := h.canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [h'.oneillANormSq_eq_sum x b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [hl]
  rw [ha, g.norm_sq, hv, hn]

/-! ### The second fundamental form of the fibres -/

variable {x : M}

private theorem inner_oneillT_canonicalVariation_of_mem_ker (u : TangentSpace I x)
    {v z : TangentSpace I x} (hv₀ : v ∈ (mfderiv I J f x).ker)
    (hz₀ : z ∈ (mfderiv I J f x).kerᗮ) :
    ⟪z, (let h' := h.isRiemannianSubmersion_canonicalVariation hc
         letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
           ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
         h'.oneillT x u v)⟫_ℝ = c * ⟪z, h.oneillT x u v⟫_ℝ := by
  obtain ⟨U, hU, hUx, hu⟩ := h.exists_mdifferentiableAt_mem_ker
    (Submodule.starProjection_apply_mem (mfderiv I J f x).ker u)
  obtain ⟨V, hV, rfl, hv⟩ := h.exists_mdifferentiableAt_mem_ker hv₀
  obtain ⟨Z, hZ, rfl, hz⟩ := h.exists_mdifferentiableAt_mem_orthogonal_ker hz₀
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  have ht := h.two_inner_oneillT_of_eventually_mem_orthogonal_ker hU hV hZ
    (hu x) (hv x) (.of_forall hz)
  conv_lhs at ht => rw [hUx, h.oneillT_starProjection_ker]
  rw [mul_left_comm, ht, ← h.canonicalVariation_inner_of_mem_orthogonal_ker hc (hz x)]
  have hp := h.starProjection_ker_canonicalVariation hc x u
  let g := h.canonicalVariation hc
  have hUV : (fun y ↦ g.inner y (U y) (V y)) = c • (fun y ↦ ⟪U y, V y⟫_ℝ) :=
    funext fun y ↦ h.canonicalVariation_inner_of_mem_ker hc (hu y) _
  have hVZ := h.canonicalVariation_inner_of_mem_ker hc (hv x) (mlieBracket I U Z x)
  have hUZ := h.canonicalVariation_inner_of_mem_ker hc (hu x) (mlieBracket I V Z x)
  have hz' y := (h.mem_orthogonal_ker_canonicalVariation_iff hc y _).mpr (hz y)
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have he := h'.two_inner_oneillT_of_eventually_mem_orthogonal_ker hU hV hZ
    (hu x) (hv x) (.of_forall hz')
  conv_lhs at he => rw [hUx, ← hp, h'.oneillT_starProjection_ker]
  simp only [g.inner_eq] at he
  rw [he, hVZ, hUZ]
  simp only [hUV, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  ring

/-- O'Neill's tensor `T` scales by `c` whenever its second argument is vertical.
Only the vertical component of the first argument contributes. -/
theorem oneillT_canonicalVariation_of_mem_ker (u : TangentSpace I x) {v : TangentSpace I x}
    (hv : v ∈ (mfderiv I J f x).ker) :
    (let h' := h.isRiemannianSubmersion_canonicalVariation hc
     letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
       ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
     h'.oneillT x u v) = c • h.oneillT x u v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, real_inner_smul_right, sub_eq_zero]
  apply h.inner_oneillT_canonicalVariation_of_mem_ker hc u hv
  refine sub_mem ?_ (Submodule.smul_mem _ c (h.oneillT_apply_mem_orthogonal_ker u hv))
  rw [← h.mem_orthogonal_ker_canonicalVariation_iff hc]
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
  exact h'.oneillT_apply_mem_orthogonal_ker u hv

/-- The fibres are totally geodesic for the varied metric exactly when they are for the
original metric, pointwise. -/
@[simp]
theorem oneillT_canonicalVariation_eq_zero_iff :
    (let h' := h.isRiemannianSubmersion_canonicalVariation hc
     letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
       ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
     h'.oneillT x = 0) ↔ h.oneillT x = 0 := by
  rw [h.oneillT_eq_zero_iff]
  have ht := h.oneillT_canonicalVariation_of_mem_ker hc (x := x)
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(h.canonicalVariation hc).toRiemannianMetric⟩
  rw [h'.oneillT_eq_zero_iff]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦
    forall_congr' fun _ ↦ forall_congr' fun hv ↦ ?_
  rw [ht u hv, smul_eq_zero, or_iff_right hc.ne']

/-! ### Scalar curvature -/

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {j : P → M} {z : P} {U : Set P}

omit [FiniteDimensional ℝ F] in
/-- The form induced by a map locally contained in a fibre scales by the vertical factor. -/
theorem canonicalVariation_inner_mfderiv_of_eventually_eq
    (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (v w : TangentSpace I' z) :
    (h.canonicalVariation hc).inner (j z) (mfderiv I' I j z v) (mfderiv I' I j z w) =
      c * ⟪mfderiv I' I j z v, mfderiv I' I j z w⟫_ℝ := by
  have hv : mfderiv I' I j z v ∈ (mfderiv I J f (j z)).ker :=
    range_mfderiv_le_ker_mfderiv_of_eventually_eq hfj ⟨v, rfl⟩
  exact h.canonicalVariation_inner_of_mem_ker hc hv _

variable [IsManifold I' ∞ P] [FiniteDimensional ℝ E'] [T2Space M] [T2Space N] [T2Space P]
  {gP : ContMDiffRiemannianMetric I' ∞ E' (fun y : P ↦ TangentSpace I' y)}

/-- **Scalar curvature of the canonical variation.** Let `j` locally parametrize the fibre
through `j z` isometrically for the original metric, and suppose that the fibres are totally
geodesic near `j z`. Then the base term stays fixed, the fibre term scales by `c⁻¹`, and
the subtracted squared norm of the horizontal tensor scales by `c`. -/
theorem scalarCurvature_canonicalVariation (hU : IsOpen U) (hzU : z ∈ U)
    (hj : ContMDiffOn I' I 3 j U)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace I' y,
      gP.inner y v w = ⟪mfderiv I' I j y v, mfderiv I' I j y w⟫_ℝ)
    (hfj : ∀ᶠ w in 𝓝 z, f (j w) = f (j z))
    (hker : (mfderiv I J f (j z)).ker ≤ (mfderiv I' I j z).range)
    (hT : ∀ᶠ y in 𝓝 (j z), h.oneillT y = 0) :
    (h.canonicalVariation hc).scalarCurvature (j z) =
      (CovariantDerivative.leviCivitaConnection J N).scalarCurvature (f (j z)) +
        c⁻¹ * gP.scalarCurvature z - c * h.oneillANormSq (j z) := by
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp hfj
  let g := h.canonicalVariation hc
  let p := gP.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hp (y) (hy : y ∈ U ∩ W) (v w : TangentSpace I' y) :
      p.inner y v w = g.inner (j y) (mfderiv I' I j y v) (mfderiv I' I j y w) := by
    have he : ∀ᶠ a in 𝓝 y, f (j a) = f (j y) :=
      (hWo.eventually_mem hy.2).mono fun _ ha ↦ (hW ha).trans (hW hy.2).symm
    rw [h.canonicalVariation_inner_mfderiv_of_eventually_eq hc he, rescale_inner, hg y hy.1]
  have ht := hT.mono fun y hy ↦ (h.oneillT_canonicalVariation_eq_zero_iff hc).mpr hy
  have ha := h.oneillANormSq_canonicalVariation hc (j z)
  rw [← ha, ← gP.scalarCurvature_rescale_const hc, scalarCurvature_def, scalarCurvature_def]
  let h' := h.isRiemannianSubmersion_canonicalVariation hc
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : P ↦ TangentSpace I' y) := ⟨p.toRiemannianMetric⟩
  refine h'.scalarCurvature_eq_add_scalarCurvature_sub_oneillANormSq
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I')
    (hU.inter hWo) ⟨hzU, hzW⟩
    (hj.mono Set.inter_subset_left) ?_ hfj hker ht
  intro y hy v w
  rw [p.inner_eq, g.inner_eq, hp y hy]

end TauCeti.IsRiemannianSubmersion
