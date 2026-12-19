/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Lipschitz
public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Rescale
public import TauCeti.Geometry.Manifold.Riemannian.LipschitzFilling
import TauCeti.Analysis.Normed.Module.Ball.AnnulusGluing

/-!
# Filling area

Let `γ` be a map from the unit sphere of a finite-dimensional real inner product space `F` to a
manifold `M` with a Riemannian metric and an extended distance. A *Lipschitz filling* of `γ` is a
map `F → M` that is Lipschitz on the closed unit ball and restricts to `γ` on the unit sphere. The
*filling area* of `γ` is the infimum of the parametric areas of its Lipschitz fillings, and `∞`
when there are none.

When `F` is a plane and the distance on `M` is the Riemannian distance, `γ` is a loop parametrized
by the unit circle, its Lipschitz fillings are its Lipschitz spanning disks with the given boundary
parametrization, and `TauCeti.fillingArea I γ` is the filling functional `Fill_g(γ)` of Morgan and
Tian, §18.3. It is the quantity whose maximum over
a family of nullhomotopic loops gives the width of the family.

## Main definitions

* `TauCeti.IsLipschitzFilling γ g`: the map `g` is Lipschitz on the closed unit ball and restricts
  to `γ` on the unit sphere.
* `TauCeti.fillingArea I γ`: the infimum of the parametric areas of the Lipschitz fillings of `γ`.

## Main results

* `TauCeti.fillingArea_le`, `TauCeti.le_fillingArea_iff`, `TauCeti.fillingArea_lt_iff`: comparison
  with every filling, and the existence of fillings of area arbitrarily close to the infimum.
* `TauCeti.fillingArea_le_mapDirichletEnergyOn`: in a plane, the filling area is at most the
  Dirichlet energy of every filling.
* `TauCeti.fillingArea_const`: a constant map has filling area zero.
* `TauCeti.fillingArea_comp_linearIsometryEquiv`: the filling area is invariant under
  reparametrization by a linear isometry `G ≃ₗᵢ[ℝ] F`, for example when transferring a
  filling from `ℂ` to `EuclideanSpace ℝ (Fin 2)`.
* `TauCeti.fillingArea_le_add_parametricAreaOn`: the annulus inequality: if a Lipschitz annulus
  joins `γ₀` to `γ₁`, then the filling area of `γ₁` is at most that of `γ₀` plus the area of the
  annulus.
* `TauCeti.fillingArea_lt_top_iff`: in a plane, and for a Riemannian distance, the filling area is
  finite exactly when a Lipschitz filling exists.
* `ContinuousMap.fillingArea_lt_top_iff_nullhomotopic`: a `C¹` loop has finite filling area
  exactly when it is nullhomotopic.
* `Bundle.ContMDiffRiemannianMetric.fillingArea_rescale_const`: in a plane, scaling the metric by
  a constant `c > 0` scales the filling area by `c`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), §18.3.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F]

section Filling

/-- A *Lipschitz filling* of a map `γ` from the unit sphere of `F` is a map `g : F → M` that is
Lipschitz on the closed unit ball and agrees with `γ` on the unit sphere. When `F` is a plane and
the distance on `M` is the Riemannian distance, these are the Lipschitz spanning disks of the loop
`γ` with its given boundary parametrization. -/
structure IsLipschitzFilling (γ : sphere (0 : F) 1 → M) (g : F → M) : Prop where
  /-- A filling is Lipschitz on the closed unit ball. -/
  exists_lipschitzOnWith : ∃ K, LipschitzOnWith K g (closedBall 0 1)
  /-- A filling restricts to the given map on the unit sphere. -/
  apply_eq : ∀ x : sphere (0 : F) 1, g x = γ x

/-- A constant map is a Lipschitz filling of the constant map with the same value. -/
theorem isLipschitzFilling_const (p : M) :
    IsLipschitzFilling (fun _ : sphere (0 : F) 1 ↦ p) (fun _ : F ↦ p) :=
  ⟨⟨0, (LipschitzWith.const p).lipschitzOnWith⟩, fun _ ↦ rfl⟩

/-- A linear isometry between the parameter spaces transports a Lipschitz filling. -/
theorem IsLipschitzFilling.comp_linearIsometryEquiv {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℝ F] {γ : sphere (0 : F) 1 → M}
    {g : F → M} (hg : IsLipschitzFilling γ g) (A : G ≃ₗᵢ[ℝ] F) :
    IsLipschitzFilling (fun x : sphere (0 : G) 1 ↦ γ ⟨A x, by simp⟩) (g ∘ A) := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  refine ⟨⟨K * 1, hK.comp A.lipschitzWith.lipschitzOnWith fun x hx ↦ ?_⟩,
    fun x ↦ hg.apply_eq ⟨A x, _⟩⟩
  simpa using hx

/-- A map Lipschitz on a filling's image sends it to a Lipschitz filling of the image boundary. -/
theorem IsLipschitzFilling.postcomp {N : Type*} [PseudoEMetricSpace N]
    {γ : sphere (0 : F) 1 → M} {f : F → M} (hf : IsLipschitzFilling γ f)
    {g : M → N} {K : ℝ≥0} (hg : LipschitzOnWith K g (f '' closedBall 0 1)) :
    IsLipschitzFilling (g ∘ γ) (g ∘ f) := by
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith
  exact ⟨⟨K * L, hg.comp hL (mapsTo_image _ _)⟩, fun x ↦ congrArg g (hf.apply_eq x)⟩

end Filling

section Area

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The *filling area* of `γ : sphere (0 : F) 1 → M` is the infimum of the parametric areas of
the Lipschitz fillings of `γ` over the closed unit ball, and `∞` when `γ` has none. For a loop,
with `F` a plane and the Riemannian distance on `M`, it is the infimum of the areas of Lipschitz
spanning disks with the given boundary parametrization. -/
def fillingArea (γ : sphere (0 : F) 1 → M) : ℝ≥0∞ :=
  ⨅ (g : F → M) (_ : IsLipschitzFilling γ g), parametricAreaOn I g (closedBall 0 1)

/-- The filling area as an infimum over Lipschitz fillings. -/
theorem fillingArea_def (γ : sphere (0 : F) 1 → M) :
    fillingArea I γ =
      ⨅ (g : F → M) (_ : IsLipschitzFilling γ g), parametricAreaOn I g (closedBall 0 1) :=
  (rfl)

/-- The filling area is at most the area of every Lipschitz filling. -/
theorem fillingArea_le {γ : sphere (0 : F) 1 → M} {g : F → M} (hg : IsLipschitzFilling γ g) :
    fillingArea I γ ≤ parametricAreaOn I g (closedBall 0 1) :=
  iInf₂_le g hg

/-- A lower bound for the filling area is a lower bound for the area of every Lipschitz filling. -/
theorem le_fillingArea_iff {γ : sphere (0 : F) 1 → M} {c : ℝ≥0∞} :
    c ≤ fillingArea I γ ↔
      ∀ g, IsLipschitzFilling γ g → c ≤ parametricAreaOn I g (closedBall 0 1) :=
  le_iInf₂_iff

/-- The filling area is below `c` exactly when some Lipschitz filling has area below `c`. -/
theorem fillingArea_lt_iff {γ : sphere (0 : F) 1 → M} {c : ℝ≥0∞} :
    fillingArea I γ < c ↔
      ∃ g, IsLipschitzFilling γ g ∧ parametricAreaOn I g (closedBall 0 1) < c := by
  simp only [fillingArea_def, iInf_lt_iff, exists_prop]

/-- A finite filling area is attained up to any positive error by a Lipschitz filling. -/
theorem exists_isLipschitzFilling_parametricAreaOn_lt_add {γ : sphere (0 : F) 1 → M}
    (h : fillingArea I γ ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g, IsLipschitzFilling γ g ∧ parametricAreaOn I g (closedBall 0 1) < fillingArea I γ + ε :=
  fillingArea_lt_iff.1 (ENNReal.lt_add_right h hε)

/-- In a plane the filling area is at most the Dirichlet energy of every Lipschitz filling. -/
theorem fillingArea_le_mapDirichletEnergyOn (hF : finrank ℝ F = 2) {γ : sphere (0 : F) 1 → M}
    {g : F → M} (hg : IsLipschitzFilling γ g) :
    fillingArea I γ ≤ mapDirichletEnergyOn I g (closedBall 0 1) :=
  (fillingArea_le hg).trans (parametricAreaOn_le_mapDirichletEnergyOn
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hF)) g _)

/-- A constant map has filling area zero, on a source of positive dimension. -/
@[simp] theorem fillingArea_const [Nontrivial F] (p : M) :
    fillingArea I (fun _ : sphere (0 : F) 1 ↦ p) = 0 :=
  nonpos_iff_eq_zero.1 <| (fillingArea_le (isLipschitzFilling_const p)).trans_eq
    (parametricAreaOn_const p _)

/-- Transporting each competitor across the parameter isometry bounds the new infimum. -/
private theorem fillingArea_comp_linearIsometryEquiv_le {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (γ : sphere (0 : F) 1 → M) (A : G ≃ₗᵢ[ℝ] F) :
    fillingArea I (fun x : sphere (0 : G) 1 ↦ γ ⟨A x, by simp⟩) ≤ fillingArea I γ := by
  refine le_fillingArea_iff.2 fun g hg ↦ (fillingArea_le (hg.comp_linearIsometryEquiv A)).trans ?_
  have h := parametricAreaOn_comp_continuousLinearEquiv (I := I) A.toContinuousLinearEquiv g
    (closedBall 0 1)
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.preimage_closedBall,
    map_zero] at h
  exact h.le

/-- The filling area is invariant under a linear isometry between the parameter spaces. -/
theorem fillingArea_comp_linearIsometryEquiv {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (γ : sphere (0 : F) 1 → M) (A : G ≃ₗᵢ[ℝ] F) :
    fillingArea I (fun x : sphere (0 : G) 1 ↦ γ ⟨A x, by simp⟩) = fillingArea I γ := by
  refine le_antisymm (fillingArea_comp_linearIsometryEquiv_le γ A) ?_
  calc fillingArea I γ
      = fillingArea I (fun x : sphere (0 : F) 1 ↦
          (fun y : sphere (0 : G) 1 ↦ γ ⟨A y, by simp⟩) ⟨A.symm x, by simp⟩) := by
        simp
    _ ≤ _ :=
      fillingArea_comp_linearIsometryEquiv_le (fun y : sphere (0 : G) 1 ↦ γ ⟨A y, by simp⟩) A.symm

/-- A map on the unit ball that is a disk `f` rescaled by `r⁻¹` on the ball of radius `r`, and an
annulus map `a` where `r ≤ ‖x‖`, has at most the area of `f` plus the area of `a` on the annulus. -/
private theorem parametricAreaOn_closedBall_le_add_of_eqOn [Nontrivial F] {G f a : F → M} {r : ℝ}
    (hr : 0 < r) (hf : EqOn G (fun x ↦ f (r⁻¹ • x)) (closedBall 0 r))
    (ha : EqOn G a {x | r ≤ ‖x‖}) :
    parametricAreaOn I G (closedBall 0 1) ≤
      parametricAreaOn I f (closedBall 0 1) +
        parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  set A : Set F := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  -- The sphere of radius `r` is null, and off it `G` is locally the rescaled disk or the annulus.
  have hsph : ∀ᵐ x ∂(volume : Measure F), x ∉ sphere (0 : F) r :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 r)
  have hdisk : parametricAreaOn I G (closedBall 0 r) = parametricAreaOn I f (closedBall 0 1) := by
    have hball : ((r⁻¹ • ·) ⁻¹' closedBall (0 : F) 1) = closedBall 0 r := by
      ext x
      simp only [mem_preimage, mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
    rw [← parametricAreaOn_comp_smul (I := I) (inv_ne_zero hr.ne') f, hball]
    refine parametricAreaOn_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae hsph] with x hx hxr
    have hx' : x ∈ ball (0 : F) r := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx)
      (fun h ↦ hxr (mem_sphere_zero_iff_norm.2 h)) |> mem_ball_zero_iff.2
    exact (hf.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx')
  have hann : parametricAreaOn I G A = parametricAreaOn I a A := by
    have hAmeas : MeasurableSet A :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    refine parametricAreaOn_congr_ae ?_
    filter_upwards [ae_restrict_mem hAmeas, ae_restrict_of_ae hsph] with x hx hxr
    have hx' : r < ‖x‖ := lt_of_le_of_ne hx.1 (fun h ↦ hxr (mem_sphere_zero_iff_norm.2 h.symm))
    exact (ha.mono fun y hy ↦ le_of_lt hy).eventuallyEq_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hx')
  calc parametricAreaOn I G (closedBall 0 1)
      ≤ parametricAreaOn I G (closedBall 0 r ∪ A) := by
        refine parametricAreaOn_mono G fun x hx ↦ ?_
        by_cases hxr : ‖x‖ ≤ r
        · exact Or.inl (mem_closedBall_zero_iff.2 hxr)
        · exact Or.inr ⟨le_of_not_ge hxr, mem_closedBall_zero_iff.1 hx⟩
    _ ≤ parametricAreaOn I G (closedBall 0 r) + parametricAreaOn I G A :=
        parametricAreaOn_union_le G _ _
    _ = parametricAreaOn I f (closedBall 0 1) + parametricAreaOn I a A := by
        rw [hdisk, hann]

/-- **Annulus inequality for filling area.** Let `0 < r ≤ 1`, and let `a` be Lipschitz on the
closed annulus `r ≤ ‖x‖ ≤ 1`, restricting to `γ₀` on its inner sphere, read through `x ↦ r • x`,
and to `γ₁` on its outer sphere. Then the filling area of `γ₁` is at most the filling area of `γ₀`
plus the area of the annulus. -/
theorem fillingArea_le_add_parametricAreaOn {γ₀ γ₁ : sphere (0 : F) 1 → M} {a : F → M} {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (ha : ∃ L, LipschitzOnWith L a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    (ha₀ : ∀ x : sphere (0 : F) 1, a (r • (x : F)) = γ₀ x)
    (ha₁ : ∀ x : sphere (0 : F) 1, a x = γ₁ x) :
    fillingArea I γ₁ ≤
      fillingArea I γ₀ + parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · -- The unit sphere of the zero space is empty.
    have hγ : γ₀ = γ₁ := funext fun x ↦ absurd x.property (by simp [Subsingleton.elim (x : F) 0])
    exact hγ ▸ le_self_add
  obtain ⟨L, hL⟩ := ha
  rw [fillingArea_def γ₀]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun g hg ↦ ?_
  -- Glue the annulus to the filling `g` of `γ₀`, rescaled to the ball of radius `r`.
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  have hga : ∀ x ∈ sphere (0 : F) r, g (r⁻¹ • x) = a x := by
    intro x hx
    have hu : r⁻¹ • x ∈ sphere (0 : F) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hx, norm_inv,
        Real.norm_of_nonneg hr₀.le, inv_mul_cancel₀ hr₀.ne']
    rw [hg.apply_eq ⟨_, hu⟩, ← ha₀ ⟨_, hu⟩, smul_inv_smul₀ hr₀.ne']
  have hL' : LipschitzOnWith L a (closedBall 0 1 ∩ {x | r ≤ ‖x‖}) :=
    hL.mono fun _ hx ↦ ⟨hx.2, mem_closedBall_zero_iff.1 hx.1⟩
  obtain ⟨G, hG, hGin, hGout⟩ := hK.exists_extension_closedBall_of_annulus hr₀ hL' hga
  have hGfill : IsLipschitzFilling γ₁ G :=
    ⟨⟨_, hG⟩, fun x ↦ by rw [hGout (by simpa using hr₁ : r ≤ ‖(x : F)‖), ha₁]⟩
  exact (fillingArea_le hGfill).trans (parametricAreaOn_closedBall_le_add_of_eqOn hr₀ hGin hGout)

end Area

end TauCeti

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- In a plane, and for the Riemannian distance, the filling area is finite exactly when a
Lipschitz filling exists. -/
theorem fillingArea_lt_top_iff (hF : finrank ℝ F = 2) {γ : sphere (0 : F) 1 → M} :
    fillingArea I γ < ⊤ ↔ ∃ g, IsLipschitzFilling γ g := by
  refine ⟨fun h ↦ (fillingArea_lt_iff.1 h).imp fun _ ↦ And.left, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
  exact (fillingArea_le hg).trans_lt (parametricAreaOn_lt_top_of_isCompact_convex
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hF)) (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) hK)

end TauCeti

namespace ContinuousMap

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [EMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [Fact (finrank ℝ F = 1 + 1)] [MeasurableSpace F] [BorelSpace F]

/-- A `C¹` loop, parametrized by the unit circle of a plane, has finite filling area exactly when
it is nullhomotopic. -/
theorem fillingArea_lt_top_iff_nullhomotopic {γ : C(sphere (0 : F) 1, M)}
    (hγ : ContMDiff (𝓡 1) I 1 γ) : fillingArea I γ < ⊤ ↔ γ.Nullhomotopic := by
  rw [fillingArea_lt_top_iff (Fact.out : finrank ℝ F = 1 + 1)]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith
    exact γ.nullhomotopic_iff_exists_extension_closedBall.2
      ⟨⟨_, hK.continuousOn.domRestrict⟩, fun x ↦ hg.apply_eq x⟩
  · intro hnull
    obtain ⟨g, L, -, hL, hEq⟩ := γ.exists_contMDiff_lipschitzOnWith_extension le_rfl hγ hnull
    exact ⟨g, ⟨L, hL⟩, hEq⟩

end ContinuousMap

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- In a plane, scaling the metric by a constant `c > 0` scales the filling area by `c`. The
Lipschitz fillings are taken for the fixed extended distance of `M`. -/
theorem fillingArea_rescale_const {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) {c : ℝ} (hc : 0 < c)
    (hF : finrank ℝ F = 2) (γ : sphere (0 : F) 1 → M) :
    (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)).toRiemannianMetric⟩
     fillingArea I γ) =
      ENNReal.ofReal c * (letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
       fillingArea I γ) := by
  have hc₀ : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  simp only [fillingArea_def, ENNReal.mul_iInf_of_ne hc₀ ENNReal.ofReal_ne_top,
    g.parametricAreaOn_rescale_const_fin_two hc ((stdOrthonormalBasis ℝ F).reindex (finCongr hF))]

end Bundle.ContMDiffRiemannianMetric
