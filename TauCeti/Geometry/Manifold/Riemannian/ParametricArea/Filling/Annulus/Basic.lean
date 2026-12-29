/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.Filling.Basic
public import TauCeti.Geometry.Sphere.Circle

/-!
# Annular competitors for filling area

A Lipschitz annulus joins two prescribed parametrized boundary loops on concentric circles.
The annular filling area is the infimum of its area over all positive inner radii smaller
than the outer radius. Gluing to a disk filling compares the two disk filling areas by
this infimum.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.7.
* [LeanEval annular area infima](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Comparison/AnnularEvolution/Infimum.lean).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {F M : Type*} [NormedAddCommGroup F] [PseudoEMetricSpace M]

section Competitors

variable [NormedSpace ℝ F]

/-- An annulus of inner radius `r` with parametrized traces `γ₀` and `γ₁`. -/
structure IsLipschitzAnnulus (γ₀ γ₁ : sphere (0 : F) 1 → M) (r : ℝ) (a : F → M) : Prop where
  /-- The inner radius is positive. -/
  radius_pos : 0 < r
  /-- The two boundary circles are disjoint. -/
  radius_lt_one : r < 1
  /-- The annulus is Lipschitz on its closed carrier. -/
  exists_lipschitzOnWith : ∃ L, LipschitzOnWith L a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  /-- The inner trace is read on the unit sphere by scaling the argument. -/
  apply_smul_eq : ∀ x : sphere (0 : F) 1, a (r • (x : F)) = γ₀ x
  /-- The outer trace is the restriction to the unit sphere. -/
  apply_eq : ∀ x : sphere (0 : F) 1, a x = γ₁ x

/-- A constant map joins the two constant traces at any positive inner radius below one. -/
theorem isLipschitzAnnulus_const (p : M) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    IsLipschitzAnnulus (fun _ : sphere (0 : F) 1 ↦ p) (fun _ ↦ p) r (fun _ : F ↦ p) :=
  ⟨hr, hr₁, ⟨0, (LipschitzWith.const p).lipschitzOnWith⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A linear isometry between the parameter spaces preserves both annular traces. -/
theorem IsLipschitzAnnulus.comp_linearIsometryEquiv {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {γ₀ γ₁ : sphere (0 : F) 1 → M}
    {r : ℝ} {a : F → M} (ha : IsLipschitzAnnulus γ₀ γ₁ r a) (e : G ≃ₗᵢ[ℝ] F) :
    IsLipschitzAnnulus (γ₀ ∘ e.unitSphereIsometryEquiv)
      (γ₁ ∘ e.unitSphereIsometryEquiv) r (a ∘ e) := by
  obtain ⟨L, hL⟩ := ha.exists_lipschitzOnWith
  refine ⟨ha.radius_pos, ha.radius_lt_one,
    ⟨L * 1, hL.comp e.lipschitzWith.lipschitzOnWith (fun x hx ↦ ?_)⟩, ?_, ?_⟩
  · simpa using hx
  · intro x
    simpa only [Function.comp_apply, e.map_smul,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      using ha.apply_smul_eq (e.unitSphereIsometryEquiv x)
  · intro x
    simpa only [Function.comp_apply, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      using ha.apply_eq (e.unitSphereIsometryEquiv x)

/-- A Lipschitz map on the image of an annulus transports both parametrized traces. -/
theorem IsLipschitzAnnulus.postcomp {N : Type*} [PseudoEMetricSpace N]
    {γ₀ γ₁ : sphere (0 : F) 1 → M} {r : ℝ} {a : F → M}
    (ha : IsLipschitzAnnulus γ₀ γ₁ r a) {f : M → N} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (a '' {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1})) :
    IsLipschitzAnnulus (f ∘ γ₀) (f ∘ γ₁) r (f ∘ a) := by
  obtain ⟨L, hL⟩ := ha.exists_lipschitzOnWith
  exact ⟨ha.radius_pos, ha.radius_lt_one, ⟨K * L, hf.comp hL (mapsTo_image _ _)⟩,
    fun x ↦ congrArg f (ha.apply_smul_eq x), fun x ↦ congrArg f (ha.apply_eq x)⟩

end Competitors

section Area

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The infimal area of Lipschitz annuli with the given parametrized traces. The value is
`⊤` when there are no competitors. -/
def annularFillingArea (γ₀ γ₁ : sphere (0 : F) 1 → M) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (a : F → M) (_ : IsLipschitzAnnulus γ₀ γ₁ r a),
    parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- The annular filling area as an infimum over Lipschitz annuli. -/
theorem annularFillingArea_def (γ₀ γ₁ : sphere (0 : F) 1 → M) :
    annularFillingArea I γ₀ γ₁ = ⨅ (r : ℝ) (a : F → M) (_ : IsLipschitzAnnulus γ₀ γ₁ r a),
      parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
  (rfl)

/-- Each competitor gives an upper bound for the annular filling area. -/
theorem IsLipschitzAnnulus.annularFillingArea_le {γ₀ γ₁ : sphere (0 : F) 1 → M}
    {r : ℝ} {a : F → M} (ha : IsLipschitzAnnulus γ₀ γ₁ r a) :
    annularFillingArea I γ₀ γ₁ ≤ parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
  iInf_le_of_le r (iInf₂_le a ha)

/-- A lower bound on each competitor area gives a lower bound on the infimum. -/
theorem le_annularFillingArea_iff {γ₀ γ₁ : sphere (0 : F) 1 → M} {c : ℝ≥0∞} :
    c ≤ annularFillingArea I γ₀ γ₁ ↔ ∀ r a, IsLipschitzAnnulus γ₀ γ₁ r a →
      c ≤ parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  simp only [annularFillingArea, le_iInf_iff]

/-- If the infimum is below a threshold, there is a competitor whose area is below it. -/
theorem annularFillingArea_lt_iff {γ₀ γ₁ : sphere (0 : F) 1 → M} {c : ℝ≥0∞} :
    annularFillingArea I γ₀ γ₁ < c ↔ ∃ r a, IsLipschitzAnnulus γ₀ γ₁ r a ∧
      parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} < c := by
  simp only [annularFillingArea, iInf_lt_iff, exists_prop]

/-- A finite annular filling area admits competitors within any positive error. -/
theorem exists_isLipschitzAnnulus_parametricAreaOn_lt_add
    {γ₀ γ₁ : sphere (0 : F) 1 → M} (h : annularFillingArea I γ₀ γ₁ ≠ ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ r a, IsLipschitzAnnulus γ₀ γ₁ r a ∧
      parametricAreaOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} < annularFillingArea I γ₀ γ₁ + ε :=
  annularFillingArea_lt_iff.1 (ENNReal.lt_add_right h hε)

/-- In a plane, each Lipschitz annulus bounds the annular filling area by its Dirichlet energy. -/
theorem annularFillingArea_le_mapDirichletEnergyOn (hF : finrank ℝ F = 2)
    {γ₀ γ₁ : sphere (0 : F) 1 → M} {r : ℝ} {a : F → M} (ha : IsLipschitzAnnulus γ₀ γ₁ r a) :
    annularFillingArea I γ₀ γ₁ ≤ mapDirichletEnergyOn I a {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
  (ha.annularFillingArea_le).trans (parametricAreaOn_le_mapDirichletEnergyOn
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hF)) a _)

/-- Two constant traces with the same value have annular filling area zero. -/
@[simp] theorem annularFillingArea_const (p : M) :
    annularFillingArea I (fun _ : sphere (0 : F) 1 ↦ p) (fun _ ↦ p) = 0 := by
  refine nonpos_iff_eq_zero.1 (((isLipschitzAnnulus_const p (r := 1 / 2) (by norm_num)
    (by norm_num)).annularFillingArea_le).trans_eq ?_)
  rcases subsingleton_or_nontrivial F with hF | hF
  · have h : {x : F | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
      ext x
      rw [Subsingleton.elim x 0]
      norm_num
    rw [h, parametricAreaOn_empty]
  · exact parametricAreaOn_const p _

private theorem annularFillingArea_comp_linearIsometryEquiv_le {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (γ₀ γ₁ : sphere (0 : F) 1 → M) (e : G ≃ₗᵢ[ℝ] F) :
    annularFillingArea I (γ₀ ∘ e.unitSphereIsometryEquiv)
      (γ₁ ∘ e.unitSphereIsometryEquiv) ≤ annularFillingArea I γ₀ γ₁ := by
  refine le_annularFillingArea_iff.2 fun r a ha ↦
    ((ha.comp_linearIsometryEquiv e).annularFillingArea_le).trans ?_
  simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, preimage_ofPred_eq,
    LinearIsometryEquiv.norm_map] using
    (parametricAreaOn_comp_continuousLinearEquiv (I := I) e.toContinuousLinearEquiv a
      {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}).le

/-- The annular filling area is invariant under linear isometries of the parameter space. -/
theorem annularFillingArea_comp_linearIsometryEquiv {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (γ₀ γ₁ : sphere (0 : F) 1 → M) (e : G ≃ₗᵢ[ℝ] F) :
    annularFillingArea I (γ₀ ∘ e.unitSphereIsometryEquiv)
      (γ₁ ∘ e.unitSphereIsometryEquiv) = annularFillingArea I γ₀ γ₁ := by
  refine le_antisymm (annularFillingArea_comp_linearIsometryEquiv_le γ₀ γ₁ e) ?_
  simpa only [← LinearIsometryEquiv.unitSphereIsometryEquiv_symm, Function.comp_assoc,
    IsometryEquiv.self_comp_symm, Function.comp_id] using
    (annularFillingArea_comp_linearIsometryEquiv_le (I := I) (γ₀ ∘ e.unitSphereIsometryEquiv)
      (γ₁ ∘ e.unitSphereIsometryEquiv) e.symm)

/-- The standard identification of the Euclidean and complex unit circles preserves annular
filling area. -/
@[simp] theorem annularFillingArea_comp_sphereHomeomorphCircle (γ₀ γ₁ : Circle → M) :
    annularFillingArea I (γ₀ ∘ EuclideanSpace.sphereHomeomorphCircle)
      (γ₁ ∘ EuclideanSpace.sphereHomeomorphCircle) = annularFillingArea I γ₀ γ₁ := by
  have heq : (EuclideanSpace.sphereHomeomorphCircle : _ → Circle) =
      Complex.orthonormalBasisOneI.repr.symm.unitSphereIsometryEquiv := by
    funext x
    exact Circle.ext ((EuclideanSpace.coe_sphereHomeomorphCircle_apply x).trans
      (LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply _ x).symm)
  rw [heq]
  exact annularFillingArea_comp_linearIsometryEquiv (I := I) (F := ℂ)
    (G := EuclideanSpace ℝ (Fin 2)) γ₀ γ₁ Complex.orthonormalBasisOneI.repr.symm

/-- The filling area of `γ₁` is at most the filling area of `γ₀` plus their annular filling area. -/
theorem fillingArea_le_add_annularFillingArea (γ₀ γ₁ : sphere (0 : F) 1 → M) :
    fillingArea I γ₁ ≤ fillingArea I γ₀ + annularFillingArea I γ₀ γ₁ := by
  simp only [annularFillingArea, ENNReal.add_iInf]
  exact le_iInf fun _ ↦ le_iInf₂ fun _ ha ↦
    fillingArea_le_add_parametricAreaOn ha.radius_pos ha.radius_lt_one.le
      ha.exists_lipschitzOnWith ha.apply_smul_eq ha.apply_eq

end Area

end TauCeti
