/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Reducible.Basic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.Geometry.Manifold.DeRham.Harmonic.Signature
import TauCeti.Topology.ConnectedComponents

/-!
# Chambers of the reducible wall at a fixed metric

For a determinant connection with curvature `i F`, a perturbation `i η` and a closed self-dual
form `γ`, the wall coordinate is the real pairing `⟨F - η, γ⟩₂`. When the self-dual harmonic
space is a line, either choice of its positive ray labels the components of the complement
of the wall. We work on smooth self-dual perturbations and allow any vector space topology
for which the inclusion in the space of square-integrable forms is continuous.

For the chamber convention see Okonek and Teleman, *Seiberg–Witten invariants for manifolds
with b⁺ = 1, and the universal wall crossing formula*, arXiv:alg-geom/9603003v4, Definition 7.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

local notation "SpinC" => spinCGroup (realCliffordForm 4 0)
  (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0))
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (CoordinateSpace n) B]

local notation "Ω" => SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) B (Fin (2 + 2)))
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s : SpinCStructure F E 4} [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (A : s.DetConnection 𝓘(ℝ, CoordinateSpace n))

open compactlySupportedForms
local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local notation "L" => (toL2Form 𝓘(ℝ, CoordinateSpace n) B 2 ∘ₗ
  (LinearEquiv.toLinearMap (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) B 2)))
local notation "P" => SmoothForm.selfDualForms o

/-- The signed coordinate relative to the curvature of `A`, using the real coefficients
of imaginary forms. The normal `γ` need not have unit length. -/
def wallCoordinate (γ η : Ω) : ℝ :=
  ⟪L (A.isConnectionForm.circleCurvature - η), L γ⟫_ℝ

/-- The coordinate is the real L² pairing of the curvature difference with the normal. -/
theorem wallCoordinate_def (γ η : Ω) :
    wallCoordinate A γ η = ⟪L (A.isConnectionForm.circleCurvature - η), L γ⟫_ℝ := (rfl)

/-- The wall coordinate as an integral, including for nonclosed perturbations. -/
theorem wallCoordinate_eq_integralTopForm (γ η : Ω) :
    wallCoordinate A γ η = integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 2
        ((A.isConnectionForm.circleCurvature - η).val x) (γ.val x) • riemannianVolumeForm o x) := by
  rw [wallCoordinate_def]
  simpa only [coe_ofCompactSpace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
    (integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) B 2 (A.isConnectionForm.circleCurvature - η))
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) B 2 γ)).symm

/-- Moving the perturbation against the normal increases the coordinate by the squared
length of the normal times the parameter. -/
theorem wallCoordinate_sub_smul (γ η : Ω) (r : ℝ) :
    wallCoordinate A γ (η - r • γ) = wallCoordinate A γ η + r * ‖L γ‖ ^ 2 := by
  have he : A.isConnectionForm.circleCurvature - (η - r • γ) =
      A.isConnectionForm.circleCurvature - η + r • γ := by abel
  rw [wallCoordinate_def, wallCoordinate_def, he,
    map_add, map_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Rescaling the normal rescales the coordinate, so its sign only depends on the ray. -/
theorem wallCoordinate_smul (r : ℝ) (γ η : Ω) :
    wallCoordinate A (r • γ) η = r * wallCoordinate A γ η := by
  rw [wallCoordinate_def, wallCoordinate_def, map_smul, real_inner_smul_right]

/-- The zero normal cannot distinguish perturbations. -/
@[simp]
theorem wallCoordinate_zero (η : Ω) : wallCoordinate A 0 η = 0 := by
  rw [wallCoordinate_def, map_zero, inner_zero_right]

/-- Reversing the normal exchanges the two signs. -/
@[simp]
theorem wallCoordinate_neg (γ η : Ω) :
    wallCoordinate A (-γ) η = -wallCoordinate A γ η := by
  rw [wallCoordinate_def, wallCoordinate_def, map_neg, inner_neg_right]

variable [T2Space B]

variable {γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) B ℝ 2}
  (hc : γ ∈ closedForms 𝓘(ℝ, CoordinateSpace n) B 2) (hs : γ ∈ SmoothForm.selfDualForms o)

include hc hs in
/-- The harmonic part of the curvature difference gives the same coordinate. -/
theorem wallCoordinate_eq_inner_selfDualHarmonicProjection (η : Ω) :
    wallCoordinate A γ η =
      ⟪L (selfDualHarmonicProjection (k := 1) o even_two
        (A.isConnectionForm.circleCurvature - η) : Ω), L γ⟫_ℝ := by
  rw [wallCoordinate_eq_integralTopForm o, ← integralTopForm_inner_selfDualHarmonicProjection
    o even_two _ hc hs]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_ofCompactSpace]

include hc hs in
/-- The wall coordinate does not depend on the determinant connection. -/
theorem wallCoordinate_eq (A' : s.DetConnection 𝓘(ℝ, CoordinateSpace n)) (η : Ω) :
    wallCoordinate A γ η = wallCoordinate A' γ η := by
  have h := (mem_reducibleWall_iff o A (η := A'.isConnectionForm.circleCurvature)).1
    ((mem_reducibleWall_iff o A').2 (by rw [sub_self, map_zero]))
  rw [map_sub, sub_eq_zero] at h
  rw [wallCoordinate_eq_inner_selfDualHarmonicProjection o A hc hs,
    wallCoordinate_eq_inner_selfDualHarmonicProjection o A' hc hs, map_sub, map_sub, h]

variable (hb : finrank ℝ (deRhamCohomology.selfDualClasses o) = 1) (hne : γ ≠ 0)

include hc hs hb hne in
/-- In positive rank one the wall is the zero set of the signed coordinate. -/
theorem mem_reducibleWall_iff_wallCoordinate_eq_zero {η : Ω} :
    η ∈ s.reducibleWall o ↔ wallCoordinate A γ η = 0 := by
  rw [mem_reducibleWall_iff o A, wallCoordinate_eq_inner_selfDualHarmonicProjection o A hc hs]
  let δ := selfDualHarmonicProjection (k := 1) o even_two (A.isConnectionForm.circleCurvature - η)
  have hd := harmonicForms_le_closedForms o rfl δ.property
  obtain ⟨r, hr⟩ := deRhamCohomology.exists_eq_smul_of_finrank_selfDualClasses_eq_one o hb
    (γ₀ := ⟨γ, hc⟩) (γ := ⟨δ.val.val, hd⟩) hs (fun h₀ ↦ hne (congrArg Subtype.val h₀))
    δ.val.property
  have he : δ.val.val = r • γ := congrArg Subtype.val hr
  constructor
  · intro h
    rw [h, Submodule.coe_zero, Submodule.coe_zero, map_zero, inner_zero_left]
  · intro h
    have hn : L γ ≠ 0 := (map_ne_zero_iff L toL2Form_comp_ofCompactSpace_injective).2 hne
    rw [he, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have hr₀ := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
    apply Subtype.ext
    apply Subtype.ext
    rw [he, hr₀, zero_smul, Submodule.coe_zero, Submodule.coe_zero]

omit [T2Space B] in
include hs hne in
/-- There are self-dual perturbations at every prescribed level, even without the rank
assumption. In particular both signs occur. -/
theorem surjective_wallCoordinate :
    Function.Surjective (fun η : P ↦ wallCoordinate A γ η.val) := by
  intro t
  have hn : L γ ≠ 0 := (map_ne_zero_iff L toL2Form_comp_ofCompactSpace_injective).2 hne
  let r := (t - wallCoordinate A γ 0) / ‖L γ‖ ^ 2
  refine ⟨⟨0 - r • γ, (P).sub_mem (P).zero_mem ((P).smul_mem r hs)⟩, ?_⟩
  dsimp only
  rw [wallCoordinate_sub_smul]
  unfold r
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))]
  exact add_sub_cancel _ _

omit [T2Space B] in
/-- The positive chamber is convex in the space of self-dual perturbations. -/
theorem convex_pos_wallCoordinate (γ : Ω) :
    Convex ℝ {η : P | 0 < wallCoordinate A γ η.val} := by
  let f := ((innerₗ _).flip (L γ)).comp ((L).comp (P).subtype)
  have he : {η : P | 0 < wallCoordinate A γ η.val} =
      {η : P | f η < ⟪L A.isConnectionForm.circleCurvature, L γ⟫_ℝ} := by
    ext η
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, wallCoordinate_def, map_sub, inner_sub_left, sub_pos]
    simp only [f, LinearMap.comp_apply, LinearMap.flip_apply, Submodule.subtype_apply,
      innerₗ_apply_apply]
  rw [he]
  exact convex_halfSpace_lt f.isLinear _

omit [T2Space B] in
/-- The negative chamber is convex in the space of self-dual perturbations. -/
theorem convex_neg_wallCoordinate (γ : Ω) :
    Convex ℝ {η : P | wallCoordinate A γ η.val < 0} := by
  simpa only [wallCoordinate_neg, neg_pos] using convex_pos_wallCoordinate o A (-γ)

variable [TopologicalSpace (SmoothForm.selfDualForms o)]
  [IsTopologicalAddGroup (SmoothForm.selfDualForms o)]
  [ContinuousSMul ℝ (SmoothForm.selfDualForms o)]

omit [T2Space B] [IsTopologicalAddGroup ↥P] [ContinuousSMul ℝ ↥P] in
/-- Continuity of the coordinate for any topology controlling the L² inclusion. -/
theorem continuous_wallCoordinate (γ : Ω) (hL : Continuous (fun η : P ↦ L η.val)) :
    Continuous (fun η : P ↦ wallCoordinate A γ η.val) := by
  simp only [wallCoordinate_def, map_sub]
  exact (continuous_const.sub hL).inner continuous_const

include hc hs hb hne in
/-- **The positive chamber** is the connected component through each of its points in the
complement of the reducible wall. Only continuity of the scalar coordinate is needed. -/
theorem connectedComponentIn_compl_reducibleWall_of_pos
    (hw : Continuous (fun η : P ↦ wallCoordinate A γ η.val))
    {η : P} (hη : 0 < wallCoordinate A γ η.val) :
    connectedComponentIn {θ : P | θ.val ∉ s.reducibleWall o} η =
      {θ : P | 0 < wallCoordinate A γ θ.val} := by
  have he (θ : P) := mem_reducibleWall_iff_wallCoordinate_eq_zero o A hc hs hb hne (η := θ.val)
  exact connectedComponentIn_eq_of_lt (convex_pos_wallCoordinate o A γ).isPreconnected
    (fun θ hθ h ↦ (ne_of_gt hθ) ((he θ).1 h)) hη hη hw.continuousOn
    (fun θ hθ ↦ mt (he θ).2 hθ) (fun _ _ h ↦ h)

include hc hs hb hne in
/-- **The negative chamber** is the other component of the wall complement. -/
theorem connectedComponentIn_compl_reducibleWall_of_neg
    (hw : Continuous (fun η : P ↦ wallCoordinate A γ η.val))
    {η : P} (hη : wallCoordinate A γ η.val < 0) :
    connectedComponentIn {θ : P | θ.val ∉ s.reducibleWall o} η =
      {θ : P | wallCoordinate A γ θ.val < 0} := by
  have hw' : Continuous (fun θ : P ↦ wallCoordinate A (-γ) θ.val) := by
    simp only [wallCoordinate_neg]
    exact hw.neg
  have hη' : 0 < wallCoordinate A (-γ) η.val := by simpa using hη
  simpa only [wallCoordinate_neg, neg_pos] using
    connectedComponentIn_compl_reducibleWall_of_pos o A (Submodule.neg_mem _ hc)
      (Submodule.neg_mem _ hs) hb (neg_ne_zero.mpr hne) hw' hη'

include hc hs hb hne in
/-- Two self-dual perturbations can be joined without encountering a reducible precisely
when their coordinates have strictly positive product. This excludes endpoints on the wall. -/
theorem joinedIn_compl_reducibleWall_iff
    (hw : Continuous (fun η : P ↦ wallCoordinate A γ η.val)) (η θ : P) :
    JoinedIn {ξ : P | ξ.val ∉ s.reducibleWall o} η θ ↔
      0 < wallCoordinate A γ η.val * wallCoordinate A γ θ.val := by
  let D := {ξ : P | ξ.val ∉ s.reducibleWall o}
  have hoff (ξ : P) : ξ ∈ D ↔ wallCoordinate A γ ξ.val ≠ 0 :=
    not_congr (mem_reducibleWall_iff_wallCoordinate_eq_zero o A hc hs hb hne)
  constructor
  · intro h
    have hp := (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
    have hm : θ ∈ connectedComponentIn D η :=
      hp.subset_connectedComponentIn
        (mem_pathComponentIn_self h.source_mem) pathComponentIn_subset h
    rcases lt_or_gt_of_ne ((hoff η).1 h.source_mem) with hη | hη
    · rw [connectedComponentIn_compl_reducibleWall_of_neg o A hc hs hb hne hw hη] at hm
      exact mul_pos_of_neg_of_neg hη hm
    · rw [connectedComponentIn_compl_reducibleWall_of_pos o A hc hs hb hne hw hη] at hm
      exact mul_pos hη hm
  · intro h
    rcases mul_pos_iff.mp h with ⟨hη, hθ⟩ | ⟨hη, hθ⟩
    · exact (((convex_pos_wallCoordinate o A γ).isPathConnected ⟨η, hη⟩).joinedIn η hη θ hθ).mono
        (fun ξ hξ ↦ (hoff ξ).2 (ne_of_gt hξ))
    · exact (((convex_neg_wallCoordinate o A γ).isPathConnected ⟨η, hη⟩).joinedIn η hη θ hθ).mono
        (fun ξ hξ ↦ (hoff ξ).2 (ne_of_lt hξ))

end TauCeti.SpinCStructure
