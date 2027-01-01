/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Reducible.Basic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Adjoint
import TauCeti.Topology.ConnectedComponents

/-!
# Chambers of the reducible wall at a fixed metric

For a determinant connection with curvature `i F`, a perturbation `i η` and a closed self-dual
form `γ`, the wall coordinate is the real pairing `⟨F - η, γ⟩₂`. When the self-dual harmonic
space is a line, either choice of its positive ray labels the components of the complement
of the wall. Perturbations may depend linearly on parameters, as for the identity
on all smooth two-forms or the inclusion of self-dual forms. The component and path criteria
require continuity of the scalar coordinate on the parameter space. On any boundaryless model,
`wallCoordinate_add` computes translations and
`surjective_wallCoordinate_of_inner_ne_zero` realizes every level for any transverse family.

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

section Coordinate

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [I.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

local notation "Ω" => SmoothForm I B ℝ 2

variable [IsManifold I ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace I x)]
  [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  (o : Manifold.Orientation I B (Fin (2 + 2)))
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {s : SpinCStructure F E 4} [ContMDiffFiberBundle ∞ SpinC s.P I IC]
  (A : s.DetConnection I)

open compactlySupportedForms
local notation "L" => (toL2Form I B 2 ∘ₗ
  (LinearEquiv.toLinearMap (ofCompactSpace I B 2)))

section

variable [IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace I x)]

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
      alternatingFormInner (TangentSpace I x) 2
        ((A.isConnectionForm.circleCurvature - η).val x) (γ.val x) • riemannianVolumeForm o x) := by
  simp only [wallCoordinate_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o, coe_ofCompactSpace]

/-- Translating the perturbation subtracts its displacement paired with the normal. -/
theorem wallCoordinate_add (γ η ξ : Ω) :
    wallCoordinate A γ (η + ξ) = wallCoordinate A γ η - ⟪L ξ, L γ⟫_ℝ := by
  rw [wallCoordinate_def, wallCoordinate_def, ← sub_sub, map_sub, inner_sub_left]

/-- Moving the perturbation against the normal increases the coordinate by the squared
length of the normal times the parameter. -/
theorem wallCoordinate_sub_smul (γ η : Ω) (r : ℝ) :
    wallCoordinate A γ (η - r • γ) = wallCoordinate A γ η + r * ‖L γ‖ ^ 2 := by
  rw [sub_eq_add_neg, wallCoordinate_add, map_neg, inner_neg_left, sub_neg_eq_add,
    map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Rescaling the normal rescales the coordinate, so its sign only depends on the ray. -/
@[simp]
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

section Convexity

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- The positive chamber is convex in the parameter space. -/
theorem convex_pos_wallCoordinate (φ : V →ₗ[ℝ] Ω) (γ : Ω) :
    Convex ℝ {η : V | 0 < wallCoordinate A γ (φ η)} := by
  let f := ((innerₗ _).flip (L γ)).comp ((L).comp φ)
  have he : {η : V | 0 < wallCoordinate A γ (φ η)} =
      {η : V | f η < ⟪L A.isConnectionForm.circleCurvature, L γ⟫_ℝ} := by
    ext η
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, wallCoordinate_def, map_sub, inner_sub_left, sub_pos]
    simp only [f, LinearMap.comp_apply, LinearMap.flip_apply, innerₗ_apply_apply]
  rw [he]
  exact convex_halfSpace_lt f.isLinear _

/-- The negative chamber is convex in the parameter space. -/
theorem convex_neg_wallCoordinate (φ : V →ₗ[ℝ] Ω) (γ : Ω) :
    Convex ℝ {η : V | wallCoordinate A γ (φ η) < 0} := by
  simpa only [wallCoordinate_neg, neg_pos] using convex_pos_wallCoordinate A φ (-γ)

end Convexity

/-- The coordinate is continuous for any family of perturbations continuous in L². -/
theorem continuous_wallCoordinate (γ : Ω) {X : Type*} [TopologicalSpace X]
    (f : X → Ω) (hL : Continuous (L ∘ f)) :
    Continuous (fun x ↦ wallCoordinate A γ (f x)) := by
  simp only [wallCoordinate_def, map_sub]
  exact (continuous_const.sub hL).inner continuous_const

/-- A linear perturbation family with a direction not orthogonal to the normal
realizes every wall coordinate. -/
theorem surjective_wallCoordinate_of_inner_ne_zero {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (φ : V →ₗ[ℝ] Ω) {γ : Ω} (h : ∃ v, ⟪L (φ v), L γ⟫_ℝ ≠ 0) :
    Function.Surjective (fun v ↦ wallCoordinate A γ (φ v)) := by
  obtain ⟨v, hv⟩ := h
  intro t
  refine ⟨((wallCoordinate A γ 0 - t) / ⟪L (φ v), L γ⟫_ℝ) • v, ?_⟩
  dsimp only
  rw [map_smul, ← zero_add (_ • φ v), wallCoordinate_add, map_smul, real_inner_smul_left,
    div_mul_cancel₀ _ hv, sub_sub_cancel]

/-- A linear family containing a nonzero normal realizes every coordinate, in particular
for the inclusion of self-dual forms when the normal is self-dual. -/
theorem surjective_wallCoordinate {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (φ : V →ₗ[ℝ] Ω) {γ : Ω} (hγ : γ ∈ LinearMap.range φ) (hne : γ ≠ 0) :
    Function.Surjective (fun v ↦ wallCoordinate A γ (φ v)) := by
  apply surjective_wallCoordinate_of_inner_ne_zero A φ
  obtain ⟨v, hv⟩ := hγ
  refine ⟨v, ?_⟩
  rw [hv, inner_self_ne_zero]
  exact (map_ne_zero_iff L toL2Form_comp_ofCompactSpace_injective).2 hne

end

variable [IsContMDiffRiemannianBundle I ∞ EB (fun x : B ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleChambers :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := EB)
    (V := fun x : B ↦ TangentSpace I x)

variable [T2Space B]

variable {γ : SmoothForm I B ℝ 2}
  (hc : γ ∈ closedForms I B 2) (hs : γ ∈ SmoothForm.selfDualForms o)

include hc hs in
/-- The wall coordinate does not depend on the determinant connection. -/
theorem wallCoordinate_eq (A' : s.DetConnection I) (η : Ω) :
    wallCoordinate A γ η = wallCoordinate A' γ η := by
  have pairing (C : s.DetConnection I) :=
    deRhamCohomology.integralTopForm_inner_sub_eq_intersectionForm_sub
      (o := o) (φ := ⟨_, C.isConnectionForm.isClosed_circleCurvature.mem_closedForms⟩)
      (γ := ⟨γ, hc⟩) (η := η) hs
  rw [wallCoordinate_eq_integralTopForm o, wallCoordinate_eq_integralTopForm o, pairing A,
    pairing A', A.isConnectionForm.deRhamCohomology_mk_circleCurvature_eq A'.isConnectionForm]

end Coordinate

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
local instance instIsContinuousRiemannianBundleCoordinateChambers :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : B ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local notation "L" => (toL2Form 𝓘(ℝ, CoordinateSpace n) B 2 ∘ₗ
  (LinearEquiv.toLinearMap (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) B 2)))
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

variable (hb : finrank ℝ (deRhamCohomology.selfDualClasses o) = 1) (hne : γ ≠ 0)

include hc hs hb hne in
/-- In positive rank one the wall is the zero set of the signed coordinate. -/
theorem mem_reducibleWall_iff_wallCoordinate_eq_zero {η : Ω} :
    η ∈ s.reducibleWall o ↔ wallCoordinate A γ η = 0 := by
  rw [mem_reducibleWall_iff o A, wallCoordinate_def,
    selfDualHarmonicProjection_eq_zero_iff_inner_eq_zero o even_two hb hc hs hne]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V]

include hc hs hb in
/-- **The positive chamber** is the connected component through each of its points in the
complement of the reducible wall. Only continuity of the scalar coordinate is needed. -/
theorem connectedComponentIn_compl_reducibleWall_of_pos (φ : V →ₗ[ℝ] Ω)
    (hw : Continuous (fun η : V ↦ wallCoordinate A γ (φ η)))
    {η : V} (hη : 0 < wallCoordinate A γ (φ η)) :
    connectedComponentIn {θ : V | φ θ ∉ s.reducibleWall o} η =
      {θ : V | 0 < wallCoordinate A γ (φ θ)} := by
  have hne : γ ≠ 0 := by
    rintro rfl
    simp at hη
  have he (θ : V) := mem_reducibleWall_iff_wallCoordinate_eq_zero o A hc hs hb hne (η := φ θ)
  exact connectedComponentIn_eq_of_lt (convex_pos_wallCoordinate A φ γ).isPreconnected
    (fun θ hθ h ↦ (ne_of_gt hθ) ((he θ).1 h)) hη hη hw.continuousOn
    (fun θ hθ ↦ mt (he θ).2 hθ) (fun _ _ h ↦ h)

include hc hs hb in
/-- **The negative chamber** is the connected component through each of its points in the
complement of the reducible wall. -/
theorem connectedComponentIn_compl_reducibleWall_of_neg (φ : V →ₗ[ℝ] Ω)
    (hw : Continuous (fun η : V ↦ wallCoordinate A γ (φ η)))
    {η : V} (hη : wallCoordinate A γ (φ η) < 0) :
    connectedComponentIn {θ : V | φ θ ∉ s.reducibleWall o} η =
      {θ : V | wallCoordinate A γ (φ θ) < 0} := by
  have hw' : Continuous (fun θ : V ↦ wallCoordinate A (-γ) (φ θ)) := by
    simp only [wallCoordinate_neg]
    exact hw.neg
  have hη' : 0 < wallCoordinate A (-γ) (φ η) := by simpa using hη
  simpa only [wallCoordinate_neg, neg_pos] using
    connectedComponentIn_compl_reducibleWall_of_pos o A (Submodule.neg_mem _ hc)
      (Submodule.neg_mem _ hs) hb φ hw' hη'

include hc hs hb hne in
/-- Two parameters can be joined without encountering a reducible precisely
when their coordinates have strictly positive product. This excludes endpoints on the wall. -/
theorem joinedIn_compl_reducibleWall_iff (φ : V →ₗ[ℝ] Ω)
    (hw : Continuous (fun η : V ↦ wallCoordinate A γ (φ η))) (η θ : V) :
    JoinedIn {ξ : V | φ ξ ∉ s.reducibleWall o} η θ ↔
      0 < wallCoordinate A γ (φ η) * wallCoordinate A γ (φ θ) := by
  let D := {ξ : V | φ ξ ∉ s.reducibleWall o}
  have hoff (ξ : V) : ξ ∈ D ↔ wallCoordinate A γ (φ ξ) ≠ 0 :=
    not_congr (mem_reducibleWall_iff_wallCoordinate_eq_zero o A hc hs hb hne)
  constructor
  · intro h
    have hp := (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected
    have hm : θ ∈ connectedComponentIn D η :=
      hp.subset_connectedComponentIn
        (mem_pathComponentIn_self h.source_mem) pathComponentIn_subset h
    rcases lt_or_gt_of_ne ((hoff η).1 h.source_mem) with hη | hη
    · rw [connectedComponentIn_compl_reducibleWall_of_neg o A hc hs hb φ hw hη] at hm
      exact mul_pos_of_neg_of_neg hη hm
    · rw [connectedComponentIn_compl_reducibleWall_of_pos o A hc hs hb φ hw hη] at hm
      exact mul_pos hη hm
  · intro h
    rcases mul_pos_iff.mp h with ⟨hη, hθ⟩ | ⟨hη, hθ⟩
    · exact (((convex_pos_wallCoordinate A φ γ).isPathConnected ⟨η, hη⟩).joinedIn η hη θ hθ).mono
        (fun ξ hξ ↦ (hoff ξ).2 (ne_of_gt hξ))
    · exact (((convex_neg_wallCoordinate A φ γ).isPathConnected ⟨η, hη⟩).joinedIn η hη θ hθ).mono
        (fun ξ hξ ↦ (hoff ξ).2 (ne_of_lt hξ))

end TauCeti.SpinCStructure
