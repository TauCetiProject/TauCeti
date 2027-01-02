/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.TransitionSign
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Orientation.Sphere.EulerClass
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.FirstChernClass
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Naturality
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EulerClass
import TauCeti.Topology.FiberBundle.Trivial
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.FirstChernClass
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Homotopy
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Isometry
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation

/-!
# The difference of two vector fields on a framed bundle and their Gauss maps

Let `E` be an oriented rank-three vector bundle with fibre metrics over a manifold `N`, with a frame
`b x : ℝ³ ≃ E x`, such as the restriction of the tangent bundle of a three-manifold to a surface in
a chart. A nowhere vanishing section `V` of `E` has a **Gauss map** `g : N → S²`, with `V x` in the
direction of `b x (g x)`. The `Spinᶜ` structures of two such sections `V` and `W` differ by a class
of `H²(N; ℤ)`. This file computes it from the Gauss maps `g` of `V` and `h` of `W`:

`𝔰(W) = (h^* κ - g^* κ) +ᵥ 𝔰(V)`

(`TauCeti.SpinCStructure.singularCohomologyMap_gaussClass_sub_vadd`) for one class
`κ ∈ H²(S²; ℤ)`, the **Gauss class** (`TauCeti.SpinCStructure.gaussClass`). It is the difference of
the `Spinᶜ` structures of the tautological field `x ↦ x` and of the constant field `e₀` on the
trivial bundle `S² × ℝ³`.

**Method.** The frame and the Gauss map make `V` the pullback of the tautological field, and the
first vector `b e₀` of the frame the pullback of the constant field. The action of `H²` is natural
for smooth maps and for isometries of bundles, so `g^* κ` is the difference of `V` and `b e₀`. A
continuous Gauss map is first deformed to a smooth one, which does not change the `Spinᶜ`
structure.

**The value of `κ`.** On the fundamental class of the sphere, with its outward-normal orientation,
`κ` takes the value `ε = TauCeti.circleBundleTransitionSign`
(`TauCeti.SpinCStructure.evalFundamentalClass_gaussClass`), because the plane field orthogonal to
the tautological field is the tangent bundle of the sphere, of Euler number two. So on a closed
oriented surface, `⟨g^* κ, [N]⟩` is the degree of `g` up to the universal sign `ε`
(`TauCeti.SpinCStructure.evalFundamentalClass_singularCohomologyMap_gaussClass`).

## Main definitions

* `TauCeti.SpinCStructure.gaussClass`: the class `κ ∈ H²(S²; ℤ)`.

## Main results

* `TauCeti.SpinCStructure.gaussClass_vadd`: `κ` takes the constant field to the tautological field.
* `TauCeti.SpinCStructure.singularCohomologyMap_gaussClass_vadd`: the pullback of `κ` along the
  Gauss map of a section of a framed bundle takes the first frame vector to the section.
* `TauCeti.SpinCStructure.singularCohomologyMap_gaussClass_sub_vadd`: the difference of the `Spinᶜ`
  structures of two sections of a framed bundle.
* `TauCeti.SpinCStructure.evalFundamentalClass_gaussClass`: `⟨κ, [S²]⟩ = ε`.
* `TauCeti.SpinCStructure.evalFundamentalClass_singularCohomologyMap_gaussClass`:
  `⟨g^* κ, [N]⟩ = deg g · ε`.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Module
open scoped ContDiff EuclideanSpace Manifold

namespace TauCeti.SpinCStructure

open OrthonormalFrameBundle
open OrthonormalFrameLift.IsoClass (fiberOrientation_mk)

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The first standard basis vector of `ℝ³`. -/
local notation "e₀" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The standard orientation of `ℝ³`. -/
local notation "o₀" =>
  Basis.orientation (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))

variable (o : Orientation ℝ ℝ³ (Fin 3))

/-- The tautological field and the constant field `e₀` of the trivial bundle over the unit sphere
differ by a unique class of `H²(S²; ℤ)`. -/
private theorem existsUnique_gauss :
    letI := isoClassAddAction (𝓡 2) (F := ℝ³) (V := Bundle.Trivial S² ℝ³) (n := 3)
    ∃! a : H²(S²; ℤ),
      a +ᵥ OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure (.trivial S² o) o
          (V := fun _ ↦ e₀) (Trivial.continuous_section_iff.2 continuous_const) (fun x ↦ by simp)
          (by simp)) =
        OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure (.trivial S² o) o
          (V := fun x ↦ (x : ℝ³)) (Trivial.continuous_section_iff.2 continuous_subtypeVal)
          (fun x ↦ ne_zero_of_mem_unit_sphere x) (by simp)) :=
  existsUnique_vadd_eq (𝓡 2) o (by
    rw [fiberOrientation_mk, fiberOrientation_mk]
    funext x
    exact (fiberOrientation_vectorFieldSpinCStructure _ _ _ _ _ x).trans
      (fiberOrientation_vectorFieldSpinCStructure _ _ _ _ _ x).symm)

/-- The **Gauss class** `κ ∈ H²(S²; ℤ)` of the unit sphere of `ℝ³`: the difference between the
`Spinᶜ` structures, on the trivial bundle `S² × ℝ³`, of the tautological field `x ↦ x` and of the
constant field `e₀` (`TauCeti.SpinCStructure.gaussClass_vadd`). Here `o` is the orientation both of
the bundle and of the model `ℝ³`. The value of `κ` on the fundamental class of the sphere is the
universal sign `TauCeti.circleBundleTransitionSign`, whichever `o` is
(`TauCeti.SpinCStructure.evalFundamentalClass_gaussClass`). -/
def gaussClass : H²(S²; ℤ) := (existsUnique_gauss o).choose

/-- **The Gauss class takes the constant field to the tautological field**: `κ +ᵥ 𝔰(e₀) = 𝔰(x ↦ x)`
on the trivial bundle `S² × ℝ³`. -/
theorem gaussClass_vadd
    (h₀ : Continuous fun x ↦ (⟨x, e₀⟩ : TotalSpace ℝ³ (Bundle.Trivial S² ℝ³)))
    (h₁ : Continuous fun x : S² ↦ (⟨x, (x : ℝ³)⟩ : TotalSpace ℝ³ (Bundle.Trivial S² ℝ³)))
    (he₀ : ∀ _ : S², e₀ ≠ 0) (hx₀ : ∀ x : S², (x : ℝ³) ≠ 0) (hF : finrank ℝ ℝ³ = 3) :
    letI := isoClassAddAction (𝓡 2) (F := ℝ³) (V := Bundle.Trivial S² ℝ³) (n := 3)
    gaussClass o +ᵥ OrthonormalFrameLift.IsoClass.mk
        (vectorFieldSpinCStructure (.trivial S² o) o (V := fun _ ↦ e₀) h₀ he₀ hF) =
      OrthonormalFrameLift.IsoClass.mk
        (vectorFieldSpinCStructure (.trivial S² o) o (V := fun x ↦ (x : ℝ³)) h₁ hx₀ hF) :=
  (existsUnique_gauss o).choose_spec.1

/-! ### Sections of a framed bundle -/

section Framed

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*}
  [TopologicalSpace HN] {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  (IN : ModelWithCorners ℝ EN HN) [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : N → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3)) (hF : finrank ℝ F = 3)
  {b : ∀ x, ℝ³ ≃ₗᵢ[ℝ] E x} (hb : Continuous fun p : N × ℝ³ ↦ (⟨p.1, b p.1 p.2⟩ : TotalSpace F E))
  (hs : ∀ x, Orientation.map (Fin 3) (b x).toLinearEquiv o = s x)

omit [SecondCountableTopology N] [T2Space N] in
include hb in
/-- Sections with homotopic Gauss maps have the same `Spinᶜ` structure. -/
private theorem mk_vectorFieldSpinCStructure_eq_of_homotopy [R1Space N] [ParacompactSpace N]
    {g g' : C(N, S²)} (H : g.Homotopy g') {V : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, b x (g' x)⟩ : TotalSpace F E)) (hW₀ : ∀ x, b x (g' x) ≠ 0)
    (hVb : ∀ x, SameRay ℝ (b x (g x)) (V x)) :
    OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hV hV₀ hF) =
      OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hW hW₀ hF) := by
  have hne (x : N) (u : S²) : b x u ≠ 0 :=
    (map_ne_zero_iff _ (b x).injective).2 (ne_zero_of_mem_unit_sphere u)
  have hU : Continuous fun x ↦ (⟨x, b x (g x)⟩ : TotalSpace F E) :=
    hb.comp (continuous_id.prodMk (by fun_prop))
  rw [← vectorFieldSpinCStructure_congr s o hU (fun x ↦ hne x (g x)) hV hV₀ hF hVb]
  exact OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2
    (nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn s o hU _ hW hW₀ hF <|
      nonvanishingHomotopicOn_iff.2 ⟨fun x t ↦ b x (H (t, x)),
        (hb.comp (continuous_fst.prodMk (by fun_prop))).continuousOn, fun x _ t ↦ hne x _,
        fun x _ ↦ by simp, fun x _ ↦ by simp⟩)

include hb hs in
/-- **The pullback of the Gauss class along a Gauss map.** Let `E` be an oriented rank-three bundle
over a manifold `N` with a continuous frame `b x : ℝ³ ≃ₗᵢ[ℝ] E x` carrying `o` to the orientation
of `E`, and let `V₀ = b e₀` be its first vector. Let `V` be a continuous nowhere vanishing section
of `E` with Gauss map `g`, that is, `V x` points in the direction of `b x (g x)`. Then
`g^* κ +ᵥ 𝔰(V₀) = 𝔰(V)`. -/
theorem singularCohomologyMap_gaussClass_vadd (g : C(N, S²)) {V V₀ : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hV' : Continuous fun x ↦ (⟨x, V₀ x⟩ : TotalSpace F E)) (hV₀' : ∀ x, V₀ x ≠ 0)
    (hVb : ∀ x, SameRay ℝ (b x (g x)) (V x)) (hV₀b : ∀ x, b x e₀ = V₀ x) :
    letI := isoClassAddAction IN (F := F) (V := E) (n := 3)
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom g) 2) (gaussClass o) +ᵥ
        OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hV' hV₀' hF) =
      OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hV hV₀ hF) := by
  let := isoClassAddAction IN (F := F) (V := E) (n := 3)
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IN
  obtain ⟨g', hg', ⟨H⟩⟩ := g.exists_contMDiff_homotopic (I := IN) (J := 𝓡 2) (⊤ : ℕ∞)
  have hb' : Continuous fun v : TotalSpace ℝ³ ((g' : N → S²) *ᵖ (Bundle.Trivial S² ℝ³)) ↦
      (⟨v.proj, (b v.proj : ((g' : N → S²) *ᵖ (Bundle.Trivial S² ℝ³)) v.proj ≃ₗᵢ[ℝ] E v.proj)
        v.snd⟩ : TotalSpace F E) :=
    hb.comp ((Pullback.continuous_proj _ _ _).prodMk (continuous_snd.comp
      ((Bundle.Trivial.homeomorphProd S² ℝ³).continuous.comp (Pullback.continuous_lift _ _ _))))
  have hW : Continuous fun x ↦ (⟨x, b x (g' x)⟩ : TotalSpace F E) :=
    hb.comp (continuous_id.prodMk (by fun_prop))
  have hW₀ (x : N) : b x (g' x) ≠ 0 :=
    (map_ne_zero_iff _ (b x).injective).2 (ne_zero_of_mem_unit_sphere _)
  have hs' (y : N) : Orientation.map (Fin 3) (b y).toLinearEquiv
      (VectorBundleOrientation.trivial S² o (g' y)) = s y := by
    rw [VectorBundleOrientation.trivial_apply, hs]
  let G : C^∞⟮IN, N; 𝓡 2, S²⟯ := ⟨g', hg'⟩
  have hg := TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom g)
    (g := TopCat.ofHom g') H (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2
  have hG := map_pullback_mk_vectorFieldSpinCStructure (.trivial S² o) o s (by simp) hF G
    (V := fun x ↦ (x : ℝ³)) hb' hs' (Trivial.continuous_section_iff.2 (by fun_prop))
    (fun x ↦ ne_zero_of_mem_unit_sphere x) hW hW₀ fun _ ↦ rfl
  have hG₀ := map_pullback_mk_vectorFieldSpinCStructure (.trivial S² o) o s (by simp) hF G
    (V := fun _ ↦ e₀) hb' hs' (Trivial.continuous_section_iff.2 (by fun_prop))
    (fun x ↦ by simp) hV' hV₀' hV₀b
  have h := pullback_vadd (IM := 𝓡 2) (IN := IN)
    (OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure (.trivial S² o) o
      (V := fun _ ↦ e₀) (Trivial.continuous_section_iff.2 continuous_const) (fun x ↦ by simp)
      (by simp))) (gaussClass o) G
  rw [gaussClass_vadd o _ (Trivial.continuous_section_iff.2 continuous_subtypeVal) _
    fun x ↦ ne_zero_of_mem_unit_sphere x] at h
  rw [mk_vectorFieldSpinCStructure_eq_of_homotopy o s hF hb H hV hV₀ hW hW₀ hVb, hg]
  refine ((congrArg (_ +ᵥ ·) hG₀.symm).trans (map_vadd (IM := IN) _ _ _ hb').symm).trans ?_
  exact (congrArg (OrthonormalFrameLift.IsoClass.map · _ hb') h).symm.trans hG

include hb hs in
/-- **The difference of two vector fields on a framed bundle is the difference of the pullbacks of
the Gauss class along their Gauss maps.** Let `E` be an oriented rank-three bundle over a manifold
`N` with a continuous frame `b x : ℝ³ ≃ₗᵢ[ℝ] E x` carrying `o` to the orientation of `E`. Let `V`
and `W` be continuous nowhere vanishing sections of `E` with Gauss maps `g` and `h`, that is,
`V x` and `W x` point in the directions of `b x (g x)` and `b x (h x)`. Then
`(h^* κ - g^* κ) +ᵥ 𝔰(V) = 𝔰(W)`. -/
theorem singularCohomologyMap_gaussClass_sub_vadd (g h : C(N, S²)) {V W : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
    (hg : ∀ x, SameRay ℝ (b x (g x)) (V x)) (hh : ∀ x, SameRay ℝ (b x (h x)) (W x)) :
    letI := isoClassAddAction IN (F := F) (V := E) (n := 3)
    ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom h) 2) (gaussClass o) -
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom g) 2) (gaussClass o)) +ᵥ
        OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hV hV₀ hF) =
      OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hW hW₀ hF) := by
  let := isoClassAddAction IN (F := F) (V := E) (n := 3)
  have hU : Continuous fun x ↦ (⟨x, b x e₀⟩ : TotalSpace F E) :=
    hb.comp (continuous_id.prodMk continuous_const)
  have hU₀ (x : N) : b x e₀ ≠ 0 := (map_ne_zero_iff _ (b x).injective).2 (by simp)
  rw [← singularCohomologyMap_gaussClass_vadd o IN s hF hb hs g hV hV₀ hU hU₀ hg fun _ ↦ rfl,
    ← singularCohomologyMap_gaussClass_vadd o IN s hF hb hs h hW hW₀ hU hU₀ hh fun _ ↦ rfl,
    vadd_vadd, sub_add_cancel]

end Framed

/-! ### The value of the Gauss class -/

/-- The first Chern class of the `Spinᶜ` structure of a nowhere vanishing section of a trivial
bundle does not depend on the orientation used both for the bundle and for the model. -/
private theorem firstChernClass_trivialSection {X : Type} [TopologicalSpace X] {V : X → ℝ³}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace ℝ³ (Bundle.Trivial X ℝ³)))
    (hV₀ : ∀ x, V x ≠ 0) (hF : finrank ℝ ℝ³ = 3) :
    (vectorFieldSpinCStructure (.trivial X o) o hV hV₀ hF).firstChernClass =
      (VectorBundleOrientation.trivial X o₀).orthogonalEulerClass hV hV₀ hF := by
  rcases o.eq_or_eq_neg o₀ (by simp) with rfl | rfl
  · rw [firstChernClass_vectorFieldSpinCStructure]
  · rw [firstChernClass_vectorFieldSpinCStructure_neg_orientation,
      ← VectorBundleOrientation.neg_trivial, VectorBundleOrientation.orthogonalEulerClass_neg,
      neg_neg]

/-- **The Gauss class evaluates to `±1` on the sphere**: for the outward-normal orientation of `S²`
in `ℝ³` with its standard orientation, `⟨κ, [S²]⟩ = ε`, the universal sign
`TauCeti.circleBundleTransitionSign` relating the transition classes of circle bundles, through
which `H²` acts on `Spinᶜ` structures, to first Chern classes. The first Chern classes of the
`Spinᶜ` structures of the tautological and constant fields are the Euler classes of `TS²` and of a
trivial plane bundle, so `2 ε ⟨κ, [S²]⟩ = χ(S²) = 2`. -/
theorem evalFundamentalClass_gaussClass :
    (((Orientation.sphereOrientation o₀).toHomologicalOrientation
        (finrank_euclideanSpace_fin (𝕜 := ℝ))).evalFundamentalClass finrank_euclideanSpace_fin
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S²)
        (((TopCat.of S²).uliftIntCohomologyIso 2).inv (gaussClass o))).down =
      circleBundleTransitionSign := by
  have hv := congrArg SpinCStructure.IsoClass.firstChernClass
    (gaussClass_vadd o (Trivial.continuous_section_iff.2 continuous_const)
      (Trivial.continuous_section_iff.2 continuous_subtypeVal) (by simp)
      (fun x ↦ ne_zero_of_mem_unit_sphere x) (by simp))
  rw [IsoClass.firstChernClass_vadd, IsoClass.firstChernClass_mk, IsoClass.firstChernClass_mk,
    firstChernClass_trivialSection, firstChernClass_trivialSection,
    VectorBundleOrientation.orthogonalEulerClass_eq_zero_of_linearIndependent _ _ _
      (W := fun _ ↦ EuclideanSpace.single 1 1) (Trivial.continuous_section_iff.2 continuous_const) _
      fun _ ↦ ?_, zero_add, ← Orientation.eulerClass_sphereOrientation] at hv
  · have h := (Orientation.sphereOrientation o₀).evalFundamentalClass_eulerClass_eq_eulerChar
      (n := 1) finrank_euclideanSpace_fin
    rw [← hv, map_zsmul, eulerChar_sphere (E := ℝ³) (n := 2) (by simp)] at h
    -- The value of an integral multiple, read in `ℤ`, is the multiple of the value.
    have h' := (ULift.smul_down _ _).symm.trans h
    rw [smul_eq_mul] at h'
    generalize ULift.down _ = m at h' ⊢
    generalize circleBundleTransitionSign = ε at h' ⊢
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num at h' ⊢ <;> omega
  · convert (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.comp ![0, 1]
      (by decide)
    ext i : 1
    fin_cases i <;> simp

/-- **The pullback of the Gauss class evaluates to the degree, up to a universal sign**: for a
continuous map `g : N → S²` from a closed oriented surface, `⟨g^* κ, [N]⟩ = deg g · ε`, with `S²`
carrying its outward-normal orientation. -/
theorem evalFundamentalClass_singularCohomologyMap_gaussClass {X N : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace X N] (oN : HomologicalOrientation N X 2) (hX : finrank ℝ X = 2)
    (g : C(N, S²)) :
    (oN.evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        (((TopCat.of N).uliftIntCohomologyIso 2).inv
          ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
              (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom g) 2) (gaussClass o)))).down =
      oN.degree ((Orientation.sphereOrientation o₀).toHomologicalOrientation
        (finrank_euclideanSpace_fin (𝕜 := ℝ))) hX g * circleBundleTransitionSign := by
  have : PreconnectedSpace S² := Subtype.preconnectedSpace <|
    isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) _ _
  have h := ConcreteCategory.congr_hom
    (TopCat.uliftIntCohomologyIso_inv_naturality _ (TopCat.ofHom g) 2) (gaussClass o)
  refine (congrArg (fun c ↦ (oN.evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.id N) c).down) h).trans ?_
  refine (congrArg ULift.down (oN.evalFundamentalClass_id_singularCohomologyMap_eq_degree_smul hX
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ((Orientation.sphereOrientation o₀).toHomologicalOrientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ))) finrank_euclideanSpace_fin g _)).trans ?_
  rw [← evalFundamentalClass_gaussClass o]
  exact ULift.smul_down _ _

end TauCeti.SpinCStructure
