/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.GaussClass
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev
import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Naturality
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Pullback

/-!
# The difference of two vector fields along a framed surface

Let `E` be an oriented rank-three vector bundle with fibre metrics over a closed three-manifold `M`,
such as its tangent bundle. The classes of two nowhere vanishing sections `V` and `W` of `E` differ
by a class `[W] - [V] ∈ H²(M; ℤ)` (`TauCeti.VectorFieldClass.addTorsor`). This file computes the
pullback of this class along a smooth map `f : N → M` over which `E` has a frame `b`, for instance
the inclusion of a closed oriented surface along which `E` is trivial. In the frame, `V` and `W`
have Gauss maps `g, h : N → S²`, and

`f^*([W] - [V]) = h^* κ - g^* κ`

for the Gauss class `κ ∈ H²(S²; ℤ)` (`TauCeti.SpinCStructure.gaussClass`). When `N` is a closed
oriented surface, evaluation on its fundamental class gives

`⟨f^*([W] - [V]), [N]⟩ = ε (deg h - deg g)`

(`TauCeti.VectorFieldClass.evalFundamentalClass_singularCohomologyMap_vsub`), where
`ε = TauCeti.circleBundleTransitionSign` is a universal sign.

Here `V` and `W` have no zeros on all of `M`. So if `f` is the inclusion of a sphere which bounds a
ball in `M`, both sides of the formula vanish, since `f` factors through the contractible ball. To
compare fields on such a sphere when one of them has zeros inside the ball, use
`TauCeti.SpinCStructure.singularCohomologyMap_gaussClass_sub_vadd`, which only needs the two
sections to be nonvanishing on the sphere.

## Main results

* `TauCeti.VectorFieldClass.singularCohomologyMap_vsub_eq_singularCohomologyMap_gaussClass_sub`:
  the pullback of the difference class is the difference of the pullbacks of the Gauss class.
* `TauCeti.VectorFieldClass.evalFundamentalClass_singularCohomologyMap_vsub`: on a closed oriented
  surface it evaluates to the difference of the degrees of the Gauss maps, up to a universal sign.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6 and Lemma 2.19.
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Module
open scoped ContDiff EuclideanSpace Manifold

namespace TauCeti.VectorFieldClass

open OrthonormalFrameBundle SpinCStructure

/-- The group `H²(M; ℤ)` of singular cohomology classes, in which transition classes of principal
circle bundles take values. -/
local macro "H²(" M:term "; " "ℤ" ")" : term =>
  `((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj
    (TopCat.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (TopCat.of $M) 2))

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The standard orientation of `ℝ³`. -/
local notation "o₀" =>
  Basis.orientation (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))

variable {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) [T2Space M] [CompactSpace M]
  {V W : ∀ x, E x}
  {hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)} {hV₀ : ∀ x, V x ≠ 0}
  {hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)} {hW₀ : ∀ x, W x ≠ 0}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [IM.Boundaryless] (hEM : finrank ℝ EM = 3) (hF : finrank ℝ F = 3)

section Smooth

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
  {IN : ModelWithCorners ℝ EN HN} [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
  [SecondCountableTopology N] [IN.Boundaryless] (f : C^∞⟮IN, N; IM, M⟯)
  {b : ∀ y, ℝ³ ≃ₗᵢ[ℝ] E (f y)}
  (hb : Continuous fun p : N × ℝ³ ↦ (⟨f p.1, b p.1 p.2⟩ : TotalSpace F E))
  (hs : ∀ y, Orientation.map (Fin 3) (b y).toLinearEquiv o = s (f y))

include hb hs in
/-- **The difference class of two vector fields, pulled back to a manifold along which the bundle is
framed.** Let `E` be an oriented rank-three bundle over a closed three-manifold `M`, such as its
tangent bundle, let `f : N → M` be a smooth map, and let `b y : ℝ³ ≃ₗᵢ[ℝ] E (f y)` be a continuous
frame of `E` along `f`, carrying `o` to the orientation of `E`. Let `V` and `W` be nowhere vanishing
sections of `E`, with Gauss maps `g` and `h` along `f`: `V (f y)` and `W (f y)` point in the
directions of `b y (g y)` and `b y (h y)`. Then the difference class pulls back to the difference
of the pullbacks of the Gauss class, `f^*([W] - [V]) = h^* κ - g^* κ` in `H²(N; ℤ)`. -/
theorem singularCohomologyMap_vsub_eq_singularCohomologyMap_gaussClass_sub (g h : C(N, S²))
    (hg : ∀ y, SameRay ℝ (b y (g y)) (V (f y))) (hh : ∀ y, SameRay ℝ (b y (h y)) (W (f y))) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2) (mk hW hW₀ -ᵥ mk hV hV₀) =
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom h) 2) (gaussClass o) -
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom g) 2) (gaussClass o) := by
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let f' : C(N, M) := ⟨f, f.contMDiff.continuous⟩
  have hfV : Continuous fun y ↦ (⟨y, V (f y)⟩ : TotalSpace F ((f : N → M) *ᵖ E)) :=
    Pullback.continuous_section_comp hV f'.continuous
  have hfW : Continuous fun y ↦ (⟨y, W (f y)⟩ : TotalSpace F ((f : N → M) *ᵖ E)) :=
    Pullback.continuous_section_comp hW f'.continuous
  have hb' : Continuous fun p : N × ℝ³ ↦
      (⟨p.1, b p.1 p.2⟩ : TotalSpace F ((f : N → M) *ᵖ E)) :=
    Pullback.continuous_iff.2 ⟨continuous_fst, hb⟩
  have hmain := singularCohomologyMap_gaussClass_sub_vadd o IN (s.pullback f') hF hb'
    (fun y ↦ (hs y).trans (s.pullback_apply f' y).symm) g h
    hfV (fun y ↦ hV₀ (f y)) hfW (fun y ↦ hW₀ (f y)) hg hh
  have hv := OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2
    (nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF f' hV hV₀ hfV (fun y ↦ hV₀ (f y))
      fun _ ↦ rfl)
  have hw := OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2
    (nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF f' hW hW₀ hfW (fun y ↦ hW₀ (f y))
      fun _ ↦ rfl)
  let := addTorsor IM (V := E) s o hEM hF
  have hd := (vsub_eq_iff IM s o hEM hF (mk hW hW₀ -ᵥ mk hV hV₀) (mk hV hV₀) (mk hW hW₀)).1 rfl
  rw [toSpinCIsoClass_mk, toSpinCIsoClass_mk] at hd
  have hp := (pullback_vadd (IN := IN) _ (mk hW hW₀ -ᵥ mk hV hV₀) f).symm.trans
    (congrArg (OrthonormalFrameLift.IsoClass.pullback · f) hd)
  let := isoClassAddAction IN (F := F) (V := (f : N → M) *ᵖ E) (n := 3)
  refine vadd_left_injective IN (OrthonormalFrameLift.IsoClass.mk
    (vectorFieldSpinCStructure (s.pullback f') o hfV (fun y ↦ hV₀ (f y)) hF)) ?_
  refine .trans ?_ hmain.symm
  exact (congrArg (_ +ᵥ ·) (hv.trans (OrthonormalFrameLift.IsoClass.pullback_mk _ f).symm)).trans
    (hp.trans ((OrthonormalFrameLift.IsoClass.pullback_mk _ f).trans hw.symm))

end Smooth

/-! ### The degree formula on surfaces -/

section Degree

variable {X N : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace X N]
  [IsManifold 𝓘(ℝ, X) ∞ N] (oN : HomologicalOrientation N X 2) (hX : finrank ℝ X = 2)
  (f : C^∞⟮𝓘(ℝ, X), N; IM, M⟯) {b : ∀ y, ℝ³ ≃ₗᵢ[ℝ] E (f y)}
  (hb : Continuous fun p : N × ℝ³ ↦ (⟨f p.1, b p.1 p.2⟩ : TotalSpace F E))
  (hs : ∀ y, Orientation.map (Fin 3) (b y).toLinearEquiv o = s (f y))

include hb hs in
/-- **The difference class of two vector fields on a surface is a difference of degrees.** Let `E`
be an oriented rank-three bundle over a closed three-manifold `M`, let `f : N → M` be a smooth map
from a closed oriented surface, and let `b` be a continuous orthonormal frame of `E` along `f`,
carrying `o` to the orientation of `E`. If `V` and `W` are nowhere vanishing sections of `E` with
Gauss maps `g, h : N → S²` in the frame `b`, then `⟨f^*([W] - [V]), [N]⟩ = ε (deg h - deg g)`, for
the universal sign `ε = TauCeti.circleBundleTransitionSign` relating the transition classes of
circle bundles, through which `H²(M; ℤ)` acts, to first Chern classes. The sphere carries its
outward-normal orientation. -/
theorem evalFundamentalClass_singularCohomologyMap_vsub (g h : C(N, S²))
    (hg : ∀ y, SameRay ℝ (b y (g y)) (V (f y))) (hh : ∀ y, SameRay ℝ (b y (h y)) (W (f y))) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    (oN.evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id N)
        (((TopCat.of N).uliftIntCohomologyIso 2).inv
          ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
              (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2)
            (mk hW hW₀ -ᵥ mk hV hV₀)))).down =
      circleBundleTransitionSign *
        (oN.degree ((Orientation.sphereOrientation o₀).toHomologicalOrientation
            (finrank_euclideanSpace_fin (𝕜 := ℝ))) hX h -
          oN.degree ((Orientation.sphereOrientation o₀).toHomologicalOrientation
            (finrank_euclideanSpace_fin (𝕜 := ℝ))) hX g) := by
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  have := ChartedSpace.secondCountable_of_sigmaCompact X N
  have hd := singularCohomologyMap_vsub_eq_singularCohomologyMap_gaussClass_sub s o IM hEM hF
    (hV₀ := hV₀) (hW₀ := hW₀) (hV := hV) (hW := hW) f hb hs g h hg hh
  refine (congrArg (fun c ↦ (oN.evalFundamentalClass hX (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.id N) c).down)
      ((congrArg ((TopCat.of N).uliftIntCohomologyIso 2).inv hd).trans (map_sub _ _ _))).trans ?_
  rw [map_sub, ULift.sub_down, evalFundamentalClass_singularCohomologyMap_gaussClass,
    evalFundamentalClass_singularCohomologyMap_gaussClass]
  ring

end Degree

end TauCeti.VectorFieldClass
