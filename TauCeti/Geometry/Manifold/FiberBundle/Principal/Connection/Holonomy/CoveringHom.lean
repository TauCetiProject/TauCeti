/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.EquivariantLift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
import TauCeti.Geometry.Manifold.FiberBundle.Principal.CoveringLift
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Lifting flat bundles along a covering homomorphism

Let `φ : G →* H` be a surjective smooth homomorphism of Lie groups whose differential
`dφ : 𝔤 → 𝔥` is invertible, such as the double cover `SU(2) → SO(3)`, and let `P` be a principal
`H`-bundle over `B`. The bundle `P` *lifts along* `φ` (`TauCeti.PrincipalBundle.LiftsAlong`) if it
receives a smooth map over `B`, equivariant along `φ`, from a principal `G`-bundle. For `SO(3)` and
its double cover this is the vanishing of the second Stiefel-Whitney class of `P`.

If `P` carries a flat connection `A`, the lifting problem for the bundle is equivalent to the
lifting problem for the holonomy representation `π₁(B, b₀) →* H` of `A`
(`TauCeti.PrincipalBundle.liftsAlong_iff_exists_comp_eq_flatHolonomy`).

* Let `F : Q → P` be a lift. The form `(dφ)⁻¹ ∘ F^* A` is a flat connection on `Q`, and `F` carries
  its horizontal curves to horizontal curves of `A`. So `φ` composed with its holonomy at `y` is the
  holonomy of `A` at `F y` (`TauCeti.PrincipalBundle.exists_flatHolonomy_eq_comp`).
* Let `σ : π₁(B, b₀) →* G` be a lift of the holonomy. The flat `H`-bundle of `φ ∘ σ` is isomorphic
  to `P`, and the flat `G`-bundle of `σ` maps to it. This direction needs neither the invertibility
  of `dφ` nor the surjectivity of `φ`
  (`TauCeti.PrincipalBundle.liftsAlong_of_comp_eq_flatHolonomy`).

## Main definitions

* `TauCeti.PrincipalBundle.LiftsAlong`: the principal `H`-bundle `P` lifts along `φ : G →* H`.

## Main results

* `TauCeti.PrincipalBundle.exists_flatHolonomy_eq_comp`: a flat connection lifts to every lift of
  the bundle, and its holonomy lifts with it.
* `TauCeti.PrincipalBundle.liftsAlong_iff_exists_comp_eq_flatHolonomy`: a bundle with a flat
  connection lifts along `φ` exactly when the holonomy representation does.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience,
  1963, Chapter II, §6 (mappings of connections) and §9 (flat connections).
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §2 (the obstruction to lifting a flat bundle to a covering
  group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

universe u

variable {B H : Type*} {G : Type u}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] [∀ b, MulAction Hᵐᵒᵖ (P b)]

variable (IB IG IH P) in
/-- A principal `H`-bundle `P` over `B` **lifts along** a homomorphism `φ : G →* H` if there is a
smooth principal `G`-bundle `Q` over `B` with a smooth map of total spaces `F : Q → P` over the
identity of `B` which is equivariant along `φ`,
`F (x · g) = F x · φ g`. The fibres of `Q` are taken in the universe of `G`. -/
def LiftsAlong (φ : G →* H) : Prop :=
  ∃ (Q : B → Type u) (_ : TopologicalSpace (TotalSpace G Q)) (_ : ∀ b, TopologicalSpace (Q b))
    (_ : FiberBundle G Q) (_ : ∀ b, MulAction Gᵐᵒᵖ (Q b)) (_ : PrincipalBundle G Q)
    (_ : ContMDiffFiberBundle ∞ G Q IB IG) (F : ManifoldTotalSpace G Q → ManifoldTotalSpace H P),
    ContMDiff (IB.prod IG) (IB.prod IH) ∞ F ∧
      (∀ (g : G) x, F (op g • x) = op (φ g) • F x) ∧
      ∀ x, ManifoldTotalSpace.proj H P (F x) = ManifoldTotalSpace.proj G Q x

variable [PrincipalBundle H P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ H P IB IH] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [FiniteDimensional ℝ EH] [IB.Boundaryless] [IG.Boundaryless] [IH.Boundaryless]
  [T2Space B] {β : EG →L[ℝ] EG →L[ℝ] EG} {β' : EH →L[ℝ] EH →L[ℝ] EH} {φ : G →* H}

section Lift

variable {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB IG] {F : ManifoldTotalSpace G Q → ManifoldTotalSpace H P}

/-- **A flat connection lifts along a homomorphism with invertible differential, and so does its
holonomy.** Let `F : Q → P` be a smooth map of principal bundles over `B`, equivariant along a
smooth homomorphism `φ : G →* H` with invertible differential `dφ`, and `A` a flat connection on
`P`. There is a flat connection `A'` on `Q` with `F^* A = dφ ∘ A'`, and the holonomy of `A` at `F y`
is `φ` composed with the holonomy of `A'` at `y`. -/
theorem exists_flatHolonomy_eq_comp (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (hφ' : Bijective (φ.groupLieAlgebraMap IG IH)) (hF : ContMDiff (IB.prod IG) (IB.prod IH) ∞ F)
    (hFφ : ∀ (g : G) x, F (op g • x) = op (φ g) • F x)
    (hFp : ∀ x, ManifoldTotalSpace.proj H P (F x) = ManifoldTotalSpace.proj G Q x)
    (A : flatConnectionForms H P IB IH hβ') :
    ∃ A' : flatConnectionForms G Q IB IG hβ,
      SmoothForm.mpullback F hF (A : SmoothForm (IB.prod IH) (ManifoldTotalSpace H P) EH 1) =
        SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A' ∧
      ∀ {b : B} (y : ManifoldTotalSpace G Q) (hy : ManifoldTotalSpace.proj G Q y = b),
        flatHolonomy hβ' (F y) ((hFp y).trans hy) A = φ.comp (flatHolonomy hβ y hy A') := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EH := FiniteDimensional.completeSpace ℝ EH
  obtain ⟨hA, hA0⟩ := (mem_flatConnectionForms_iff hβ').1 A.property
  let D : EG →L[ℝ] EH := φ.groupLieAlgebraMap IG IH
  let e : EG ≃L[ℝ] EH := (LinearEquiv.ofBijective D.toLinearMap hφ').toContinuousLinearEquiv
  have he : (e : EG →L[ℝ] EH) = φ.groupLieAlgebraMap IG IH := by ext v; rfl
  set A' := SmoothForm.mapCoeff (e.symm : EH →L[ℝ] EG) (SmoothForm.mpullback F hF A.val) with hA'
  have hconn : IsConnectionForm A' := hA.mapCoeff_symm_mpullback φ hF hFφ e he
  have hAA' : SmoothForm.mpullback F hF A.val = SmoothForm.mapCoeff (F := EG) (G := EH) D A' := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    simp only [hA', SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact (e.apply_symm_apply _).symm
  have hflat : gaugeCurvature β A' = 0 := by
    have h : SmoothForm.mapCoeff (F := EG) (G := EH) D (gaugeCurvature β A') = 0 := by
      rw [← gaugeCurvature_mpullback_eq_zero hF hA0, hAA']
      refine mapCoeff_gaugeCurvature (𝔨 := EG) (𝔩 := EH) β β' D (fun a b ↦ ?_) A'
      exact (congrArg _ (hβ a b)).trans ((ContMDiffMonoidMorphism.groupLieAlgebraMap_lie
        (⟨φ, hφ⟩ : ContMDiffMonoidMorphism IG IH ∞ G H) a b).trans (hβ' _ _).symm)
    refine SmoothBundleForm.ext fun x v ↦ hφ'.1 ?_
    have hx := congrArg (fun α ↦ α.val x v) h
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] at hx
    exact hx.trans (map_zero D).symm
  refine ⟨⟨A', (mem_flatConnectionForms_iff hβ).2 ⟨hconn, hflat⟩⟩, hAA', fun {b} y hy ↦ ?_⟩
  refine MonoidHom.ext fun γ ↦ ?_
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  rw [MonoidHom.comp_apply, flatHolonomy_ofCurve hβ' _ A (hc.mdifferentiable two_ne_zero),
    flatHolonomy_ofCurve hβ hy _ (hc.mdifferentiable two_ne_zero)]
  refine hconn.holonomy_apply_of_mfderiv_mem (h := id) hA (hF.mdifferentiable (by simp))
    (fun g ↦ hFφ g y) hFp (fun x v hv ↦ ?_) hc (hy.trans h₀.symm) (h₁.trans h₀.symm)
  rw [mem_horizontalDistribution] at hv ⊢
  refine (SmoothForm.mpullback_apply_one F hF A.val x v).symm.trans ?_
  rw [hAA', SmoothForm.coe_mapCoeff]
  exact (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).trans
    ((congrArg D hv).trans (map_zero D))

end Lift

/-- **A principal bundle with a flat connection whose holonomy lifts is itself lifted.** If the
holonomy of a flat connection on `P` factors as `φ ∘ σ`, then the flat `G`-bundle of `σ` maps to `P`
equivariantly along `φ`. -/
theorem liftsAlong_of_comp_eq_flatHolonomy [PathConnectedSpace B] [SigmaCompactSpace B]
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (A : flatConnectionForms H P IB IH hβ')
    {b₀ : B} {y₀ : ManifoldTotalSpace H P} (hy₀ : ManifoldTotalSpace.proj H P y₀ = b₀)
    {σ : FundamentalGroup B b₀ →* G} (hσ : φ.comp σ = flatHolonomy hβ' y₀ hy₀ A) :
    LiftsAlong IB IG IH P φ := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  have : ContinuousMul G := continuousMul_of_contMDiffMul IG ∞
  have : ContinuousMul H := continuousMul_of_contMDiffMul IH ∞
  have hcov := UniversalCover.isQuotientCoveringMap (x₀ := b₀)
  let Q := (σ.flatBundleCore hcov).Fiber
  have := Extend.contMDiffFiberBundle (P := Q) (IB := IB) IG (hρ := hφ.continuous) hφ
  let j : ManifoldTotalSpace G Q → ManifoldTotalSpace H (Extend Q φ hφ.continuous) :=
    ManifoldTotalSpace.fiberwiseMap (F := G) (F' := H) fun _ ↦ Extend.inl φ hφ.continuous
  have hj : ContMDiff (IB.prod IG) (IB.prod IH) ∞ j := by
    simp only [j, ManifoldTotalSpace.fiberwiseMap_eq]
    exact Extend.contMDiff_inl hφ.continuous hφ
  have hjφ (g : G) (x) : j (op g • x) = op (φ g) • j x :=
    ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : Gᵐᵒᵖ ↦ op (φ a.unop))
      (fun b p a ↦ Extend.inl_smul φ hφ.continuous p a.unop) (op g) x
  have hjp (x) : ManifoldTotalSpace.proj H _ (j x) = ManifoldTotalSpace.proj G Q x :=
    ManifoldTotalSpace.proj_fiberwiseMap _ x
  obtain ⟨hA, hA0⟩ := (mem_flatConnectionForms_iff hβ').1 A.property
  have hq := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA hA0
  obtain ⟨Ψ, hΨ, hΨg, hΨp, -⟩ := exists_equivariant_map_of_smul_eq hcov
    (UniversalCover.isLocalDiffeomorph_proj b₀) (ρ := φ.comp σ)
    (s := fun e ↦ j (σ.flatBundleLift hcov e))
    (hj.comp (σ.contMDiff_flatBundleLift IB IG))
    (WithHorizontalLeafTopology.contMDiff_universalCoverLift hA hA0 hq y₀ hy₀)
    (fun e ↦ (hjp _).trans (σ.proj_flatBundleLift hcov e))
    (WithHorizontalLeafTopology.proj_universalCoverLift hq y₀ hy₀)
    (fun γ e ↦ by simp only [σ.flatBundleLift_smul, hjφ, map_inv, MonoidHom.comp_apply])
    (fun γ e ↦ by
      rw [hσ, flatHolonomy_eq_holonomy hβ' hy₀ A hq]
      exact WithHorizontalLeafTopology.universalCoverLift_smul hq y₀ hy₀ hA γ e)
  exact ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Ψ ∘ j, hΨ.comp hj, fun g x ↦ by simp only [comp_apply, hjφ, hΨg],
    fun x ↦ (hΨp _).trans (hjp x)⟩

/-- **A bundle with a flat connection lifts along a covering homomorphism exactly when its holonomy
representation lifts.** Let `φ : G →* H` be a surjective smooth homomorphism of Lie groups with
invertible differential, and `A` a flat connection on the principal `H`-bundle `P`. Then `P` lifts
to a principal `G`-bundle along `φ` if and only if the holonomy of `A` lifts to a homomorphism
`π₁(B, b₀) →* G`. In particular the second condition does not depend on `A`. -/
theorem liftsAlong_iff_exists_comp_eq_flatHolonomy [PathConnectedSpace B] [SigmaCompactSpace B]
    (hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆) (hφ : ContMDiff IG IH ∞ φ)
    (hφ' : Bijective (φ.groupLieAlgebraMap IG IH)) (hφs : Surjective φ)
    (A : flatConnectionForms H P IB IH hβ')
    {b₀ : B} {y₀ : ManifoldTotalSpace H P} (hy₀ : ManifoldTotalSpace.proj H P y₀ = b₀) :
    LiftsAlong IB IG IH P φ ↔
      ∃ σ : FundamentalGroup B b₀ →* G, φ.comp σ = flatHolonomy hβ' y₀ hy₀ A := by
  have : LieGroup IG (minSmoothness ℝ 3) G := .of_le (n := ∞) (by simp)
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ liftsAlong_of_comp_eq_flatHolonomy hβ' hφ A hy₀ hσ⟩
  rintro ⟨Q, _, _, _, _, _, _, F, hF, hFφ, hFp⟩
  obtain ⟨x, hx⟩ := ManifoldTotalSpace.proj_surjective G Q b₀
  obtain ⟨h, hh⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq H
    ((hFp x).trans (hx.trans hy₀.symm))
  obtain ⟨g, rfl⟩ := hφs h
  obtain ⟨A', -, hA'⟩ := exists_flatHolonomy_eq_comp
    (GroupLieAlgebra.bracketCLM_apply IG G) hβ' hφ hφ' hF hFφ hFp A
  have hy : F (op g • x) = y₀ := (hFφ g x).trans hh
  subst hy
  exact ⟨_, (hA' _ ((ManifoldTotalSpace.proj_smul _ x).trans hx)).symm⟩

end TauCeti.PrincipalBundle
