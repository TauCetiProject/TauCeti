/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Descent
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Tensorial forms along equivariant maps of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, let `φ : G →* H` be a homomorphism, and let `f : P → Q` be a smooth map of fibres over each
point of `B` which is equivariant along `φ`, `f (p · g) = f p · φ(g)`. The main example is the
canonical map from `P` to its extension of structure group `P ×_φ H`. This file relates the
tensorial forms of type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) on the two total spaces.

* **Restriction.** If a linear map `L : 𝔥 → 𝔤` satisfies `L (Ad(φ g) Z) = Ad(g) (L Z)`, then
  `L ∘ f^* η` is tensorial on `P` for every tensorial form `η` on `Q`.
* **Uniqueness.** A tensorial form on `Q` is determined by its pullback along `f`: every point of
  `Q` is a right translate of a point of the image of `f`, and a tensorial form sees tangent vectors
  only through their images in the tangent space of `B`.
* **Extension.** A smooth `𝔥`-valued form `c` on `P` which vanishes on vertical vectors and
  satisfies `R_g^* c = Ad(φ g)⁻¹ ∘ c` is `f^* η` for a tensorial form `η` on `Q`. For a smooth local
  section `σ` of `P` and the function `h` with `y = f(σ(π y)) · h(y)`, the form is
  `η_y = Ad(h(y))⁻¹ ∘ ((σ ∘ π)^* c)_y` near a given point; this does not depend on `σ`.

Uniqueness and extension are the cases of `s = f` of the descent along a map to the total space, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Descent`.

For a tensorial form `b` on `P` and a linear map `N : 𝔤 → 𝔥` with `N (Ad(g) v) = Ad(φ g) (N v)`, the
extension of `c = N ∘ b` is, in terms of forms on the base, the image of `b` under the map of
adjoint bundles `ad P → ad Q`, `[p, v] ↦ [f p, N v]`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.mapCoeff_mpullback_fiberwiseMap`: restriction.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_fiberwiseMap_eq`,
  `TauCeti.PrincipalBundle.IsAdTensorialForm.apply_fiberwiseMap_eq`: uniqueness, and the comparison
  of two tensorial forms at the points of the image of `f`.
* `TauCeti.PrincipalBundle.exists_isAdTensorialForm_mpullback_fiberwiseMap_eq`: extension.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms) and §6 (homomorphisms of principal bundles).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (fiberwiseMap homeomorph proj proj_fiberwiseMap)

namespace TauCeti.PrincipalBundle

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] {f : ∀ b, P b → Q b} {k : ℕ}

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [TopologicalSpace H] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- A map of fibres lies over the identity of the base. -/
private theorem proj_comp_fiberwiseMap :
    proj H Q ∘ fiberwiseMap (F := G) (F' := H) f = proj G P :=
  funext (proj_fiberwiseMap f)

variable [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [Group H] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] {φ : G →* H}

omit [TopologicalSpace H] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group H] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] in
/-- The composite of a map of fibres with the projection of `Q` has surjective derivatives. -/
private theorem surjective_mfderiv_proj_comp_fiberwiseMap (x : ManifoldTotalSpace G P) :
    Surjective (mfderiv (IB.prod IG) IB (proj H Q ∘ fiberwiseMap (F := G) (F' := H) f) x) :=
  proj_comp_fiberwiseMap (G := G) (H := H) (f := f) ▸
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A tensorial form is determined by its pullback along a map of fibres.** -/
theorem eq_of_mpullback_fiberwiseMap_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (h : SmoothForm.mpullback _ hf η = SmoothForm.mpullback _ hf η') : η = η' :=
  hη.eq_of_mpullback_eq_of_surjective hη' hf (fun b ↦
    let ⟨x, hx⟩ := ManifoldTotalSpace.proj_surjective G P b
    ⟨x, (proj_fiberwiseMap f x).trans hx, surjective_mfderiv_proj_comp_fiberwiseMap x⟩) h

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **Comparison of tensorial forms at the image of a map of fibres.** If the pullbacks of two
tensorial forms along `f` are related by a coefficient map `L`, so are the forms themselves at every
point of the image of `f`, on all tangent vectors and not only on those of the form `df(w)`. -/
theorem apply_fiberwiseMap_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    {L : EH →L[ℝ] EH}
    (h : SmoothForm.mpullback _ hf η' = SmoothForm.mapCoeff L (SmoothForm.mpullback _ hf η))
    (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IH) (fiberwiseMap (F := G) (F' := H) f x)) :
    η'.val (fiberwiseMap f x) v = L (η.val (fiberwiseMap f x) v) := by
  -- Lift the vectors `v` to `x`.
  obtain ⟨w, hw⟩ : ∃ w : Fin k → TangentSpace (IB.prod IG) x, ∀ i,
      mfderiv (IB.prod IG) IB (proj H Q ∘ fiberwiseMap (F := G) (F' := H) f) x (w i) =
        mfderiv (IB.prod IH) IB (proj H Q) (fiberwiseMap f x) (v i) :=
    Classical.skolem.1 fun _ ↦ surjective_mfderiv_proj_comp_fiberwiseMap x _
  have hvw (i : Fin k) := (hw i).symm.trans (mfderiv_comp_apply x
    (ManifoldTotalSpace.mdifferentiableAt_proj _) ((hf x).mdifferentiableAt (by simp)) (w i))
  rw [hη.apply_eq_apply_of_mfderiv_proj_eq hvw, hη'.apply_eq_apply_of_mfderiv_proj_eq hvw,
    ← SmoothForm.mpullback_apply _ hf, ← SmoothForm.mpullback_apply _ hf, h,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- **Restriction of tensorial forms.** Let `f : P → Q` be equivariant along `φ : G → H`, and let
`L : 𝔥 → 𝔤` be a linear map with `L (Ad(φ g) Z) = Ad(g) (L Z)`. Then `L ∘ f^* η` is a tensorial form
on `P` for every tensorial form `η` on `Q`. -/
theorem mapCoeff_mpullback_fiberwiseMap (hη : IsAdTensorialForm η)
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p) {L : EH →L[ℝ] EG}
    (hL : ∀ (g : G) (Z : EH), L (Lie.adjointContinuousLinearMap (I := IH) (φ g) Z) =
      Lie.adjointContinuousLinearMap (I := IG) g (L Z)) :
    IsAdTensorialForm (SmoothForm.mapCoeff L (SmoothForm.mpullback _ hf η)) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply,
      hη.apply_eq_zero_of_mfderiv_proj_eq_zero _ (j := i), map_zero]
    rw [ManifoldTotalSpace.mfderiv_proj_mfderiv_fiberwiseMap ((hf x).mdifferentiableAt (by simp)),
      update_self]
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, ← hL,
      map_inv]
    refine congrArg L ?_
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
    refine hη.apply_eq_adjointContinuousLinearMap_apply (φ g)
      (ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop) (op g) x).symm _ _
        fun i ↦ ?_
    rw [ManifoldTotalSpace.mfderiv_proj_mfderiv_fiberwiseMap ((hf _).mdifferentiableAt (by simp)),
      ManifoldTotalSpace.mfderiv_proj_mfderiv_fiberwiseMap ((hf x).mdifferentiableAt (by simp)),
      mfderiv_proj_mfderiv_op_smul]

end IsAdTensorialForm

/-! ### Extension of forms -/

/-- **Extension of tensorial forms.** Let `f : P → Q` be a smooth map of fibres which is equivariant
along `φ : G → H`. A smooth `𝔥`-valued form `c` on `P` which vanishes on fundamental vectors and
satisfies `R_g^* c = Ad(φ g)⁻¹ ∘ c` is the pullback `f^* η` of a tensorial form `η` on `Q`. By
`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_fiberwiseMap_eq` there is only one such
`η`. -/
theorem exists_isAdTensorialForm_mpullback_fiberwiseMap_eq
    {c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EH k}
    (hc : ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k)
      (ξ : GroupLieAlgebra IG G),
      c.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x)) = 0)
    (hcφ : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
      c.val (op g • x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i)) =
        Lie.adjointContinuousLinearMap (I := IH) (φ g)⁻¹ (c.val x v))
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p) :
    ∃ η : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k, IsAdTensorialForm η ∧
      SmoothForm.mpullback _ hf η = c := by
  refine exists_isAdTensorialForm_mpullback_eq_of_forall hf (fun b₁ ↦ ?_)
    fun x x' a hx w u hu ↦ ?_
  · -- A smooth local section of `P` is a local section.
    obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b₁
    obtain ⟨U, σ, hU, hb₁, hσ, -⟩ := ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq
      (IB := IB) (IF := IG) (F := G) (n := ∞) b₁ p
    refine ⟨fun b ↦ homeomorph G P ⟨b, σ b⟩, ?_⟩
    filter_upwards [hU.mem_nhds hb₁] with b hb
    exact ⟨hσ.contMDiffAt (hU.mem_nhds hb), by simp⟩
  · -- `x` and `x'` lie over the same point, so they differ by an element `g` of `G`.
    obtain ⟨g, rfl⟩ := exists_op_smul_eq_of_proj_eq (x := x) (y := x') <| by
      rw [← proj_fiberwiseMap (F' := H) f x, ← proj_fiberwiseMap (F' := H) f x', hx,
        ManifoldTotalSpace.proj_smul]
    have ha : φ g = a := op_smul_eq_op_smul_iff.1
      ((ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop) (op g) x).symm.trans hx)
    rw [proj_comp_fiberwiseMap (G := G) (H := H)] at hu
    rw [apply_eq_apply_of_mfderiv_proj_eq_of_forall_fundamental hc (w := fun i ↦
        mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (w i))
      fun i ↦ by rw [hu i, mfderiv_proj_mfderiv_op_smul], hcφ, ha]

end TauCeti.PrincipalBundle
