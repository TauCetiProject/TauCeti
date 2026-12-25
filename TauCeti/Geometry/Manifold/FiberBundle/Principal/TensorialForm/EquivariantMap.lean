/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.LinearAlgebra.Multilinear.Quotient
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
open TauCeti.ManifoldTotalSpace (contMDiffAt_fiberCoord fiberCoord fiberwiseMap homeomorph proj)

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

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [TopologicalSpace H] [∀ b, TopologicalSpace (Q b)] [FiberBundle H Q] in
/-- A map of fibres lies over the identity of the base. -/
theorem proj_fiberwiseMap (x : ManifoldTotalSpace G P) :
    proj H Q (fiberwiseMap f x) = proj G P x := by
  simp only [proj, ManifoldTotalSpace.homeomorph_symm_fiberwiseMap]

/-- The derivative of a map of fibres commutes with the derivatives of the bundle projections. -/
theorem mfderiv_proj_mfderiv_fiberwiseMap
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IH) IB (proj H Q) (fiberwiseMap f x)
        (mfderiv (IB.prod IG) (IB.prod IH) (fiberwiseMap (F := G) (F' := H) f) x v) =
      mfderiv (IB.prod IG) IB (proj G P) x v := by
  rw [← mfderiv_comp_apply x (ManifoldTotalSpace.mdifferentiableAt_proj _)
    ((hf x).mdifferentiableAt (by simp)),
    show proj H Q ∘ fiberwiseMap f = proj G P from funext proj_fiberwiseMap]

variable [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [Group H] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- Every point of `Q` is a right translate of a point of the image of `P`. -/
private theorem exists_op_smul_fiberwiseMap_eq (f : ∀ b, P b → Q b)
    (y : ManifoldTotalSpace H Q) :
    ∃ (x : ManifoldTotalSpace G P) (h : H), op h • fiberwiseMap f x = y := by
  obtain ⟨x, hx⟩ := ManifoldTotalSpace.proj_surjective G P (proj H Q y)
  exact ⟨x, exists_op_smul_eq_of_proj_eq ((proj_fiberwiseMap x).trans hx)⟩

variable [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] {φ : G →* H}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [Group H] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] in
/-- Tangent vectors of `Q` have lifts to `P` with the same images in the tangent space of the
base. -/
private theorem exists_mfderiv_proj_eq (x : ManifoldTotalSpace G P) {y : ManifoldTotalSpace H Q}
    (v : Fin k → TangentSpace (IB.prod IH) y) :
    ∃ w : Fin k → TangentSpace (IB.prod IG) x, ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (w i) =
      mfderiv (IB.prod IH) IB (proj H Q) y (v i) :=
  Classical.skolem.1 fun _ ↦
    (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv (by simp) x _

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A tensorial form is determined by its pullback along a map of fibres.** -/
theorem eq_of_mpullback_fiberwiseMap_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (h : SmoothForm.mpullback _ hf η = SmoothForm.mpullback _ hf η') : η = η' := by
  refine SmoothBundleForm.ext fun y v ↦ ?_
  obtain ⟨x, a, rfl⟩ := exists_op_smul_fiberwiseMap_eq (G := G) f y
  obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq (IG := IG) x v
  have hvw (i : Fin k) := (hw i).symm.trans (mfderiv_proj_mfderiv_fiberwiseMap hf x (w i)).symm
  rw [hη.apply_eq_adjointContinuousLinearMap_apply a rfl _ v hvw,
    hη'.apply_eq_adjointContinuousLinearMap_apply a rfl _ v hvw,
    ← SmoothForm.mpullback_apply _ hf, ← SmoothForm.mpullback_apply _ hf, h]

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
  obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq (IG := IG) x v
  have hvw (i : Fin k) := (hw i).symm.trans (mfderiv_proj_mfderiv_fiberwiseMap hf x (w i)).symm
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
    rw [mfderiv_proj_mfderiv_fiberwiseMap hf, update_self]
    exact mfderiv_proj_rightFundamentalVectorField x ξ
  apply_mfderiv_op_smul g x v := by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, ← hL,
      map_inv]
    refine congrArg L ?_
    rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
    refine hη.apply_eq_adjointContinuousLinearMap_apply (φ g)
      (ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop) (op g) x).symm _ _
        fun i ↦ ?_
    rw [mfderiv_proj_mfderiv_fiberwiseMap hf, mfderiv_proj_mfderiv_fiberwiseMap hf,
      mfderiv_proj_mfderiv_op_smul]

end IsAdTensorialForm

/-! ### Extension of forms -/

section Extension

variable {c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EH k}
  (hc : ∀ (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) (i : Fin k)
    (ξ : GroupLieAlgebra IG G), c.val x (update v i (rightFundamentalVectorField (IB.prod IG) ξ x))
      = 0)
  (hcφ : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x),
    c.val (op g • x) (fun i ↦ mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i)) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g)⁻¹ (c.val x v))

include hc hcφ in
omit [∀ b, MulAction Hᵐᵒᵖ (Q b)] in
/-- The values of `c` at `x` and at `x · g`, on tangent vectors with the same images in the base,
differ by `Ad(φ g)⁻¹`. -/
private theorem apply_eq_of_op_smul_eq (g : G) {x z : ManifoldTotalSpace G P} (hz : op g • x = z)
    (v : Fin k → TangentSpace (IB.prod IG) x) (w : Fin k → TangentSpace (IB.prod IG) z)
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) z (w i) =
      mfderiv (IB.prod IG) IB (proj G P) x (v i)) :
    c.val z w = Lie.adjointContinuousLinearMap (I := IH) (φ g)⁻¹ (c.val x v) := by
  subst hz
  rw [← hcφ]
  refine (c.val _).toMultilinearMap.apply_eq_of_mkQ_eq
    (fun _ ↦ (mfderiv (IB.prod IG) IB (proj G P) (op g • x)).ker) (fun u j t ht ↦ ?_)
    fun j ↦ (Submodule.Quotient.eq _).2 <| by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact (h j).trans (mfderiv_proj_mfderiv_op_smul g x (v j)).symm
  -- A vertical vector is the value of a fundamental vector field.
  obtain ⟨ξ, hξ⟩ := (range_rightFundamentalLinearMap_eq_ker_mfderiv_proj _).ge ht
  rw [rightFundamentalLinearMap_apply] at hξ
  have key (u : Fin k → TangentSpace (IB.prod IG) (op g • x))
      (hu : rightFundamentalVectorField (IB.prod IG) ξ (op g • x) = u j) : c.val _ u = 0 := by
    simpa only [hu, update_eq_self] using hc _ u j ξ
  exact key _ (by simpa using hξ)

/-- The candidate `y ↦ Ad(h(y))⁻¹ ∘ ((σ ∘ π)^* c)_y` for the extension of `c` to `Q`, for a local
section `σ` of `P` and a function `h` with `y = f(σ(π y)) · h(y)`. -/
private def roughExtension (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EH k)
    (σ : B → ManifoldTotalSpace G P) (h : ManifoldTotalSpace H Q → H) :
    RoughForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k :=
  fun y ↦ (show EH →L[ℝ] EH from
    Lie.adjointContinuousLinearMap (I := IH) (h y)⁻¹).compContinuousAlternatingMap
      (mpullback (F := EH) (IB.prod IH) (IB.prod IG) (σ ∘ proj H Q) c.val y)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
private theorem contMDiffAt_roughExtension {σ : B → ManifoldTotalSpace G P}
    {h : ManifoldTotalSpace H Q → H} {y : ManifoldTotalSpace H Q}
    (hσ : ContMDiffAt IB (IB.prod IG) ∞ σ (proj H Q y)) (hh : ContMDiffAt (IB.prod IH) IH ∞ h y) :
    ContMDiffAt (IB.prod IH) ((IB.prod IH).prod 𝓘(ℝ, (EB × EH) [⋀^Fin k]→L[ℝ] EH)) ∞
      (fun z ↦ TotalSpace.mk' ((EB × EH) [⋀^Fin k]→L[ℝ] EH) z
        (roughExtension (IH := IH) c σ h z)) y :=
  ContMDiffAt.clm_compContinuousAlternatingMap (F := EH) (G := EH)
    ((Lie.contMDiff_adjointContinuousLinearMap (I := IH) (G := H) _).comp y hh.inv)
    ((c.contMDiff _).mpullback_form
      (hσ.comp y (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH y)) (by simp))

omit [ContMDiffFiberBundle ∞ H Q IB IH] in
include hc hcφ in
/-- The candidate at `y = f(x) · a` is `Ad(a)⁻¹` of the value of `c` at `x`. In particular it does
not depend on the section. -/
private theorem roughExtension_apply
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    {σ : B → ManifoldTotalSpace G P} {h : ManifoldTotalSpace H Q → H}
    {y : ManifoldTotalSpace H Q} (hσ : ContMDiffAt IB (IB.prod IG) ∞ σ (proj H Q y))
    (hσp : ∀ b, proj G P (σ b) = b)
    (hh : op (h y) • fiberwiseMap f (σ (proj H Q y)) = y)
    {x : ManifoldTotalSpace G P} {a : H} (hx : op a • fiberwiseMap f x = y)
    {v : Fin k → TangentSpace (IB.prod IH) y} {w : Fin k → TangentSpace (IB.prod IG) x}
    (hvw : ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (w i) =
      mfderiv (IB.prod IH) IB (proj H Q) y (v i)) :
    roughExtension (IH := IH) c σ h y v =
      Lie.adjointContinuousLinearMap (I := IH) a⁻¹ (c.val x w) := by
  have hπ : ContMDiffAt (IB.prod IH) IB ∞ (proj H Q) y :=
    ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH y
  -- `x` and `σ (π y)` lie over the same point, so they differ by an element `g` of `G`.
  obtain ⟨g, hg⟩ : ∃ g : G, op g • x = σ (proj H Q y) := exists_op_smul_eq_of_proj_eq <| by
    rw [hσp, ← hx, ManifoldTotalSpace.proj_smul, proj_fiberwiseMap]
  have ha : a = φ g * h y := by
    rw [← hg, ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop), unop_op,
      smul_smul, ← op_mul] at hh
    exact (op_smul_eq_op_smul_iff.1 (hh.trans hx.symm)).symm
  have hd (i : Fin k) : mfderiv (IB.prod IG) IB (proj G P) ((σ ∘ proj H Q) y)
      (mfderiv (IB.prod IH) (IB.prod IG) (σ ∘ proj H Q) y (v i)) =
        mfderiv (IB.prod IH) IB (proj H Q) y (v i) := by
    rw [← mfderiv_comp_apply y (ManifoldTotalSpace.mdifferentiableAt_proj _)
      ((hσ.comp y hπ).mdifferentiableAt (by simp)),
      show proj G P ∘ σ ∘ proj H Q = proj H Q from funext fun _ ↦ hσp _]
  have key := (mpullback_apply (F := EH) (I := IB.prod IH) (I' := IB.prod IG)
    (σ ∘ proj H Q) c.val y v).trans
      (apply_eq_of_op_smul_eq hc hcφ g hg w _ fun i ↦ (hd i).trans (hvw i).symm)
  refine (congrArg (Lie.adjointContinuousLinearMap (I := IH) (h y)⁻¹) key).trans ?_
  rw [ha, mul_inv_rev, Lie.adjointContinuousLinearMap_mul]
  exact (ContinuousLinearMap.comp_apply _ _ _).symm

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- Near every point of `Q` there are a smooth section `σ` of `P` and a smooth function `h` with
`y = f(σ(π y)) · h(y)`. -/
private theorem exists_section_fiberCoord
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (y₁ : ManifoldTotalSpace H Q) :
    ∃ (σ : B → ManifoldTotalSpace G P) (h : ManifoldTotalSpace H Q → H),
      (∀ b, proj G P (σ b) = b) ∧ ContMDiffAt (IB.prod IH) IH ∞ h y₁ ∧ ∀ᶠ y in 𝓝 y₁,
        ContMDiffAt IB (IB.prod IG) ∞ σ (proj H Q y) ∧
        op (h y) • fiberwiseMap f (σ (proj H Q y)) = y := by
  obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P (proj H Q y₁)
  obtain ⟨U, s, hU, hy₁, hs, -⟩ := ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq
    (IB := IB) (IF := IG) (F := G) (n := ∞) (proj H Q y₁) p
  set σ : B → ManifoldTotalSpace G P := fun b ↦ homeomorph G P ⟨b, s b⟩
  have hσp (b : B) : proj G P (σ b) = b := ManifoldTotalSpace.proj_homeomorph ..
  have hσ {b : B} (hb : b ∈ U) : ContMDiffAt IB (IB.prod IG) ∞ σ b :=
    hs.contMDiffAt (hU.mem_nhds hb)
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH
  set t := trivializationAt H Q (proj H Q y₁)
  have ht : proj H Q y₁ ∈ t.baseSet := mem_baseSet_trivializationAt H Q _
  have hFσ (y : ManifoldTotalSpace H Q) :
      proj H Q (fiberwiseMap f (σ (proj H Q y))) = proj H Q y :=
    (proj_fiberwiseMap _).trans (hσp _)
  refine ⟨σ, fun y ↦ (fiberCoord H Q (proj H Q y₁) (fiberwiseMap f (σ (proj H Q y))))⁻¹ *
    fiberCoord H Q (proj H Q y₁) y, hσp, ?_, ?_⟩
  · have ht' : proj H Q (fiberwiseMap f (σ (proj H Q y₁))) ∈ t.baseSet := by rwa [hFσ]
    exact (ContMDiffAt.comp y₁ (contMDiffAt_fiberCoord ht')
      ((hf _).comp y₁ ((hσ hy₁).comp y₁ (hπ y₁)))).inv.mul (contMDiffAt_fiberCoord ht)
  · filter_upwards [hπ.continuous.continuousAt.preimage_mem_nhds
      ((hU.inter t.open_baseSet).mem_nhds ⟨hy₁, ht⟩)] with y hy
    exact ⟨hσ hy.1, op_inv_fiberCoord_mul_fiberCoord_smul (hFσ y)
      (by rw [hFσ y]; exact hy.2)⟩

include hc hcφ in
/-- **Extension of tensorial forms.** Let `f : P → Q` be a smooth map of fibres which is equivariant
along `φ : G → H`. A smooth `𝔥`-valued form `c` on `P` which vanishes on fundamental vectors and
satisfies `R_g^* c = Ad(φ g)⁻¹ ∘ c` is the pullback `f^* η` of a tensorial form `η` on `Q`. By
`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_fiberwiseMap_eq` there is only one such
`η`. -/
theorem exists_isAdTensorialForm_mpullback_fiberwiseMap_eq
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p) :
    ∃ η : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k, IsAdTensorialForm η ∧
      SmoothForm.mpullback _ hf η = c := by
  choose σ h hσp hh hev using exists_section_fiberCoord (IB := IB) (IG := IG) (IH := IH) hf
  -- The form is defined at each point by a local candidate there, and does not depend on it.
  let η : RoughForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k :=
    fun y ↦ roughExtension (IH := IH) c (σ y) (h y) y
  have key (x : ManifoldTotalSpace G P) (a : H) {y : ManifoldTotalSpace H Q}
      (hx : op a • fiberwiseMap f x = y) {v : Fin k → TangentSpace (IB.prod IH) y}
      {w : Fin k → TangentSpace (IB.prod IG) x}
      (hvw : ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (w i) =
        mfderiv (IB.prod IH) IB (proj H Q) y (v i)) :
      η y v = Lie.adjointContinuousLinearMap (I := IH) a⁻¹ (c.val x w) :=
    have hy := (hev y).self_of_nhds
    roughExtension_apply hc hcφ hfφ hy.1 (hσp y) hy.2 hx hvw
  have hηs : IsSmoothForm (IB.prod IH) ∞ η := by
    refine (isSmoothForm_def _ _).2 fun y₁ ↦ ?_
    refine (contMDiffAt_roughExtension (c := c) (hev y₁).self_of_nhds.1
      (hh y₁)).congr_of_eventuallyEq ?_
    filter_upwards [hev y₁] with y hy
    refine congrArg _ (ContinuousAlternatingMap.ext fun v ↦ ?_)
    obtain ⟨x, a, ha⟩ := exists_op_smul_fiberwiseMap_eq (G := G) f y
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq (IG := IG) x v
    exact (key x a ha hw).trans
      (roughExtension_apply hc hcφ hfφ hy.1 (hσp y₁) hy.2 ha hw).symm
  refine ⟨⟨η, hηs.mem_smoothBundleForms⟩, ⟨fun y v i ξ ↦ ?_, fun g y v ↦ ?_⟩,
    SmoothBundleForm.ext fun x v ↦ ?_⟩
  · obtain ⟨x, a, ha⟩ := exists_op_smul_fiberwiseMap_eq (G := G) f y
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq (IG := IG) x v
    -- The vector lifted at the index `i` may be taken to be zero.
    refine (key x a ha (w := update w i 0) fun j ↦ ?_).trans ((congrArg _
      ((c.val x).map_coord_zero i (update_self ..))).trans (map_zero _))
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self, map_zero]
      exact (mfderiv_proj_rightFundamentalVectorField y ξ).symm
    · rw [update_of_ne hj, update_of_ne hj, hw]
  · obtain ⟨x, a, ha⟩ := exists_op_smul_fiberwiseMap_eq (G := G) f y
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq (IG := IG) x v
    refine (key x (a * g) (by rw [op_mul, mul_smul, ha]) fun i ↦
      (hw i).trans (mfderiv_proj_mfderiv_op_smul g y (v i)).symm).trans ?_
    rw [mul_inv_rev, Lie.adjointContinuousLinearMap_mul]
    exact congrArg (Lie.adjointContinuousLinearMap (I := IH) g⁻¹) (key x a ha hw).symm
  · rw [SmoothForm.mpullback_apply]
    refine (key x 1 (by rw [op_one, one_smul]) fun i ↦
      (mfderiv_proj_mfderiv_fiberwiseMap hf x (v i)).symm).trans ?_
    rw [inv_one, Lie.adjointContinuousLinearMap_one]
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (c.val x v)

end Extension

end TauCeti.PrincipalBundle
