/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Descent
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Pointwise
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

* `TauCeti.PrincipalBundle.mpullback_fiberwiseMap_mpullback_proj`: a form pulled back from the base
  to `Q` pulls back along `f` to the same form pulled back from the base to `P`.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mapCoeff_mpullback_fiberwiseMap`: restriction.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_fiberwiseMap_eq`,
  `TauCeti.PrincipalBundle.IsAdTensorialForm.apply_fiberwiseMap_eq`: uniqueness, and the comparison
  of two tensorial forms at the points of the image of `f`.
* `TauCeti.PrincipalBundle.exists_isAdTensorialForm_mpullback_fiberwiseMap_eq`: extension.
* `TauCeti.PrincipalBundle.extendAdTensorialForms`,
  `TauCeti.PrincipalBundle.restrictAdTensorialForms`: the linear maps `b ↦ N_* b` and
  `η ↦ r ∘ f^* η` of tensorial forms, and
  `TauCeti.PrincipalBundle.restrictAdTensorialForms_extendAdTensorialForms`: the second is a left
  inverse of the first when `r ∘ N = 1`.
* `TauCeti.PrincipalBundle.evalAdTensorialForms_extendAdTensorialForms`,
  `TauCeti.PrincipalBundle.evalAdTensorialForms_restrictAdTensorialForms`: the values of the
  extension and of the restriction of a section, `(N_* ξ)(f x) = N (ξ x)` and
  `(r ∘ f^* ζ)(x) = r (ζ (f x))`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms) and §6 (homomorphisms of principal bundles).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (fiberwiseMap homeomorph proj proj_fiberwiseMap
  proj_comp_fiberwiseMap surjective_mfderiv_proj_comp_fiberwiseMap)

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

/-- **Forms on the base pulled back along a map of fibres.** For a smooth map of fibres
`f : P → Q` and a form `a` on the base, `f^* (π_Q^* a) = π_P^* a`. -/
theorem mpullback_fiberwiseMap_mpullback_proj [IsManifold IB ∞ B] [IsManifold IG ∞ G]
    [ContMDiffFiberBundle ∞ G P IB IG] [IsManifold IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (a : SmoothForm IB B F k) :
    SmoothForm.mpullback _ hf
        (SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH) a) =
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a := by
  rw [SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ proj_fiberwiseMap f x) _

variable [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [Group H] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] {φ : G →* H}

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH k}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A tensorial form is determined by its pullback along a map of fibres.** -/
theorem eq_of_mpullback_fiberwiseMap_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (h : SmoothForm.mpullback _ hf η = SmoothForm.mpullback _ hf η') : η = η' :=
  hη.eq_of_mpullback_eq_of_surjective hη' hf (fun b ↦
    let ⟨x, hx⟩ := ManifoldTotalSpace.proj_surjective G P b
    ⟨x, (proj_fiberwiseMap f x).trans hx, surjective_mfderiv_proj_comp_fiberwiseMap f x⟩) h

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
    Classical.skolem.1 fun _ ↦ surjective_mfderiv_proj_comp_fiberwiseMap f x _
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
    obtain ⟨g, rfl⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G (x := x) (y := x') <| by
      rw [← proj_fiberwiseMap (F' := H) f x, ← proj_fiberwiseMap (F' := H) f x', hx,
        ManifoldTotalSpace.proj_smul]
    have ha : φ g = a := op_smul_eq_op_smul_iff.1
      ((ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop) (op g) x).symm.trans hx)
    rw [proj_comp_fiberwiseMap f] at hu
    rw [apply_eq_apply_of_mfderiv_proj_eq_of_forall_fundamental hc (w := fun i ↦
        mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (w i))
      fun i ↦ by rw [hu i, mfderiv_proj_mfderiv_op_smul], hcφ, ha]

/-! ### The maps of tensorial forms along an equivariant map -/

section Maps

variable {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A tensorial form on `Q` is determined by its pullback along a map of fibres**, as an element
of `TauCeti.PrincipalBundle.adTensorialForms`. -/
theorem adTensorialForms_ext_of_mpullback_fiberwiseMap
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    {η η' : adTensorialForms H Q IB IH k}
    (h : SmoothForm.mpullback _ hf η.val = SmoothForm.mpullback _ hf η'.val) : η = η' :=
  Subtype.ext ((mem_adTensorialForms.1 η.property).eq_of_mpullback_fiberwiseMap_eq
    (mem_adTensorialForms.1 η'.property) hf h)

/-- For every tensorial form `b` on `P`, the form `N ∘ b` is the pullback of a tensorial form on
`Q`. -/
private theorem exists_mpullback_fiberwiseMap_eq_mapCoeff
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (b : adTensorialForms G P IB IG k) :
    ∃ η : adTensorialForms H Q IB IH k,
      SmoothForm.mpullback _ hf η.val = SmoothForm.mapCoeff N b.val := by
  obtain ⟨η, hη, hηb⟩ := exists_isAdTensorialForm_mpullback_fiberwiseMap_eq (φ := φ) (IH := IH)
    (c := SmoothForm.mapCoeff N b.val) (f := f) (fun x v i ξ ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        (mem_adTensorialForms.1 b.property).apply_update_rightFundamentalVectorField, map_zero])
    (fun g x v ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
        (mem_adTensorialForms.1 b.property).apply_mfderiv_op_smul, hN, map_inv])
    hf hfφ
  exact ⟨⟨η, mem_adTensorialForms.2 hη⟩, hηb⟩

variable (k) in
/-- **The extension `b ↦ N_* b` of tensorial forms** along a map of fibres `f : P → Q` which is
equivariant along `φ : G → H`, for a linear map `N : 𝔤 → 𝔥` with `N (Ad(g) v) = Ad(φ g) (N v)`.
It is characterized by `f^* (N_* b) = N ∘ b`
(`TauCeti.PrincipalBundle.mpullback_extendAdTensorialForms`); in terms of forms on the base it is
the map induced by the map of adjoint bundles `ad P → ad Q`, `[p, v] ↦ [f p, N v]`. -/
def extendAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v)) :
    adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms H Q IB IH k where
  toFun b := (exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN b).choose
  map_add' b b' := adTensorialForms_ext_of_mpullback_fiberwiseMap hf <| by
    rw [(exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN _).choose_spec, Submodule.coe_add,
      Submodule.coe_add, map_add, map_add,
      (exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN _).choose_spec,
      (exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN _).choose_spec]
  map_smul' c b := adTensorialForms_ext_of_mpullback_fiberwiseMap hf <| by
    rw [(exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN _).choose_spec, RingHom.id_apply,
      Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul,
      (exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN _).choose_spec]

/-- The extension of tensorial forms pulls back along `f` to `N ∘ b`. -/
@[simp]
theorem mpullback_extendAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (b : adTensorialForms G P IB IG k) :
    SmoothForm.mpullback _ hf (extendAdTensorialForms k hf hfφ hN b).val =
      SmoothForm.mapCoeff N b.val :=
  (exists_mpullback_fiberwiseMap_eq_mapCoeff hf hfφ hN b).choose_spec

/-- The extension of a section `ξ` of the adjoint bundle takes the value `N (ξ x)` at `f x`. Not
`@[simp]`: `simp` first unfolds the evaluation by
`TauCeti.PrincipalBundle.evalAdTensorialForms_apply`. -/
theorem evalAdTensorialForms_extendAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (x : ManifoldTotalSpace G P) (ξ : adTensorialForms G P IB IG 0) :
    evalAdTensorialForms IB IH (fiberwiseMap f x) (extendAdTensorialForms 0 hf hfφ hN ξ) =
      N (evalAdTensorialForms IB IG x ξ) := by
  rw [evalAdTensorialForms_apply, evalAdTensorialForms_apply,
    ← SmoothForm.mpullback_apply_zero _ hf, mpullback_extendAdTensorialForms,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

variable (k) in
/-- **The restriction `η ↦ r ∘ f^* η` of tensorial forms** along a map of fibres `f : P → Q` which
is equivariant along `φ : G → H`, for a linear map `r : 𝔥 → 𝔤` with `r (Ad(φ g) Z) = Ad(g) (r Z)`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.mapCoeff_mpullback_fiberwiseMap`). -/
def restrictAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T)) :
    adTensorialForms H Q IB IH k →ₗ[ℝ] adTensorialForms G P IB IG k :=
  (SmoothForm.mapCoeff r ∘ₗ SmoothForm.mpullback _ hf).restrict fun _ hη ↦
    mem_adTensorialForms.2 ((mem_adTensorialForms.1 hη).mapCoeff_mpullback_fiberwiseMap hf hfφ hr)

/-- The restriction of a tensorial form `η` is `r ∘ f^* η`. -/
@[simp]
theorem coe_restrictAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (η : adTensorialForms H Q IB IH k) :
    (restrictAdTensorialForms k hf hfφ hr η).val =
      SmoothForm.mapCoeff r (SmoothForm.mpullback _ hf η.val) :=
  (rfl)

/-- The restriction of a section `ζ` of the adjoint bundle takes the value `r (ζ (f x))` at `x`. Not
`@[simp]`, as for
`TauCeti.PrincipalBundle.evalAdTensorialForms_extendAdTensorialForms`. -/
theorem evalAdTensorialForms_restrictAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (x : ManifoldTotalSpace G P) (ζ : adTensorialForms H Q IB IH 0) :
    evalAdTensorialForms IB IG x (restrictAdTensorialForms 0 hf hfφ hr ζ) =
      r (evalAdTensorialForms IB IH (fiberwiseMap f x) ζ) := by
  rw [evalAdTensorialForms_apply, evalAdTensorialForms_apply, coe_restrictAdTensorialForms,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply_zero _ hf]

/-- **Restriction is a left inverse of extension** when `r ∘ N = 1`. -/
theorem restrictAdTensorialForms_extendAdTensorialForms
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T))
    (hrN : ∀ v, r (N v) = v) (b : adTensorialForms G P IB IG k) :
    restrictAdTensorialForms k hf hfφ hr (extendAdTensorialForms k hf hfφ hN b) = b := by
  refine Subtype.ext ?_
  rw [coe_restrictAdTensorialForms, mpullback_extendAdTensorialForms]
  exact SmoothBundleForm.ext fun x v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, hrN]

end Maps

end TauCeti.PrincipalBundle
