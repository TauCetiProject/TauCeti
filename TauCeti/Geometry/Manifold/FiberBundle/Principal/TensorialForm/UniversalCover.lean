/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Lie.Adjoint.Smooth

/-!
# Tensorial forms as equivariant forms on the universal cover

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤` over a path-connected base, let
`X` be the universal cover of `B` based at `b₀`, and let `s : X → P` be a smooth lift of the
covering projection which is equivariant for a map `ρ : π₁(B, b₀) → G`, in the sense that

`s (γ • e) = s e · ρ(γ)⁻¹`.

A flat connection provides such a lift, with `ρ` its holonomy representation
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`). This file identifies the
tensorial `k`-forms on `P`, which are the `k`-forms on `B` with values in the adjoint bundle
`ad P`, with the `𝔤`-valued `k`-forms `α` on `X` which are equivariant,

`γ^* α = Ad(ρ(γ)) ∘ α` for all `γ ∈ π₁(B, b₀)`,

through the pullback `η ↦ s^* η`. Every point of `P` is of the form `s e · g`, and a tensorial form
`η` satisfies `η_(s e · g)(v) = Ad(g⁻¹) (s^* η)_e(w)` when `v` and `w` have the same image in the
tangent space of `B`. This formula shows that `s^* η` determines `η`, and defines `η` from an
equivariant form `α`. The equivariance of `α` makes the value independent of `e` and `g`, and
the form is smooth because `e` and `g` can be chosen to depend smoothly on the point of `P`, through
a local inverse of the covering projection.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_eq`: a tensorial form is determined by
  its pullback along `s`.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_smul_mpullback`: the pullback of a tensorial
  form is equivariant.
* `TauCeti.PrincipalBundle.exists_localInverse_op_smul_eq`: near every point of `P`, smooth
  coordinates `x = s (ψ (π x)) · h x` relative to a smooth lift `s` of the covering projection.
* `TauCeti.PrincipalBundle.exists_isAdTensorialForm_mpullback_eq`: every equivariant form is the
  pullback of a tensorial form.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience,
  1963, Chapter II, §5 (tensorial forms) and §9 (flat connections).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberCoord contMDiffAt_fiberCoord)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] [PathConnectedSpace B]
  {b₀ : B} {s : UniversalCover b₀ → ManifoldTotalSpace G P} {k : ℕ}

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PathConnectedSpace B] in
/-- The differential of a lift `s` of the covering projection is a section of the derivative of the
bundle projection over that of the covering projection. -/
private theorem mfderiv_proj_mfderiv_lift (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj) (e : UniversalCover b₀)
    (v : TangentSpace IB e) :
    mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) (s e) (mfderiv IB (IB.prod IG) s e v) =
      mfderiv IB IB UniversalCover.proj e v := by
  rw [← mfderiv_comp_apply e (ManifoldTotalSpace.mdifferentiableAt_proj _)
    (hs.mdifferentiableAt (by simp)),
    show ManifoldTotalSpace.proj G P ∘ s = UniversalCover.proj from funext hsp]

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- Every point of the total space is `s e · g` for a point `e` of the universal cover and
`g ∈ G`. -/
private theorem exists_op_smul_lift_eq (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (x : ManifoldTotalSpace G P) : ∃ (e : UniversalCover b₀) (g : G), op g • s e = x := by
  obtain ⟨e, he⟩ := UniversalCover.proj_surjective (x₀ := b₀) (ManifoldTotalSpace.proj G P x)
  exact ⟨e, exists_op_smul_eq_of_proj_eq ((hsp e).trans he)⟩

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PathConnectedSpace B] in
/-- Tangent vectors of the total space at `x` have lifts to the universal cover at every point over
the base point of `x`. -/
private theorem exists_mfderiv_proj_eq (e : UniversalCover b₀) {x : ManifoldTotalSpace G P}
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    ∃ w : Fin k → TangentSpace IB e, ∀ i, mfderiv IB IB UniversalCover.proj e (w i) =
      mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x (v i) :=
  Classical.skolem.1 fun _ ↦ (UniversalCover.isInvertible_mfderiv_proj e).surjective _

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **A tensorial form is determined by its pullback to the universal cover** along a lift `s` of
the covering projection: if `s^* η = s^* η'` for tensorial forms `η` and `η'`, then `η = η'`. -/
theorem eq_of_mpullback_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (h : SmoothForm.mpullback s hs η = SmoothForm.mpullback s hs η') : η = η' := by
  refine SmoothBundleForm.ext fun x v ↦ ?_
  obtain ⟨e, g, rfl⟩ := exists_op_smul_lift_eq hsp x
  obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq e v
  have hvw (i : Fin k) := (hw i).symm.trans (mfderiv_proj_mfderiv_lift hs hsp e (w i)).symm
  rw [hη.apply_eq_adjointContinuousLinearMap_apply g rfl _ v hvw,
    hη'.apply_eq_adjointContinuousLinearMap_apply g rfl _ v hvw,
    ← SmoothForm.mpullback_apply s hs, ← SmoothForm.mpullback_apply s hs, h]

omit [PathConnectedSpace B] in
/-- **The pullback of a tensorial form to the universal cover is equivariant.** If a lift `s` of the
covering projection satisfies `s (γ • e) = s e · g⁻¹`, then the pullback of a tensorial form `η`
satisfies `γ^* s^* η = Ad(g) ∘ s^* η`. -/
theorem mpullback_smul_mpullback (hη : IsAdTensorialForm η) (hs : ContMDiff IB (IB.prod IG) ∞ s)
    {γ : FundamentalGroup B b₀} {g : G} (hγ : ∀ e, s (γ • e) = op g⁻¹ • s e) :
    SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ)
        (SmoothForm.mpullback s hs η) =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g)
        (SmoothForm.mpullback s hs η) := by
  have h := congrArg (SmoothForm.mpullback s hs) (hη.mpullback_op_smul g⁻¹)
  rw [SmoothForm.mpullback_mpullback, inv_inv] at h
  rw [SmoothForm.mpullback_mpullback]
  simp only [show s ∘ (γ • ·) = (fun x ↦ op g⁻¹ • x) ∘ s from funext hγ]
  exact h.trans (SmoothForm.mpullback_mapCoeff (F := EG) (G := EG) _ s hs η)

end IsAdTensorialForm

/-! ### Descent of equivariant forms -/

/-- The candidate for the tensorial form of a form `α` on the universal cover, along a local
inverse `ψ` of the covering projection and a function `h` to the group:
`x ↦ Ad(h x)⁻¹ ((ψ ∘ π)^* α)_x`. -/
private def roughDescent (α : SmoothForm IB (UniversalCover b₀) EG k) (ψ : B → UniversalCover b₀)
    (h : ManifoldTotalSpace G P → G) : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k :=
  fun x ↦ (show EG →L[ℝ] EG from
    Lie.adjointContinuousLinearMap (I := IG) (h x)⁻¹).compContinuousAlternatingMap
      (mpullback (F := EG) (IB.prod IG) IB (ψ ∘ ManifoldTotalSpace.proj G P) α.val x)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [PathConnectedSpace B] in
private theorem contMDiffAt_roughDescent (α : SmoothForm IB (UniversalCover b₀) EG k)
    {ψ : B → UniversalCover b₀} {h : ManifoldTotalSpace G P → G} {x : ManifoldTotalSpace G P}
    (hψ : ContMDiffAt IB IB ∞ ψ (ManifoldTotalSpace.proj G P x))
    (hh : ContMDiffAt (IB.prod IG) IG ∞ h x) :
    ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) [⋀^Fin k]→L[ℝ] EG)) ∞
      (fun y ↦ TotalSpace.mk' ((EB × EG) [⋀^Fin k]→L[ℝ] EG) y (roughDescent (IG := IG) α ψ h y))
      x :=
  ContMDiffAt.clm_compContinuousAlternatingMap (F := EG) (G := EG)
    ((Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp x hh.inv)
    ((α.contMDiff _).mpullback_form
      (hψ.comp x (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x)) (by simp))

omit [PathConnectedSpace B] in
/-- The values of an equivariant form at `e` and `γ • e`, on vectors with the same images in the
tangent space of the base, differ by `Ad(ρ γ)`. -/
private theorem apply_smul_eq {g : G} {γ : FundamentalGroup B b₀}
    {α : SmoothForm IB (UniversalCover b₀) EG k}
    (hα : SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) α =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) g) α)
    {e e' : UniversalCover b₀} (he : γ • e = e') {w : Fin k → TangentSpace IB e}
    {u : Fin k → TangentSpace IB e'}
    (huw : ∀ i, mfderiv IB IB UniversalCover.proj e' (u i) =
      mfderiv IB IB UniversalCover.proj e (w i)) :
    α.val e' u = Lie.adjointContinuousLinearMap (I := IG) g (α.val e w) := by
  subst he
  have hu : u = fun i ↦ mfderiv IB IB (γ • · : UniversalCover b₀ → _) e (w i) := funext fun i ↦ by
    refine (UniversalCover.isInvertible_mfderiv_proj (γ • e)).injective ((huw i).trans ?_)
    rw [← mfderiv_comp_apply e (UniversalCover.mdifferentiable_proj b₀ _)
      ((contMDiff_const_smul (I := IB) (n := ∞) γ e).mdifferentiableAt (by simp)),
      show UniversalCover.proj ∘ (γ • · : UniversalCover b₀ → _) = UniversalCover.proj from
        funext (UniversalCover.proj_smul γ)]
  have h := congrArg (fun φ : SmoothForm IB (UniversalCover b₀) EG k ↦ φ.val e w) hα
  rw [hu, ← SmoothForm.mpullback_apply _ (contMDiff_const_smul γ)]
  exact h.trans (DFunLike.congr_fun (SmoothForm.mapCoeff_val_apply (F := EG) (G := EG)
    (Lie.adjointContinuousLinearMap (I := IG) g) α e) w)

omit [ContMDiffFiberBundle ∞ G P IB IG] [PathConnectedSpace B] in
/-- The value of the local candidate does not depend on the local inverse nor on the function to
the group: at `x = s e · g`, it is `Ad(g⁻¹) (α_e(w))`, where the vectors `w` at `e` and `v` at `x`
have the same images in the tangent space of the base. -/
private theorem roughDescent_apply {ρ : FundamentalGroup B b₀ → G}
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e)
    {α : SmoothForm IB (UniversalCover b₀) EG k}
    (hα : ∀ γ, SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) α =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) (ρ γ)) α)
    {ψ : B → UniversalCover b₀} {h : ManifoldTotalSpace G P → G} {x : ManifoldTotalSpace G P}
    (hψ : ContMDiffAt IB IB ∞ ψ (ManifoldTotalSpace.proj G P x))
    (hψp : ∀ᶠ b in 𝓝 (ManifoldTotalSpace.proj G P x), (ψ b).proj = b)
    (hh : op (h x) • s (ψ (ManifoldTotalSpace.proj G P x)) = x)
    {e : UniversalCover b₀} {g : G} (hx : op g • s e = x)
    {v : Fin k → TangentSpace (IB.prod IG) x} {w : Fin k → TangentSpace IB e}
    (hvw : ∀ i, mfderiv IB IB UniversalCover.proj e (w i) =
      mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x (v i)) :
    roughDescent (IG := IG) α ψ h x v =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (α.val e w) := by
  have hπ : ContMDiffAt (IB.prod IG) IB ∞ (ManifoldTotalSpace.proj G P) x :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x
  -- `e` and `ψ (π x)` lie over the same point, so they differ by a deck transformation `γ`.
  have he : (ψ (ManifoldTotalSpace.proj G P x)).proj = e.proj := by
    rw [hψp.self_of_nhds, ← hsp e, ← hx, ManifoldTotalSpace.proj_smul]
  obtain ⟨γ, hγ⟩ := UniversalCover.proj_eq_iff_mem_orbit.1 he
  have hg : h x = ρ γ * g := by
    rw [← show γ • e = ψ (ManifoldTotalSpace.proj G P x) from hγ, hsρ, smul_smul, ← op_mul] at hh
    rw [← op_smul_eq_op_smul_iff.1 (hh.trans hx.symm), mul_inv_cancel_left]
  have hloc : UniversalCover.proj ∘ ψ ∘ ManifoldTotalSpace.proj G P =ᶠ[𝓝 x]
      ManifoldTotalSpace.proj G P := hπ.continuousAt.eventually hψp
  have hd (i : Fin k) : mfderiv IB IB UniversalCover.proj ((ψ ∘ ManifoldTotalSpace.proj G P) x)
      (mfderiv (IB.prod IG) IB (ψ ∘ ManifoldTotalSpace.proj G P) x (v i)) =
        mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x (v i) :=
    (mfderiv_comp_apply x (UniversalCover.mdifferentiable_proj b₀ _)
      ((hψ.comp x hπ).mdifferentiableAt (by simp)) (v i)).symm.trans (by
        rw [hloc.mfderiv_eq, ContinuousLinearMap.comp_apply]
        -- `tangentSpaceCast` is the identity of the model space `EB` between the tangent spaces at
        -- the two base points, so both sides agree by definition; Mathlib has no lemma for this.
        rfl)
  have key := (mpullback_apply (F := EG) (I := IB.prod IG) (I' := IB)
    (ψ ∘ ManifoldTotalSpace.proj G P) α.val x v).trans
      (apply_smul_eq (hα γ) hγ fun i ↦ (hd i).trans (hvw i).symm)
  refine (congrArg (Lie.adjointContinuousLinearMap (I := IG) (h x)⁻¹) key).trans ?_
  rw [hg, mul_inv_rev, Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
  exact congrArg _ (Lie.adjointContinuousLinearMap_inv_adjointContinuousLinearMap (ρ γ) _)

omit [IsManifold IB ∞ B] in
/-- **Local coordinates relative to a lift of the universal cover.** Let `s` be a smooth lift of the
covering projection to the total space. Every point `x₁` of the total space has a neighbourhood on
which `x = s (ψ (π x)) · h x`, for a smooth local inverse `ψ` of the covering projection and a
smooth function `h` to the group. -/
theorem exists_localInverse_op_smul_eq (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj) (x₁ : ManifoldTotalSpace G P) :
    ∃ (ψ : B → UniversalCover b₀) (h : ManifoldTotalSpace G P → G), ∀ᶠ x in 𝓝 x₁,
      ContMDiffAt (IB.prod IG) IG ∞ h x ∧
      ContMDiffAt IB IB ∞ ψ (ManifoldTotalSpace.proj G P x) ∧
      (∀ᶠ b in 𝓝 (ManifoldTotalSpace.proj G P x), (ψ b).proj = b) ∧
      op (h x) • s (ψ (ManifoldTotalSpace.proj G P x)) = x := by
  obtain ⟨e, he⟩ := UniversalCover.proj_surjective (x₀ := b₀) (ManifoldTotalSpace.proj G P x₁)
  have hloc := UniversalCover.isLocalDiffeomorph_proj (I := IB) (n := ∞) b₀ e
  set ψ := hloc.localInverse
  have hU : ψ.source ∈ 𝓝 (ManifoldTotalSpace.proj G P x₁) :=
    he ▸ hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source
  have hψp {b : B} (hb : b ∈ ψ.source) : (ψ b).proj = b := hloc.localInverse_right_inv hb
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  set t := trivializationAt G P (ManifoldTotalSpace.proj G P x₁)
  have ht : t.baseSet ∈ 𝓝 (ManifoldTotalSpace.proj G P x₁) :=
    t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P _)
  have hψs {b : B} (hb : b ∈ ψ.source) : ContMDiffAt IB IB ∞ ψ b :=
    hloc.contMDiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hb)
  refine ⟨ψ, fun x ↦ (fiberCoord G P (ManifoldTotalSpace.proj G P x₁)
    (s (ψ (ManifoldTotalSpace.proj G P x))))⁻¹ * fiberCoord G P (ManifoldTotalSpace.proj G P x₁) x,
    ?_⟩
  filter_upwards [hπ.continuous.continuousAt.preimage_mem_nhds (inter_mem hU ht)] with x hx
  have hx' : ManifoldTotalSpace.proj G P (s (ψ (ManifoldTotalSpace.proj G P x))) =
      ManifoldTotalSpace.proj G P x := (hsp _).trans (hψp hx.1)
  have hs' : ManifoldTotalSpace.proj G P (s (ψ (ManifoldTotalSpace.proj G P x))) ∈ t.baseSet :=
    hx'.symm ▸ hx.2
  exact ⟨(ContMDiffAt.comp x (contMDiffAt_fiberCoord hs')
      ((hs _).comp x ((hψs hx.1).comp x (hπ x)))).inv.mul (contMDiffAt_fiberCoord hx.2),
    hψs hx.1, eventually_of_mem (hloc.localInverse_open_source.mem_nhds hx.1)
      fun _ hb ↦ hψp hb, op_inv_fiberCoord_mul_fiberCoord_smul hx' hs'⟩

/-- **Equivariant forms on the universal cover descend to tensorial forms.** Let `s` be a smooth
lift to the total space of the covering projection of the universal cover, equivariant for a map
`ρ : π₁(B, b₀) → G`, that is, `s (γ • e) = s e · ρ(γ)⁻¹`. Every `𝔤`-valued form `α` on the
universal cover with `γ^* α = Ad(ρ γ) ∘ α` for all `γ` is the pullback `s^* η` of a tensorial form
`η`, which is unique by `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_eq`. -/
theorem exists_isAdTensorialForm_mpullback_eq {ρ : FundamentalGroup B b₀ → G}
    (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (hsρ : ∀ γ e, s (γ • e) = op (ρ γ)⁻¹ • s e)
    {α : SmoothForm IB (UniversalCover b₀) EG k}
    (hα : ∀ γ, SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) α =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) (ρ γ)) α) :
    ∃ η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k, IsAdTensorialForm η ∧
      SmoothForm.mpullback s hs η = α := by
  choose ψ h hev using exists_localInverse_op_smul_eq (IB := IB) (IG := IG) hs hsp
  -- The form is defined at each point by a local candidate there, and does not depend on it.
  let η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k :=
    fun x ↦ roughDescent (IG := IG) α (ψ x) (h x) x
  have key (e : UniversalCover b₀) (g : G) {x : ManifoldTotalSpace G P} (hx : op g • s e = x)
      {v : Fin k → TangentSpace (IB.prod IG) x} {w : Fin k → TangentSpace IB e}
      (hvw : ∀ i, mfderiv IB IB UniversalCover.proj e (w i) =
        mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) x (v i)) :
      η x v = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (α.val e w) :=
    have hx' := (hev x).self_of_nhds
    roughDescent_apply hsp hsρ hα hx'.2.1 hx'.2.2.1 hx'.2.2.2 hx hvw
  have hηs : IsSmoothForm (IB.prod IG) ∞ η := by
    refine (isSmoothForm_def _ _).2 fun x₁ ↦ ?_
    refine (contMDiffAt_roughDescent α (hev x₁).self_of_nhds.2.1
      (hev x₁).self_of_nhds.1).congr_of_eventuallyEq ?_
    filter_upwards [hev x₁] with x hx
    refine congrArg _ (ContinuousAlternatingMap.ext fun v ↦ ?_)
    obtain ⟨e, g, hg⟩ := exists_op_smul_lift_eq hsp x
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq e v
    exact (key e g hg hw).trans (roughDescent_apply hsp hsρ hα hx.2.1 hx.2.2.1 hx.2.2.2 hg hw).symm
  refine ⟨⟨η, hηs.mem_smoothBundleForms⟩, ⟨fun x v i ξ ↦ ?_, fun g x v ↦ ?_⟩,
    SmoothBundleForm.ext fun e v ↦ ?_⟩
  · obtain ⟨e, g, hg⟩ := exists_op_smul_lift_eq hsp x
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq e (update v i
      (rightFundamentalVectorField (IB.prod IG) ξ x))
    have hwi : w i = 0 := (UniversalCover.isInvertible_mfderiv_proj e).injective <| by
      rw [map_zero]
      refine (hw i).trans ?_
      rw [update_self]
      exact mfderiv_proj_rightFundamentalVectorField x ξ
    exact (key e g hg hw).trans ((congrArg _ ((α.val e).map_coord_zero i hwi)).trans
      (map_zero (Lie.adjointContinuousLinearMap (I := IG) g⁻¹)))
  · obtain ⟨e, g', hg⟩ := exists_op_smul_lift_eq hsp x
    obtain ⟨w, hw⟩ := exists_mfderiv_proj_eq e v
    refine (key e (g' * g) (by rw [op_mul, mul_smul, hg]) fun i ↦
      (hw i).trans (mfderiv_proj_mfderiv_op_smul g x (v i)).symm).trans ?_
    rw [mul_inv_rev, Lie.adjointContinuousLinearMap_mul]
    exact congrArg (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) (key e g' hg hw).symm
  · rw [SmoothForm.mpullback_apply]
    refine (key e 1 (by rw [op_one, one_smul]) fun i ↦
      (mfderiv_proj_mfderiv_lift hs hsp e (v i)).symm).trans ?_
    rw [inv_one, Lie.adjointContinuousLinearMap_one]
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (α.val e v)

end TauCeti.PrincipalBundle
