/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Descent
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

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
a local inverse of the covering projection. Both statements are cases of the descent along a map to
the total space, in `TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Descent`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_eq`: a tensorial form is determined by
  its pullback along `s`.
* `TauCeti.PrincipalBundle.IsAdTensorialForm.mpullback_smul_mpullback`: the pullback of a tensorial
  form is equivariant.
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
open TauCeti.ManifoldTotalSpace (op_smul_eq_op_smul_iff)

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

namespace IsAdTensorialForm

variable {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **A tensorial form is determined by its pullback to the universal cover** along a lift `s` of
the covering projection: if `s^* η = s^* η'` for tensorial forms `η` and `η'`, then `η = η'`. -/
theorem eq_of_mpullback_eq (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η')
    (hs : ContMDiff IB (IB.prod IG) ∞ s)
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj)
    (h : SmoothForm.mpullback s hs η = SmoothForm.mpullback s hs η') : η = η' := by
  have hπs : ManifoldTotalSpace.proj G P ∘ s = UniversalCover.proj := funext hsp
  refine hη.eq_of_mpullback_eq_of_surjective hη' hs (fun b ↦ ?_) h
  obtain ⟨e, he⟩ := UniversalCover.proj_surjective (x₀ := b₀) b
  exact ⟨e, (hsp e).trans he, hπs ▸ (UniversalCover.isInvertible_mfderiv_proj e).surjective⟩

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
  have hπs : ManifoldTotalSpace.proj G P ∘ s = UniversalCover.proj := funext hsp
  refine exists_isAdTensorialForm_mpullback_eq_of_forall hs (fun b₁ ↦ ?_)
    fun e e' a he w u hu ↦ ?_
  · -- A local inverse of the covering projection is a local section.
    obtain ⟨e, rfl⟩ := UniversalCover.proj_surjective (x₀ := b₀) b₁
    have hloc := UniversalCover.isLocalDiffeomorph_proj (I := IB) (n := ∞) b₀ e
    refine ⟨hloc.localInverse, ?_⟩
    filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with b hb
    exact ⟨hloc.contMDiffOn_localInverse.contMDiffAt (hloc.localInverse_open_source.mem_nhds hb),
      (hsp _).trans (hloc.localInverse_right_inv hb)⟩
  · -- `e` and `e'` lie over the same point, so they differ by a deck transformation `γ`.
    have hee : e'.proj = e.proj := by rw [← hsp, ← hsp, he, ManifoldTotalSpace.proj_smul]
    obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.1 hee
    have ha : (ρ γ)⁻¹ = a := op_smul_eq_op_smul_iff.1 ((hsρ γ e).symm.trans he)
    rw [hπs] at hu
    rw [← ha, inv_inv]
    exact apply_smul_eq (hα γ) rfl hu

end TauCeti.PrincipalBundle
