/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
import TauCeti.Geometry.Lie.Adjoint.Smooth

/-!
# Tensorial forms through their pullbacks along a map to the total space

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`, and let `s : X → P` be a smooth
map from a manifold `X`. The two examples are a lift to `P` of the covering projection of the
universal cover of `B`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.UniversalCover`, and a map to `P`
from another principal bundle over `B`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap`. This file describes
the tensorial forms of type `Ad` on `P` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) through their
pullbacks along `s`.

When every fibre of `P` contains a point `s x` at which `π ∘ s : X → B` has surjective derivative,
every point of `P` is of the form `s x · g` for such an `x`, and a tensorial form `η` satisfies
`η_(s x · g)(v) = Ad(g⁻¹) (s^* η)_x(w)` when `v` and `w` have the same image in the tangent space of
`B`. This formula shows that `s^* η` determines `η`. Conversely, when `π ∘ s` has smooth local
sections, it defines a tensorial form `η` with `s^* η = α` from a `𝔤`-valued form `α` on `X` such
that

`α_x'(u) = Ad(a⁻¹) α_x(w)` whenever `s x' = s x · a` and `u`, `w` have the same image in `TB`.

This condition makes the value independent of `x` and `g`, and the form is smooth because `x` and
`g` can be chosen to depend smoothly on the point of `P`, through a local section of `π ∘ s` and a
fibre coordinate of `P`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_eq_of_surjective`: a tensorial form is
  determined by its pullback along `s`.
* `TauCeti.PrincipalBundle.exists_isAdTensorialForm_mpullback_eq_of_forall`: every form on `X`
  satisfying the condition above is the pullback of a tensorial form.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (tensorial forms).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (contMDiffAt_fiberCoord fiberCoord proj op_smul_eq_op_smul_iff)

namespace TauCeti.PrincipalBundle

variable {B G X : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {s : X → ManifoldTotalSpace G P} {k : ℕ}

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [IsManifold IX ∞ X] in
/-- The derivative of `s` lies over the derivative of `π ∘ s`. -/
private theorem mfderiv_proj_mfderiv (hs : ContMDiff IX (IB.prod IG) ∞ s) (x : X)
    (w : TangentSpace IX x) :
    mfderiv (IB.prod IG) IB (proj G P) (s x) (mfderiv IX (IB.prod IG) s x w) =
      mfderiv IX IB (proj G P ∘ s) x w :=
  (mfderiv_comp_apply x (ManifoldTotalSpace.mdifferentiableAt_proj _)
    (hs.mdifferentiableAt (by simp)) w).symm

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [IsManifold IX ∞ X] in
/-- Every point `y` of the total space is `s x · g` for a point `x` of `X` at which `π ∘ s` has
surjective derivative and `g ∈ G`, and tangent vectors at `y` have lifts at `x` with the same
images in the tangent space of the base. -/
private theorem exists_op_smul_eq_mfderiv_eq
    (hreg : ∀ b, ∃ x, proj G P (s x) = b ∧ Surjective (mfderiv IX IB (proj G P ∘ s) x))
    (y : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) y) :
    ∃ (x : X) (g : G) (w : Fin k → TangentSpace IX x), op g • s x = y ∧
      ∀ i, mfderiv IX IB (proj G P ∘ s) x (w i) = mfderiv (IB.prod IG) IB (proj G P) y (v i) := by
  obtain ⟨x, hx, hsub⟩ := hreg (proj G P y)
  obtain ⟨g, hg⟩ := ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G hx
  obtain ⟨w, hw⟩ := Classical.skolem.1 fun i ↦ hsub (mfderiv (IB.prod IG) IB (proj G P) y (v i))
  exact ⟨x, g, w, hg, hw⟩

/-- **A tensorial form is determined by its pullback along `s`**, when every fibre of `P`
contains the image under `s` of a point at which `π ∘ s` has surjective derivative: if
`s^* η = s^* η'` for tensorial forms `η` and `η'`, then `η = η'`. -/
theorem IsAdTensorialForm.eq_of_mpullback_eq_of_surjective
    {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    (hη' : IsAdTensorialForm η') (hs : ContMDiff IX (IB.prod IG) ∞ s)
    (hreg : ∀ b, ∃ x, proj G P (s x) = b ∧ Surjective (mfderiv IX IB (proj G P ∘ s) x))
    (h : SmoothForm.mpullback s hs η = SmoothForm.mpullback s hs η') : η = η' := by
  refine SmoothBundleForm.ext fun y v ↦ ?_
  obtain ⟨x, g, w, rfl, hw⟩ := exists_op_smul_eq_mfderiv_eq hreg y v
  have hvw (i : Fin k) := (hw i).symm.trans (mfderiv_proj_mfderiv hs x (w i)).symm
  rw [hη.apply_eq_adjointContinuousLinearMap_apply g rfl _ v hvw,
    hη'.apply_eq_adjointContinuousLinearMap_apply g rfl _ v hvw,
    ← SmoothForm.mpullback_apply s hs, ← SmoothForm.mpullback_apply s hs, h]

/-! ### Existence -/

/-- The candidate `y ↦ Ad(h y)⁻¹ ((ψ ∘ π)^* α)_y` for the tensorial form of a form `α` on `X`, along
a local section `ψ` of `π ∘ s` and a function `h` with `y = s (ψ (π y)) · h y`. -/
private def roughDescent (α : SmoothForm IX X EG k) (ψ : B → X) (h : ManifoldTotalSpace G P → G) :
    RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k :=
  fun y ↦ (show EG →L[ℝ] EG from
    Lie.adjointContinuousLinearMap (I := IG) (h y)⁻¹).compContinuousAlternatingMap
      (mpullback (F := EG) (IB.prod IG) IX (ψ ∘ proj G P) α.val y)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
private theorem contMDiffAt_roughDescent (α : SmoothForm IX X EG k) {ψ : B → X}
    {h : ManifoldTotalSpace G P → G} {y : ManifoldTotalSpace G P}
    (hψ : ContMDiffAt IB IX ∞ ψ (proj G P y)) (hh : ContMDiffAt (IB.prod IG) IG ∞ h y) :
    ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) [⋀^Fin k]→L[ℝ] EG)) ∞
      (fun z ↦ TotalSpace.mk' ((EB × EG) [⋀^Fin k]→L[ℝ] EG) z
        (roughDescent (IB := IB) (IG := IG) α ψ h z)) y :=
  ContMDiffAt.clm_compContinuousAlternatingMap (F := EG) (G := EG)
    ((Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G) _).comp y hh.inv)
    ((α.contMDiff _).mpullback_form
      (hψ.comp y (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y)) (by simp))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The value of the local candidate does not depend on the local section nor on the function to
the group: at `y = s x · g` it is `Ad(g⁻¹) (α_x(w))`, where the vectors `w` at `x` and `v` at `y`
have the same images in the tangent space of the base. -/
private theorem roughDescent_apply {α : SmoothForm IX X EG k} (hs : ContMDiff IX (IB.prod IG) ∞ s)
    (hα : ∀ (x x' : X) (a : G), s x' = op a • s x →
      ∀ (w : Fin k → TangentSpace IX x) (u : Fin k → TangentSpace IX x'),
        (∀ i, mfderiv IX IB (proj G P ∘ s) x' (u i) = mfderiv IX IB (proj G P ∘ s) x (w i)) →
          α.val x' u = Lie.adjointContinuousLinearMap (I := IG) a⁻¹ (α.val x w))
    {ψ : B → X} {h : ManifoldTotalSpace G P → G} {y : ManifoldTotalSpace G P}
    (hψ : ContMDiffAt IB IX ∞ ψ (proj G P y))
    (hψp : ∀ᶠ b in 𝓝 (proj G P y), proj G P (s (ψ b)) = b)
    (hh : op (h y) • s (ψ (proj G P y)) = y) {x : X} {g : G} (hx : op g • s x = y)
    {v : Fin k → TangentSpace (IB.prod IG) y} {w : Fin k → TangentSpace IX x}
    (hvw : ∀ i, mfderiv IX IB (proj G P ∘ s) x (w i) =
      mfderiv (IB.prod IG) IB (proj G P) y (v i)) :
    roughDescent (IB := IB) (IG := IG) α ψ h y v =
      Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (α.val x w) := by
  have hπ : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) y :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y
  -- `s x` and `s (ψ (π y))` lie over the same point, so they differ by an element `a` of `G`.
  obtain ⟨a, ha⟩ : ∃ a : G, op a • s x = s (ψ (proj G P y)) :=
    ManifoldTotalSpace.exists_op_smul_eq_of_proj_eq G <| by
      rw [hψp.self_of_nhds, ← hx, ManifoldTotalSpace.proj_smul]
  have hg : g = a * h y := by
    rw [← ha, smul_smul, ← op_mul] at hh
    exact (op_smul_eq_op_smul_iff.1 (hh.trans hx.symm)).symm
  have hloc : (proj G P ∘ s) ∘ ψ ∘ proj G P =ᶠ[𝓝 y] proj G P := hπ.continuousAt.eventually hψp
  have hd (i : Fin k) : mfderiv IX IB (proj G P ∘ s) ((ψ ∘ proj G P) y)
      (mfderiv (IB.prod IG) IX (ψ ∘ proj G P) y (v i)) =
        mfderiv (IB.prod IG) IB (proj G P) y (v i) :=
    (mfderiv_comp_apply y ((ManifoldTotalSpace.mdifferentiableAt_proj _).comp _
      (hs.mdifferentiableAt (by simp))) ((hψ.comp y hπ).mdifferentiableAt (by simp))
        (v i)).symm.trans (by
          rw [hloc.mfderiv_eq]
          -- `tangentSpaceCast` is the identity of the model space `EB` between the tangent spaces
          -- at the two base points, so both sides agree by definition; Mathlib has no lemma for
          -- this.
          rfl)
  have key := (mpullback_apply (F := EG) (I := IB.prod IG) (I' := IX) (ψ ∘ proj G P) α.val y
    v).trans (hα x _ a ha.symm w _ fun i ↦ (hd i).trans (hvw i).symm)
  refine (congrArg (Lie.adjointContinuousLinearMap (I := IG) (h y)⁻¹) key).trans ?_
  rw [hg, mul_inv_rev, Lie.adjointContinuousLinearMap_mul]
  exact (ContinuousLinearMap.comp_apply _ _ _).symm

omit [IsManifold IB ∞ B] [IsManifold IX ∞ X] in
/-- The local candidates: every point `y₁` of the total space has a local section `ψ` of `π ∘ s`
near `π y₁` and a function `h` to the group which is smooth at `y₁`, with `y = s (ψ (π y)) · h y`
for `y` near `y₁`. -/
private theorem exists_localSection_fiberCoord (hs : ContMDiff IX (IB.prod IG) ∞ s)
    (hψ : ∀ b₁ : B, ∃ ψ : B → X, ∀ᶠ b in 𝓝 b₁,
      ContMDiffAt IB IX ∞ ψ b ∧ proj G P (s (ψ b)) = b)
    (y₁ : ManifoldTotalSpace G P) :
    ∃ (ψ : B → X) (h : ManifoldTotalSpace G P → G),
      ContMDiffAt (IB.prod IG) IG ∞ h y₁ ∧ ∀ᶠ y in 𝓝 y₁,
        ContMDiffAt IB IX ∞ ψ (proj G P y) ∧
        (∀ᶠ b in 𝓝 (proj G P y), proj G P (s (ψ b)) = b) ∧
        op (h y) • s (ψ (proj G P y)) = y := by
  obtain ⟨ψ, hψ⟩ := hψ (proj G P y₁)
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  set t := trivializationAt G P (proj G P y₁)
  have ht : ∀ᶠ b in 𝓝 (proj G P y₁), b ∈ t.baseSet :=
    t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G P _)
  refine ⟨ψ, fun y ↦ (fiberCoord G P (proj G P y₁) (s (ψ (proj G P y))))⁻¹ *
    fiberCoord G P (proj G P y₁) y, ?_, ?_⟩
  · -- The point `s (ψ (π y₁))` lies over `π y₁`.
    have h₁ := hψ.self_of_nhds
    have hx₁ : proj G P (s (ψ (proj G P y₁))) ∈ t.baseSet := h₁.2.symm ▸ ht.self_of_nhds
    exact (ContMDiffAt.comp y₁ (contMDiffAt_fiberCoord hx₁)
      ((hs _).comp y₁ (h₁.1.comp y₁ (hπ y₁)))).inv.mul (contMDiffAt_fiberCoord ht.self_of_nhds)
  · filter_upwards [(hπ y₁).continuousAt.eventually (hψ.eventually_nhds.and ht)] with y hy
    have hy' := hy.1.self_of_nhds
    exact ⟨hy'.1, hy.1.mono fun _ hb ↦ hb.2,
      op_inv_fiberCoord_mul_fiberCoord_smul hy'.2 (hy'.2.symm ▸ hy.2)⟩

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [IsManifold IX ∞ X] in
/-- A smooth local section `ψ` of `π ∘ s` near `b` gives a point `ψ b` over `b` at which `π ∘ s`
has surjective derivative. -/
private theorem exists_proj_eq_surjective_mfderiv (hs : ContMDiff IX (IB.prod IG) ∞ s)
    (hψ : ∀ b₁ : B, ∃ ψ : B → X, ∀ᶠ b in 𝓝 b₁,
      ContMDiffAt IB IX ∞ ψ b ∧ proj G P (s (ψ b)) = b) (b : B) :
    ∃ x, proj G P (s x) = b ∧ Surjective (mfderiv IX IB (proj G P ∘ s) x) := by
  obtain ⟨ψ, hψ⟩ := hψ b
  have h₁ := hψ.self_of_nhds
  have hid : (proj G P ∘ s) ∘ ψ =ᶠ[𝓝 b] id := hψ.mono fun _ hb ↦ hb.2
  refine ⟨ψ b, h₁.2, fun v ↦ ⟨mfderiv IB IX ψ b v, ?_⟩⟩
  refine (mfderiv_comp_apply b ((ManifoldTotalSpace.mdifferentiableAt_proj _).comp _
    (hs.mdifferentiableAt (by simp))) (h₁.1.mdifferentiableAt (by simp)) v).symm.trans ?_
  rw [hid.mfderiv_eq, mfderiv_id]
  -- The tangent spaces at `(π ∘ s) (ψ b)` and at `b` are both the model space `EB`.
  exact ContinuousLinearMap.id_apply v

/-- **Forms along `s` descend to tensorial forms.** Let `s : X → P` be a smooth map such that
`π ∘ s` has smooth local sections. Every `𝔤`-valued
form `α` on `X` with `α_x'(u) = Ad(a⁻¹) α_x(w)` whenever `s x' = s x · a` and the vectors `u` at
`x'` and `w` at `x` have the same images in the tangent space of the base is the pullback `s^* η`
of a tensorial form `η`, which is unique by
`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_mpullback_eq_of_surjective`. -/
theorem exists_isAdTensorialForm_mpullback_eq_of_forall {α : SmoothForm IX X EG k}
    (hs : ContMDiff IX (IB.prod IG) ∞ s)
    (hψ : ∀ b₁ : B, ∃ ψ : B → X, ∀ᶠ b in 𝓝 b₁,
      ContMDiffAt IB IX ∞ ψ b ∧ proj G P (s (ψ b)) = b)
    (hα : ∀ (x x' : X) (a : G), s x' = op a • s x →
      ∀ (w : Fin k → TangentSpace IX x) (u : Fin k → TangentSpace IX x'),
        (∀ i, mfderiv IX IB (proj G P ∘ s) x' (u i) = mfderiv IX IB (proj G P ∘ s) x (w i)) →
          α.val x' u = Lie.adjointContinuousLinearMap (I := IG) a⁻¹ (α.val x w)) :
    ∃ η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k, IsAdTensorialForm η ∧
      SmoothForm.mpullback s hs η = α := by
  have hreg := exists_proj_eq_surjective_mfderiv hs hψ
  choose ψ h hh hev using exists_localSection_fiberCoord (IG := IG) hs hψ
  -- The form is defined at each point by a local candidate there, and does not depend on it.
  let η : RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k :=
    fun y ↦ roughDescent (IB := IB) (IG := IG) α (ψ y) (h y) y
  have key (x : X) (g : G) {y : ManifoldTotalSpace G P} (hx : op g • s x = y)
      {v : Fin k → TangentSpace (IB.prod IG) y} {w : Fin k → TangentSpace IX x}
      (hvw : ∀ i, mfderiv IX IB (proj G P ∘ s) x (w i) =
        mfderiv (IB.prod IG) IB (proj G P) y (v i)) :
      η y v = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (α.val x w) :=
    have hy := (hev y).self_of_nhds
    roughDescent_apply hs hα hy.1 hy.2.1 hy.2.2 hx hvw
  have hηs : IsSmoothForm (IB.prod IG) ∞ η := by
    refine (isSmoothForm_def _ _).2 fun y₁ ↦ ?_
    refine (contMDiffAt_roughDescent α (hev y₁).self_of_nhds.1 (hh y₁)).congr_of_eventuallyEq ?_
    filter_upwards [hev y₁] with y hy
    refine congrArg _ (ContinuousAlternatingMap.ext fun v ↦ ?_)
    obtain ⟨x, g, w, hg, hw⟩ := exists_op_smul_eq_mfderiv_eq hreg y v
    exact (key x g hg hw).trans (roughDescent_apply hs hα hy.1 hy.2.1 hy.2.2 hg hw).symm
  refine ⟨⟨η, hηs.mem_smoothBundleForms⟩, ⟨fun y v i ξ ↦ ?_, fun g y v ↦ ?_⟩,
    SmoothBundleForm.ext fun x v ↦ ?_⟩
  · obtain ⟨x, g, w, hg, hw⟩ := exists_op_smul_eq_mfderiv_eq hreg y v
    -- The vector lifted at the index `i` may be taken to be zero.
    refine (key x g hg (w := update w i 0) fun j ↦ ?_).trans ((congrArg _
      ((α.val x).map_coord_zero i (update_self ..))).trans (map_zero _))
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self, map_zero]
      exact (mfderiv_proj_rightFundamentalVectorField y ξ).symm
    · rw [update_of_ne hj, update_of_ne hj, hw]
  · obtain ⟨x, g', w, hg, hw⟩ := exists_op_smul_eq_mfderiv_eq hreg y v
    refine (key x (g' * g) (y := op g • y) (by rw [op_mul, mul_smul, hg]) fun i ↦
      (hw i).trans (mfderiv_proj_mfderiv_op_smul g y (v i)).symm).trans ?_
    rw [mul_inv_rev, Lie.adjointContinuousLinearMap_mul]
    exact congrArg (Lie.adjointContinuousLinearMap (I := IG) g⁻¹) (key x g' hg hw).symm
  · rw [SmoothForm.mpullback_apply]
    refine (key x 1 (by rw [op_one, one_smul]) fun i ↦
      (mfderiv_proj_mfderiv hs x (v i)).symm).trans ?_
    rw [inv_one, Lie.adjointContinuousLinearMap_one]
    exact ContinuousLinearMap.id_apply (R₁ := ℝ) (α.val x v)

end TauCeti.PrincipalBundle
