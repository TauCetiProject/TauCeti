/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Adjoint
public import Mathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap

/-!
# Tensorial forms as forms with values in the adjoint bundle

Let `P → B` be a smooth principal `G`-bundle, with Lie algebra `𝔤` of `G` and adjoint bundle
`ad(P) = P ×_G 𝔤` (`TauCeti.AdjointBundle`). A `𝔤`-valued `k`-form `η` on the total space is
tensorial of type `Ad` (`TauCeti.PrincipalBundle.IsAdTensorialForm`) when it vanishes on vertical
vectors and `R_g^* η = Ad(g⁻¹) ∘ η`. This file identifies these forms with the smooth `k`-forms on
the base with values in `ad(P)` (Kobayashi–Nomizu I, Chapter II, Example 5.2): the linear
equivalence

`Ω^k_{Ad}(P; 𝔤) ≃ Ω^k(B; ad(P))`

(`TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`) is characterized by

`α_{π x}(dπ v₁, …, dπ v_k) = [x, η_x(v₁, …, v_k)]`

for every point `x` of the total space and tangent vectors `vᵢ` at `x`, where `[x, X]` is the
class in `ad(P)` of `X ∈ 𝔤` in the frame `x`. Connection forms differ by tensorial one-forms and
curvature forms are tensorial two-forms, so through this equivalence they give sections of
`T*B ⊗ ad(P)` and `ad(P)`-valued two-forms on the base, the form in which the analysis of gauge
theory (Sobolev completions, elliptic estimates) treats them.

* **Independence of choices.** A tensorial form only depends on the images of its arguments under
  `dπ` (`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_apply_of_mfderiv_proj_eq`), and
  changing the frame `x` to `x · g` changes its value by `Ad(g⁻¹)`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.apply_eq_adjointContinuousLinearMap_apply`), which
  the class `[x, ·]` absorbs (`TauCeti.PrincipalBundle.IsAdTensorialForm.mk_apply_eq_mk_apply`).
  Since `dπ` is onto, this defines `α` (`TauCeti.PrincipalBundle.adjointBundleForm`), computed with
  the preferred local sections of `P` (`TauCeti.PrincipalBundle.adjointBundleForm_apply_mfderiv`).
* **Smoothness.** In the chart of `ad(P)` at `b₀`, `α` reads as the pullback of `η` along the
  preferred section at `b₀` (`TauCeti.PrincipalBundle.adjointBundleForm_apply_of_mem_baseSet`),
  so it is smooth (`TauCeti.PrincipalBundle.isSmoothBundleForm_adjointBundleForm`).
* **The inverse.** An `ad(P)`-valued form `α` defines `η_x(v) = [x, ·]⁻¹ (α(dπ v))`
  (`TauCeti.PrincipalBundle.ofAdjointBundleForm`). Over the base set of the chart at `b₀` it is
  `Ad(g⁻¹)` applied to the pullback along `π` of the coordinate form of `α`, where `g` is the fibre
  coordinate (`TauCeti.PrincipalBundle.ofAdjointBundleForm_apply_of_mem_baseSet`); hence it is
  smooth (`TauCeti.PrincipalBundle.isSmoothBundleForm_ofAdjointBundleForm`) and tensorial
  (`TauCeti.PrincipalBundle.isAdTensorialForm_ofAdjointBundleForm`).

No compactness, connectedness of `G` or invariant metric is used. For a commutative structure
group the adjoint bundle is trivial and the corresponding statement for `𝔤`-valued forms on the
base is `TauCeti.PrincipalBundle.adTensorialFormsEquiv`.

## Main definitions

* `TauCeti.PrincipalBundle.adjointBundleForm`: the `ad(P)`-valued form of a form on the total space.
* `TauCeti.PrincipalBundle.ofAdjointBundleForm`: the form on the total space of an `ad(P)`-valued
  form on the base.
* `TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`: the linear equivalence of the
  tensorial `k`-forms of type `Ad` with the smooth `ad(P)`-valued `k`-forms on the base.

## Main results

* `TauCeti.PrincipalBundle.adjointBundleForm_apply_mfderiv`: `α(dπ v) = [x, η_x(v)]`.
* `TauCeti.PrincipalBundle.mk_ofAdjointBundleForm_apply`: `[x, η_x(v)] = α(dπ v)` for the inverse.
* `TauCeti.PrincipalBundle.isSmoothBundleForm_adjointBundleForm`,
  `TauCeti.PrincipalBundle.isSmoothBundleForm_ofAdjointBundleForm`,
  `TauCeti.PrincipalBundle.isAdTensorialForm_ofAdjointBundleForm`: smoothness and tensoriality.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (Example 5.2: tensorial forms of type `Ad` as forms with values in the adjoint
  bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj homeomorph)

/-! ### Coordinates of points of associated bundles in a frame -/

namespace TauCeti.AssociatedBundle

variable {𝕜 B G F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]

/-- **A point of `P ×_G F` read in a frame.** Let `p` be a point of `P` over a point `b` of the base
set of the preferred trivialization at `b₀`, with coordinate `g` there. The model vector `X` with
`[p, X] = Y` is `g⁻¹ • Y'`, where `Y'` is the coordinate of `Y` in the associated chart at `b₀`. -/
theorem mkContinuousLinearEquiv_symm_apply_eq_inv_smul {b₀ b : B}
    (hb : b ∈ (trivializationAt G P b₀).baseSet) (p : P b) (Y : AssociatedBundle G P F b) :
    (mkContinuousLinearEquiv 𝕜 G p).symm Y =
      (trivializationAt G P b₀ ⟨b, p⟩).2⁻¹ •
        (trivializationAt F (AssociatedBundle G P F) b₀ ⟨b, Y⟩).2 := by
  have hb' : b ∈ (trivializationAt F (AssociatedBundle G P F) b₀).baseSet := by
    rwa [baseSet_trivializationAt]
  rw [ContinuousLinearEquiv.symm_apply_eq, mkContinuousLinearEquiv_apply, mk_eq_symmL (𝕜 := 𝕜) hb,
    smul_inv_smul, Trivialization.symmL_apply _ hb', Trivialization.symm_apply_apply_mk _ hb']

end TauCeti.AssociatedBundle

namespace TauCeti.PrincipalBundle

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] {k : ℕ}

open Lie

/-! ### Tensorial forms and the derivative of the projection -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The bundle projection is invariant under the right action, also on tangent vectors:
`dπ (dR_g v) = dπ v`. -/
theorem mfderiv_proj_mfderiv_op_smul (g : G) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) :
    mfderiv (IB.prod IG) IB (proj G P) (op g • x)
        (mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v) =
      mfderiv (IB.prod IG) IB (proj G P) x v := by
  have h := mfderiv_comp_apply x (ManifoldTotalSpace.mdifferentiableAt_proj (op g • x))
    ((contMDiff_const_smul (I := IB.prod IG) (n := 1) (op g) x).mdifferentiableAt one_ne_zero) v
  rw [show proj G P ∘ (fun y ↦ op g • y) = proj G P from
    funext (ManifoldTotalSpace.proj_smul (op g))] at h
  exact h.symm

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- Over the base set of the preferred trivialization at `x`, the preferred section at `x` is a
section of the projection also on tangent vectors: `dπ (ds u) = u`. -/
theorem mfderiv_proj_mfderiv_preferredSection {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) (u : TangentSpace IB y) :
    mfderiv (IB.prod IG) IB (proj G P) (preferredSection G P x y)
        (mfderiv IB (IB.prod IG) (preferredSection G P x) y u) = u := by
  have hev : proj G P ∘ preferredSection G P x =ᶠ[𝓝 y] id := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hy] with z hz
    exact proj_preferredSection hz
  have hs : MDifferentiableAt IB (IB.prod IG) (preferredSection G P x) y :=
    ((contMDiffOn_preferredSection (n := 1) x).contMDiffAt
      ((trivializationAt G P x).open_baseSet.mem_nhds hy)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp_apply y (ManifoldTotalSpace.mdifferentiableAt_proj _) hs u
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact h.symm

namespace IsAdTensorialForm

variable {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- A tensorial form only depends on the images of its arguments under the derivative of the
bundle projection. -/
theorem apply_eq_apply_of_mfderiv_proj_eq (hη : IsAdTensorialForm η) {x : ManifoldTotalSpace G P}
    {v w : Fin k → TangentSpace (IB.prod IG) x}
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) x (v i) =
      mfderiv (IB.prod IG) IB (proj G P) x (w i)) :
    η.val x v = η.val x w := by
  classical
  -- Expand `η (v + (w - v))` multilinearly: every term with a vertical argument `w i - v i` is
  -- zero, which leaves `η v`.
  have hw : w = v + (w - v) := (add_sub_cancel v w).symm
  rw [hw, ContinuousAlternatingMap.map_add_univ, Finset.sum_eq_single Finset.univ]
  · rw [Finset.piecewise_univ]
  · intro s _ hs
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra! h'
      exact hs (Finset.eq_univ_of_forall h')
    refine hη.apply_eq_zero_of_mfderiv_proj_eq_zero _ (j := i) ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.sub_apply, map_sub, h i, sub_self]
  · exact fun h' ↦ absurd (Finset.mem_univ _) h'

/-- **Change of frame.** If `z = x · g` and the arguments `w` at `z` and `v` at `x` have the same
images under the derivative of the projection, then `η_z(w) = Ad(g⁻¹) η_x(v)`. -/
theorem apply_eq_adjointContinuousLinearMap_apply (hη : IsAdTensorialForm η) (g : G)
    {x z : ManifoldTotalSpace G P} (hz : op g • x = z) (v : Fin k → TangentSpace (IB.prod IG) x)
    (w : Fin k → TangentSpace (IB.prod IG) z)
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) z (w i) =
      mfderiv (IB.prod IG) IB (proj G P) x (v i)) :
    η.val z w = Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (η.val x v) := by
  subst hz
  rw [hη.apply_eq_apply_of_mfderiv_proj_eq (w := fun i ↦
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (v i))
    fun i ↦ by rw [h i, mfderiv_proj_mfderiv_op_smul]]
  exact hη.apply_mfderiv_op_smul g x v

/-- The class `[p, η(v)]` in the adjoint bundle only depends on the images of the arguments under
the derivative of the projection, not on the frame `p` over the base point. -/
theorem mk_apply_eq_mk_apply (hη : IsAdTensorialForm η) {b : B} (p q : P b)
    (v : Fin k → TangentSpace (IB.prod IG) (homeomorph G P ⟨b, p⟩))
    (w : Fin k → TangentSpace (IB.prod IG) (homeomorph G P ⟨b, q⟩))
    (h : ∀ i, mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i) =
      mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, q⟩) (w i)) :
    AssociatedBundle.mk G p (AdjointModule.of (I := IG) (G := G) (η.val _ v)) =
      AssociatedBundle.mk G q (AdjointModule.of (I := IG) (G := G) (η.val _ w)) := by
  obtain ⟨g, rfl⟩ : ∃ g : G, op g • p = q := ⟨_, smul_division p q⟩
  rw [hη.apply_eq_adjointContinuousLinearMap_apply g (ManifoldTotalSpace.smul_homeomorph _ _) v w
      fun i ↦ (h i).symm, AssociatedBundle.mk_smul, AdjointModule.smul_of]
  exact congrArg (fun X ↦ AssociatedBundle.mk G p (AdjointModule.of (I := IG) (G := G) X))
    (adjointContinuousLinearMap_adjointContinuousLinearMap_inv g _).symm

end IsAdTensorialForm

/-! ### The `ad(P)`-valued form of a tensorial form -/

variable (IB) in
/-- The `ad(P)`-valued form `α` on the base of a `𝔤`-valued form `η` on the total space:
`α_b(u) = [p₀, η_{p₀}(ds u)]`, where `p₀` is the point over `b` with coordinate `1` in the preferred
trivialization at `b` and `s` the preferred local section through it. For a tensorial `η` it does
not depend on these choices: `α_{π x}(dπ v) = [x, η_x(v)]` for every point `x` of the total space
(`TauCeti.PrincipalBundle.adjointBundleForm_apply_mfderiv`). -/
def adjointBundleForm (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) :
    RoughBundleForm IB B (AdjointBundle IG G P) k := fun b ↦
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  (((AdjointModule.of (I := IG) (G := G)).trans
    (AssociatedBundle.mkContinuousLinearEquiv ℝ G ((trivializationAt G P b).symm b 1))) :
      GroupLieAlgebra IG G →L[ℝ] AdjointBundle IG G P b).compContinuousAlternatingMap
    ((η.val (homeomorph G P ⟨b, (trivializationAt G P b).symm b 1⟩)).compContinuousLinearMap
      (mfderiv IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, (trivializationAt G P b).symm y 1⟩) b))

/-- The defining formula of `adjointBundleForm`, through the preferred section at the base point
and the frame `p₀` with coordinate `1` there. -/
private theorem adjointBundleForm_apply (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k)
    (b : B) (u : Fin k → TangentSpace IB b) :
    letI := fun b ↦ nonempty_fiber_of_nonempty G P b
    adjointBundleForm IB η b u = AssociatedBundle.mk G ((trivializationAt G P b).symm b 1)
      (AdjointModule.of (I := IG) (G := G)
        (η.val (homeomorph G P ⟨b, (trivializationAt G P b).symm b 1⟩) (fun i ↦ mfderiv IB
          (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, (trivializationAt G P b).symm y 1⟩) b
            (u i)))) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  -- Unfold the composite of continuous linear maps, without unfolding the frame map `[p₀, ·]`.
  have h : adjointBundleForm IB η b u = AssociatedBundle.mkContinuousLinearEquiv ℝ G
      ((trivializationAt G P b).symm b 1) (AdjointModule.of (I := IG) (G := G)
        (η.val (homeomorph G P ⟨b, (trivializationAt G P b).symm b 1⟩) (fun i ↦ mfderiv IB
          (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, (trivializationAt G P b).symm y 1⟩) b (u i)))) :=
    (rfl)
  rw [h, AssociatedBundle.mkContinuousLinearEquiv_apply]

/-- **The `ad(P)`-valued form of a tensorial form.** For a tensorial form `η` of type `Ad`, a point
`p` of the fibre over `b` and tangent vectors `v` of the total space at `p`,
`α_b(dπ v) = [p, η_p(v)]`, where `α` is `adjointBundleForm IB η`. -/
theorem adjointBundleForm_apply_mfderiv {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}
    (hη : IsAdTensorialForm η) {b : B} (p : P b)
    (v : Fin k → TangentSpace (IB.prod IG) (homeomorph G P ⟨b, p⟩)) :
    adjointBundleForm IB η b
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) =
      AssociatedBundle.mk G p (AdjointModule.of (I := IG) (G := G) (η.val _ v)) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  refine (adjointBundleForm_apply η b _).trans (hη.mk_apply_eq_mk_apply _ p _ v fun i ↦ ?_)
  have h := mfderiv_proj_mfderiv_preferredSection (IB := IB) (IG := IG)
    (mem_baseSet_trivializationAt G P b) (mfderiv (IB.prod IG) IB (proj G P) _ (v i))
  rw [preferredSection_def] at h
  exact h

/-- **`adjointBundleForm` in a preferred chart.** Over the base set of the preferred trivialization
of `P` at `b₀`, the `ad(P)`-valued form of a tensorial form `η` is read along the preferred section
`s₀` at `b₀`: `α_y(u) = [s₀ y, η_{s₀ y}(ds₀ u)]`. -/
theorem adjointBundleForm_apply_of_mem_baseSet
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η)
    [∀ b, Nonempty (P b)] {b₀ y : B} (hy : y ∈ (trivializationAt G P b₀).baseSet)
    (u : Fin k → TangentSpace IB y) :
    adjointBundleForm IB η y u = AssociatedBundle.mk G ((trivializationAt G P b₀).symm y 1)
      (AdjointModule.of (I := IG) (G := G)
        (η.val (homeomorph G P ⟨y, (trivializationAt G P b₀).symm y 1⟩) (fun i ↦ mfderiv IB
          (IB.prod IG) (fun z ↦ homeomorph G P ⟨z, (trivializationAt G P b₀).symm z 1⟩) y
            (u i)))) := by
  have hlift : (fun i ↦ mfderiv (IB.prod IG) IB (proj G P)
      (homeomorph G P ⟨y, (trivializationAt G P b₀).symm y 1⟩) (mfderiv IB (IB.prod IG)
        (fun z ↦ homeomorph G P ⟨z, (trivializationAt G P b₀).symm z 1⟩) y (u i))) = u := by
    funext i
    have h := mfderiv_proj_mfderiv_preferredSection (IB := IB) (IG := IG) hy (u i)
    rwa [preferredSection_def] at h
  exact (congrArg (adjointBundleForm IB η y) hlift).symm.trans
    (adjointBundleForm_apply_mfderiv hη _ _)

/-! ### The tensorial form of an `ad(P)`-valued form -/

variable (IB) in
/-- The `𝔤`-valued form on the total space of an `ad(P)`-valued form `α` on the base:
`η_x(v) = X`, where `[x, X] = α(dπ v)`. For a smooth `α` it is a smooth tensorial form of type
`Ad` (`TauCeti.PrincipalBundle.isAdTensorialForm_ofAdjointBundleForm`). -/
def ofAdjointBundleForm (α : RoughBundleForm IB B (AdjointBundle IG G P) k) :
    RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k := fun x ↦
  ((((AdjointModule.of (I := IG) (G := G)).trans (AssociatedBundle.mkContinuousLinearEquiv ℝ G
      ((homeomorph G P).symm x).snd)).symm : AdjointBundle IG G P (proj G P x) →L[ℝ]
        GroupLieAlgebra IG G)).compContinuousAlternatingMap
    ((α (proj G P x)).compContinuousLinearMap (mfderiv (IB.prod IG) IB (proj G P) x))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **The tensorial form of an `ad(P)`-valued form.** For a point `x` of the total space and
tangent vectors `v` at `x`, `[x, η_x(v)] = α(dπ v)`, where `η` is `ofAdjointBundleForm IB α`. -/
theorem mk_ofAdjointBundleForm_apply (α : RoughBundleForm IB B (AdjointBundle IG G P) k)
    (x : ManifoldTotalSpace G P) (v : Fin k → TangentSpace (IB.prod IG) x) :
    AssociatedBundle.mk G ((homeomorph G P).symm x).snd (AdjointModule.of (I := IG) (G := G)
        (ofAdjointBundleForm IB α x v)) =
      α (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) := by
  have h := ((AdjointModule.of (I := IG) (G := G)).trans
    (AssociatedBundle.mkContinuousLinearEquiv ℝ G ((homeomorph G P).symm x).snd)).apply_symm_apply
      (α (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)))
  rw [ContinuousLinearEquiv.trans_apply, AssociatedBundle.mkContinuousLinearEquiv_apply] at h
  exact h

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- `TauCeti.PrincipalBundle.mk_ofAdjointBundleForm_apply` at the point of the total space given by
a point `p` of the fibre over `b`. -/
theorem mk_ofAdjointBundleForm_apply_homeomorph
    (α : RoughBundleForm IB B (AdjointBundle IG G P) k) {b : B} (p : P b)
    (v : Fin k → TangentSpace (IB.prod IG) (homeomorph G P ⟨b, p⟩)) :
    AssociatedBundle.mk G p (AdjointModule.of (I := IG) (G := G)
        (ofAdjointBundleForm IB α (homeomorph G P ⟨b, p⟩) v)) =
      α b (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) := by
  have h := mk_ofAdjointBundleForm_apply α (homeomorph G P ⟨b, p⟩) v
  simp only [ManifoldTotalSpace.proj] at h
  rw [Homeomorph.symm_apply_apply] at h
  exact h

variable [FiniteDimensional ℝ EG]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- **`ofAdjointBundleForm` in a preferred chart.** Over the base set of the preferred
trivialization of `P` at `b₀`, the form on the total space of an `ad(P)`-valued form `α` is
`η_x(v) = Ad(g⁻¹) Y`, where `g` is the fibre coordinate of `x` and `Y` the coordinate of `α(dπ v)`
in the charts at `b₀`. -/
theorem ofAdjointBundleForm_apply_of_mem_baseSet
    (α : RoughBundleForm IB B (AdjointBundle IG G P) k) {b₀ : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P b₀).baseSet)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    ofAdjointBundleForm IB α x v =
      adjointContinuousLinearMap (I := IG) (ManifoldTotalSpace.fiberCoord G P b₀ x)⁻¹
        ((AdjointModule.of (I := IG) (G := G)).symm
          (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b₀
            ⟨proj G P x, α (proj G P x)
              (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i))⟩).2) := by
  have h : ofAdjointBundleForm IB α x v = (AdjointModule.of (I := IG) (G := G)).symm
      ((AssociatedBundle.mkContinuousLinearEquiv ℝ G ((homeomorph G P).symm x).snd).symm
        (α (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)))) :=
    rfl
  have hg : ManifoldTotalSpace.fiberCoord G P b₀ x =
      (trivializationAt G P b₀ ((homeomorph G P).symm x)).2 := by
    rw [← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply]
  rw [h, AssociatedBundle.mkContinuousLinearEquiv_symm_apply_eq_inv_smul hx,
    AdjointModule.of_symm_smul, hg]

/-! ### Smoothness and the equivalence -/

/-- The chart of a trivial bundle reads every fibre identically. -/
private theorem continuousLinearMapAt_trivializationAt_trivial_apply {M F : Type*}
    [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] (x₀ x : M) (z : F) :
    (trivializationAt F (Trivial M F) x₀).continuousLinearMapAt ℝ x z = z :=
  -- `trivializationAt` of the trivial bundle is `Bundle.Trivial.trivialization` by definition.
  ContinuousLinearMap.ext_iff.mp (Trivial.continuousLinearMapAt_trivialization ℝ M F x) z

/-- **The `ad(P)`-valued form of a tensorial form is smooth.** -/
theorem isSmoothBundleForm_adjointBundleForm
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k} (hη : IsAdTensorialForm η) :
    IsSmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) ∞
      (adjointBundleForm IB η) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := AssociatedBundle.contMDiffVectorBundle (𝕜 := ℝ) (n := ∞) (G := G)
    (F := AdjointModule IG G) (P := P) (IB := IB) IG
  rw [isSmoothBundleForm_def]
  intro b₀
  rw [contMDiffAt_continuousAlternatingMap_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  -- In the chart at `b₀`, `α` is the pullback of `η` along the preferred section `s₀` at `b₀`.
  set s₀ : B → ManifoldTotalSpace G P :=
    fun y ↦ homeomorph G P ⟨y, (trivializationAt G P b₀).symm y 1⟩
  have hs : ContMDiffAt IB (IB.prod IG) ∞ s₀ b₀ := by
    simpa only [preferredSection_def] using
      contMDiffAt_preferredSection (G := G) (P := P) (IB := IB) (IG := IG) (n := ∞) b₀
  have hμ := (((isSmoothBundleForm_def ∞ η.val).mp (mem_smoothBundleForms.mp η.property))
    (s₀ b₀)).mpullback_form hs (by simp)
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hμ
  refine (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ EB EG (AdjointModule IG G)
    (Fin k)) (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap).contMDiff.contMDiffAt.comp
      b₀ hμ.2).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt G P b₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P b₀)] with y hy
  ext u
  have hyV : y ∈ (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b₀).baseSet := by
    rwa [AssociatedBundle.baseSet_trivializationAt]
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
  rw [adjointBundleForm_apply_of_mem_baseSet hη hy,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (e := trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b₀) hyV,
    AssociatedBundle.trivializationAt_mk_snd hy, (trivializationAt G P b₀).apply_mk_symm hy,
    one_smul]
  -- The right side is `of ((s₀^* η)_y u)`, read in the trivial chart of the trivial bundle.
  exact congrArg (AdjointModule.of (I := IG) (G := G)) ((mpullback_apply s₀ η.val y _).symm.trans
    (continuousLinearMapAt_trivializationAt_trivial_apply (F := EG) b₀ y _).symm)

/-- **The form on the total space of a smooth `ad(P)`-valued form is smooth.** -/
theorem isSmoothBundleForm_ofAdjointBundleForm
    {α : RoughBundleForm IB B (AdjointBundle IG G P) k}
    (hα : IsSmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) ∞ α) :
    IsSmoothBundleForm (IB.prod IG) EG (Trivial (ManifoldTotalSpace G P) EG) ∞
      (ofAdjointBundleForm IB α) := by
  have := AssociatedBundle.contMDiffVectorBundle (𝕜 := ℝ) (n := ∞) (G := G)
    (F := AdjointModule IG G) (P := P) (IB := IB) IG
  rw [isSmoothBundleForm_def] at hα ⊢
  intro x₀
  set b₀ := proj G P x₀
  set e := trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b₀
  -- The coordinate form `β` of `α` in the chart at `b₀`, a form with fixed coefficients.
  set β : RoughForm IB B (AdjointModule IG G) k :=
    fun b ↦ (e.continuousLinearMapAt ℝ b).compContinuousAlternatingMap (α b)
  have hβ : ContMDiffAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin k]→L[ℝ] AdjointModule IG G)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin k]→L[ℝ] AdjointModule IG G) b (β b)) b₀ := by
    have h := hα b₀
    rw [contMDiffAt_continuousAlternatingMap_bundle] at h ⊢
    refine ⟨contMDiffAt_id, h.2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)⟩
    ext u
    exact continuousLinearMapAt_trivializationAt_trivial_apply (F := AdjointModule IG G) b₀ y _
  have hψ := hβ.mpullback_form (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x₀) (by simp)
  rw [contMDiffAt_continuousAlternatingMap_bundle] at hψ ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  -- Near `x₀`, `η` is `π^* β` followed by `Ad(g⁻¹)`, where `g` is the fibre coordinate at `b₀`.
  have hx₀ : ((homeomorph G P).symm x₀).proj ∈ (trivializationAt G P b₀).baseSet :=
    mem_baseSet_trivializationAt G P b₀
  have hL : ContMDiffAt (IB.prod IG) 𝓘(ℝ, AdjointModule IG G →L[ℝ] EG) ∞
      (fun x ↦ (show EG →L[ℝ] EG from
        adjointContinuousLinearMap (I := IG) (ManifoldTotalSpace.fiberCoord G P b₀ x)⁻¹).comp
          (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap) x₀ :=
    ((contMDiff_adjointContinuousLinearMap.contMDiffAt.comp x₀
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hx₀).inv).clm_comp contMDiffAt_const)
  refine (hL.compContinuousAlternatingMapCLM.clm_apply hψ.2).congr_of_eventuallyEq ?_
  filter_upwards [ManifoldTotalSpace.eventually_mem_baseSet_trivializationAt hx₀] with x hx
  ext v
  have hxe : proj G P x ∈ e.baseSet := by rwa [AssociatedBundle.baseSet_trivializationAt]
  -- Both sides are read in trivial charts of trivial bundles.
  refine (continuousLinearMapAt_trivializationAt_trivial_apply (F := EG) x₀ x _).trans
    ((ofAdjointBundleForm_apply_of_mem_baseSet α hx _).trans ?_)
  rw [ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply]
  exact congrArg (fun z ↦ adjointContinuousLinearMap (I := IG)
    (ManifoldTotalSpace.fiberCoord G P b₀ x)⁻¹ ((AdjointModule.of (I := IG) (G := G)).symm z))
      ((Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) (e := e) hxe _).symm.trans
        ((continuousLinearMapAt_trivializationAt_trivial_apply (F := AdjointModule IG G) x₀ x
          _).trans
          (mpullback_apply _ β x _)).symm)

/-- **Smooth `ad(P)`-valued forms give tensorial forms.** The `𝔤`-valued form on the total space
of a smooth `ad(P)`-valued form is tensorial of type `Ad`. -/
theorem isAdTensorialForm_ofAdjointBundleForm
    (α : SmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) k) :
    IsAdTensorialForm (⟨ofAdjointBundleForm IB α.val, mem_smoothBundleForms.mpr
      (isSmoothBundleForm_ofAdjointBundleForm (mem_smoothBundleForms.mp α.property))⟩ :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) where
  apply_update_rightFundamentalVectorField x v i ξ := by
    -- The derivative of the projection kills the fundamental vector `ξ♯`.
    have hv : (fun j ↦ mfderiv (IB.prod IG) IB (proj G P) x
        (update v i (rightFundamentalVectorField (IB.prod IG) ξ x) j)) =
          update (fun j ↦ mfderiv (IB.prod IG) IB (proj G P) x (v j)) i 0 := by
      ext j : 1
      rw [apply_update (fun _ ↦ mfderiv (IB.prod IG) IB (proj G P) x),
        mfderiv_proj_rightFundamentalVectorField]
    have h := mk_ofAdjointBundleForm_apply α.val x
      (update v i (rightFundamentalVectorField (IB.prod IG) ξ x))
    rw [hv, ContinuousAlternatingMap.map_update_zero,
      ← AssociatedBundle.mkContinuousLinearEquiv_apply (𝕜 := ℝ)] at h
    exact (AdjointModule.of (I := IG) (G := G)).map_eq_zero_iff.mp
      ((AssociatedBundle.mkContinuousLinearEquiv ℝ G _).map_eq_zero_iff.mp h)
  apply_mfderiv_op_smul g x v := by
    obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph G P).surjective x
    -- Compare both sides in the frames `p · g` and `p` over `b`.
    suffices key : ∀ (z : ManifoldTotalSpace G P) (_ : homeomorph G P ⟨b, op g • p⟩ = z)
        (w : Fin k → TangentSpace (IB.prod IG) z),
        (∀ i, mfderiv (IB.prod IG) IB (proj G P) z (w i) =
          mfderiv (IB.prod IG) IB (proj G P) (homeomorph G P ⟨b, p⟩) (v i)) →
        ofAdjointBundleForm IB α.val z w = adjointContinuousLinearMap (I := IG) g⁻¹
          (ofAdjointBundleForm IB α.val (homeomorph G P ⟨b, p⟩) v) from
      key _ (ManifoldTotalSpace.smul_homeomorph (op g) (⟨b, p⟩ : TotalSpace G P)).symm _
        fun i ↦ mfderiv_proj_mfderiv_op_smul g _ (v i)
    rintro z rfl w hw
    have h := (mk_ofAdjointBundleForm_apply_homeomorph α.val (op g • p) w).trans
      ((congrArg (α.val b) (funext hw)).trans
        (mk_ofAdjointBundleForm_apply_homeomorph α.val p v).symm)
    rw [AssociatedBundle.mk_smul] at h
    -- `[p, g • X] = [p, Y]` gives `Ad_g X = Y`.
    have h' := (AdjointModule.of (I := IG) (G := G)).injective
      ((AdjointModule.smul_of g _).symm.trans ((AssociatedBundle.mk_bijective p).1 h))
    exact (adjointContinuousLinearMap_inv_adjointContinuousLinearMap g _).symm.trans
      (congrArg _ h')

variable (G P IB IG k) in
/-- **Tensorial forms are the forms with values in the adjoint bundle.** The tensorial `k`-forms of
type `Ad` on the total space of `P` are linearly equivalent to the smooth `k`-forms on the base with
values in `ad(P) = P ×_G 𝔤`, by `η ↦ α` with `α_{π x}(dπ v) = [x, η_x(v)]`
(`TauCeti.PrincipalBundle.adjointBundleForm_apply_mfderiv`). The inverse sends `α` to
`η_x(v) = X` where `[x, X] = α(dπ v)` (`TauCeti.PrincipalBundle.mk_ofAdjointBundleForm_apply`). -/
def adTensorialFormsEquivAdjointBundleForms :
    adTensorialForms G P IB IG k ≃ₗ[ℝ]
      SmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) k where
  toFun η := ⟨adjointBundleForm IB (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k),
    mem_smoothBundleForms.mpr
      (isSmoothBundleForm_adjointBundleForm (mem_adTensorialForms.1 η.property))⟩
  map_add' η η' := by
    refine Subtype.ext (funext fun b ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    simp only [adjointBundleForm_apply, Submodule.coe_add, Pi.add_apply, add_apply]
    exact (congrArg _ (map_add _ _ _)).trans (AssociatedBundle.mk_add _ _ _)
  map_smul' c η := by
    refine Subtype.ext (funext fun b ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    simp only [adjointBundleForm_apply, Submodule.coe_smul, Pi.smul_apply, smul_apply,
      RingHom.id_apply]
    exact (congrArg _ (map_smul _ _ _)).trans (AssociatedBundle.mk_smul_scalar _ _ _)
  invFun α := ⟨⟨ofAdjointBundleForm IB α.val, mem_smoothBundleForms.mpr
      (isSmoothBundleForm_ofAdjointBundleForm (mem_smoothBundleForms.mp α.property))⟩,
    mem_adTensorialForms.2 (isAdTensorialForm_ofAdjointBundleForm α)⟩
  left_inv η := by
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_))
    obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph G P).surjective x
    -- Both sides have the class `α_b(dπ v)` in the frame `p`.
    have h := (mk_ofAdjointBundleForm_apply_homeomorph _ p v).trans
      (adjointBundleForm_apply_mfderiv (mem_adTensorialForms.1 η.property) p v)
    exact (AdjointModule.of (I := IG) (G := G)).injective ((AssociatedBundle.mk_bijective p).1 h)
  right_inv α := by
    refine Subtype.ext (funext fun b ↦ ContinuousAlternatingMap.ext fun u ↦ ?_)
    have := fun b ↦ nonempty_fiber_of_nonempty G P b
    refine (adjointBundleForm_apply _ b u).trans
      ((mk_ofAdjointBundleForm_apply_homeomorph α.val _ _).trans
        (congrArg (α.val b) (funext fun i ↦ ?_)))
    -- The preferred section at `b` is a section of the projection.
    have h := mfderiv_proj_mfderiv_preferredSection (IB := IB) (IG := IG)
      (mem_baseSet_trivializationAt G P b) (u i)
    rw [preferredSection_def] at h
    exact h

/-- The equivalence sends a tensorial form `η` to `adjointBundleForm IB η`. -/
@[simp]
theorem coe_adTensorialFormsEquivAdjointBundleForms (η : adTensorialForms G P IB IG k) :
    ((adTensorialFormsEquivAdjointBundleForms G P IB IG k η :
        SmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) k) :
      RoughBundleForm IB B (AdjointBundle IG G P) k) =
      adjointBundleForm IB (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) :=
  (rfl)

/-- The inverse equivalence sends an `ad(P)`-valued form `α` to `ofAdjointBundleForm IB α`. -/
@[simp]
theorem coe_adTensorialFormsEquivAdjointBundleForms_symm
    (α : SmoothBundleForm IB (AdjointModule IG G) (AdjointBundle IG G P) k) :
    ((((adTensorialFormsEquivAdjointBundleForms G P IB IG k).symm α :
        adTensorialForms G P IB IG k) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) :
      RoughForm (IB.prod IG) (ManifoldTotalSpace G P) EG k) =
      ofAdjointBundleForm IB (α : RoughBundleForm IB B (AdjointBundle IG G P) k) :=
  (rfl)

end TauCeti.PrincipalBundle
