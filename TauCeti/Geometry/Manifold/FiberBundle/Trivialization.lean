/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.VectorField.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Smooth trivializations and lifts of vector fields

Let `proj : Z → B` be a fibre bundle with fibre `N`, and let `e` be a trivialization of it which is
smooth on its source with smooth inverse on its target, the product `B × N` being charted by the
product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`, a local instance). On the source
of `e`, the projection is `Prod.fst ∘ e`, so its derivative is the first component of the derivative
of `e`; since `de` is invertible, the projection is a submersion there.

A vector field `X` on `B` therefore lifts along `e`: the field `(X, 0)` of `B × N` pulls back to the
field `de⁻¹ (X, 0)` on the source of `e`, which projects to `X`. Given trivializations around every
point of the base, these local lifts glue by a smooth partition of unity on `Z` to a global smooth
lift of a smooth field `X`. At each point the condition `dπ v = X (π z)` on a tangent vector `v` is
affine, and so is the further condition that `v` be the pullback of `(X, 0)` by `e_a` over a closed
set `K_a`, the `K_a` being pairwise disjoint (`exists_contMDiffSection_forall_mem_convex_of_local`).
This is the relative patching of the product connections of local trivializations.

## Main results

* `Bundle.Trivialization.isInvertible_mfderiv_of_contMDiffOn`: the derivative of a smooth
  trivialization with smooth inverse is invertible on its source.
* `Bundle.Trivialization.mfderiv_proj_of_contMDiffOn`: on the source of a smooth trivialization,
  the derivative of the projection is the first component of the derivative of the trivialization.
* `Bundle.Trivialization.isRegularPoint_proj_of_contMDiffOn`: the projection is a submersion on the
  source of a smooth trivialization with smooth inverse.
* `Bundle.Trivialization.mfderiv_proj_mpullback_prodVectorField`: the pullback of `(X, 0)` along
  such a trivialization lifts `X`.
* `TauCeti.exists_contMDiff_lift_eq_mpullback_prodVectorField`: a smooth vector field on the base
  of a bundle with smooth local trivializations lifts to a smooth vector field on the total space,
  equal to the pullback of `(X, 0)` by given trivializations over given disjoint closed sets.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

attribute [local instance low] TauCeti.chartedSpaceProd

attribute [local instance] TauCeti.isManifold_chartedSpaceProd

open TauCeti

/-! ### Smooth trivializations -/

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {B N Z : Type*} [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace N]
  [ChartedSpace E' N] [TopologicalSpace Z] [ChartedSpace F Z] {n : WithTop ℕ∞}
  {proj : Z → B} {e : Trivialization N proj} {X : (b : B) → TangentSpace 𝓘(𝕜, E) b}
  (he : ContMDiffOn 𝓘(𝕜, F) 𝓘(𝕜, E × E') n e e.source)
  (he' : ContMDiffOn 𝓘(𝕜, E × E') 𝓘(𝕜, F) n e.toOpenPartialHomeomorph.symm e.target)

include he he' in
/-- The derivative of a trivialization which is `C^n`, `n ≠ 0`, with `C^n` inverse is invertible on
its source. -/
theorem isInvertible_mfderiv_of_contMDiffOn (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E × E') e z).IsInvertible :=
  (e.toOpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn he he' hz).isInvertible_mfderiv hn

include he in
/-- The projection is differentiable on the source of a trivialization which is `C^n`, `n ≠ 0`. -/
theorem mdifferentiableAt_proj_of_contMDiffOn (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) proj z := by
  have hfst : MDifferentiableAt 𝓘(𝕜, E × E') 𝓘(𝕜, E) Prod.fst (e z) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  exact (hfst.comp z ((he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt
    hn)).congr_of_eventuallyEq
    (eventually_of_mem (e.open_source.mem_nhds hz) fun y hy ↦ (e.coe_fst hy).symm)

include he in
/-- On the source of a trivialization `e` which is `C^n`, `n ≠ 0`, the differential of the
projection is the first component of the differential of `e`. -/
theorem mfderiv_proj_of_contMDiffOn (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) proj z =
      (ContinuousLinearMap.fst 𝕜 E E').comp (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E × E') e z) := by
  have heq : proj =ᶠ[𝓝 z] Prod.fst ∘ e :=
    eventually_of_mem (e.open_source.mem_nhds hz) fun y hy ↦ (e.coe_fst hy).symm
  have hed : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E × E') e z :=
    (he.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt hn
  have hfst : mfderiv 𝓘(𝕜, E × E') 𝓘(𝕜, E) Prod.fst (e z) = ContinuousLinearMap.fst 𝕜 E E' := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hfstd : MDifferentiableAt 𝓘(𝕜, E × E') 𝓘(𝕜, E) Prod.fst (e z) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  rw [heq.mfderiv_eq, mfderiv_comp z hfstd hed, hfst]
  -- `tangentSpaceCast` between the tangent spaces at `proj z` and `(e z).1` is the identity.
  rfl

include he he' in
/-- On the source of a trivialization which is `C^n`, `n ≠ 0`, with `C^n` inverse, the projection
is a submersion: `dproj` is onto, since `de` is. -/
theorem isRegularPoint_proj_of_contMDiffOn (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    IsRegularPoint 𝓘(𝕜, F) 𝓘(𝕜, E) proj z := isRegularPoint_iff.2 fun v ↦ by
  obtain ⟨u, hu⟩ := (isInvertible_mfderiv_of_contMDiffOn he he' hn hz).surjective
    ((v, 0) : E × E')
  exact ⟨u, (DFunLike.congr_fun (mfderiv_proj_of_contMDiffOn he hn hz) u).trans
    (congrArg Prod.fst hu)⟩

/-! ### The pullback of `(X, 0)` by a trivialization -/

include he he' in
/-- The derivative of a trivialization `e` which is `C^n`, `n ≠ 0`, with `C^n` inverse sends the
pullback of `(X, 0)` by `e` to `(X, 0)`. -/
theorem mfderiv_mpullback_prodVectorField (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E × E') e z (VectorField.mpullback 𝓘(𝕜, F) 𝓘(𝕜, E × E') e
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(𝕜, E') y)) z) =
      (X (proj z), 0) := by
  refine ((isInvertible_mfderiv_of_contMDiffOn he he' hn hz).self_apply_inverse _).trans ?_
  exact Prod.ext ((Manifold.prodVectorField_fst X _ (e z)).trans (by rw [e.coe_fst hz]))
    (Manifold.prodVectorField_snd X _ (e z))

include he he' in
/-- **The local lift of a vector field.** Over the source of a trivialization `e` which is `C^n`,
`n ≠ 0`, with `C^n` inverse, the pullback of `(X, 0)` by `e` lifts `X`. -/
theorem mfderiv_proj_mpullback_prodVectorField (hn : n ≠ 0) {z : Z} (hz : z ∈ e.source) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) proj z (VectorField.mpullback 𝓘(𝕜, F) 𝓘(𝕜, E × E') e
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(𝕜, E') y)) z) = X (proj z) := by
  have h := DFunLike.congr_fun (mfderiv_proj_of_contMDiffOn he hn hz)
    (VectorField.mpullback 𝓘(𝕜, F) 𝓘(𝕜, E × E') e
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(𝕜, E') y)) z)
  -- `(fst ∘ de) v` is `(de v).1` by `ContinuousLinearMap.comp_apply` and `coe_fst'`; `rw` cannot
  -- see it, because `v` lives in a tangent space of `Z` rather than in the model space `F`.
  exact h.trans (congrArg Prod.fst (mfderiv_mpullback_prodVectorField he he' hn hz))

include he he' in
/-- At a point `p w` of the source of `e`, with `p` the inverse of `e`, the pullback of `(X, 0)` is
the image of `(X w.1, 0)` under the derivative of `p`. -/
theorem mpullback_prodVectorField_symm_apply (hn : n ≠ 0) {w : B × N} (hw : w ∈ e.target) :
    VectorField.mpullback 𝓘(𝕜, F) 𝓘(𝕜, E × E') e
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(𝕜, E') y))
      (e.toOpenPartialHomeomorph.symm w) =
      mfderiv 𝓘(𝕜, E × E') 𝓘(𝕜, F) e.toOpenPartialHomeomorph.symm w ((X w.1, 0) : E × E') := by
  set p := e.toOpenPartialHomeomorph.symm
  have hws : p w ∈ e.source := e.map_target hw
  -- `de` sends both sides to `(X w.1, 0)`, and is injective.
  refine (isInvertible_mfderiv_of_contMDiffOn he he' hn hws).injective ?_
  have h₁ := mfderiv_mpullback_prodVectorField (X := X) he he' hn hws
  rw [e.proj_symm_apply hw] at h₁
  exact h₁.trans (e.toOpenPartialHomeomorph.mfderiv_apply_mfderiv_symm_apply hw
    ((he.contMDiffAt (e.open_source.mem_nhds hws)).mdifferentiableAt hn)
    ((he'.contMDiffAt (e.open_target.mem_nhds hw)).mdifferentiableAt hn) _).symm

end Bundle.Trivialization

/-! ### Smoothness of the pullback of `(X, 0)` -/

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B N Z : Type*} [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace N]
  [ChartedSpace E' N] [TopologicalSpace Z] [ChartedSpace F Z]
  {proj : Z → B} {X : (b : B) → TangentSpace 𝓘(ℝ, E) b}

namespace Bundle.Trivialization

variable {e : Trivialization N proj}
  (he : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E × E') ∞ e e.source)
  (he' : ContMDiffOn 𝓘(ℝ, E × E') 𝓘(ℝ, F) ∞ e.toOpenPartialHomeomorph.symm e.target)

variable [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, E') ∞ N] [IsManifold 𝓘(ℝ, F) ∞ Z]

include he he' in
/-- The pullback of `(X, 0)` by a smooth trivialization with smooth inverse is smooth on its source
when `X` is smooth. -/
theorem contMDiffOn_mpullback_prodVectorField [CompleteSpace F]
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun b ↦ (⟨b, X b⟩ : TangentBundle 𝓘(ℝ, E) B))) :
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun z ↦ (⟨z, VectorField.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E × E') e
        (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y)) z⟩ :
          TangentBundle 𝓘(ℝ, F) Z)) e.source := fun z hz ↦
  (ContMDiffAt.mpullback_vectorField_preimage
    (Manifold.contMDiff_prodVectorField_chartedSpaceProd hX
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E'))) (e z))
    (he.contMDiffAt (e.open_source.mem_nhds hz))
    (isInvertible_mfderiv_of_contMDiffOn he he' (by simp) hz) (by simp)).contMDiffWithinAt

end Bundle.Trivialization

/-! ### Gluing the local lifts -/

namespace TauCeti

variable [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, E') ∞ N] [IsManifold 𝓘(ℝ, F) ∞ Z]

/-- **Lifting a vector field to a fibre bundle.** Let `proj : Z → B` be a fibre bundle with a
trivialization `e b` around each point `b` of the base, smooth with smooth inverse, and let `X` be
a smooth vector field on `B`. Given closed sets `K a`, `a ∈ S` with `S` finite, pairwise disjoint
and each inside the base set of `e a`, there is a smooth lift `Y` of `X`,
`dproj (Y z) = X (proj z)`, which is the pullback of `(X, 0)` by `e a` over `K a`. -/
theorem exists_contMDiff_lift_eq_mpullback_prodVectorField [FiniteDimensional ℝ F]
    [T2Space Z] [SigmaCompactSpace Z]
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun b ↦ (⟨b, X b⟩ : TangentBundle 𝓘(ℝ, E) B)))
    (e : B → Bundle.Trivialization N proj) (hmem : ∀ b, b ∈ (e b).baseSet)
    (he : ∀ b, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E × E') ∞ (e b) (e b).source)
    (he' : ∀ b, ContMDiffOn 𝓘(ℝ, E × E') 𝓘(ℝ, F) ∞ (e b).toOpenPartialHomeomorph.symm
      (e b).target)
    {S : Set B} (hS : S.Finite) {K : B → Set B} (hKc : ∀ a, IsClosed (K a))
    (hKe : ∀ a, K a ⊆ (e a).baseSet) (hKd : S.PairwiseDisjoint K) :
    ∃ Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun z ↦ (⟨z, Y z⟩ : TangentBundle 𝓘(ℝ, F) Z)) ∧
      (∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) proj z (Y z) = X (proj z)) ∧
      ∀ a ∈ S, ∀ z, proj z ∈ K a → Y z = VectorField.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E × E') (e a)
        (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y)) z := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- The local lift along `e b`.
  let L : B → (z : Z) → TangentSpace 𝓘(ℝ, F) z := fun b ↦
    VectorField.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E × E') (e b)
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y))
  have hsrc : ∀ z, z ∈ (e (proj z)).source := fun z ↦ (e (proj z)).mem_source.2 (hmem _)
  have hπc : Continuous proj :=
    continuous_iff_continuousAt.2 fun z ↦ (e (proj z)).continuousAt_proj (hsrc z)
  -- At each point the conditions on `Y z` are affine, hence convex.
  let t : (z : Z) → Set (TangentSpace 𝓘(ℝ, F) z) := fun z ↦
    {v | mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) proj z v = X (proj z) ∧ ∀ a ∈ S, proj z ∈ K a → v = L a z}
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc
    refine ⟨?_, fun a ha hz ↦ ?_⟩
    · rw [map_add, map_smul, map_smul, hv₁.1, hv₂.1, ← add_smul, hc, one_smul]
    · rw [hv₁.2 a ha hz, hv₂.2 a ha hz, ← add_smul, hc, one_smul]
  -- Near `z₀`, take the pullback of `(X, 0)` by `e a` if `proj z₀ ∈ K a`, and by `e (proj z₀)`
  -- otherwise, on a neighbourhood meeting no other `K a'`.
  have Hloc (z₀ : Z) : ∃ V ∈ 𝓝 z₀, ∃ s : (z : Z) → TangentSpace 𝓘(ℝ, F) z,
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞ (fun z ↦ (⟨z, s z⟩ : TangentBundle 𝓘(ℝ, F) Z)) V ∧
      ∀ z ∈ V, s z ∈ t z := by
    obtain ⟨b, hb⟩ : ∃ b, z₀ ∈ (e b).source ∧ ∀ a ∈ S, proj z₀ ∈ K a → a = b := by
      by_cases h : ∃ a ∈ S, proj z₀ ∈ K a
      · obtain ⟨a, ha, hz₀⟩ := h
        exact ⟨a, (e a).mem_source.2 (hKe a hz₀), fun a' ha' hz' ↦ hKd.elim ha' ha
          (Set.not_disjoint_iff.2 ⟨proj z₀, hz', hz₀⟩)⟩
      · exact ⟨proj z₀, hsrc z₀, fun a ha hz ↦ absurd ⟨a, ha, hz⟩ h⟩
    have hKc' : IsClosed (⋃ a ∈ {a ∈ S | a ≠ b}, K a) :=
      (hS.subset (sep_subset _ _)).isClosed_biUnion fun a _ ↦ hKc a
    refine ⟨(e b).source ∩ proj ⁻¹' (⋃ a ∈ {a ∈ S | a ≠ b}, K a)ᶜ,
      ((e b).open_source.inter (hKc'.isOpen_compl.preimage hπc)).mem_nhds ⟨hb.1, ?_⟩,
      L b, ((e b).contMDiffOn_mpullback_prodVectorField (he b) (he' b) hX).mono
        inter_subset_left,
      fun z hz ↦ ⟨(e b).mfderiv_proj_mpullback_prodVectorField (he b) (he' b) (by simp) hz.1,
        fun a ha hza ↦ ?_⟩⟩
    · simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      exact fun a ha hz ↦ ha.2 (hb.2 a ha.1 hz)
    · by_contra hab
      exact hz.2 (mem_biUnion ⟨ha, fun h ↦ hab (by rw [h])⟩ hza)
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, F) (n := (⊤ : ℕ∞))
    (fun z : Z ↦ TangentSpace 𝓘(ℝ, F) z) t ht Hloc
  exact ⟨fun z ↦ Y z, Y.contMDiff, fun z ↦ (hY z).1, fun a ha z hz ↦ (hY z).2 a ha hz⟩

end TauCeti
