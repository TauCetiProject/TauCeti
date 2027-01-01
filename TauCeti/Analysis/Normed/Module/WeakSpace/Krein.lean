/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.James
import TauCeti.Topology.Algebra.Module.Separable
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Krein's theorem on closed convex hulls of weakly compact sets

In a real or complex Banach space, the closed convex hull of a weakly compact set is weakly compact
(`IsCompact.toWeakSpace_closure_convexHull`). It is enough that the set be relatively weakly
compact, and this is then also necessary: `TauCeti.isCompact_toWeakSpace_closure_convexHull_iff`.
The convex hull is taken over `ℝ`, also in complex spaces, and by Mazur's theorem its norm closure
is its weak closure.

The proof first treats a norm-separable weakly compact set `K`. A continuous linear functional
attains the maximum of its real part on `K`, and this is also its maximum on the closed convex hull
of `K`, so James's theorem in the separable case (`TauCeti.james_of_isSeparable`) applies. In
general, a sequence in the convex hull of `K` lies in the convex hull of a separable part of `K`,
and the Eberlein–Šmulian theorem reduces relative weak compactness to sequences.

Completeness cannot be omitted: in the space of finitely supported sequences with the `ℓ²` norm, the
set consisting of `0` and the vectors `eₙ / n` is compact, but its closed convex hull is not weakly
compact.

## References

* M. G. Krein, *Sur quelques questions de la géométrie des ensembles convexes situés dans un espace
  linéaire normé et complet*, Doklady Acad. Sci. URSS 14 (1937), 5–7.
* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.8.
-/

public section

open Filter Set Topology TopologicalSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {K : Set E}

namespace TauCeti

/-- Krein's theorem for norm-separable sets, from James's theorem. -/
private theorem isCompact_toWeakSpace_closure_convexHull_of_isSeparable
    (hK : IsCompact (toWeakSpace 𝕜 E '' K)) (hsep : IsSeparable K) :
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hsub : K ⊆ closure (convexHull ℝ K) := (subset_convexHull ℝ K).trans subset_closure
  refine (james_of_isSeparable (hne.mono hsub) isClosed_closure (convex_convexHull ℝ K).closure
    hsep.convexHull.closure).2 fun f ↦ ?_
  obtain ⟨a, ha, hmax⟩ := f.exists_isMaxOn_re_of_isCompact_toWeakSpace hne hK
  refine ⟨a, hsub ha, ?_⟩
  -- The half-space `{y | re (f y) ≤ re (f a)}` is closed and convex, and contains `K`.
  let g : StrongDual ℝ E := RCLike.reCLM.comp (f.restrictScalars ℝ)
  have hKg : K ⊆ {y | g y ≤ g a} := fun y hy ↦ by simpa [g] using isMaxOn_iff.1 hmax y hy
  have hle : closure (convexHull ℝ K) ⊆ {y | g y ≤ g a} :=
    closure_minimal (convexHull_min hKg (convex_halfSpace_le g.toLinearMap.isLinear (g a)))
      (isClosed_le g.continuous continuous_const)
  exact isMaxOn_iff.2 fun y hy ↦ by simpa [g] using hle hy

end TauCeti

/-- **Krein's theorem.** In a real or complex Banach space, the closed convex hull of a weakly
compact set is weakly compact. -/
theorem IsCompact.toWeakSpace_closure_convexHull (hK : IsCompact (toWeakSpace 𝕜 E '' K)) :
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ K)) := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  rw [(convex_convexHull ℝ K).toWeakSpace_closure 𝕜, TauCeti.isCompact_closure_toWeakSpace_iff]
  intro u hu
  -- The terms of `u` are convex combinations of points of a countable subset `A` of `K`.
  have hfin (n : ℕ) : ∃ t : Finset E, (t : Set E) ⊆ K ∧ u n ∈ convexHull ℝ (t : Set E) := by
    have := hu n
    rw [convexHull_eq_union_convexHull_finite_subsets] at this
    simpa only [mem_iUnion, exists_prop] using this
  choose t htK ht using hfin
  have hA : IsSeparable (closure (Submodule.span ℝ (⋃ n, (t n : Set E)) : Set E)) :=
    (countable_iUnion fun n ↦ (t n).countable_toSet).isSeparable.span.closure
  -- The part of `K` in the closed span of `A` is weakly compact and separable.
  set L := K ∩ closure (Submodule.span ℝ (⋃ n, (t n : Set E)) : Set E)
  have hL : IsCompact (toWeakSpace 𝕜 E '' L) := by
    rw [image_inter (toWeakSpace 𝕜 E).injective]
    exact hK.inter_right
      ((Submodule.convex _).closure.isClosed_toWeakSpace_image 𝕜 isClosed_closure)
  have hLc := TauCeti.isCompact_toWeakSpace_closure_convexHull_of_isSeparable hL
    (hA.mono inter_subset_right)
  rw [(convex_convexHull ℝ L).toWeakSpace_closure 𝕜, TauCeti.isCompact_closure_toWeakSpace_iff]
    at hLc
  refine hLc u fun n ↦ convexHull_mono (subset_inter (htK n) ?_) (ht n)
  exact (subset_iUnion (fun n ↦ (t n : Set E)) n).trans
    (Submodule.subset_span.trans subset_closure)

/-- **Krein's theorem**, as a characterization: in a real or complex Banach space, the closed convex
hull of a set is weakly compact if and only if the set is relatively weakly compact. -/
theorem TauCeti.isCompact_toWeakSpace_closure_convexHull_iff :
    IsCompact (toWeakSpace 𝕜 E '' closure (convexHull ℝ K)) ↔
      IsCompact (closure (toWeakSpace 𝕜 E '' K)) := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' 𝕜
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun h ↦ h.closure_of_subset
    (image_mono ((subset_convexHull ℝ K).trans subset_closure)), fun h ↦ ?_⟩
  -- Apply the theorem to the weak closure `L` of `K`.
  set L : Set E := toWeakSpace 𝕜 E ⁻¹' closure (toWeakSpace 𝕜 E '' K)
  have hL : toWeakSpace 𝕜 E '' L = closure (toWeakSpace 𝕜 E '' K) :=
    image_preimage_eq _ (toWeakSpace 𝕜 E).surjective
  refine (IsCompact.toWeakSpace_closure_convexHull (hL ▸ h)).of_isClosed_subset
    ((convex_convexHull ℝ K).closure.isClosed_toWeakSpace_image 𝕜 isClosed_closure)
    (image_mono (closure_mono (convexHull_mono fun x hx ↦ ?_)))
  exact mem_preimage.2 (subset_closure (mem_image_of_mem _ hx))
