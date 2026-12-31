/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Topology.MapClusterPt

/-!
# Iterated limits on relatively weakly compact sets

Let `S` be a subset of a normed space `E` with weakly compact closure. For a family `f` in `S` and
a bounded family `φ` of continuous linear functionals on `E`, the iterated limits of `φ m (f n)`
agree whenever they exist (`IsCompact.iterated_limits_eq_of_closure_toWeakSpace`). This is the
elementary half of Grothendieck's double-limit criterion for weak compactness. It only uses cluster
points and the Banach–Alaoglu theorem, so `E` need not be complete.

The case of point evaluations on `C(K, 𝕜)` is
`IsCompact.iterated_limits_eval_eq_of_closure_toWeakSpace`. The criterion for weakly compact
operators is `ContinuousLinearMap.isWeaklyCompact_iff_forall_tendsto_dual`.

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186.
-/

public section

open Bornology Filter Set Topology

/-- If a subset `S` of a normed space `E` has weakly compact closure, then the iterated limits of
`φ m (f n)` agree whenever they exist, for every family `f` in `S` and every bounded family `φ` of
continuous linear functionals on `E`. The limits are along arbitrary nontrivial filters. -/
theorem IsCompact.iterated_limits_eq_of_closure_toWeakSpace {𝕜 E ι κ : Type*}
    [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {S : Set E} (hS : IsCompact (closure (toWeakSpace 𝕜 E '' S)))
    {l : Filter ι} [l.NeBot] {l' : Filter κ} [l'.NeBot] {f : ι → E} (hf : ∀ n, f n ∈ S)
    {φ : κ → StrongDual 𝕜 E} (hφ : IsBounded (range φ)) {u : ι → 𝕜} {v : κ → 𝕜} {a b : 𝕜}
    (hu : ∀ n, Tendsto (fun m ↦ φ m (f n)) l' (𝓝 (u n))) (ha : Tendsto u l (𝓝 a))
    (hv : ∀ m, Tendsto (fun n ↦ φ m (f n)) l (𝓝 (v m))) (hb : Tendsto v l' (𝓝 b)) :
    a = b := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hφ
  -- Both limits are `ψ g`, for a weak cluster point `g` of `f` and a weak-star one `ψ` of `φ`.
  obtain ⟨g, -, hg⟩ := hS.exists_mapClusterPt (f := l) (u := fun n ↦ toWeakSpace 𝕜 E (f n))
    (tendsto_principal.2 <| .of_forall fun n ↦ subset_closure (mem_image_of_mem _ (hf n)))
  obtain ⟨g, rfl⟩ := (toWeakSpace 𝕜 E).surjective g
  obtain ⟨ψ, -, hψ⟩ := (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E) 0 C).exists_mapClusterPt
    (f := l') (u := fun m ↦ StrongDual.toWeakDual (φ m))
    (tendsto_principal.2 <| .of_forall fun m ↦
      mem_closedBall_zero_iff.2 (hC _ (mem_range_self m)))
  obtain ⟨ψ, rfl⟩ := StrongDual.toWeakDual.surjective ψ
  have hg' (χ : StrongDual 𝕜 E) : MapClusterPt (χ g) l fun n ↦ χ (f n) := by
    simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
      hg.continuousAt_comp
        (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) χ).continuousAt
  have hψ' (x : E) : MapClusterPt (ψ x) l' fun m ↦ φ m x := by
    simpa only [Function.comp_def, WeakDual.pairing_apply_apply, StrongDual.toWeakDual_apply] using
      hψ.continuousAt_comp
        (LinearMap.IsWeak.continuous_eval (WeakDual.pairing 𝕜 E) x).continuousAt
  have hψu : (fun n ↦ ψ (f n)) = u := funext fun n ↦ (hu n).mapClusterPt_iff_eq.1 (hψ' (f n))
  have hgv : (fun m ↦ φ m g) = v := funext fun m ↦ (hv m).mapClusterPt_iff_eq.1 (hg' (φ m))
  exact (ha.mapClusterPt_iff_eq.1 (hψu ▸ hg' ψ)).symm.trans
    (hb.mapClusterPt_iff_eq.1 (hgv ▸ hψ' g))
