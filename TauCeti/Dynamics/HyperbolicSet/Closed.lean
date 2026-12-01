/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.TimeChange
public import TauCeti.Dynamics.HyperbolicSet.Flow.Uniqueness
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# The stable and unstable bundles of a hyperbolic set are closed

Let `Λ` be a closed set carrying a hyperbolic splitting `E^s ⊕ E^u` of a `C¹` diffeomorphism `f`,
with constants `C` and `λ`, for a continuous Riemannian metric. The set of tangent vectors `v` with
base point `x ∈ Λ` and `v ∈ E^s_x` is closed in the total space of the tangent bundle
(`TauCeti.HyperbolicSplitting.isClosed_stableSet`), and likewise for `E^u`
(`TauCeti.HyperbolicSplitting.isClosed_unstableSet`).

The proof identifies the stable set with the set of vectors `v` over `Λ` satisfying
`|D(fⁿ) v| ≤ Cλⁿ|v|` for every `n`: these vectors have bounded forward derivative orbit, so they
are stable by the characterisation of the stable subspaces
(`TauCeti.HyperbolicSplitting.mem_stable_iff_exists_bound_norm_mfderiv_iterate`). Each of these
inequalities defines a closed set, since the tangent map of the `C¹` map `fⁿ` and the norm of the
continuous metric are continuous on the total space.

The same holds for a hyperbolic set of a `C¹` flow `g` with constants `C` and `κ`
(`TauCeti.FlowHyperbolicSplitting.isClosed_stableSet`,
`TauCeti.FlowHyperbolicSplitting.isClosed_unstableSet`), the inequalities now being
`|Dg^t v| ≤ Ce^(−κt)|v|` for `t ≥ 0`, which force `|Dg^t v| → 0`
(`TauCeti.FlowHyperbolicSplitting.mem_stable_iff_tendsto_norm_mfderiv`); the unstable case is the
stable case of the reversed flow.

This is the first step of the continuity of the splitting.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section Diffeomorph

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

/-- The stable bundle of a hyperbolic splitting: the tangent vectors `v` with base point `x ∈ Λ`
and `v ∈ E^s_x`. -/
@[expose]
def stableSet : Set (TangentBundle I M) :=
  {v | ∃ hx : v.proj ∈ Λ, v.snd ∈ S.stable ⟨v.proj, hx⟩}

/-- The unstable bundle of a hyperbolic splitting: the tangent vectors `v` with base point
`x ∈ Λ` and `v ∈ E^u_x`. -/
@[expose]
def unstableSet : Set (TangentBundle I M) :=
  {v | ∃ hx : v.proj ∈ Λ, v.snd ∈ S.unstable ⟨v.proj, hx⟩}

theorem mem_stableSet {v : TangentBundle I M} :
    v ∈ S.stableSet ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ S.stable ⟨v.proj, hx⟩ :=
  Iff.rfl

theorem mem_unstableSet {v : TangentBundle I M} :
    v ∈ S.unstableSet ↔ ∃ hx : v.proj ∈ Λ, v.snd ∈ S.unstable ⟨v.proj, hx⟩ :=
  Iff.rfl

/-- The unstable bundle of `f` is the stable bundle of the splitting of `f⁻¹`. -/
theorem stableSet_symm (hf : MapsTo f.symm Λ Λ) : (S.symm hf).stableSet = S.unstableSet :=
  rfl

end HyperbolicSplitting

end Diffeomorph

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a `C¹` map `φ` and a real `c`, the set of tangent vectors `v` with `|Dφ v| ≤ c|v|` is
closed. -/
private theorem isClosed_setOf_norm_mfderiv_le {φ : M → M} (hφ : ContMDiff I I 1 φ) (c : ℝ) :
    IsClosed {v : TangentBundle I M | ‖mfderiv I I φ v.proj v.snd‖ ≤ c * ‖v.snd‖} :=
  isClosed_le
    ((continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
      (ContMDiff.continuous_tangentMap hφ le_rfl))
    (continuous_const.mul (continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)))

namespace HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The stable bundle is the set of tangent vectors over `Λ` satisfying the hyperbolicity
estimates `|D(fⁿ) v| ≤ Cλⁿ|v|` for every `n`. -/
theorem stableSet_eq :
    S.stableSet = TotalSpace.proj ⁻¹' Λ ∩ ⋂ n : ℕ,
      {v | ‖mfderiv I I (⇑f)^[n] v.proj v.snd‖ ≤ S.C * S.rate ^ n * ‖v.snd‖} := by
  ext v
  simp only [mem_stableSet, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, fun n ↦ S.norm_stable_le ⟨v.proj, hx⟩ n v.snd hv⟩,
    fun ⟨hx, hv⟩ ↦ ⟨hx, ?_⟩⟩
  exact (S.mem_stable_iff_exists_bound_norm_mfderiv_iterate ⟨v.proj, hx⟩ v.snd).2
    ⟨S.C * ‖v.snd‖, fun n ↦ (hv n).trans (S.C_mul_rate_pow_mul_le n (norm_nonneg _))⟩

/-- **The stable bundle is closed.** Over a closed set `Λ`, the tangent vectors `v` with base
point `x ∈ Λ` and `v ∈ E^s_x` form a closed subset of the tangent bundle. -/
theorem isClosed_stableSet (hΛ : IsClosed Λ) : IsClosed S.stableSet := by
  rw [stableSet_eq]
  refine (hΛ.preimage (FiberBundle.continuous_proj E _)).inter (isClosed_iInter fun n ↦ ?_)
  rw [← Diffeomorph.coe_pow]
  exact isClosed_setOf_norm_mfderiv_le (f ^ n).contMDiff _

/-- **The unstable bundle is closed.** Over a closed set `Λ` with `f⁻¹(Λ) ⊆ Λ`, the tangent
vectors `v` with base point `x ∈ Λ` and `v ∈ E^u_x` form a closed subset of the tangent
bundle. -/
theorem isClosed_unstableSet (hΛ : IsClosed Λ) (hf : MapsTo f.symm Λ Λ) :
    IsClosed S.unstableSet :=
  (S.symm hf).isClosed_stableSet hΛ

end HyperbolicSplitting

/-- The stable bundle of a hyperbolic set of a diffeomorphism on a Hausdorff manifold is
closed. -/
theorem IsHyperbolicSet.isClosed_stableSet [T2Space M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ) : IsClosed S.stableSet :=
  S.isClosed_stableSet h.isCompact.isClosed

/-- The unstable bundle of a hyperbolic set of a diffeomorphism on a Hausdorff manifold is
closed. -/
theorem IsHyperbolicSet.isClosed_unstableSet [T2Space M] {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}
    (h : IsHyperbolicSet I f Λ) (S : HyperbolicSplitting I f Λ) : IsClosed S.unstableSet :=
  S.isClosed_unstableSet h.isCompact.isClosed h.mapsTo_symm

namespace FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- The stable bundle of a hyperbolic splitting of a flow: the tangent vectors `v` with base
point `x ∈ Λ` and `v ∈ E^s_x`. -/
@[expose]
def stableSet : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj}

/-- The unstable bundle of a hyperbolic splitting of a flow: the tangent vectors `v` with base
point `x ∈ Λ` and `v ∈ E^u_x`. -/
@[expose]
def unstableSet : Set (TangentBundle I M) :=
  {v | v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj}

theorem mem_stableSet {v : TangentBundle I M} :
    v ∈ S.stableSet ↔ v.proj ∈ Λ ∧ v.snd ∈ S.stable v.proj :=
  Iff.rfl

theorem mem_unstableSet {v : TangentBundle I M} :
    v ∈ S.unstableSet ↔ v.proj ∈ Λ ∧ v.snd ∈ S.unstable v.proj :=
  Iff.rfl

/-- The unstable bundle of a flow is the stable bundle of the splitting of the reversed flow. -/
theorem stableSet_reverse : S.reverse.stableSet = S.unstableSet :=
  rfl

/-- The stable bundle of a hyperbolic set of a flow is the set of tangent vectors over `Λ`
satisfying the hyperbolicity estimates `|Dg^t v| ≤ Ce^(−κt)|v|` for every `t ≥ 0`. -/
theorem stableSet_eq (h : IsFlowHyperbolicSet I g Λ) :
    S.stableSet = TotalSpace.proj ⁻¹' Λ ∩ ⋂ t : ℝ, ⋂ _ : 0 ≤ t,
      {v | ‖mfderiv I I (g t) v.proj v.snd‖ ≤ S.C * Real.exp (-(S.rate * t)) * ‖v.snd‖} := by
  ext v
  simp only [mem_stableSet, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
  refine ⟨fun ⟨hx, hv⟩ ↦ ⟨hx, fun t ht ↦ S.norm_stable_le v.proj hx t ht v.snd hv⟩,
    fun ⟨hx, hv⟩ ↦ ⟨hx, ?_⟩⟩
  exact (S.mem_stable_iff_tendsto_norm_mfderiv h hx v.snd).2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht ↦ hv t ht) (S.tendsto_C_mul_exp_mul ‖v.snd‖))

/-- **The stable bundle of a hyperbolic set of a flow is closed.** -/
theorem isClosed_stableSet (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.stableSet := by
  rw [S.stableSet_eq h]
  refine (hΛ.preimage (FiberBundle.continuous_proj E _)).inter
    (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_setOf_norm_mfderiv_le (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) _

/-- **The unstable bundle of a hyperbolic set of a flow is closed.** -/
theorem isClosed_unstableSet (h : IsFlowHyperbolicSet I g Λ) (hΛ : IsClosed Λ) :
    IsClosed S.unstableSet :=
  S.reverse.isClosed_stableSet h.reverse hΛ

end FlowHyperbolicSplitting

end TauCeti
