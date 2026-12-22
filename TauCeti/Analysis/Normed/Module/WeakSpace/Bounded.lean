/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import TauCeti.Analysis.Normed.Module.Seminorm.Basic

/-!
# Weak boundedness and norm boundedness

In a real or complex seminormed space, a set is norm bounded if and only if every
continuous linear functional has bounded image on it. Equivalently, its image in
`WeakSpace` is von Neumann bounded. In particular, weakly compact sets, weakly
convergent and weakly Cauchy sequences, and sets in which every sequence has a weakly
convergent subsequence are norm bounded. No completeness or separability assumption
on the original space is needed.

Applied to the seminormed structure a seminorm `p` puts on a vector space, the first
criterion becomes `Seminorm.bddAbove_image_iff_forall_dual`: `p` is bounded above on a
set exactly when every linear functional dominated by a multiple of `p` is bounded on
it. No topology on the space is involved.

The proof applies Mathlib's `banach_steinhaus` to the evaluation functionals on the
complete continuous dual, then uses `NormedSpace.inclusionInDoubleDualLi` to recover
the original norms. Weak boundedness uses `Bornology.IsVonNBounded`, rather than a
metric bornology on the weak topology.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.5 (weak topologies).
-/

public section

open Bornology Filter Set Topology

namespace TauCeti.NormedSpace

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A set is norm bounded exactly when all its continuous linear functional images
are bounded. The space itself need not be complete. -/
theorem isBounded_iff_forall_dual_isBounded {s : Set E} :
    IsBounded s ↔ ∀ f : StrongDual 𝕜 E, IsBounded (f '' s) := by
  constructor
  · intro hs f
    exact f.lipschitzWith.isBounded_image hs
  · intro hs
    have hpointwise (f : StrongDual 𝕜 E) :
        ∃ C, ∀ x : s, ‖NormedSpace.inclusionInDoubleDual 𝕜 E x f‖ ≤ C := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hs f)
      exact ⟨C, fun x ↦ by simpa using hC (f x) (mem_image_of_mem f x.property)⟩
    obtain ⟨C, hC⟩ := banach_steinhaus
      (g := fun x : s ↦ NormedSpace.inclusionInDoubleDual 𝕜 E x) hpointwise
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun x hx ↦ ?_⟩
    exact (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x ▸ hC ⟨x, hx⟩

/-- A set is bounded for the weak topology exactly when it is norm bounded. -/
@[simp]
theorem isVonNBounded_toWeakSpace_iff {s : Set E} :
    IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' s) ↔ IsBounded s := by
  constructor
  · intro hs
    apply (isBounded_iff_forall_dual_isBounded 𝕜).mpr
    intro f
    have hf := hs.image (LinearMap.IsWeak.eval (WeakSpace.pairing 𝕜 E) f)
    apply (NormedSpace.isVonNBounded_iff 𝕜).mp
    -- Evaluation after the topology change is the original functional.
    convert hf using 1
    rw [image_image]
    congr 1
  · intro hs
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr hs).image (toWeakSpaceCLM 𝕜 E)

end TauCeti.NormedSpace

namespace Seminorm

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A seminorm `p` is bounded above on a set `s` if and only if every linear functional `f` with
`‖f x‖ ≤ C * p x` for some constant `C` is bounded on `s`. No topology on `E` is involved. -/
theorem bddAbove_image_iff_forall_dual (p : Seminorm 𝕜 E) {s : Set E} :
    BddAbove (p '' s) ↔ ∀ f : Module.Dual 𝕜 E, (∃ C, ∀ x, ‖f x‖ ≤ C * p x) →
      BddAbove ((fun x ↦ ‖f x‖) '' s) := by
  refine ⟨fun ⟨M, hM⟩ f ⟨C, hC⟩ ↦ ⟨max C 0 * M, forall_mem_image.2 fun x hx ↦ ?_⟩, fun h ↦ ?_⟩
  · calc ‖f x‖ ≤ C * p x := hC x
      _ ≤ max C 0 * p x := by gcongr; exact le_max_left C 0
      _ ≤ max C 0 * M := by gcongr; exact hM (mem_image_of_mem p hx)
  -- Equip `E` with the seminormed structure of `p` and apply the uniform boundedness principle.
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace 𝕜 E := ⟨fun c x ↦ by
    rw [p.norm_toSeminormedAddCommGroup, p.norm_toSeminormedAddCommGroup]
    exact (map_smul_eq_mul p c x).le⟩
  have hs : Bornology.IsBounded s := by
    refine (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜).2 fun f ↦ ?_
    obtain ⟨M, hM⟩ := h f.toLinearMap ⟨‖f‖, fun x ↦ by
      simpa only [ContinuousLinearMap.coe_coe, p.norm_toSeminormedAddCommGroup] using
        f.le_opNorm x⟩
    exact isBounded_iff_forall_norm_le.2 ⟨M, forall_mem_image.2 fun x hx ↦ by
      simpa using hM (mem_image_of_mem _ hx)⟩
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hs
  refine ⟨M, forall_mem_image.2 fun x hx ↦ ?_⟩
  simpa only [p.norm_toSeminormedAddCommGroup] using hM x hx

end Seminorm

variable {𝕜 E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

open RCLike in
/-- If every continuous linear functional attains its real-part supremum on a set, then
that set is bounded. The ambient space need not be complete. -/
theorem TauCeti.isBounded_of_forall_exists_isMaxOn_re {A : Set E}
    (hmax : ∀ g : StrongDual 𝕜 E, ∃ a ∈ A, IsMaxOn (fun y ↦ re (g y)) A a) : IsBounded A := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := .of_algebraMap_smul fun _ _ ↦ rfl
  refine (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded ℝ).2 fun f ↦ ?_
  obtain ⟨x, -, hx⟩ := hmax f.extendRCLike
  obtain ⟨y, -, hy⟩ := hmax (-f).extendRCLike
  refine (Metric.isBounded_Icc (f y) (f x)).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨by simpa using hy ha, by simpa using hx ha⟩

/-- A weakly compact set is norm bounded, even in an incomplete space. -/
theorem IsCompact.isBounded_toWeakSpace_preimage {s : Set (WeakSpace 𝕜 E)}
    (hs : IsCompact s) : IsBounded (toWeakSpace 𝕜 E ⁻¹' s) := by
  rw [← TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff 𝕜,
    (toWeakSpace 𝕜 E).surjective.image_preimage]
  exact hs.isVonNBounded 𝕜

/-- A weakly convergent sequence is norm bounded, even in an incomplete space. -/
theorem Filter.Tendsto.isBounded_range_of_toWeakSpace {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Bornology.IsBounded (range u) := by
  rw [← TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff 𝕜, ← range_comp]
  exact hu.isVonNBounded_range 𝕜

/-- A weakly Cauchy sequence, one whose values under every continuous linear functional form a
Cauchy sequence, is norm bounded, even in an incomplete space. -/
theorem TauCeti.isBounded_range_of_forall_cauchySeq {u : ℕ → E}
    (hu : ∀ f : StrongDual 𝕜 E, CauchySeq fun n ↦ f (u n)) : Bornology.IsBounded (range u) :=
  (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜).2 fun f ↦ by
    rw [← range_comp]
    exact (hu f).isBounded_range

/-- A set with weakly convergent subsequences for all its sequences is norm bounded.
Subsequential limits need not belong to the set. -/
theorem TauCeti.isBounded_of_forall_tendsto_subseq_toWeakSpace {K : Set E}
    (hK : ∀ u : ℕ → E, (∀ n, u n ∈ K) → ∃ x : E, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (u (σ n))) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Bornology.IsBounded K := by
  classical
  by_contra h
  rw [isBounded_iff_forall_norm_le] at h
  push Not at h
  choose u hu hnorm using fun n : ℕ ↦ h n
  obtain ⟨x, σ, hσ, hlim⟩ := hK u hu
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h₁ := hnorm (σ n)
  have h₂ := hC _ (mem_range_self n)
  have h₃ : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
  linarith
