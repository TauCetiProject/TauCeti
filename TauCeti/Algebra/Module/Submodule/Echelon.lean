module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Echelon elimination criterion for submodule inclusion

Given a linear coordinate map `b : V →ₗ[A] ι →₀ A` over a commutative ring `A` and submodules
`W, W' : Submodule A V`, we prove an induction-on-support elimination criterion for `W ≤ W'`:

* `Submodule.exists_proportional_of_support_le`: every nonzero `w ∈ W` has a nonzero `v ∈ W`
  supported within `b w` such that every `y ∈ W` supported within `b v` satisfies
  `b v k • y = b y k • v` for all `k`.
* `Submodule.le_of_echelon`: if `W ⊓ LinearMap.ker b = ⊥` (so `b` is injective on `W`) and every
  nonzero `v ∈ W` satisfying `b v k • y = b y k • v` for all `y ∈ W` supported within `b v` and
  all `k` admits `u ∈ W ⊓ W'` supported within `b v` with some coordinate `b u k = 1`, then
  `W ≤ W'`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/TateSen.lean`
(`New.Period.le_of_echelon`).
-/

public section

namespace Submodule

variable {A V ι : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- Eliminating a nonzero coordinate `k` of `b w` using `y` supported within `b w` strictly
shrinks the support of `b w`. -/
theorem support_smul_sub_smul_lt (b : V →ₗ[A] ι →₀ A) {w y : V} {k : ι}
    (hy : ∀ i : ι, b w i = 0 → b y i = 0) (hk : b w k ≠ 0) :
    (b (b y k • w - b w k • y)).support < (b w).support := by
  refine ⟨fun i ↦ not_imp_not.mp (by simp +contextual [hy]), fun h_sub ↦ ?_⟩
  simpa [mul_comm] using h_sub (Finsupp.mem_support_iff.mpr hk)

/-- For any linear coordinate map `b : V →ₗ[A] ι →₀ A` and nonzero `w ∈ W`, there exists a nonzero
`v ∈ W` supported within `b w` such that every `y ∈ W` supported within `b v` satisfies
`b v k • y = b y k • v` for all `k : ι`. -/
theorem exists_proportional_of_support_le (b : V →ₗ[A] ι →₀ A) {W : Submodule A V}
    {w : V} (hw : w ∈ W) (hw₀ : w ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ (∀ i : ι, b w i = 0 → b v i = 0) ∧
      ∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v := by
  have wf := InvImage.wf (fun x : V ↦ (b x).support) (wellFounded_lt (α := Finset ι))
  induction w using wf.induction with | _ w ih =>
    by_cases h_prop : ∀ y ∈ W, (∀ i : ι, b w i = 0 → b y i = 0) →
        ∀ k : ι, b w k • y = b y k • w
    · exact ⟨w, hw, hw₀, fun _ h ↦ h, h_prop⟩
    · push Not at h_prop
      obtain ⟨y, hy, h_supp, k, h_ne⟩ := h_prop
      have hk : b w k ≠ 0 := fun hk₀ ↦ h_ne (by simp [hk₀, h_supp k hk₀])
      obtain ⟨v, hv, hv₀, hv_supp, hv_prop⟩ := ih _ (support_smul_sub_smul_lt b h_supp hk)
        (sub_mem (W.smul_mem _ hw) (W.smul_mem _ hy)) (sub_ne_zero.mpr (Ne.symm h_ne))
      exact ⟨v, hv, hv₀, fun i hi ↦ hv_supp i (by simp [hi, h_supp i hi]), hv_prop⟩

/-- Echelon elimination criterion for submodule inclusion: given a linear coordinate map
`b : V →ₗ[A] ι →₀ A` that is injective on `W` (`W ⊓ LinearMap.ker b = ⊥`), if every nonzero
`v ∈ W` satisfying `b v k • y = b y k • v` for all `y ∈ W` supported within `b v` and all `k : ι`
admits a vector `u ∈ W ⊓ W'` supported within `b v` with some coordinate equal to `1`, then
`W ≤ W'`. -/
theorem le_of_echelon (b : V →ₗ[A] ι →₀ A) {W W' : Submodule A V}
    (hb : W ⊓ LinearMap.ker b = ⊥)
    (h_exists_pivot : ∀ v ∈ W, v ≠ 0 →
      (∀ y ∈ W, (∀ i : ι, b v i = 0 → b y i = 0) → ∀ k : ι, b v k • y = b y k • v) →
      ∃ u ∈ W ⊓ W', (∃ k : ι, b u k = 1) ∧ ∀ i : ι, b v i = 0 → b u i = 0) :
    W ≤ W' := by
  have wf := InvImage.wf (fun x : V ↦ (b x).support) (wellFounded_lt (α := Finset ι))
  intro w hw
  induction w using wf.induction with | _ w ih =>
    obtain rfl | hw₀ := eq_or_ne w 0
    · exact zero_mem _
    obtain ⟨v, hv, hv₀, hv_supp, hv_prop⟩ := exists_proportional_of_support_le b hw hw₀
    obtain ⟨u, ⟨huW, huW'⟩, ⟨k, hk⟩, hu_supp⟩ := h_exists_pivot v hv hv₀ hv_prop
    have h_supp : ∀ i : ι, b w i = 0 → b u i = 0 := fun i hi ↦ hu_supp i (hv_supp i hi)
    have hwk : b w k ≠ 0 := fun h_zero ↦ by
      have h10 : (1 : A) = 0 := hk.symm.trans (h_supp k h_zero)
      have hbw : b w = 0 := by
        ext i
        rw [← one_mul (b w i), h10, zero_mul, Finsupp.coe_zero, Pi.zero_apply]
      have hmem : w ∈ (⊥ : Submodule A V) := hb ▸ (⟨hw, hbw⟩ : w ∈ W ⊓ LinearMap.ker b)
      exact hw₀ (by simpa using hmem)
    have h_diff : b u k • w - b w k • u ∈ W' :=
      ih _ (support_smul_sub_smul_lt b h_supp hwk) (sub_mem (W.smul_mem _ hw) (W.smul_mem _ huW))
    rwa [hk, one_smul, sub_mem_iff_left _ (smul_mem _ _ huW')] at h_diff

end Submodule

end
