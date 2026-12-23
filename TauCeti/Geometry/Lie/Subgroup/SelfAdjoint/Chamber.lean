/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedRoot
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# The minimal parabolic subgroup depends only on the chamber

Let `G` be a subgroup of `GL m ℝ` with Lie algebra `𝔤`, and `𝔞` a maximal abelian subspace of the
symmetric part of `𝔤`. For `H₀ ∈ 𝔞` let `N` be the dynamic unipotent subgroup of `H₀` in `G`, and
`P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`).

The Lie algebra of `N` is the sum of the restricted root spaces `𝔤_μ` with `μ H₀ > 0`, and for
closed `G` the group `N` is the exponential of its Lie algebra. So `N` and `P` depend only on the
set of restricted roots that are positive at `H₀`: for regular `H₀`, on its Weyl chamber.
Conversely, for transpose-stable `G` and regular elements, `P` determines this set. The minimal
parabolic subgroup of `-H₀` is the image of that of `H₀` under `θ g = (g⁻¹)ᵀ`.

## Main results

All in the namespace `Subgroup.IsMaximalAbelianSymmetric`:

* `linearLieSubalgebra_dynamicUnipotent`: the Lie algebra of `N` is the sum of the `𝔤_μ` with
  `μ H₀ > 0`.
* `dynamicUnipotent_le_iff`, `dynamicUnipotent_eq_iff`: comparison of the groups `N` of two elements
  of `𝔞` through the positive restricted roots.
* `minimalParabolic_le_iff`, `minimalParabolic_eq_iff`: the same comparison for the groups `P`.
* `minimalParabolic_neg_ne`: if `G` has a restricted root, the groups `P` of `H₀` and `-H₀` differ.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §4 and Ch. VII §7.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module Filter Topology

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup.IsMaximalAbelianSymmetric

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)} (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-! ### The unipotent subgroup -/

/-- **The Lie algebra of `N` is the sum of the positive restricted root spaces**: for `H₀ ∈ 𝔞`, the
Lie algebra of the dynamic unipotent subgroup of `H₀` is the sum of the `𝔤_μ` with `μ H₀ > 0`. -/
theorem linearLieSubalgebra_dynamicUnipotent (H₀ : 𝔞) :
    (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule =
      ⨆ (μ : Dual ℝ 𝔞) (_ : 0 < μ H₀), G.restrictedRootSpace 𝔞 μ := by
  refine le_antisymm ?_ (iSup₂_le fun μ hμ Z hZ ↦ ?_)
  · rw [← iSup_inf_restrictedRootSpace h𝔞.isSymm h𝔞.commute
      (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule fun H hH Z hZ ↦ ?_]
    · refine iSup_le fun μ Z ⟨hZ, hZμ⟩ ↦ ?_
      rcases eq_or_ne Z 0 with rfl | hZ0
      · exact zero_mem _
      rw [SetLike.mem_coe, LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff] at hZ
      have hZG := (mem_linearLieAlgebra_dynamicUnipotent_iff.1 hZ).1
      have hZμ' : Z ∈ G.restrictedRootSpace 𝔞 μ :=
        restrictedRootSpace_def G 𝔞 μ ▸ ⟨mem_linearLieSubalgebra_iff.2 hZG, hZμ⟩
      exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem
        ((mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZG hZ0
          ((mem_restrictedRootSpace.1 hZμ').2 H₀)).1 hZ) hZμ')
    · -- `exp (t H₀)` commutes with `H ∈ 𝔞`, so the conjugates of `H * Z - Z * H` tend to `0`.
      rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff,
        mem_linearLieAlgebra_dynamicUnipotent_iff] at hZ ⊢
      refine ⟨commutator_mem_linearLieAlgebra (h𝔞.mem_linearLieAlgebra H hH) hZ.1, ?_⟩
      have hc (t : ℝ) : Commute H (NormedSpace.exp (t • (H₀ : Matrix m m ℝ))) :=
        ((h𝔞.commute H hH H₀ H₀.property).smul_right t).exp_right
      have h := (hZ.2.const_mul H).sub (hZ.2.mul_const H)
      rw [mul_zero, zero_mul, sub_zero] at h
      refine h.congr fun t ↦ ?_
      rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, (hc (-t)).eq]
      simp only [mul_assoc, (hc t).eq]
  · rcases eq_or_ne Z 0 with rfl | hZ0
    · exact zero_mem _
    obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
    exact mem_linearLieSubalgebra_iff.2
      ((mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZG hZ0 (hZμ H₀)).2 hμ)

/-- **Comparison of the unipotent subgroups of two elements of `𝔞`**: for closed `G`, the dynamic
unipotent subgroup of `H₀` lies in that of `H₁` if and only if every restricted root that is
positive at `H₀` is positive at `H₁`. -/
theorem dynamicUnipotent_le_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤ G.dynamicUnipotent (H₁ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 < μ H₁ := by
  constructor
  · intro hle μ hμ h0
    obtain ⟨-, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
    have h := (mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZG hZ0
      (hZμ H₀)).2 h0
    exact (mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZG hZ0 (hZμ H₁)).1
      (mem_linearLieAlgebra_iff.2 fun t ↦ hle (mem_linearLieAlgebra_iff.1 h t))
  · intro h u hu
    obtain ⟨Z, hZ, rfl⟩ := (mem_dynamicUnipotent_iff_exists_expUnit hG
      (h𝔞.mem_linearLieAlgebra H₀ H₀.property)).1 hu
    have hle : (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule ≤
        (G.dynamicUnipotent (H₁ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule := by
      rw [h𝔞.linearLieSubalgebra_dynamicUnipotent, h𝔞.linearLieSubalgebra_dynamicUnipotent]
      refine iSup₂_le fun μ hμ ↦ ?_
      by_cases hbot : G.restrictedRootSpace 𝔞 μ = ⊥
      · exact hbot.le.trans bot_le
      · exact le_iSup₂_of_le μ (h μ
          (mem_restrictedRoots.2 ⟨fun h0 ↦ by simp [h0] at hμ, hbot⟩) hμ) le_rfl
    simpa using mem_linearLieAlgebra_iff.1
      (mem_linearLieSubalgebra_iff.1 (hle (mem_linearLieSubalgebra_iff.2 hZ))) 1

/-- For closed `G`, two elements of `𝔞` have the same dynamic unipotent subgroup if and only if the
same restricted roots are positive at both. -/
theorem dynamicUnipotent_eq_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.dynamicUnipotent (H₀ : Matrix m m ℝ) = G.dynamicUnipotent (H₁ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, (0 < μ H₀ ↔ 0 < μ H₁) := by
  rw [le_antisymm_iff, h𝔞.dynamicUnipotent_le_iff hG, h𝔞.dynamicUnipotent_le_iff hG]
  exact ⟨fun h μ hμ ↦ ⟨h.1 μ hμ, h.2 μ hμ⟩, fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).1, fun μ hμ ↦ (h μ hμ).2⟩⟩

/-! ### The minimal parabolic subgroup -/

/-- **Comparison of the minimal parabolic subgroups of two elements of `𝔞`**: for a closed `G`, the
group `P` of `H₀ ∈ 𝔞` lies in that of `H₁ ∈ 𝔞` if and only if every restricted root that is positive
at `H₀` is positive at `H₁`. -/
theorem minimalParabolic_le_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₁ ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 < μ H₁ := by
  constructor
  · intro hle μ hμ h0
    by_contra! h1
    obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
    -- If `μ H₁ ≤ 0`, then `exp (t Z)` lies in `P(H₁)` and in the dynamic parabolic subgroup of
    -- `-H₁`, so in `M * exp 𝔞`. Hence `Z` commutes with `𝔞`, and `μ = 0`.
    have hneg (t : ℝ) :
        TauCeti.expUnit (t • Z) ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic (-H₁) := by
      refine dynamicParabolic_mono (le_top : G ≤ ⊤) _ ?_
      have h2 : (-(H₁ : Matrix m m ℝ)) * Z - Z * -(H₁ : Matrix m m ℝ) = (-μ H₁) • Z := by
        rw [neg_smul, ← hZμ H₁, neg_mul, mul_neg]
        abel
      rcases h1.lt_or_eq with h1 | h1
      · exact dynamicUnipotent_le_dynamicParabolic G _
          (expUnit_smul_mem_dynamicUnipotent hZG (neg_pos.2 h1) h2 t)
      · rw [h1, neg_zero, zero_smul, sub_eq_zero] at h2
        refine dynamicLevi_le_dynamicParabolic G _ (mem_dynamicLevi.2
          ⟨mem_linearLieAlgebra_iff.1 hZG t, ?_⟩)
        rw [TauCeti.expUnit_coe]
        exact ((show Commute Z _ from h2.symm).smul_left t).exp_left
    refine hμ0 (LinearMap.ext fun H ↦ ?_)
    have hc : Commute (H : Matrix m m ℝ) Z := TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ by
      obtain ⟨k, hk, A, hA, hkA⟩ := h𝔞.exists_mul_expUnit_eq_of_mem_dynamicParabolic_neg
        H₁.property (hle (dynamicUnipotent_le_minimalParabolic G 𝔞 H₀
          (expUnit_smul_mem_dynamicUnipotent hZG h0 (hZμ H₀) t))) (hneg t)
      have h := (mem_dynamicLevi.1 (h𝔞.mul_expUnit_mem_dynamicLevi H.property hk hA)).2
      rw [hkA, TauCeti.expUnit_coe] at h
      exact h.symm
    have h := hZμ H
    rw [hc.eq, sub_self] at h
    exact (smul_eq_zero.1 h.symm).resolve_right hZ0
  · intro h
    rw [minimalParabolic_def, minimalParabolic_def]
    exact sup_le_sup_left ((h𝔞.dynamicUnipotent_le_iff hG H₀ H₁).2 h) _

/-- **The minimal parabolic subgroup depends only on the chamber, and determines it**: for a closed
`G`, two elements of `𝔞` have the same group `P` if and only if the same restricted roots are
positive at both. For regular elements, this says that they lie on the same side of the kernel of
every restricted root. -/
theorem minimalParabolic_eq_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.minimalParabolic 𝔞 H₀ = G.minimalParabolic 𝔞 H₁ ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, (0 < μ H₀ ↔ 0 < μ H₁) := by
  rw [le_antisymm_iff, h𝔞.minimalParabolic_le_iff hG, h𝔞.minimalParabolic_le_iff hG]
  exact ⟨fun h μ hμ ↦ ⟨h.1 μ hμ, h.2 μ hμ⟩, fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).1, fun μ hμ ↦ (h μ hμ).2⟩⟩

/-- If `G` has a restricted root, the minimal parabolic subgroups of a regular element and of its
negative are different. -/
theorem minimalParabolic_neg_ne (hG : IsClosed (G : Set (GL m ℝ))) {H₀ : Matrix m m ℝ}
    (hH₀ : G.IsRegularElement 𝔞 H₀) (hroots : (G.restrictedRoots 𝔞).Nonempty) :
    G.minimalParabolic 𝔞 (-H₀) ≠ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨μ, hμ⟩ := hroots
  have h0 := (h𝔞.isRegularElement_iff_forall_restrictedRoots ⟨H₀, hH₀.mem⟩).1 hH₀ μ hμ
  intro h
  have := (h𝔞.minimalParabolic_eq_iff hG (-⟨H₀, hH₀.mem⟩) ⟨H₀, hH₀.mem⟩).1 h μ hμ
  rw [map_neg, neg_pos] at this
  rcases h0.lt_or_gt with h1 | h1
  · exact h1.not_gt (this.1 h1)
  · exact h1.not_gt (this.2 h1)

end Subgroup.IsMaximalAbelianSymmetric
