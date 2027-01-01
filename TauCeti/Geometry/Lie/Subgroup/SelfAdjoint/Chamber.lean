/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.RestrictedRoot
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# The minimal parabolic subgroup depends only on the chamber

Let `G` be a subgroup of `GL m ℝ` with Lie algebra `𝔤`, and `𝔞` a maximal abelian subspace of the
symmetric part of `𝔤`. For `H₀ ∈ 𝔞` let `N` be the dynamic unipotent subgroup of `H₀` in `G`, and
`P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`).

The Lie algebra of `N` is the sum of the restricted root spaces `𝔤_μ` with `μ H₀ > 0`, and for
closed `G` the group `N` is the exponential of its Lie algebra. So for closed `G` the groups `N` and
`P` depend only on the set of restricted roots that are positive at `H₀`: for regular `H₀`, on its
Weyl chamber. Conversely, `P` determines this set. The statements about `N` do not need `𝔞` to be
maximal.

By `Subgroup.IsMaximalAbelianSymmetric.eq_of_forall_expUnit_mem_minimalParabolic`, a minimal
parabolic subgroup containing `exp 𝔞` is that of a regular element of `𝔞` itself. For closed `G` and
`𝔞` of dimension one, this file deduces that these subgroups are the groups `P` of `H₀` and `-H₀`,
for any regular `H₀ ∈ 𝔞`, and that the two are different if `G` has a restricted root. If `G` has
none, as for the group of the matrices `((cosh t, sinh t), (sinh t, cosh t))`, they are equal. For
`G` stable under transposition, the second is the image of the first under `θ g = (g⁻¹)ᵀ`, by
`Subgroup.map_inverseTranspose_minimalParabolic`.

## Main results

* `Subgroup.linearLieSubalgebra_dynamicUnipotent`: the Lie algebra of `N` is the sum of the `𝔤_μ`
  with `μ H₀ > 0`.
* `Subgroup.linearLieSubalgebra_dynamicParabolic`: the Lie algebra of the dynamic parabolic subgroup
  of `X ∈ 𝔞` is the sum of the `𝔤_μ` with `μ X ≥ 0`.
* `Subgroup.dynamicUnipotent_le_iff_forall_restrictedRootSpace_le`: for closed `G`, the subgroups
  containing `N` are those whose Lie algebra contains the `𝔤_μ` with `μ H₀ > 0`.
* `Subgroup.dynamicUnipotent_le_iff`, `Subgroup.dynamicUnipotent_eq_iff`: for closed `G`, comparison
  of the groups `N` of two elements of `𝔞` through the positive restricted roots.
* `Subgroup.IsMaximalAbelianSymmetric.minimalParabolic_le_iff`,
  `Subgroup.IsMaximalAbelianSymmetric.minimalParabolic_eq_iff`: the same comparison for the groups
  `P`, for closed `G`; `Subgroup.IsMaximalAbelianSymmetric.pos_of_minimalParabolic_le` is the
  implication that holds for every `G`.
* `Subgroup.IsMaximalAbelianSymmetric.minimalParabolic_le_dynamicParabolic_iff`: for closed `G`, the
  dynamic parabolic subgroups containing `P`.
* `Subgroup.IsMaximalAbelianSymmetric.minimalParabolic_neg_ne`: if `G` has a restricted root and
  `H₀` is regular, the groups `P` of `H₀` and `-H₀` differ.
* `Subgroup.IsMaximalAbelianSymmetric.setOf_minimalParabolic_eq_pair`,
  `Subgroup.IsMaximalAbelianSymmetric.ncard_setOf_minimalParabolic`: for `𝔞` of dimension one, the
  minimal parabolic subgroups containing `exp 𝔞` are those of `H₀` and `-H₀`, and there are exactly
  two if `G` has a restricted root.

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

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)}

/-! ### The unipotent subgroup -/

/-- A nonzero `Z ∈ 𝔤_μ` lies in the Lie algebra of the dynamic unipotent subgroup of `H₀` if and only
if `μ H₀ > 0`. -/
private theorem mem_linearLieSubalgebra_dynamicUnipotent_iff {μ : Dual ℝ 𝔞} {Z : Matrix m m ℝ}
    (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ) (hZ0 : Z ≠ 0) (H₀ : 𝔞) :
    Z ∈ (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule ↔ 0 < μ H₀ := by
  obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff,
    mem_linearLieAlgebra_dynamicUnipotent_iff_of_commutator_eq_smul hZG hZ0 (hZμ H₀)]

/-- A nonzero `Z ∈ 𝔤_μ` lies in the Lie algebra of the dynamic parabolic subgroup of `X` if and only
if `μ X ≥ 0`. -/
private theorem mem_linearLieSubalgebra_dynamicParabolic_iff {μ : Dual ℝ 𝔞} {Z : Matrix m m ℝ}
    (hZ : Z ∈ G.restrictedRootSpace 𝔞 μ) (hZ0 : Z ≠ 0) (X : 𝔞) :
    Z ∈ (G.dynamicParabolic (X : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule ↔ 0 ≤ μ X := by
  obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff,
    mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul hZG hZ0 (hZμ X)]

/-- If all nonzero elements of `𝔤_μ`, for a restricted root `μ`, lie in `V` under the same condition
`q`, then `𝔤_μ ≤ V` if and only if `q` holds. -/
private theorem restrictedRootSpace_le_iff {μ : Dual ℝ 𝔞} (hμ : μ ∈ G.restrictedRoots 𝔞)
    {V : Submodule ℝ (Matrix m m ℝ)} {q : Prop}
    (h : ∀ Z ∈ G.restrictedRootSpace 𝔞 μ, Z ≠ 0 → (Z ∈ V ↔ q)) :
    G.restrictedRootSpace 𝔞 μ ≤ V ↔ q := by
  obtain ⟨-, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
  refine ⟨fun hle ↦ (h Z hZ hZ0).1 (hle hZ), fun hq Y hY ↦ ?_⟩
  rcases eq_or_ne Y 0 with rfl | hY0
  · exact zero_mem _
  · exact (h Y hY hY0).2 hq

/-- **The Lie algebra of `N` is the sum of the positive restricted root spaces**: for a space `𝔞` of
commuting symmetric matrices in the Lie algebra of `G` and `H₀ ∈ 𝔞`, the Lie algebra of the dynamic
unipotent subgroup of `H₀` is the sum of the `𝔤_μ` with `μ H₀ > 0`. -/
theorem linearLieSubalgebra_dynamicUnipotent (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (H₀ : 𝔞) :
    (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule =
      ⨆ (μ : Dual ℝ 𝔞) (_ : 0 < μ H₀), G.restrictedRootSpace 𝔞 μ := by
  refine eq_iSup_restrictedRootSpace_of_forall_mem_iff hs hc
    ((LieSubalgebra.toSubmodule_le_toSubmodule _ _).2
      (linearLieSubalgebra_mono (dynamicUnipotent_le G _)))
    (fun H hH Z hZ ↦ ?_) fun μ Z hZ hZ0 ↦ mem_linearLieSubalgebra_dynamicUnipotent_iff hZ hZ0 H₀
  -- `exp (t H₀)` commutes with `H ∈ 𝔞`, so the conjugates of `H * Z - Z * H` tend to `0`.
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff,
    mem_linearLieAlgebra_dynamicUnipotent_iff] at hZ ⊢
  refine ⟨commutator_mem_linearLieAlgebra (hle H hH) hZ.1, ?_⟩
  have hcomm (t : ℝ) : Commute H (NormedSpace.exp (t • (H₀ : Matrix m m ℝ))) :=
    ((hc H hH H₀ H₀.property).smul_right t).exp_right
  have h := (hZ.2.const_mul H).sub (hZ.2.mul_const H)
  rw [mul_zero, zero_mul, sub_zero] at h
  refine h.congr fun t ↦ ?_
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, (hcomm (-t)).eq]
  simp only [mul_assoc, (hcomm t).eq]

/-- **The Lie algebra of the dynamic parabolic subgroup is the sum of the non-negative restricted
root spaces**: for a space `𝔞` of commuting symmetric matrices in the Lie algebra of `G` and
`X ∈ 𝔞`, the Lie algebra of the dynamic parabolic subgroup of `X` is the sum of the `𝔤_μ` with
`μ X ≥ 0`, including `𝔤_0`. -/
theorem linearLieSubalgebra_dynamicParabolic (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (X : 𝔞) :
    (G.dynamicParabolic (X : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule =
      ⨆ (μ : Dual ℝ 𝔞) (_ : 0 ≤ μ X), G.restrictedRootSpace 𝔞 μ := by
  refine eq_iSup_restrictedRootSpace_of_forall_mem_iff hs hc
    ((LieSubalgebra.toSubmodule_le_toSubmodule _ _).2
      (linearLieSubalgebra_mono (dynamicParabolic_le G _)))
    (fun H hH Z hZ ↦ ?_) fun μ Z hZ hZ0 ↦ mem_linearLieSubalgebra_dynamicParabolic_iff hZ hZ0 X
  -- `exp 𝔞` commutes with `X`, so `𝔞` lies in this Lie algebra.
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff] at hZ ⊢
  exact commutator_mem_linearLieAlgebra (mem_linearLieAlgebra_iff.2 fun t ↦
    dynamicLevi_le_dynamicParabolic G _ <|
      expUnit_smul_mem_dynamicLevi_of_commute (hle H hH) (hc H hH X X.property) t) hZ

/-- **The subgroups containing `N`**: for closed `G` and a space `𝔞` of commuting symmetric matrices
in its Lie algebra, a subgroup `Q` contains the dynamic unipotent subgroup of `H₀ ∈ 𝔞` if and only if
its Lie algebra contains `𝔤_μ` for every restricted root `μ` that is positive at `H₀`. -/
theorem dynamicUnipotent_le_iff_forall_restrictedRootSpace_le (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (hG : IsClosed (G : Set (GL m ℝ))) (H₀ : 𝔞) {Q : Subgroup (GL m ℝ)} :
    G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤ Q ↔ ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ →
      G.restrictedRootSpace 𝔞 μ ≤ Q.linearLieSubalgebra.toSubmodule := by
  have hN := linearLieSubalgebra_dynamicUnipotent hs hc hle H₀
  refine ⟨fun h μ _ hμ ↦ (le_iSup₂_of_le μ hμ le_rfl).trans <| hN.ge.trans <|
    (LieSubalgebra.toSubmodule_le_toSubmodule _ _).2 (linearLieSubalgebra_mono h), fun h u hu ↦ ?_⟩
  -- `u = exp Z` with `Z` in the sum of the `𝔤_μ`, `μ H₀ > 0`.
  obtain ⟨Z, hZ, rfl⟩ := (mem_dynamicUnipotent_iff_exists_expUnit hG
    (mem_linearLieAlgebra_iff.2 fun t ↦
      le_normalizer (mem_linearLieAlgebra_iff.1 (hle H₀ H₀.property) t))).1 hu
  have hNQ : (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule ≤
      Q.linearLieSubalgebra.toSubmodule := hN.le.trans (iSup₂_le fun μ hμ ↦ by
    by_cases hbot : G.restrictedRootSpace 𝔞 μ = ⊥
    · exact hbot.le.trans bot_le
    · exact h μ (mem_restrictedRoots.2 ⟨fun h0 ↦ by simp [h0] at hμ, hbot⟩) hμ)
  have hZQ := hNQ ((LieSubalgebra.mem_toSubmodule _).2 (mem_linearLieSubalgebra_iff.2 hZ))
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff] at hZQ
  exact expUnit_mem_of_mem_linearLieAlgebra hZQ

/-- **Comparison of the unipotent subgroups of two elements of `𝔞`**: for closed `G` and a space `𝔞`
of commuting symmetric matrices in its Lie algebra, the dynamic unipotent subgroup of `H₀` lies in
that of `H₁` if and only if every restricted root that is positive at `H₀` is positive at `H₁`. -/
theorem dynamicUnipotent_le_iff (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤ G.dynamicUnipotent (H₁ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 < μ H₁ :=
  (dynamicUnipotent_le_iff_forall_restrictedRootSpace_le hs hc hle hG H₀).trans <|
    forall₂_congr fun _ hμ ↦ imp_congr_right fun _ ↦ restrictedRootSpace_le_iff hμ
      fun _ hZ hZ0 ↦ mem_linearLieSubalgebra_dynamicUnipotent_iff hZ hZ0 H₁

/-- For closed `G` and a space `𝔞` of commuting symmetric matrices in its Lie algebra, two elements
of `𝔞` have the same dynamic unipotent subgroup if and only if the same restricted roots are
positive at both. -/
theorem dynamicUnipotent_eq_iff (hs : ∀ H ∈ 𝔞, H.IsSymm)
    (hc : ∀ H ∈ 𝔞, ∀ H' ∈ 𝔞, Commute H H') (hle : ∀ H ∈ 𝔞, H ∈ G.linearLieAlgebra)
    (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.dynamicUnipotent (H₀ : Matrix m m ℝ) = G.dynamicUnipotent (H₁ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, (0 < μ H₀ ↔ 0 < μ H₁) := by
  rw [le_antisymm_iff, dynamicUnipotent_le_iff hs hc hle hG, dynamicUnipotent_le_iff hs hc hle hG]
  exact ⟨fun h μ hμ ↦ ⟨h.1 μ hμ, h.2 μ hμ⟩, fun h ↦ ⟨fun μ hμ ↦ (h μ hμ).1, fun μ hμ ↦ (h μ hμ).2⟩⟩

/-! ### The minimal parabolic subgroup -/

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- If the group `P` of `H₀ ∈ 𝔞` lies in that of `H₁ ∈ 𝔞`, then every restricted root that is
positive at `H₀` is positive at `H₁`. The group `G` need not be closed. -/
theorem pos_of_minimalParabolic_le {H₀ H₁ : 𝔞}
    (hle : G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₁) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ G.restrictedRoots 𝔞) (h0 : 0 < μ H₀) : 0 < μ H₁ := by
  by_contra! h1
  obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
  obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
  -- If `μ H₁ ≤ 0`, then `exp (t Z)` lies in `P(H₁)` and in the dynamic parabolic subgroup of
  -- `-H₁`, so in `M * exp 𝔞`. Hence `Z` commutes with `𝔞`, and `μ = 0`.
  have hneg (t : ℝ) :
      TauCeti.expUnit (t • Z) ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic (-H₁) := by
    have h2 : (-(H₁ : Matrix m m ℝ)) * Z - Z * -(H₁ : Matrix m m ℝ) = (-μ H₁) • Z := by
      rw [neg_smul, ← hZμ H₁, neg_mul, mul_neg]
      abel
    exact dynamicParabolic_mono (le_top : G ≤ ⊤) _ (mem_linearLieAlgebra_iff.1
      ((mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul hZG hZ0 h2).2
        (neg_nonneg.2 h1)) t)
  refine hμ0 (eq_zero_of_forall_commute_of_mem_restrictedRootSpace hZ hZ0 fun H hH ↦
    TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ ?_)
  obtain ⟨k, hk, A, hA, hkA⟩ := h𝔞.exists_mul_expUnit_eq_of_mem_dynamicParabolic_neg
    H₁.property (hle (dynamicUnipotent_le_minimalParabolic G 𝔞 H₀
      (expUnit_smul_mem_dynamicUnipotent hZG h0 (hZμ H₀) t))) (hneg t)
  have h := (mem_dynamicLevi.1 (h𝔞.mul_expUnit_mem_dynamicLevi hH hk hA)).2
  rw [hkA, TauCeti.expUnit_coe] at h
  exact h.symm

/-- **Comparison of the minimal parabolic subgroups of two elements of `𝔞`**: for a closed `G`, the
group `P` of `H₀ ∈ 𝔞` lies in that of `H₁ ∈ 𝔞` if and only if every restricted root that is positive
at `H₀` is positive at `H₁`. -/
theorem minimalParabolic_le_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ H₁ : 𝔞) :
    G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₁ ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 < μ H₁ := by
  refine ⟨fun hle _ ↦ h𝔞.pos_of_minimalParabolic_le hle, fun h ↦ ?_⟩
  rw [minimalParabolic_def, minimalParabolic_def]
  exact sup_le_sup_left ((dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute h𝔞.mem_linearLieAlgebra hG
    H₀ H₁).2 h) _

/-- **The dynamic parabolic subgroups containing `P`**: for a closed `G` and `H₀, X ∈ 𝔞`, the group
`P` of `H₀` lies in the dynamic parabolic subgroup of `X` if and only if every restricted root that
is positive at `H₀` is non-negative at `X`. -/
theorem minimalParabolic_le_dynamicParabolic_iff (hG : IsClosed (G : Set (GL m ℝ))) (H₀ X : 𝔞) :
    G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic (X : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 ≤ μ X := by
  -- `M * exp 𝔞` commutes with `X`, so only `N` matters.
  have hPN : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic (X : Matrix m m ℝ) ↔
      G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤ G.dynamicParabolic (X : Matrix m m ℝ) := by
    refine ⟨(dynamicUnipotent_le_minimalParabolic G 𝔞 H₀).trans, fun h g hg ↦ ?_⟩
    obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic H₀.property).1 hg
    exact mul_mem (dynamicLevi_le_dynamicParabolic G _
      (h𝔞.mul_expUnit_mem_dynamicLevi X.property hk hH)) (h hu)
  rw [hPN, dynamicUnipotent_le_iff_forall_restrictedRootSpace_le h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra hG]
  exact forall₂_congr fun _ hμ ↦ imp_congr_right fun _ ↦ restrictedRootSpace_le_iff hμ
    fun _ hZ hZ0 ↦ mem_linearLieSubalgebra_dynamicParabolic_iff hZ hZ0 X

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
theorem minimalParabolic_neg_ne {H₀ : Matrix m m ℝ} (hH₀ : G.IsRegularElement 𝔞 H₀)
    (hroots : (G.restrictedRoots 𝔞).Nonempty) :
    G.minimalParabolic 𝔞 (-H₀) ≠ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨μ, hμ⟩ := hroots
  have h0 := (isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra ⟨H₀, hH₀.mem⟩).1 hH₀ μ hμ
  have hneg : ((-⟨H₀, hH₀.mem⟩ : 𝔞) : Matrix m m ℝ) = -H₀ := Submodule.coe_neg _ _
  intro h
  rw [← hneg] at h
  rcases h0.lt_or_gt with h1 | h1
  · exact h1.not_gt (h𝔞.pos_of_minimalParabolic_le (H₀ := -⟨H₀, hH₀.mem⟩)
      (H₁ := ⟨H₀, hH₀.mem⟩) h.le hμ (by rwa [map_neg, neg_pos]))
  · have h2 := h𝔞.pos_of_minimalParabolic_le (H₀ := ⟨H₀, hH₀.mem⟩)
      (H₁ := -⟨H₀, hH₀.mem⟩) h.ge hμ h1
    rw [map_neg, neg_pos] at h2
    exact h1.not_gt h2

/-! ### The minimal parabolic subgroups containing `exp 𝔞` -/

/-- **Rank one**: if `𝔞` has dimension one, the minimal parabolic subgroups of `G` containing
`exp 𝔞` are those of `H₀` and `-H₀`, for `H₀ ∈ 𝔞` regular. Both also contain
`M = G.orthogonalCentralizer 𝔞`, by `Subgroup.orthogonalCentralizer_le_minimalParabolic`, so they
are the minimal parabolic subgroups containing `M * exp 𝔞`. For transpose-stable `G` the second is
the image of the first under the inverse transpose, by
`Subgroup.map_inverseTranspose_minimalParabolic`. -/
theorem setOf_minimalParabolic_eq_pair {H₀ : Matrix m m ℝ}
    (hG : IsClosed (G : Set (GL m ℝ))) (hH₀ : G.IsRegularElement 𝔞 H₀) (hdim : finrank ℝ 𝔞 = 1) :
    {P : Subgroup (GL m ℝ) | (∃ 𝔞' H₀', G.IsMaximalAbelianSymmetric 𝔞' ∧
        G.IsRegularElement 𝔞' H₀' ∧ P = G.minimalParabolic 𝔞' H₀') ∧
      ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ P} =
      {G.minimalParabolic 𝔞 H₀, G.minimalParabolic 𝔞 (-H₀)} := by
  ext P
  constructor
  · rintro ⟨⟨𝔞', H₁, h𝔞', hH₁, rfl⟩, hexp⟩
    obtain rfl := h𝔞.eq_of_forall_expUnit_mem_minimalParabolic h𝔞' hH₁.mem hexp
    have heq {H₂ : Matrix m m ℝ} (hH₂ : G.IsRegularElement 𝔞 H₂) :=
      h𝔞.minimalParabolic_eq_iff hG ⟨H₁, hH₁.mem⟩ ⟨H₂, hH₂.mem⟩
    rcases (G.restrictedRoots 𝔞).eq_empty_or_nonempty with h0 | ⟨μ, hμ⟩
    · exact Or.inl ((heq hH₀).2 (by simp [h0]))
    · -- `H₁ = c • H₀` with `c ≠ 0`.
      have hiff := isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
        h𝔞.mem_linearLieAlgebra
      have hne := (hiff ⟨H₀, hH₀.mem⟩).1 hH₀ μ hμ
      have hne₁ := (hiff ⟨H₁, hH₁.mem⟩).1 hH₁ μ hμ
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨H₀, hH₀.mem⟩ : 𝔞)
        fun h ↦ hne (by rw [h, map_zero])).1 hdim ⟨H₁, hH₁.mem⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hne₁ (by rw [← hc, zero_smul, map_zero])
      rcases hc0.lt_or_gt with hneg | hpos
      · refine Or.inr ((heq hH₀.neg).2 fun ν _ ↦ ?_)
        have h1 : (⟨-H₀, hH₀.neg.mem⟩ : 𝔞) = -⟨H₀, hH₀.mem⟩ := by ext1; simp
        rw [← hc, h1, map_smul, map_neg, smul_pos_iff_of_neg_left hneg, neg_pos]
      · refine Or.inl ((heq hH₀).2 fun ν _ ↦ ?_)
        rw [← hc, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left hpos]
  · rintro (rfl | rfl)
    · exact ⟨⟨𝔞, H₀, h𝔞, hH₀, rfl⟩, fun H hH ↦ expUnit_mem_minimalParabolic hH⟩
    · exact ⟨⟨𝔞, -H₀, h𝔞, hH₀.neg, rfl⟩, fun H hH ↦ expUnit_mem_minimalParabolic hH⟩

/-- **Rank one**: if `𝔞` has dimension one and `G` has a restricted root, exactly two minimal
parabolic subgroups of `G` contain `exp 𝔞`. Both also contain `M = G.orthogonalCentralizer 𝔞`, by
`Subgroup.orthogonalCentralizer_le_minimalParabolic`. -/
theorem ncard_setOf_minimalParabolic
    (hG : IsClosed (G : Set (GL m ℝ))) (hdim : finrank ℝ 𝔞 = 1)
    (hroots : (G.restrictedRoots 𝔞).Nonempty) :
    {P : Subgroup (GL m ℝ) | (∃ 𝔞' H₀', G.IsMaximalAbelianSymmetric 𝔞' ∧
        G.IsRegularElement 𝔞' H₀' ∧ P = G.minimalParabolic 𝔞' H₀') ∧
      ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ P}.ncard = 2 := by
  obtain ⟨H₀, hH₀⟩ := h𝔞.exists_isRegularElement
  rw [h𝔞.setOf_minimalParabolic_eq_pair hG hH₀ hdim]
  exact Set.ncard_pair (h𝔞.minimalParabolic_neg_ne hH₀ hroots).symm

end IsMaximalAbelianSymmetric

end Subgroup
