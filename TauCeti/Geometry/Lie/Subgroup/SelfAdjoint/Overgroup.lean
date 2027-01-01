/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ComponentCondition
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Geometry.Lie.Subgroup.DynamicUnipotent
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Bruhat
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Chamber
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The subgroups containing the minimal parabolic subgroup

Let `G` be a closed subgroup of `GL m ℝ`, stable under transposition and satisfying the component
condition (`Subgroup.LinearComponentCondition`). Let `𝔞` be a maximal abelian subspace of the
symmetric part of its Lie algebra `𝔤`, let `H₀ ∈ 𝔞` be a regular element, and put
`P = G.minimalParabolic 𝔞 H₀`. This file shows that every subgroup `Q` of `G` containing `P` is the
dynamic parabolic subgroup `G.dynamicParabolic X` of some `X ∈ 𝔞`, and that, among the `X ∈ 𝔞` with
`P ≤ G.dynamicParabolic X`, this group determines and is determined by the centralizer of `X` in
`𝔤`. In particular every such `Q` is closed.

The comparison through centralizers fails without the component condition. For `G = O(1, 1)` the
line `𝔞` is the whole Lie algebra, so `0` and a nonzero `Y ∈ 𝔞` have the same centralizer in `𝔤`,
but the dynamic parabolic subgroup of `0` is `G` and that of `Y` has index two in `G`.

## The proof

Let `W_Q` be the group of the actions on `𝔞` of the elements of `Q ∩ N_K(𝔞)`. By the component
condition it lies in the finite group `W(Σ)`. Let `X` be the sum of the `w H₀` with `w ∈ W_Q`, which
is fixed by `W_Q`. For `w ∈ W_Q`, `Q` contains the dynamic unipotent subgroup `N` of `w H₀`. If a
restricted root `μ` takes values of opposite signs at `H₀` and `w H₀`, then a root vector `Z` of `μ`
and its transpose lie in the Lie algebra of `Q`, and the reflection in `μ`, which is the action of
some `exp (c (Z - Zᵀ))`, lies in `W_Q`. Otherwise `μ H₀` and `μ X` are nonzero of the same sign. So
`P` lies in the dynamic parabolic subgroup of `X`, and `W_Q` contains the reflections in all
restricted roots vanishing at `X`. These generate the stabilizer of `X` in `W(Σ)`
(`Subgroup.IsMaximalAbelianSymmetric.mem_of_mem_restrictedWeylGroup_of_apply_eq_self`). By the
Bruhat decomposition, `Q` and `G.dynamicParabolic X` are the unions of the double cosets `P * k * P`
over the `k ∈ N_K(𝔞)` acting by `W_Q`, and by this stabilizer, so they are equal. For `X = H₀` the
stabilizer is trivial, as no restricted root vanishes at `H₀`, and `G.dynamicParabolic H₀ = P`.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.dynamicParabolic_eq_minimalParabolic`: the dynamic parabolic
  subgroup of `H₀` is `P`.
* `Subgroup.IsMaximalAbelianSymmetric.exists_eq_dynamicParabolic_of_le`: every subgroup of `G`
  containing `P` is the dynamic parabolic subgroup of an element of `𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.dynamicParabolic_le_iff`,
  `Subgroup.IsMaximalAbelianSymmetric.dynamicParabolic_eq_iff`: comparison of two dynamic parabolic
  subgroups containing `P` through the centralizers in `𝔤`.
* `Subgroup.IsMaximalAbelianSymmetric.isClosed_of_minimalParabolic_le`: a subgroup of `G` containing
  `P` is closed.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §7.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

open scoped Matrix.Norms.L2Operator Pointwise

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)}

/-- The group `W_Q` of the actions on `𝔞` of the elements of `Q ∩ N_K(𝔞)`. -/
private abbrev normalizerImage (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ))
    (Q : Subgroup (GL m ℝ)) : Subgroup (𝔞 ≃ₗ[ℝ] 𝔞) :=
  (Q.subgroupOf (G.orthogonalNormalizer 𝔞)).map (G.orthogonalNormalizerToLinearEquiv 𝔞)

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- If a root vector of `μ` and its transpose lie in the Lie algebra of `Q`, then the reflection in
`μ` lies in `W_Q`. -/
private theorem reflection_mem_normalizerImage {Q : Subgroup (GL m ℝ)} (hQ : Q ≤ G)
    {μ : Dual ℝ 𝔞} (hμ : μ ≠ 0) {Z : Matrix m m ℝ} (hZ0 : Z ≠ 0)
    (hZμ : ∀ H : 𝔞, (H : Matrix m m ℝ) * Z - Z * H = μ H • Z)
    (hZ : Z ∈ Q.linearLieAlgebra) (hZT : Zᵀ ∈ Q.linearLieAlgebra) :
    reflection (LinearMap.BilinForm.apply_coroot
      (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic) hμ) ∈ normalizerImage G 𝔞 Q := by
  have hmono {A : Matrix m m ℝ} (hA : A ∈ Q.linearLieAlgebra) : A ∈ G.linearLieAlgebra :=
    mem_linearLieAlgebra_iff.2 fun t ↦ hQ (mem_linearLieAlgebra_iff.1 hA t)
  obtain ⟨c, k, hkc, -, hk⟩ := h𝔞.exists_orthogonalNormalizerRepresentation_eq_reflection hμ
    (hmono hZ) (hmono hZT) hZ0 hZμ
  have hsub : Z - Zᵀ ∈ Q.linearLieAlgebra := by
    simpa [sub_eq_add_neg] using add_mem_linearLieAlgebra hZ (neg_mem_linearLieAlgebra hZT)
  exact mem_map.2 ⟨k, mem_subgroupOf.2 (hkc ▸ mem_linearLieAlgebra_iff.1 hsub c),
    LinearEquiv.toLinearMap_injective ((coe_orthogonalNormalizerToLinearEquiv k).trans hk)⟩

omit h𝔞 in
/-- If `Q` contains `P` and `w ∈ W_Q`, then `Q` contains the dynamic unipotent subgroup of
`w H₀`. -/
private theorem dynamicUnipotent_apply_le {Q : Subgroup (GL m ℝ)} {H₀ : 𝔞}
    (hPQ : G.minimalParabolic 𝔞 H₀ ≤ Q) {w : 𝔞 ≃ₗ[ℝ] 𝔞} (hw : w ∈ normalizerImage G 𝔞 Q) :
    G.dynamicUnipotent (w H₀ : Matrix m m ℝ) ≤ Q := by
  obtain ⟨k, hk, rfl⟩ := mem_map.1 hw
  rw [mem_subgroupOf] at hk
  rw [orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_eq_smul,
    dynamicUnipotent_smul (le_normalizer (mem_orthogonalNormalizer.1 k.property).1),
    conjAct_smul_eq_map, MulEquiv.toMonoidHom_eq_coe, TauCeti.map_conj_eq_conj_smul]
  exact conj_smul_le_of_le ((dynamicUnipotent_le_minimalParabolic G 𝔞 H₀).trans hPQ) ⟨k, hk⟩

/-- **The element `X` attached to a subgroup `Q` containing `P`**: some `X ∈ 𝔞` fixed by `W_Q` is
non-negative at the restricted roots positive at `H₀`, and `W_Q` contains the reflection in every
restricted root vanishing at `X`. -/
private theorem exists_forall_reflection_mem
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ : 𝔞}
    (hH₀ : G.IsRegularElement 𝔞 H₀) {Q : Subgroup (GL m ℝ)} (hQ : Q ≤ G)
    (hPQ : G.minimalParabolic 𝔞 H₀ ≤ Q) [Finite (normalizerImage G 𝔞 Q)] :
    ∃ X : 𝔞, (∀ w ∈ normalizerImage G 𝔞 Q, w X = X) ∧
      (∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 ≤ μ X) ∧
      ∀ (μ : Dual ℝ 𝔞) (hμ : μ ∈ G.restrictedRoots 𝔞), μ X = 0 →
        reflection (LinearMap.BilinForm.apply_coroot
          (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic)
          (mem_restrictedRoots.1 hμ).1) ∈ normalizerImage G 𝔞 Q := by
  have := Fintype.ofFinite (normalizerImage G 𝔞 Q)
  let ρ : Representation ℝ (normalizerImage G 𝔞 Q) 𝔞 :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (normalizerImage G 𝔞 Q).subtype
  have hX : ρ.norm H₀ = ∑ w : normalizerImage G 𝔞 Q, (w : 𝔞 ≃ₗ[ℝ] 𝔞) H₀ := by
    simp [ρ, Representation.norm]
  set X : 𝔞 := ρ.norm H₀
  have hfix (w : 𝔞 ≃ₗ[ℝ] 𝔞) (hw : w ∈ normalizerImage G 𝔞 Q) : w X = X := by
    simpa [ρ] using ρ.self_norm_apply ⟨w, hw⟩ H₀
  have hreg := (isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra H₀).1 hH₀
  -- A reflection outside `W_Q` comes from a root with the same sign at `H₀` and at every `w H₀`.
  have hsign (μ : Dual ℝ 𝔞) (hμ : μ ∈ G.restrictedRoots 𝔞)
      (hr : reflection (LinearMap.BilinForm.apply_coroot
        (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic)
        (mem_restrictedRoots.1 hμ).1) ∉ normalizerImage G 𝔞 Q) : 0 < μ H₀ * μ X := by
    obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
    obtain ⟨hZTG, hZTμ⟩ := mem_restrictedRootSpace.1
      ((transpose_mem_restrictedRootSpace_neg_iff hstar h𝔞.isSymm).2 hZ)
    have hmem {w : 𝔞 ≃ₗ[ℝ] 𝔞} (hw : w ∈ normalizerImage G 𝔞 Q) {A : Matrix m m ℝ}
        (hA : A ∈ G.linearLieAlgebra) {c : ℝ} (hc : 0 < c)
        (hAc : (w H₀ : Matrix m m ℝ) * A - A * (w H₀ : Matrix m m ℝ) = c • A) :
        A ∈ Q.linearLieAlgebra :=
      mem_linearLieAlgebra_iff.2 fun t ↦ dynamicUnipotent_apply_le hPQ hw
        (expUnit_smul_mem_dynamicUnipotent hA hc hAc t)
    have hnonneg (w : normalizerImage G 𝔞 Q) : 0 ≤ μ H₀ * μ ((w : 𝔞 ≃ₗ[ℝ] 𝔞) H₀) := by
      by_contra! hneg
      have h1 := one_mem (normalizerImage G 𝔞 Q)
      refine hr ?_
      rcases mul_neg_iff.1 hneg with ⟨h0, hw⟩ | ⟨h0, hw⟩
      · exact h𝔞.reflection_mem_normalizerImage hQ hμ0 hZ0 hZμ
          (hmem h1 hZG h0 (hZμ H₀)) (hmem w.property hZTG (by simpa using hw) (hZTμ _))
      · exact h𝔞.reflection_mem_normalizerImage hQ hμ0 hZ0 hZμ
          (hmem w.property hZG hw (hZμ _)) (hmem h1 hZTG (by simpa using h0) (hZTμ H₀))
    rw [hX, map_sum, Finset.mul_sum]
    exact Finset.sum_pos' (fun w _ ↦ hnonneg w)
      ⟨1, Finset.mem_univ _, by simpa using mul_self_pos.2 (hreg μ hμ)⟩
  refine ⟨X, hfix, fun μ hμ h0 ↦ ?_, fun μ hμ hμX ↦ ?_⟩
  · have hμ0 := (mem_restrictedRoots.1 hμ).1
    by_cases hr : reflection (LinearMap.BilinForm.apply_coroot
        (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic) hμ0) ∈ normalizerImage G 𝔞 Q
    · -- The reflection in `μ` fixes `X`, so `μ X = 0`.
      have h1 := congrArg μ (hfix _ hr)
      rw [reflection_apply, map_sub, map_smul, LinearMap.BilinForm.apply_coroot hμ0,
        smul_eq_mul] at h1
      linarith
    · exact ((pos_iff_pos_of_mul_pos (hsign μ hμ hr)).1 h0).le
  · by_contra hr
    simpa [hμX] using hsign μ hμ hr

section

variable (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
  (hcomp : G.LinearComponentCondition 𝔞) {H₀ : Matrix m m ℝ} (hH₀ : G.IsRegularElement 𝔞 H₀)
include hG hstar hcomp hH₀

/-- If the dynamic parabolic subgroup of `X` contains `P`, a group `Q` containing `P` contains it as
soon as `W_Q` contains the reflection in every restricted root vanishing at `X`. -/
private theorem dynamicParabolic_le_of_forall_reflection_mem {X : 𝔞}
    (hPX : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic (X : Matrix m m ℝ))
    {Q : Subgroup (GL m ℝ)} (hPQ : G.minimalParabolic 𝔞 H₀ ≤ Q)
    (h : ∀ (μ : Dual ℝ 𝔞) (hμ : μ ∈ G.restrictedRoots 𝔞), μ X = 0 →
      reflection (LinearMap.BilinForm.apply_coroot
        (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic)
        (mem_restrictedRoots.1 hμ).1) ∈ normalizerImage G 𝔞 Q) :
    G.dynamicParabolic (X : Matrix m m ℝ) ≤ Q := by
  have hexp := hcomp.expUnit_smul_mem hG hstar
  intro g hg
  obtain ⟨k, hk, hkX, hgk⟩ := (h𝔞.mem_dynamicParabolic_iff_exists_mem_doubleCoset hG hstar hexp hH₀
    (h𝔞.isSymm X X.property) hPX).1 hg
  -- `k` acts by an element of `W(Σ)` fixing `X`, so by one of `W_Q`, and `Q` contains the
  -- kernel `M` of the action.
  have hkW : G.orthogonalNormalizerToLinearEquiv 𝔞 ⟨k, hk⟩ ∈ normalizerImage G 𝔞 Q :=
    h𝔞.mem_of_mem_restrictedWeylGroup_of_apply_eq_self
      (fun _ ↦ transpose_mem_linearLieAlgebra_l2_opNorm hstar) h
      (((h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp).1 hcomp).le ⟨⟨k, hk⟩, rfl⟩)
      (orthogonalNormalizerToLinearEquiv_apply_eq_self_iff.2 hkX)
  have hker : (G.orthogonalNormalizerToLinearEquiv 𝔞).ker ≤
      Q.subgroupOf (G.orthogonalNormalizer 𝔞) :=
    (ker_orthogonalNormalizerToLinearEquiv G 𝔞).trans_le
      (subgroupOf_mono _ ((orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀).trans hPQ))
  rw [← mem_comap, comap_map_eq_self hker, mem_subgroupOf] at hkW
  exact Submonoid.mem_of_mem_doubleCoset (Δ := Q.toSubmonoid) hPQ hPQ hkW hgk

/-- **Under the component condition the dynamic parabolic subgroup of a regular element is the
minimal parabolic subgroup**: let `G` be a closed transpose-stable subgroup of `GL m ℝ` satisfying
the component condition, and let `H₀ ∈ 𝔞` be regular. -/
theorem dynamicParabolic_eq_minimalParabolic : G.dynamicParabolic H₀ = G.minimalParabolic 𝔞 H₀ := by
  have hP := h𝔞.minimalParabolic_le_dynamicParabolic hH₀.mem
  lift H₀ to 𝔞 using hH₀.mem
  exact le_antisymm (h𝔞.dynamicParabolic_le_of_forall_reflection_mem hG hstar hcomp hH₀ hP le_rfl
    fun μ hμ h0 ↦ absurd h0 ((isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm
      h𝔞.commute h𝔞.mem_linearLieAlgebra H₀).1 hH₀ μ hμ)) hP

/-- **The subgroups containing the minimal parabolic subgroup are dynamic parabolic subgroups**: let
`G` be a closed transpose-stable subgroup of `GL m ℝ` satisfying the component condition, and let
`H₀ ∈ 𝔞` be regular. Every subgroup `Q` of `G` containing the minimal parabolic subgroup of `H₀` is
the dynamic parabolic subgroup of some `X ∈ 𝔞`. -/
theorem exists_eq_dynamicParabolic_of_le {Q : Subgroup (GL m ℝ)} (hQ : Q ≤ G)
    (hPQ : G.minimalParabolic 𝔞 H₀ ≤ Q) : ∃ X ∈ 𝔞, Q = G.dynamicParabolic X := by
  have hexp := hcomp.expUnit_smul_mem hG hstar
  lift H₀ to 𝔞 using hH₀.mem
  have hW : normalizerImage G 𝔞 Q ≤ G.restrictedWeylGroup 𝔞 :=
    (map_le_range _ _).trans
      ((h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp).1 hcomp).le
  have hstar' (X : Matrix m m ℝ) (hX : X ∈ G.linearLieAlgebra) : Xᵀ ∈ G.linearLieAlgebra :=
    transpose_mem_linearLieAlgebra_l2_opNorm hstar hX
  have := h𝔞.finite_restrictedWeylGroup hstar'
  have := Finite.of_injective _ (inclusion_injective hW)
  obtain ⟨X, hfix, hpos, hX⟩ := h𝔞.exists_forall_reflection_mem hstar' hH₀ hQ hPQ
  have hPX := (minimalParabolic_le_dynamicParabolic_iff h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra hG H₀ X).2 hpos
  refine ⟨X, X.property, le_antisymm (fun g hg ↦ ?_)
    (h𝔞.dynamicParabolic_le_of_forall_reflection_mem hG hstar hcomp hH₀ hPX hPQ hX)⟩
  obtain ⟨k, hk, hkQ, hgk⟩ :=
    (h𝔞.mem_iff_exists_mem_doubleCoset_of_minimalParabolic_le hG hstar hexp hH₀ hQ hPQ).1 hg
  -- `k ∈ Q` acts by an element of `W_Q`, which fixes `X`.
  exact (h𝔞.mem_dynamicParabolic_iff_exists_mem_doubleCoset hG hstar hexp hH₀
    (h𝔞.isSymm X X.property) hPX).2 ⟨k, hk,
      (orthogonalNormalizerToLinearEquiv_apply_eq_self_iff (k := ⟨k, hk⟩)).1
        (hfix _ (mem_map.2 ⟨⟨k, hk⟩, mem_subgroupOf.2 hkQ, rfl⟩)), hgk⟩

/-- Under the component condition, every subgroup of `G` containing the minimal parabolic subgroup
of a regular element of `𝔞` is closed. -/
theorem isClosed_of_minimalParabolic_le {Q : Subgroup (GL m ℝ)} (hQ : Q ≤ G)
    (hPQ : G.minimalParabolic 𝔞 H₀ ≤ Q) : IsClosed (Q : Set (GL m ℝ)) := by
  obtain ⟨X, hX, rfl⟩ := h𝔞.exists_eq_dynamicParabolic_of_le hG hstar hcomp hH₀ hQ hPQ
  exact isClosed_dynamicParabolic hG (h𝔞.isSymm X hX)

/-- **Comparison of the dynamic parabolic subgroups containing `P`**: let `G` be a closed
transpose-stable subgroup of `GL m ℝ` satisfying the component condition. Let `X, Y ∈ 𝔞` be
such that their dynamic parabolic subgroups contain the minimal parabolic subgroup of a regular
`H₀ ∈ 𝔞`. Then that of `X` lies in that of `Y` if and only if the elements of the Lie algebra of `G`
commuting with `X` commute with `Y`. -/
theorem dynamicParabolic_le_iff {X Y : Matrix m m ℝ} (hX : X ∈ 𝔞) (hY : Y ∈ 𝔞)
    (hPX : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic X)
    (hPY : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic Y) :
    G.dynamicParabolic X ≤ G.dynamicParabolic Y ↔
      ∀ Z ∈ G.linearLieAlgebra, Commute Z X → Commute Z Y := by
  constructor
  · -- The Levi subgroup of `X` is the intersection of `G.dynamicParabolic X` with its transpose.
    intro h Z hZ hZX
    have hθ (g : GL m ℝ) (hg : g ∈ G) := inverseTranspose_mem_of_star_mem hstar hg
    have hL : G.dynamicLevi X ≤ G.dynamicLevi Y := by
      rw [← dynamicParabolic_inf_map_inverseTranspose hθ (h𝔞.isSymm X hX),
        ← dynamicParabolic_inf_map_inverseTranspose hθ (h𝔞.isSymm Y hY)]
      exact inf_le_inf h (map_mono h)
    refine (TauCeti.forall_commute_exp_smul_iff.1 fun t ↦ ?_).symm
    rw [← TauCeti.expUnit_coe]
    exact (mem_dynamicLevi.1 (hL (expUnit_smul_mem_dynamicLevi_of_commute hZ hZX t))).2.symm
  · intro h
    lift X to 𝔞 using hX
    lift Y to 𝔞 using hY
    refine h𝔞.dynamicParabolic_le_of_forall_reflection_mem hG hstar hcomp hH₀ hPX hPY
      fun μ hμ hμX ↦ ?_
    -- As `μ Y = 0`, a root vector of `μ` and its transpose lie in the Lie algebra of
    -- `G.dynamicParabolic Y`.
    obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
    obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
    have hμY := (apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 Y).2
      (h Z hZG ((apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 X).1 hμX).symm).symm
    obtain ⟨hZTG, hZTμ⟩ := mem_restrictedRootSpace.1
      ((transpose_mem_restrictedRootSpace_neg_iff
        (fun _ ↦ transpose_mem_linearLieAlgebra_l2_opNorm hstar) h𝔞.isSymm).2 hZ)
    exact h𝔞.reflection_mem_normalizerImage (dynamicParabolic_le _ _) hμ0 hZ0 hZμ
      ((mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul hZG hZ0 (hZμ Y)).2 hμY.ge)
      ((mem_linearLieAlgebra_dynamicParabolic_iff_of_commutator_eq_smul hZTG
        (transpose_eq_zero.not.2 hZ0) (hZTμ Y)).2 (by simp [hμY]))

/-- **The dynamic parabolic subgroups containing `P` are determined by centralizers**: let `G` be a
closed transpose-stable subgroup of `GL m ℝ` satisfying the component condition. Let `X, Y ∈ 𝔞`
be such that their dynamic parabolic subgroups contain the minimal parabolic subgroup of a regular
`H₀ ∈ 𝔞`. These are equal if and only if `X` and `Y` commute with the same elements of the Lie
algebra of `G`. -/
theorem dynamicParabolic_eq_iff {X Y : Matrix m m ℝ} (hX : X ∈ 𝔞) (hY : Y ∈ 𝔞)
    (hPX : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic X)
    (hPY : G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic Y) :
    G.dynamicParabolic X = G.dynamicParabolic Y ↔
      ∀ Z ∈ G.linearLieAlgebra, (Commute Z X ↔ Commute Z Y) := by
  rw [le_antisymm_iff, h𝔞.dynamicParabolic_le_iff hG hstar hcomp hH₀ hX hY hPX hPY,
    h𝔞.dynamicParabolic_le_iff hG hstar hcomp hH₀ hY hX hPY hPX]
  exact ⟨fun h Z hZ ↦ ⟨h.1 Z hZ, h.2 Z hZ⟩, fun h ↦ ⟨fun Z hZ ↦ (h Z hZ).1, fun Z hZ ↦ (h Z hZ).2⟩⟩

end

end IsMaximalAbelianSymmetric

end Subgroup
