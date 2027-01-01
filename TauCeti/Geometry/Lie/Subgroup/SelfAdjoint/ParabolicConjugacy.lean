/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Chamber
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Geometry.Lie.Subgroup.Conjugation
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Conjugacy of minimal parabolic subgroups

Let `G` be a closed transpose-stable subgroup of `GL m ℝ`, with orthogonal part
`K = G ⊓ unitarySubgroup (GL m ℝ)`. A pair of a maximal abelian subspace `𝔞` of the symmetric part
of the Lie algebra and a regular element `H₀ ∈ 𝔞` gives a minimal parabolic subgroup
`P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`). This file proves that any two such pairs are
conjugate, in the sense that some `k` in the identity component of `K` carries one subspace onto the
other and one group `P` onto the other. No connectedness of `G` is assumed. It also determines which
elements of the normalizer `N_K(𝔞)` carry `N`, or `P`, into itself.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.exists_smul_minimalParabolic_eq`,
  `Subgroup.IsMaximalAbelianSymmetric.exists_conj_minimalParabolic`: conjugacy of the pairs
  `(𝔞, P)`, for the action by conjugation and in terms of matrix products.
* `Subgroup.IsMaximalAbelianSymmetric.smul_dynamicUnipotent_le_iff`: `k ∈ N_K(𝔞)` satisfies
  `k N k⁻¹ ⊆ N` if and only if it keeps positive the restricted roots positive at `H₀`;
  `Subgroup.IsMaximalAbelianSymmetric.smul_minimalParabolic_le_iff`: this is equivalent to
  `k P k⁻¹ ⊆ P`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §5 and Ch. VII §7.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Pointwise

open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 𝔞' : Submodule ℝ (Matrix m m ℝ)} {H₀ H₀' : Matrix m m ℝ}

namespace IsMaximalAbelianSymmetric

/-- **Conjugacy of minimal parabolic subgroups under `K⁰`**: for a closed transpose-stable `G` and
regular elements `H₀`, `H₀'` of maximal abelian subspaces `𝔞`, `𝔞'` of the symmetric part of its Lie
algebra, some `k` in the identity component of `G ⊓ unitarySubgroup (GL m ℝ)` carries `𝔞` onto `𝔞'`
and the minimal parabolic subgroup of `(𝔞, H₀)` onto that of `(𝔞', H₀')`. -/
theorem exists_smul_minimalParabolic_eq (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞') (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hH₀ : G.IsRegularElement 𝔞 H₀)
    (hH₀' : G.IsRegularElement 𝔞' H₀') :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      ConjAct.toConjAct k • 𝔞 = 𝔞' ∧
        ConjAct.toConjAct k • G.minimalParabolic 𝔞 H₀ = G.minimalParabolic 𝔞' H₀' := by
  obtain ⟨k, hk, hk𝔞, hkH, h⟩ :=
    h𝔞.exists_smul_eq_and_forall_restrictedRoots_apply_pos_iff h𝔞' hG hstar hH₀ hH₀'
  obtain ⟨hkG, hkU⟩ := mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)
  refine ⟨k, hk, hk𝔞, ?_⟩
  rw [← minimalParabolic_smul (le_normalizer hkG) hkU, hk𝔞]
  exact (h𝔞'.minimalParabolic_eq_iff hG ⟨_, hkH⟩ ⟨H₀', hH₀'.mem⟩).2 h

/-- **Conjugacy of minimal parabolic subgroups under `K⁰`, in terms of matrix products**: some `k`
in the identity component of `G ⊓ unitarySubgroup (GL m ℝ)` satisfies `k * 𝔞 * kᵀ ⊆ 𝔞'` and
`kᵀ * 𝔞' * k ⊆ 𝔞`, and `g` lies in the minimal parabolic subgroup of `(𝔞', H₀')` if and only if
`k⁻¹ * g * k` lies in that of `(𝔞, H₀)`. -/
theorem exists_conj_minimalParabolic (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞') (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G) (hH₀ : G.IsRegularElement 𝔞 H₀)
    (hH₀' : G.IsRegularElement 𝔞' H₀') :
    ∃ k ∈ (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne,
      (∀ H ∈ 𝔞, (k : Matrix m m ℝ) * H * (k : Matrix m m ℝ)ᵀ ∈ 𝔞') ∧
      (∀ H ∈ 𝔞', (k : Matrix m m ℝ)ᵀ * H * (k : Matrix m m ℝ) ∈ 𝔞) ∧
      ∀ g : GL m ℝ, g ∈ G.minimalParabolic 𝔞' H₀' ↔ k⁻¹ * g * k ∈ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨k, hk, hk𝔞, hkP⟩ := h𝔞.exists_smul_minimalParabolic_eq h𝔞' hG hstar hH₀ hH₀'
  have hkU := (mem_inf.1 (ambientConnectedComponentOfOne_le _ hk)).2
  refine ⟨k, hk, fun H hH ↦ ?_, fun H hH ↦ ?_, fun g ↦ ?_⟩
  · rw [← TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hkU, ← hk𝔞]
    exact Submodule.smul_mem_pointwise_smul _ _ _ hH
  · rwa [← hk𝔞, Submodule.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv,
      TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hkU] at hH
  · rw [← hkP, mem_conjAct_smul_iff]

/-! ### The stabilizers of `N` and `P` in `N_K(𝔞)` -/

/-- **The stabilizer of `N`**: for `H₀ ∈ 𝔞` and `k ∈ N_K(𝔞)`, `k * N * k⁻¹ ⊆ N` for
`N = G.dynamicUnipotent H₀` if and only if the restricted roots positive at `H₀` are positive at
`k * H₀ * kᵀ`. -/
theorem smul_dynamicUnipotent_le_iff (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (H₀ : 𝔞) (k : G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct (k : GL m ℝ) • G.dynamicUnipotent (H₀ : Matrix m m ℝ) ≤
        G.dynamicUnipotent (H₀ : Matrix m m ℝ) ↔
      ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ →
        0 < μ (G.orthogonalNormalizerRepresentation 𝔞 k H₀) := by
  rw [← dynamicUnipotent_smul (le_normalizer (mem_orthogonalNormalizer.1 k.property).1),
    ← coe_orthogonalNormalizerRepresentation_eq_smul, dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute
      (fun H hH ↦ mem_linearLieAlgebra_normalizer (h𝔞.mem_linearLieAlgebra H hH)) hG,
    forall_restrictedRoots_pos_orthogonalNormalizerRepresentation_iff]

/-- **The stabilizer of `P` in `N_K(𝔞)`**: for `H₀ ∈ 𝔞` and `k ∈ N_K(𝔞)`, `k * P * k⁻¹ ⊆ P` for
the minimal parabolic subgroup `P` of `(𝔞, H₀)` if and only if `k * N * k⁻¹ ⊆ N` for its unipotent
part `N = G.dynamicUnipotent H₀`. -/
theorem smul_minimalParabolic_le_iff (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (hH₀ : H₀ ∈ 𝔞) {k : GL m ℝ}
    (hk : k ∈ G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct k • G.minimalParabolic 𝔞 H₀ ≤ G.minimalParabolic 𝔞 H₀ ↔
      ConjAct.toConjAct k • G.dynamicUnipotent H₀ ≤ G.dynamicUnipotent H₀ := by
  obtain ⟨hkG, hkU, -⟩ := mem_orthogonalNormalizer.1 hk
  lift H₀ to 𝔞 using hH₀
  rw [← dynamicUnipotent_smul (le_normalizer hkG), ← minimalParabolic_smul (le_normalizer hkG) hkU,
    smul_eq_of_mem_orthogonalNormalizer hk,
    ← coe_orthogonalNormalizerRepresentation_eq_smul ⟨k, hk⟩, h𝔞.minimalParabolic_le_iff hG,
    dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute
      (fun H hH ↦ mem_linearLieAlgebra_normalizer (h𝔞.mem_linearLieAlgebra H hH)) hG]

end IsMaximalAbelianSymmetric

end Subgroup
