/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Chamber
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Hermitian.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# Conjugacy of minimal parabolic subgroups

Let `G` be a closed transpose-stable subgroup of `GL m ℝ`, with orthogonal part
`K = G ⊓ unitarySubgroup (GL m ℝ)`. A pair of a maximal abelian subspace `𝔞` of the symmetric part
of the Lie algebra and a regular element `H₀ ∈ 𝔞` gives a minimal parabolic subgroup
`P = M * exp 𝔞 * N` (`Subgroup.minimalParabolic`). This file proves that any two such pairs are
conjugate, in the sense that some `k` in the identity component of `K` carries one subspace onto the
other and one group `P` onto the other. No connectedness of `G` is assumed.

It also determines the minimal parabolic subgroups containing a given `exp 𝔞`: they are those of the
regular elements of `𝔞` itself. When `𝔞` is a line they are `P` and `θ P`, for `θ g = (g⁻¹)ᵀ`, and
these are different if `G` has a restricted root. If it has none, as for the group of the matrices
`((cosh t, sinh t), (sinh t, cosh t))`, then `P = θ P`.

## Main results

* `Subgroup.minimalParabolic_smul`: `k ∈ K` carries the group `P` of `(𝔞, H₀)` to that of
  `(k * 𝔞 * k⁻¹, k * H₀ * k⁻¹)`.
* `Subgroup.IsMaximalAbelianSymmetric.exists_smul_minimalParabolic_eq`,
  `Subgroup.IsMaximalAbelianSymmetric.exists_conj_minimalParabolic`: conjugacy of the pairs
  `(𝔞, P)`, for the action by conjugation and in terms of matrix products.
* `Subgroup.IsMaximalAbelianSymmetric.eq_of_forall_expUnit_mem_minimalParabolic`: if `P` contains
  `exp 𝔞'` then `𝔞' = 𝔞`.
* `Subgroup.IsMaximalAbelianSymmetric.setOf_minimalParabolic_eq_pair`,
  `Subgroup.IsMaximalAbelianSymmetric.ncard_setOf_minimalParabolic`: for `𝔞` of dimension one, the
  minimal parabolic subgroups containing `M` and `exp 𝔞` are those of `H₀` and `-H₀`, and there are
  exactly two if `G` has a restricted root.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §5 and Ch. VII §7.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module Topology Pointwise

open scoped Matrix.Norms.L2Operator MatrixOrder

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 𝔞' : Submodule ℝ (Matrix m m ℝ)} {H₀ H₀' : Matrix m m ℝ} {k : GL m ℝ}

/-- **Transport of `P`**: for `k` in the orthogonal part of `G`, the group `P = M * exp 𝔞 * N` of
`k * 𝔞 * k⁻¹` and `k * H₀ * k⁻¹` is the conjugate by `k` of that of `𝔞` and `H₀`. -/
theorem minimalParabolic_smul (hk : k ∈ G ⊓ unitarySubgroup (GL m ℝ)) :
    G.minimalParabolic (ConjAct.toConjAct k • 𝔞) (ConjAct.toConjAct k • H₀) =
      ConjAct.toConjAct k • G.minimalParabolic 𝔞 H₀ := by
  have hA : TauCeti.expUnit '' ((ConjAct.toConjAct k • 𝔞 : Submodule ℝ (Matrix m m ℝ)) :
      Set (Matrix m m ℝ)) = ConjAct.toConjAct k • TauCeti.expUnit '' (𝔞 : Set (Matrix m m ℝ)) := by
    rw [Submodule.coe_pointwise_smul, ← Set.image_smul, ← Set.image_smul, Set.image_image,
      Set.image_image]
    refine Set.image_congr fun H _ ↦ ?_
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, TauCeti.expUnit_units_conj,
      ConjAct.toConjAct_smul]
  rw [minimalParabolic_def, minimalParabolic_def, smul_sup, smul_sup, smul_closure, hA,
    dynamicUnipotent_smul (mem_inf.1 hk).1, Submodule.coe_pointwise_smul,
    orthogonalCentralizer_smul hk]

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
    h𝔞.exists_smul_eq_and_forall_restrictedRoots h𝔞' hG hstar hH₀ hH₀'
  have hkK := ambientConnectedComponentOfOne_le _ hk
  refine ⟨k, hk, hk𝔞, ?_⟩
  rw [← minimalParabolic_smul hkK, hk𝔞]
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
  · rw [← hk𝔞] at hH
    obtain ⟨A, hA, rfl⟩ := hH
    have h : ConjAct.toConjAct k⁻¹ • ConjAct.toConjAct k • A = A := by
      rw [ConjAct.toConjAct_inv, inv_smul_smul]
    rw [ConjAct.units_smul_def _ (ConjAct.toConjAct k • A), ConjAct.ofConjAct_toConjAct, inv_inv,
      TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hkU] at h
    exact h.symm ▸ hA
  · rw [← hkP, mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]

/-! ### The minimal parabolic subgroups containing `exp 𝔞` -/

/-- If the group `P = M * exp 𝔞' * N` contains `exp 𝔞`, for maximal abelian subspaces `𝔞` and `𝔞'`
of the symmetric part of the Lie algebra of `G`, then `𝔞 = 𝔞'`. -/
theorem eq_of_forall_expUnit_mem_minimalParabolic (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (h𝔞' : G.IsMaximalAbelianSymmetric 𝔞') (hH₀' : H₀' ∈ 𝔞')
    (h : ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ G.minimalParabolic 𝔞' H₀') : 𝔞 = 𝔞' := by
  have hle : 𝔞 ≤ 𝔞' := fun H hH ↦ by
    -- `exp H = θ (exp (-H))` lies in `P ∩ θ P = M * exp 𝔞'`, so it commutes with `𝔞'`.
    have hθ : inverseTranspose (TauCeti.expUnit (-H)) = TauCeti.expUnit H := by
      ext1
      rw [coe_inverseTranspose, ← TauCeti.expUnit_neg, neg_neg, TauCeti.expUnit_coe,
        ← exp_transpose, h𝔞.isSymm H hH]
    obtain ⟨k, hk, A, hA, hkA⟩ := (h𝔞'.mem_minimalParabolic_inf_map_inverseTranspose hH₀').1
      (mem_inf.2 ⟨h H hH, mem_map.2 ⟨_, h (-H) (neg_mem hH), hθ⟩⟩)
    refine h𝔞'.mem_of_forall_commute H (h𝔞.mem_linearLieAlgebra H hH) (h𝔞.isSymm H hH)
      fun B hB ↦ ?_
    have hc := (mem_dynamicLevi.1 (h𝔞'.mul_expUnit_mem_dynamicLevi hB hk hA)).2
    rw [hkA, TauCeti.expUnit_coe] at hc
    exact (h𝔞.isSelfAdjoint hH).isHermitian.commute_exp_iff.1 hc.symm |>.symm
  exact le_antisymm hle fun H hH ↦ h𝔞.mem_of_forall_commute H (h𝔞'.mem_linearLieAlgebra H hH)
    (h𝔞'.isSymm H hH) fun H' hH' ↦ h𝔞'.commute H hH H' (hle hH')

/-- **Rank one**: if `𝔞` has dimension one, the minimal parabolic subgroups of `G` containing `M`
and `exp 𝔞` are those of `H₀` and `-H₀`, for `H₀ ∈ 𝔞` regular. For
transpose-stable `G` the second is the image of the first under the inverse transpose, by
`Subgroup.map_inverseTranspose_minimalParabolic`. -/
theorem setOf_minimalParabolic_eq_pair (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (hH₀ : G.IsRegularElement 𝔞 H₀) (hdim : finrank ℝ 𝔞 = 1) :
    {P : Subgroup (GL m ℝ) | (∃ 𝔞' H₀', G.IsMaximalAbelianSymmetric 𝔞' ∧
        G.IsRegularElement 𝔞' H₀' ∧ P = G.minimalParabolic 𝔞' H₀') ∧
      G.orthogonalCentralizer 𝔞 ≤ P ∧ ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ P} =
      {G.minimalParabolic 𝔞 H₀, G.minimalParabolic 𝔞 (-H₀)} := by
  ext P
  constructor
  · rintro ⟨⟨𝔞', H₁, h𝔞', hH₁, rfl⟩, -, hexp⟩
    obtain rfl := h𝔞.eq_of_forall_expUnit_mem_minimalParabolic h𝔞' hH₁.mem hexp
    have heq {H₂ : Matrix m m ℝ} (hH₂ : G.IsRegularElement 𝔞 H₂) :=
      h𝔞.minimalParabolic_eq_iff hG ⟨H₁, hH₁.mem⟩ ⟨H₂, hH₂.mem⟩
    rcases (G.restrictedRoots 𝔞).eq_empty_or_nonempty with h0 | ⟨μ, hμ⟩
    · exact Or.inl ((heq hH₀).2 (by simp [h0]))
    · -- `H₁ = c • H₀` with `c ≠ 0`.
      have hne := (h𝔞.isRegularElement_iff_forall_restrictedRoots ⟨H₀, hH₀.mem⟩).1 hH₀ μ hμ
      have hne₁ := (h𝔞.isRegularElement_iff_forall_restrictedRoots ⟨H₁, hH₁.mem⟩).1 hH₁ μ hμ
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
    · exact ⟨⟨𝔞, H₀, h𝔞, hH₀, rfl⟩, orthogonalCentralizer_le_minimalParabolic G 𝔞 _,
        fun H hH ↦ expUnit_mem_minimalParabolic hH⟩
    · exact ⟨⟨𝔞, -H₀, h𝔞, hH₀.neg, rfl⟩, orthogonalCentralizer_le_minimalParabolic G 𝔞 _,
        fun H hH ↦ expUnit_mem_minimalParabolic hH⟩

/-- **Rank one**: if `𝔞` has dimension one and `G` has a restricted root, exactly two minimal
parabolic subgroups of `G` contain `M` and `exp 𝔞`. -/
theorem ncard_setOf_minimalParabolic (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
    (hG : IsClosed (G : Set (GL m ℝ))) (hdim : finrank ℝ 𝔞 = 1)
    (hroots : (G.restrictedRoots 𝔞).Nonempty) :
    {P : Subgroup (GL m ℝ) | (∃ 𝔞' H₀', G.IsMaximalAbelianSymmetric 𝔞' ∧
        G.IsRegularElement 𝔞' H₀' ∧ P = G.minimalParabolic 𝔞' H₀') ∧
      G.orthogonalCentralizer 𝔞 ≤ P ∧ ∀ H ∈ 𝔞, TauCeti.expUnit H ∈ P}.ncard = 2 := by
  obtain ⟨H₀, hH₀⟩ := h𝔞.exists_isRegularElement
  rw [h𝔞.setOf_minimalParabolic_eq_pair hG hH₀ hdim]
  exact Set.ncard_pair (h𝔞.minimalParabolic_neg_ne hG hH₀ hroots).symm

end IsMaximalAbelianSymmetric

end Subgroup
