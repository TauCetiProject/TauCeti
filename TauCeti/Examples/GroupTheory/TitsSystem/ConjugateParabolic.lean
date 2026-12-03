/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Conjugate
public import TauCeti.GroupTheory.TitsSystem.Bruhat.Separation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# Conjugate standard parabolics of a Tits system: examples

These examples check `TauCeti.TitsSystem.conj_standardParabolic_le_iff` and
`TauCeti.TitsSystem.conj_standardParabolic_eq_iff` (`g P_J g⁻¹ ⊆ P_{J'}` exactly when `J ⊆ J'` and
`g ∈ P_{J'}`) in the standard Tits system `TauCeti.glTitsSystem` of `GL₃(k)` and in degenerate
ranks.

* In `GL₃(k)`, the maximal standard parabolics `P_{{s₀}}` and `P_{{s₁}}`, of block sizes `(2, 1)`
  and `(1, 2)`, are not conjugate (`not_conj_smul_standardParabolic_eq`), and the permutation
  matrix of `s₁ ∉ W_{{s₀}}` conjugates `B` out of `P_{{s₀}}`
  (`not_conj_smul_subgroupB_le_standardParabolic`).
* With no simple reflections (`B = G`), every conjugate of every standard parabolic is every
  standard parabolic (`conj_smul_standardParabolic_eq_of_simple_eq_empty`).
* For a simple reflection `s` and `g ∈ B s B`, `g B g⁻¹ ⊄ B`
  (`not_conj_smul_subgroupB_le_self_of_mem_bruhatCell`), the axiom `s B s ≠ B`; and the reversed
  inclusion `J' ⊆ J` fails at `J = ∅`, `J' = S`, `g = 1` as soon as there is a simple reflection
  (`not_forall_conj_smul_standardParabolic_le_imp_subset`).
-/

public section

open scoped Pointwise

namespace TauCeti.Examples.TitsSystemConjugateParabolic

open TauCeti TauCeti.TitsSystem

section GL3

variable (k : Type*) [Field k] [Nontrivial kˣ]

/-- The `i`-th simple reflection of the standard Tits system of `GL₃(k)`, the class of the
permutation matrix of the transposition of `i` and `i + 1`. -/
noncomputable def simpleRefl (i : Fin 2) : (glTitsSystem k 2).simple :=
  ⟨QuotientGroup.mk (glTitsSystemSimpleRep k 2 i), by rw [glTitsSystem_simple]; exact ⟨i, rfl⟩⟩

theorem glTitsSystemWeylGroupMulEquivPerm_simpleRefl (i : Fin 2) :
    glTitsSystemWeylGroupMulEquivPerm k 2 (simpleRefl k i) = Equiv.swap i.castSucc i.succ :=
  glTitsSystemWeylGroupMulEquivPerm_simpleRep k 2 i

/-- The two simple reflections of `GL₃(k)` are distinct. -/
theorem simpleRefl_zero_ne_one : simpleRefl k 0 ≠ simpleRefl k 1 := by
  intro h
  have h' := congrArg (fun s : (glTitsSystem k 2).simple ↦
    glTitsSystemWeylGroupMulEquivPerm k 2 s) h
  simp only [glTitsSystemWeylGroupMulEquivPerm_simpleRefl] at h'
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h') (by decide)

/-- **The two maximal standard parabolics of `GL₃(k)` are not conjugate**: no conjugate of the
block `(2, 1)` parabolic `P_{{s₀}}` is the block `(1, 2)` parabolic `P_{{s₁}}`. -/
theorem not_conj_smul_standardParabolic_eq (g : GL (Fin 3) k) :
    MulAut.conj g • (glTitsSystem k 2).standardParabolic {simpleRefl k 0} ≠
      (glTitsSystem k 2).standardParabolic {simpleRefl k 1} := by
  rw [Ne, conj_standardParabolic_eq_iff, Set.singleton_eq_singleton_iff]
  exact fun h ↦ simpleRefl_zero_ne_one k h.1

/-- **A permutation matrix outside `W_J` conjugates `B` out of `P_J`**: the permutation matrix of
the transposition `(1 2)`, which represents `s₁ ∉ W_{{s₀}}`, conjugates the upper-triangular group
out of `P_{{s₀}}`. -/
theorem not_conj_smul_subgroupB_le_standardParabolic :
    ¬ MulAut.conj (glTitsSystemSimpleRep k 2 1 : GL (Fin 3) k) • (glTitsSystem k 2).subgroupB ≤
      (glTitsSystem k 2).standardParabolic {simpleRefl k 0} := by
  rw [conj_smul_subgroupB_le_standardParabolic_iff, coe_mem_standardParabolic_iff,
    Set.image_singleton, Subgroup.mem_closure_singleton]
  rintro ⟨m, hm⟩
  have h := congrArg (fun w ↦ glTitsSystemWeylGroupMulEquivPerm k 2 w 2) hm
  simp only [map_zpow, glTitsSystemWeylGroupMulEquivPerm_simpleRefl,
    glTitsSystemWeylGroupMulEquivPerm_simpleRep] at h
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide)] at h
  exact absurd h (by decide)

end GL3

section Degenerate

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- **No simple reflections**: when `S = ∅`, so that `B = G`, every standard parabolic is `G` and
every conjugate of `P_J` is `P_{J'}`. -/
theorem conj_smul_standardParabolic_eq_of_simple_eq_empty (h : T.simple = ∅)
    (J J' : Set T.simple) (g : G) :
    MulAut.conj g • T.standardParabolic J = T.standardParabolic J' := by
  have htop (J : Set T.simple) : T.standardParabolic J = ⊤ :=
    top_unique ((T.subgroupB_eq_top_iff.2 h).symm.le.trans (T.subgroupB_le_standardParabolic J))
  rw [htop, htop]
  exact top_unique fun x _ ↦ (Subgroup.mem_smul_pointwise_iff_exists _ _ _).2
    ⟨(MulAut.conj g)⁻¹ • x, trivial, smul_inv_smul _ _⟩

/-- **`s B s ≠ B`**: for a simple reflection `s` and `g ∈ B s B`, the conjugate `g B g⁻¹` is not
contained in `B`. This is the case `J = J' = ∅` of `conj_smul_standardParabolic_le_iff`. -/
theorem not_conj_smul_subgroupB_le_self_of_mem_bruhatCell {s : T.WeylGroup} (hs : s ∈ T.simple)
    {g : G} (hg : g ∈ T.bruhatCell s) :
    ¬ MulAut.conj g • T.subgroupB ≤ T.subgroupB := by
  rw [conj_smul_subgroupB_le_self_iff]
  intro hgB
  rw [← SetLike.mem_coe, ← T.bruhatCell_one] at hgB
  exact Set.disjoint_left.1 (T.bruhatCell_one_disjoint_bruhatCell (T.simple_ne_one hs)) hgB hg

/-- **The inclusion of types goes `J ⊆ J'`**: as soon as there is a simple reflection, the reversed
conclusion `J' ⊆ J` fails at `J = ∅`, `J' = S` and `g = 1`, where `g P_J g⁻¹ = B ⊆ G = P_S`. -/
theorem not_forall_conj_smul_standardParabolic_le_imp_subset [Nonempty T.simple] :
    ¬ ∀ (J J' : Set T.simple) (g : G),
      MulAut.conj g • T.standardParabolic J ≤ T.standardParabolic J' → J' ⊆ J := by
  intro h
  have hle : MulAut.conj (1 : G) • T.standardParabolic ∅ ≤ T.standardParabolic Set.univ := by
    rw [standardParabolic_univ]
    exact le_top
  obtain ⟨s⟩ := ‹Nonempty T.simple›
  exact h ∅ Set.univ 1 hle (Set.mem_univ s)

end Degenerate

end TauCeti.Examples.TitsSystemConjugateParabolic
