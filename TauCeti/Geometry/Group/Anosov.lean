/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.SingularValueGap
public import TauCeti.Geometry.Group.WordMetric.Basic

/-!
# Anosov representations in singular-value-gap form

A real or complex representation of a group is `k`-Anosov when its `k`-th logarithmic
singular-value gap grows at least linearly in the word length. This condition does not depend on
the finite generating family, and it is invariant under automorphisms of the group. Along a group
isomorphism that also transports the generators, a lower bound holds with the same constants.
For a finite generating family the gap has finite sublevel sets, so the kernel is finite.
In particular, the trivial representation is Anosov exactly for finite groups.

## References

* K. Tsouvalas, *Robust quasi-isometric embeddings inapproximable by Anosov representations*,
  arXiv:2402.09339, Definition 2.3.
* J. Bochi, R. Potrie and A. Sambarino, *Anosov representations and dominated splittings*,
  J. Eur. Math. Soc. 21 (2019), arXiv:1605.01742, (3.2).
-/

public section

namespace Group.Generators

open Matrix.GeneralLinearGroup

variable {𝕜 n Γ Δ ι κ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ] [Group Δ]

/-- The singular-value-gap condition for a representation to be `k`-Anosov.
Usually the generating family is finite and `k` lies strictly between zero and the size of the
matrices. The inequality also makes sense without these restrictions. -/
def IsKAnosov (S : Group.Generators Γ ι) (k : ℕ) (ρ : Γ →* GL n 𝕜) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ γ : Γ, c * S.wordLength γ - C ≤ singularValueGap k (ρ γ)

/-- A representation is `k`-Anosov exactly when its `k`-th singular-value gap has a linear lower
bound in the word length. -/
theorem isKAnosov_iff {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL n 𝕜} :
    S.IsKAnosov k ρ ↔ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ γ : Γ, c * S.wordLength γ - C ≤ singularValueGap k (ρ γ) :=
  Iff.rfl

/-- A representation that is `k`-Anosov for a finite generating family is `k`-Anosov for every
other generating family, including infinite ones. -/
theorem IsKAnosov.of_generators [Finite ι] {S : Group.Generators Γ ι} {k : ℕ} {ρ : Γ →* GL n 𝕜}
    (h : S.IsKAnosov k ρ) (T : Group.Generators Γ κ) : T.IsKAnosov k ρ := by
  obtain ⟨c, hc, C, hC, h⟩ := isKAnosov_iff.1 h
  let m := ⨆ i, T.wordLength (S.val i)
  have hm : 0 < (m + 1 : ℝ) := by positivity
  refine isKAnosov_iff.2
    ⟨c / (m + 1), div_pos hc hm, C, hC, fun γ ↦ le_trans (sub_le_sub ?_ le_rfl) (h γ)⟩
  have hb : (T.wordLength γ : ℝ) ≤ (m + 1 : ℝ) * S.wordLength γ := by
    exact_mod_cast (S.wordLength_le_iSup_mul_wordLength T γ).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ m))
  calc
    _ ≤ c / (m + 1) * ((m + 1 : ℝ) * S.wordLength γ) :=
      mul_le_mul_of_nonneg_left hb (div_pos hc hm).le
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']

/-- The Anosov condition is independent of the finite generating family. -/
theorem isKAnosov_iff_of_generators [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (T : Group.Generators Γ κ) (k : ℕ) (ρ : Γ →* GL n 𝕜) :
    S.IsKAnosov k ρ ↔ T.IsKAnosov k ρ :=
  ⟨fun h ↦ h.of_generators T, fun h ↦ h.of_generators S⟩

/-- Changing the source group by an isomorphism and transporting the generators preserves a linear
lower bound for the gap with the same constants, even for infinite families. -/
theorem forall_le_singularValueGap_comp_mulEquiv_iff (S : Group.Generators Γ ι) (e : Γ ≃* Δ)
    (k : ℕ) (ρ : Δ →* GL n 𝕜) (c C : ℝ) :
    (∀ γ, c * S.wordLength γ - C ≤ singularValueGap k (ρ.comp (e : Γ →* Δ) γ)) ↔
      ∀ δ, c * (S.map (e : Γ →* Δ) e.surjective).wordLength δ - C ≤ singularValueGap k (ρ δ) := by
  simp only [e.surjective.forall, S.wordLength_map_mulEquiv, MonoidHom.comp_apply,
    MonoidHom.coe_ofClass]

/-- Changing the source group by an isomorphism and transporting the generators preserves the
Anosov condition, even for infinite families. -/
theorem isKAnosov_comp_mulEquiv_iff (S : Group.Generators Γ ι) (e : Γ ≃* Δ)
    (k : ℕ) (ρ : Δ →* GL n 𝕜) :
    S.IsKAnosov k (ρ.comp (e : Γ →* Δ)) ↔
      (S.map (e : Γ →* Δ) e.surjective).IsKAnosov k ρ := by
  simp only [isKAnosov_iff, forall_le_singularValueGap_comp_mulEquiv_iff]

/-- Along a group isomorphism the Anosov condition does not depend on the finite generating
families chosen for the two groups. -/
theorem isKAnosov_comp_mulEquiv_iff_of_generators [Finite ι] [Finite κ] (S : Group.Generators Γ ι)
    (T : Group.Generators Δ κ) (e : Γ ≃* Δ) (k : ℕ) (ρ : Δ →* GL n 𝕜) :
    S.IsKAnosov k (ρ.comp (e : Γ →* Δ)) ↔ T.IsKAnosov k ρ :=
  (S.isKAnosov_comp_mulEquiv_iff e k ρ).trans (isKAnosov_iff_of_generators _ T k ρ)

/-- Precomposition by an automorphism preserves the Anosov condition for a fixed
finite generating family. -/
@[simp]
theorem isKAnosov_comp_mulAut_iff [Finite ι] (S : Group.Generators Γ ι) (e : Γ ≃* Γ)
    (k : ℕ) (ρ : Γ →* GL n 𝕜) :
    S.IsKAnosov k (ρ.comp (e : Γ →* Γ)) ↔ S.IsKAnosov k ρ :=
  S.isKAnosov_comp_mulEquiv_iff_of_generators S e k ρ

/-- With a finite generating family, an Anosov representation has only finitely many group
elements whose singular-value gap is at most a given bound. -/
theorem IsKAnosov.finite_setOf_singularValueGap_le [Finite ι] {S : Group.Generators Γ ι}
    {k : ℕ} {ρ : Γ →* GL n 𝕜} (h : S.IsKAnosov k ρ) (B : ℝ) :
    {γ | singularValueGap k (ρ γ) ≤ B}.Finite := by
  obtain ⟨c, hc, C, -, hgap⟩ := isKAnosov_iff.1 h
  refine (S.finite_setOf_wordLength_le ⌈(B + C) / c⌉₊).subset fun γ hγ ↦ ?_
  rw [Set.mem_ofPred_eq] at hγ ⊢
  have hle : (S.wordLength γ : ℝ) ≤ (B + C) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact sub_le_iff_le_add.mp ((hgap γ).trans hγ)
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- An Anosov representation with respect to a finite generating family has finite kernel. -/
theorem IsKAnosov.finite_ker [Finite ι] {S : Group.Generators Γ ι} {k : ℕ}
    {ρ : Γ →* GL n 𝕜} (h : S.IsKAnosov k ρ) : Finite ρ.ker := by
  rw [← SetLike.coe_sort_coe, Set.finite_coe_iff]
  refine (h.finite_setOf_singularValueGap_le (singularValueGap k (1 : GL n 𝕜))).subset fun γ hγ ↦ ?_
  rw [Set.mem_ofPred_eq, MonoidHom.mem_ker.mp (SetLike.mem_coe.mp hγ)]

/-- Every representation of a finite group satisfies the Anosov inequality. -/
theorem isKAnosov_of_finite [Finite Γ] (S : Group.Generators Γ ι) (k : ℕ)
    (ρ : Γ →* GL n 𝕜) : S.IsKAnosov k ρ := by
  obtain ⟨m, hm⟩ := (Set.finite_range S.wordLength).bddAbove
  refine isKAnosov_iff.2 ⟨1, one_pos, m, by positivity, fun γ ↦ ?_⟩
  rw [one_mul]
  exact (sub_nonpos.mpr (Nat.cast_le.mpr (hm (Set.mem_range_self γ)))).trans
    (singularValueGap_nonneg k _)

/-- For a finite generating family, the trivial representation is Anosov exactly when the
source group is finite. -/
@[simp]
theorem isKAnosov_one_iff [Finite ι] (S : Group.Generators Γ ι) (k : ℕ) :
    S.IsKAnosov k (1 : Γ →* GL n 𝕜) ↔ Finite Γ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ S.isKAnosov_of_finite k _⟩
  have hker := h.finite_ker
  rw [MonoidHom.ker_one] at hker
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

end Group.Generators
