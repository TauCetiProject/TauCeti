/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Anosov
public import TauCeti.Geometry.Group.WordMetric.Quasiconvex.Basic

/-!
# Restricting `k`-Anosov representations to finite-index subgroups

If `ρ : Γ →* GL_n(𝕜)` is `k`-Anosov and `H ≤ Γ` has finite index, then the restriction
`ρ.comp H.subtype : H →* GL_n(𝕜)` is `k`-Anosov for every finite generating family of `H`.

The proof uses quasiconvexity of finite-index subgroups: the short elements of `H` (with ambient
word length at most `2K + 1`) form a finite generating family of `H` whose word length is bounded
by the ambient word length. If `T` is any finite generating family of `H`, then
`T.wordLength h ≤ (M + 1) * ambientWordLength h` for a constant `M` depending only on `T` and
the finitely many short elements of `H`; the linear lower bound for `ρ` then transfers to `T`.

## Main results

* `TauCeti.Group.Generators.IsKAnosov.comp_subtype_of_finiteIndex`: the restriction of a
  `k`-Anosov representation to a finite-index subgroup is `k`-Anosov for every finite generating
  family of the subgroup.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Group.Generators

variable {𝕜 n Γ ι κ : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- **Restriction to a finite-index subgroup**: if `S` is a finite generating family of `Γ`,
`H ≤ Γ` has finite index, `T` is a finite generating family of `H`, and `ρ` is `k`-Anosov, then
`ρ` restricted to `H` is `k`-Anosov for `T`. -/
theorem IsKAnosov.comp_subtype_of_finiteIndex [Finite ι] [Finite κ]
    (S : Group.Generators Γ ι) (H : Subgroup Γ) [H.FiniteIndex]
    (T : Group.Generators H κ) (ρ : Γ →* GL n 𝕜) (k : ℕ)
    (h : S.IsKAnosov k ρ) : T.IsKAnosov k (ρ.comp H.subtype) := by
  let K : ℝ := ↑(⨆ q : Γ ⧸ H, S.wordLength q.out)
  have hH : S.IsQuasiconvex H K := S.isQuasiconvex_of_finiteIndex
  let N : ℕ := ⌈2 * K + 1⌉₊
  have hset : ({h : H | S.wordLength (h : Γ) ≤ N} : Set H).Finite := by
    have hpre : (H.subtype ⁻¹' {g : Γ | S.wordLength g ≤ N}).Finite :=
      (S.finite_setOf_wordLength_le N).preimage
        (fun a _ b _ hab ↦ Subtype.ext hab)
    simpa only [Set.preimage, Set.mem_ofPred_eq, Subgroup.coe_subtype] using hpre
  let s : Finset H := hset.toFinset
  let M : ℕ := s.sup fun x : H ↦ T.wordLength x
  have hmem_s : ∀ i : {h : H | (S.wordLength (h : Γ) : ℝ) ≤ 2 * K + 1}, (i : H) ∈ s := by
    intro i
    rw [hset.mem_toFinset]
    exact Nat.cast_le.mp (i.property.trans (Nat.le_ceil (2 * K + 1)))
  have hM_bound : ∀ i : {h : H | (S.wordLength (h : Γ) : ℝ) ≤ 2 * K + 1},
      T.wordLength (hH.generators.val i) ≤ M := by
    intro i
    rw [hH.generators_val]
    exact Finset.le_sup (f := fun x : H ↦ T.wordLength x) (hmem_s i)
  have hT_bound (h' : H) :
      T.wordLength h' ≤ (M + 1) * hH.generators.wordLength h' := by
    refine hH.generators.wordLength_map_le_mul T (MonoidHom.id H) (M := M + 1)
      (fun i ↦ ?_) h'
    exact (hM_bound i).trans (Nat.le_succ M)
  have hG_bound (h' : H) :
      (hH.generators.wordLength h' : ℝ) ≤ (S.wordLength (h' : Γ) : ℝ) := by
    exact_mod_cast hH.wordLength_le_wordLength_coe h'
  obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
  refine isKAnosov_iff.2 ⟨c / (M + 1 : ℝ), div_pos hc (by positivity), C, hC, fun h' ↦ ?_⟩
  have hT : (T.wordLength h' : ℝ) ≤ (M + 1 : ℝ) * (S.wordLength (h' : Γ) : ℝ) := by
    have h1 : (T.wordLength h' : ℝ) ≤ (M + 1 : ℝ) * hH.generators.wordLength h' := by
      exact_mod_cast hT_bound h'
    nlinarith [h1, hG_bound h']
  have hdiv : (T.wordLength h' : ℝ) / (M + 1 : ℝ) ≤ (S.wordLength (h' : Γ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M + 1 : ℝ))]
    nlinarith
  have hlin : c / (M + 1 : ℝ) * (T.wordLength h' : ℝ) - C ≤
      c * (S.wordLength (h' : Γ) : ℝ) - C := by
    have hmul : c / (M + 1 : ℝ) * (T.wordLength h' : ℝ) =
        c * ((T.wordLength h' : ℝ) / (M + 1 : ℝ)) := by ring
    rw [hmul]
    nlinarith [hc]
  have hgap := hle (h' : Γ)
  have hcomp : ρ.comp H.subtype h' = ρ (h' : Γ) := rfl
  rw [hcomp]
  exact hlin.trans hgap

end Group.Generators

end

end
