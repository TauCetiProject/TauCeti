/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic

/-!
# Graded Nakayama over an algebra of finite degree

Let `A` be a graded algebra whose pieces vanish above some degree `e ≥ 0`, and let `M` be a
graded `A`-module. If every homogeneous piece of `M` above degree `b` lies in the positive-degree
action `A₊ M`, then `M` vanishes above degree `b + e`
(`TauCeti.InternalGrading.piece_eq_bot_of_lt_add_of_piece_le_positive_smul_top`). In terms of the
coinvariants `M / A₊ M`, this says that `deg M ≤ deg (M / A₊ M) + deg A`. In particular, for any
`A`-module `M`, graded or not, `A₊ M = M` forces `M = 0`, because `A₊` is nilpotent
(`TauCeti.InternalGrading.subsingleton_of_positive_smul_top_eq_top_of_forall_lt_eq_bot`).

Unlike `TauCeti.InternalGrading.piece_eq_bot_of_piece_le_positive_smul_top`, no lower bound on the
grading of `M` is assumed; the bound on the degrees of `A` replaces it. Some bound is necessary: for
`A = k[t]` with `t` of degree one, the Laurent polynomials `M = k[t, t⁻¹]` satisfy `A₊ M = M`
without being zero. Nor is `A` required to be nonnegatively graded: only its positive pieces act
in `A₊ M`. The proof iterates the inclusion `M_p ⊆ Σ_{i > 0} A_i M_(p - i)`: an element of
degree `p > b` lies in the action of the pieces of `A` of degree at least `p - b`, and these
vanish once `p - b > e`.

This is the form of graded Nakayama used for a quotient `R / U R` of finite degree of a graded
algebra `R` by a central element `U` of positive degree, where the augmentation ideal is
nilpotent.

## References

* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and
  the Cohen–Lenstra conjecture over function fields*, Ann. of Math. 183 (2016), Lemma 4.8.
-/

public section

namespace TauCeti.InternalGrading

open _root_.DirectSum

variable {k : Type*} [CommSemiring k] {A : Type*} [Semiring A] [Algebra k A]
  {M : Type*} [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝒜 : ℤ → Submodule k A} [SetLike.GradedMul 𝒜]

/-- The action of the pieces of degree at least `i` on the action of the pieces of degree at
least `n` lies in the action of the pieces of degree at least `i + n`. -/
private theorem iSup_smul_iSup_smul_top_le (i n : ℤ) :
    (⨆ (j : ℤ) (_ : i ≤ j), 𝒜 j) • (⨆ (j : ℤ) (_ : n ≤ j), 𝒜 j) • (⊤ : Submodule k M) ≤
      (⨆ (j : ℤ) (_ : i + n ≤ j), 𝒜 j) • (⊤ : Submodule k M) := by
  rw [← Submodule.smul_assoc]
  refine Submodule.smul_mono_left ?_
  simp_rw [Submodule.iSup_smul, Submodule.smul_iSup]
  refine iSup₂_le fun j hj => iSup₂_le fun j' hj' => Submodule.smul_le.mpr fun a ha b hb => ?_
  exact Submodule.mem_iSup_of_mem (j + j')
    (Submodule.mem_iSup_of_mem (by omega) (SetLike.GradedMul.mul_mem ha hb))

/-- **Graded Nakayama over an algebra of finite degree.** If the pieces of the graded algebra
vanish above degree `e ≥ 0`, and the pieces of the graded module above degree `b` lie in the
positive-degree action `A₊ M`, then the module vanishes above degree `b + e`. No lower bound on
the grading of the module is needed. -/
theorem piece_eq_bot_of_lt_add_of_piece_le_positive_smul_top {G : InternalGrading k M ℤ}
    [SetLike.GradedSMul 𝒜 G.piece] {e : ℤ} (he : 0 ≤ e) (h𝒜 : ∀ i, e < i → 𝒜 i = ⊥) {b : ℤ}
    (h : ∀ p, b < p → G.piece p ≤ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    {p : ℤ} (hp : b + e < p) : G.piece p = ⊥ := by
  -- A piece of degree `q > b` lies in the action of the pieces of `A` of degree at least `q - b`.
  have key : ∀ q, b < q →
      G.piece q ≤ (⨆ (j : ℤ) (_ : q - b ≤ j), 𝒜 j) • (⊤ : Submodule k M) := by
    intro q hq
    induction hn : (q - b).toNat using Nat.strong_induction_on generalizing q with
    | ind n ih =>
      intro x hx
      have hspan := decompose_mem_span_of_mem_positive_smul_top 𝒜 (G := G) (h q hq hx) q
      rw [decompose_of_mem_same G.piece hx] at hspan
      refine Submodule.span_le.mpr ?_ hspan
      rintro _ ⟨i, hi, a, ha, y, hy, rfl⟩
      have ha' : a ∈ ⨆ (j : ℤ) (_ : i ≤ j), 𝒜 j :=
        Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem le_rfl ha)
      by_cases hib : q - i ≤ b
      · refine Submodule.smul_mono_left ?_ (Submodule.smul_mem_smul ha' Submodule.mem_top)
        exact iSup₂_le fun j hj => le_iSup₂_of_le j (by omega) le_rfl
      · have hy' := ih (q - i - b).toNat (by omega) (q - i) (by omega) (by omega) hy
        refine Submodule.smul_mono_left ?_
          (iSup_smul_iSup_smul_top_le i (q - i - b) (Submodule.smul_mem_smul ha' hy'))
        exact iSup₂_le fun j hj => le_iSup₂_of_le j (by omega) le_rfl
  have hbot : (⨆ (j : ℤ) (_ : p - b ≤ j), 𝒜 j) = ⊥ :=
    iSup₂_eq_bot.mpr fun j hj => h𝒜 j (by omega)
  refine eq_bot_iff.mpr ((key p (by omega)).trans ?_)
  rw [hbot, Submodule.bot_smul]

/-- **Graded Nakayama over an algebra of finite degree.** If the pieces of a family of
submodules closed under multiplication vanish above some degree, then a module `M` with
`A₊ M = M` is zero. No grading of `M` is needed: `A₊` is nilpotent. -/
theorem subsingleton_of_positive_smul_top_eq_top_of_forall_lt_eq_bot {e : ℤ}
    (h𝒜 : ∀ i, e < i → 𝒜 i = ⊥)
    (h : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) = ⊤) : Subsingleton M := by
  have hpos : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) ≤ ⨆ (j : ℤ) (_ : 1 ≤ j), 𝒜 j :=
    iSup₂_le fun i hi => le_iSup₂_of_le i (by omega) le_rfl
  -- `M` is the action of the pieces of degree at least `n`, for every `n`.
  have hn : ∀ n : ℕ, (⊤ : Submodule k M) ≤ (⨆ (j : ℤ) (_ : (n : ℤ) ≤ j), 𝒜 j) • ⊤ := by
    intro n
    induction n with
    | zero =>
      exact h.symm.le.trans
        (Submodule.smul_mono_left (iSup₂_le fun i hi => le_iSup₂_of_le i (by omega) le_rfl))
    | succ n ih =>
      calc (⊤ : Submodule k M) = (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • ⊤ := h.symm
        _ ≤ (⨆ (j : ℤ) (_ : 1 ≤ j), 𝒜 j) • (⨆ (j : ℤ) (_ : (n : ℤ) ≤ j), 𝒜 j) • ⊤ :=
          Submodule.smul_mono hpos ih
        _ ≤ (⨆ (j : ℤ) (_ : 1 + n ≤ j), 𝒜 j) • ⊤ := iSup_smul_iSup_smul_top_le 1 n
        _ ≤ _ := Submodule.smul_mono_left
          (iSup₂_le fun j hj => le_iSup₂_of_le j (by omega) le_rfl)
  have hbot : (⨆ (j : ℤ) (_ : ((e + 1).toNat : ℤ) ≤ j), 𝒜 j) = ⊥ :=
    iSup₂_eq_bot.mpr fun j hj => h𝒜 j (by omega)
  have htop := hn (e + 1).toNat
  rw [hbot, Submodule.bot_smul, top_le_iff] at htop
  exact (Submodule.subsingleton_iff k).mp (subsingleton_iff_bot_eq_top.mp htop)

end TauCeti.InternalGrading
