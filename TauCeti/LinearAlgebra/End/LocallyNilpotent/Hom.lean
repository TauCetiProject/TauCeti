/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.End.LocallyNilpotent.Commute

/-!
# Word kernels on spaces of linear maps

Precomposition tests whether a map kills a word range, while postcomposition tests whether
its image lies in a word kernel. In particular, the word kernel on the dual is the annihilator
of the word range. Combining the two tests gives the exponent bound for the difference action
on Hom used in Katz's *Nilpotent connections and the monodromy theorem* (1970), Proposition 5.7.
-/

public section

namespace Module.End

variable {ι R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] in
/-- Precomposition by every word of length `d` kills a map exactly when the map vanishes on
the `d`-th word range. -/
theorem mem_wordKer_lcomp_iff [AddCommMonoid N] [Module R N] [Module S N]
    [SMulCommClass R S N] (f : ι → End R M) (d : ℕ) (u : M →ₗ[R] N) :
    u ∈ wordKer (fun i ↦ LinearMap.lcomp S N (f i)) d ↔ wordRange f d ≤ LinearMap.ker u := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    simp only [mem_wordKer_succ, ih, LinearMap.lcomp_apply', LinearMap.ker_comp,
      wordRange_succ, iSup_le_iff, Submodule.map_le_iff_le_comap]

variable {ι R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Postcomposition by every word of length `d` kills a map exactly when its image lies in
the `d`-th word kernel. -/
theorem mem_wordKer_llcomp_iff [AddCommMonoid N] [Module R N] (g : ι → End R N)
    (d : ℕ) (u : M →ₗ[R] N) :
    u ∈ wordKer (fun i ↦ LinearMap.llcomp R M N N (g i)) d ↔ LinearMap.range u ≤ wordKer g d := by
  induction d generalizing u with
  | zero => simp [LinearMap.range_eq_bot]
  | succ d ih =>
    rw [mem_wordKer_succ, wordKer_succ g]
    simp only [ih, LinearMap.llcomp_apply', LinearMap.range_comp, le_iInf_iff,
      Submodule.map_le_iff_le_comap]

/-- The word kernel of the transpose family is the annihilator of the original word range. -/
theorem wordKer_dualMap (f : ι → End R M) (d : ℕ) :
    wordKer (fun i ↦ (f i).dualMap) d = (wordRange f d).dualAnnihilator := by
  ext u
  simp only [LinearMap.dualMap_eq_lcomp, mem_wordKer_lcomp_iff, Submodule.mem_dualAnnihilator,
    le_iff_mem_imp_mem, LinearMap.mem_ker]

/-- For the difference of postcomposition and precomposition, the nilpotence exponents
add with a saving of one. No commutation within either family is necessary. -/
theorem wordKer_llcomp_sub_lcomp_eq_top {S V W : Type*} [CommSemiring S]
    [AddCommMonoid V] [Module S V] [AddCommGroup W] [Module S W]
    {f : ι → End S V} {g : ι → End S W} {m n : ℕ}
    (hf : wordKer f m = ⊤) (hg : wordKer g n = ⊤) :
    wordKer (fun i ↦ LinearMap.llcomp S V W W (g i) - LinearMap.lcomp S W (f i))
      (m + n - 1) = ⊤ := by
  simp_rw [sub_eq_add_neg, Nat.add_comm m n]
  have hcomm (i j : ι) : Commute (LinearMap.llcomp S V W W (g i)) (LinearMap.lcomp S W (f j)) := by
    rw [Commute, SemiconjBy]
    ext u x
    simp only [mul_apply_eq_comp, LinearMap.llcomp_apply, LinearMap.lcomp_apply]
  refine wordKer_add_eq_top_of_commute (m := n) (n := m) (fun i j ↦ (hcomm i j).neg_right) ?_ ?_
  · simp only [Submodule.eq_top_iff', mem_wordKer_llcomp_iff, hg, le_top, implies_true]
  · rw [← wordRange_eq_bot_iff] at hf
    simp only [wordKer_neg, Submodule.eq_top_iff', mem_wordKer_lcomp_iff, hf, bot_le, implies_true]

end Module.End
