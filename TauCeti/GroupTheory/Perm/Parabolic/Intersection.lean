/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Intersections along distinguished parabolic double cosets

For monotone block maps `f` and `g`, let `W_f` and `W_g` be their standard parabolic
subgroups of the symmetric group. If `d` is increasing on each `f`-block, then
`W_f ∩ d⁻¹ W_g d` is standard parabolic: its generators are precisely the adjacent pairs
in the same `f`-block whose images under `d` lie in the same `g`-block.

If `d⁻¹` is also increasing on each `g`-block, every such adjacent pair has adjacent
images. Thus a nontrivial intersection supplies simple generators `s_i` and `s_j` with
`d s_i = s_j d`. This is the collision criterion used to cancel products of row and
column Hecke symmetrizers without dividing by the difference of their eigenvalues.
The results allow consecutive blocks of arbitrary sizes, including empty generator sets.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Section 1.3.
-/

public section

namespace TauCeti

open BraidGroup

variable {n : ℕ} {α β : Type*} [PartialOrder α] [PartialOrder β]
  {f : Fin n → α} {g : Fin n → β} {d : Equiv.Perm (Fin n)}

/-- The joint block map of a minimal coset representative is monotone in lexicographic order.
Its fibers are the intersections of an `f`-block with the inverse image of a `g`-block. -/
private theorem monotone_lex_blocks_of_isMinimalCosetRep (hf : Monotone f) (hg : Monotone g)
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet f) d) :
    Monotone (fun x => toLex (f x, g (d x))) := by
  intro x y hxy
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases (hf hxy).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hg ((isMinimalCosetRep_levelParabolicSet_iff hf).mp hd hlt heq).le

/-- **The intersection along a minimal representative is standard parabolic.** Its simple
indices keep both the original block and the block of the image fixed. The conjugate subgroup
is expressed as a comap so that membership means `d * w * d⁻¹ ∈ W_g`. -/
theorem parabolic_inf_comap_conj_eq (hf : Monotone f) (hg : Monotone g)
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet f) d) :
    (permCoxeterSystem n).parabolic (levelParabolicSet f) ⊓
        ((permCoxeterSystem n).parabolic (levelParabolicSet g)).comap
          (MulAut.conj d).toMonoidHom =
      (permCoxeterSystem n).parabolic
        (levelParabolicSet f ∩ levelParabolicSet (g ∘ d)) := by
  have hconj : (fiberSubgroup g).comap (MulAut.conj d).toMonoidHom =
      fiberSubgroup (g ∘ d) := by
    rw [Subgroup.comap_equiv_eq_map_symm']
    have he : (MulAut.conj d).symm = MulAut.conj d⁻¹ := by
      ext w
      simp
    rw [he]
    exact fiberSubgroup_map_conj d⁻¹ (fun a b => by simp)
  rw [parabolic_levelParabolicSet_eq_fiberSubgroup hf,
    parabolic_levelParabolicSet_eq_fiberSubgroup hg, hconj, fiberSubgroup_inf]
  have hlevel : levelParabolicSet (fun x => toLex (f x, g (d x))) =
      levelParabolicSet f ∩ levelParabolicSet (g ∘ d) := by
    ext i
    simp [mem_levelParabolicSet, Prod.ext_iff]
  rw [← hlevel, parabolic_levelParabolicSet_eq_fiberSubgroup
    (monotone_lex_blocks_of_isMinimalCosetRep hf hg hd)]
  exact (fiberSubgroup_comp_of_injective toLex.injective _).symm

/-- In a distinguished double-coset representative, an adjacent pair contained in one block
on both sides has adjacent images. Minimality of the inverse rules out an intervening label. -/
private theorem val_apply_strandSucc_eq_succ_of_isMinimalCosetRep
    (hf : Monotone f) (hg : Monotone g)
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet f) d)
    (hdi : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet g) d⁻¹)
    {i : Fin (n - 1)} (hi : i ∈ levelParabolicSet f)
    (hgi : g (d (strand i)) = g (d (strandSucc i))) :
    (d (strandSucc i) : ℕ) = (d (strand i) : ℕ) + 1 := by
  have hlt : d (strand i) < d (strandSucc i) :=
    (isMinimalCosetRep_levelParabolicSet_iff hf).mp hd
      (Fin.lt_def.mpr (by simp)) (mem_levelParabolicSet.mp hi)
  by_contra hgap
  let z : Fin n := ⟨(d (strand i) : ℕ) + 1, by have := (d (strandSucc i)).isLt; omega⟩
  have haz : d (strand i) < z := by simp [Fin.lt_def, z]
  have hzb : z < d (strandSucc i) := by simp only [Fin.lt_def, z]; omega
  have hgz : g (d (strand i)) = g z :=
    le_antisymm (hg haz.le) (hgi ▸ hg hzb.le)
  have h₁ := (isMinimalCosetRep_levelParabolicSet_iff hg).mp hdi haz hgz
  have h₂ := (isMinimalCosetRep_levelParabolicSet_iff hg).mp hdi hzb (hgz.symm.trans hgi)
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h₁ h₂
  have := val_strand i
  have := val_strandSucc i
  omega

/-- **A shared adjacent block pair gives intertwining simple generators.** Both minimality
conditions are essential: without the inverse condition the conjugate transposition need not
be adjacent. -/
theorem exists_transposition_mul_eq_of_isMinimalCosetRep
    (hf : Monotone f) (hg : Monotone g)
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet f) d)
    (hdi : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet g) d⁻¹)
    {i : Fin (n - 1)} (hi : i ∈ levelParabolicSet f)
    (hgi : i ∈ levelParabolicSet (g ∘ d)) :
    ∃ j ∈ levelParabolicSet g, d * transposition i = transposition j * d := by
  have hsucc := val_apply_strandSucc_eq_succ_of_isMinimalCosetRep hf hg hd hdi hi
    (mem_levelParabolicSet.mp hgi)
  let j : Fin (n - 1) := ⟨d (strand i), by have := (d (strandSucc i)).isLt; omega⟩
  have hj₀ : strand j = d (strand i) := Fin.ext (by simp [j])
  have hj₁ : strandSucc j = d (strandSucc i) :=
    Fin.ext (by simpa using hsucc.symm)
  refine ⟨j, ?_, ?_⟩
  · rw [mem_levelParabolicSet, hj₀, hj₁]
    exact mem_levelParabolicSet.mp hgi
  · simp only [transposition_eq_swap, Equiv.mul_swap_eq_swap_mul, hj₀, hj₁]

/-- **A block collision gives intertwining simple generators.** If distinct letters lie in
one `f`-block and their images lie in one `g`-block, a distinguished double-coset representative
intertwines a simple generator of each parabolic. -/
theorem exists_transposition_mul_eq_of_not_injective
    (hf : Monotone f) (hg : Monotone g)
    (hd : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet f) d)
    (hdi : (permCoxeterSystem n).IsMinimalCosetRep (levelParabolicSet g) d⁻¹)
    (h : ¬Function.Injective (fun x => (f x, g (d x)))) :
    ∃ i ∈ levelParabolicSet f, ∃ j ∈ levelParabolicSet g,
      d * transposition i = transposition j * d := by
  cases n with
  | zero => exact (h (fun x => Fin.elim0 x)).elim
  | succ m =>
    let F : Fin (m + 1) →o α ×ₗ β :=
      ⟨fun x => toLex (f x, g (d x)), monotone_lex_blocks_of_isMinimalCosetRep hf hg hd⟩
    have hn : ¬Function.Injective F := fun hinj => h (fun _ _ heq => hinj (congrArg toLex heq))
    rw [Fin.orderHom_injective_iff] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have ha : strand (n := m + 1) i = i.castSucc := Fin.ext (by simp)
    have hb : strandSucc (n := m + 1) i = i.succ := Fin.ext (by simp)
    have heq : f (strand i) = f (strandSucc i) ∧
        g (d (strand i)) = g (d (strandSucc i)) := by
      simpa only [F, OrderHom.coe_mk, toLex_inj, Prod.mk.injEq, ha, hb] using hi
    have hif : i ∈ levelParabolicSet f := mem_levelParabolicSet.mpr heq.1
    obtain ⟨j, hj, hij⟩ := exists_transposition_mul_eq_of_isMinimalCosetRep hf hg hd hdi hif
      (mem_levelParabolicSet.mpr heq.2)
    exact ⟨i, hif, j, hj, hij⟩

end TauCeti
