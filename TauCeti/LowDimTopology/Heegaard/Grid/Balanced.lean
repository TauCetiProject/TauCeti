/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Balanced
public import TauCeti.LowDimTopology.Heegaard.Grid.Grading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.LowDimTopology.Heegaard.Admissibility

/-!
# The Heegaard diagram of a grid is balanced and admissible

Let `G` be an `n × n` grid diagram, viewed as a multi-pointed genus-one Heegaard diagram
(`TauCeti.GridDiagram.heegaardRegionSystem`): the `α`-curves are the horizontal grid circles, the
`β`-curves the vertical ones, every region is a square, and the `O`- and `X`-markings are the
basepoints. This file shows that this diagram has the shape that the Heegaard Floer theory of a
multi-pointed diagram requires.

* **Components.** The components of `Σ - α` are the rows of squares and those of `Σ - β` the
  columns (`TauCeti.GridDiagram.sameAlphaComponent_heegaardRegionSystem_iff`,
  `TauCeti.GridDiagram.sameBetaComponent_heegaardRegionSystem_iff`). Each row is an annulus: with
  Euler characteristic `1` for every square, the row cut along the horizontal circles has Euler
  characteristic `0` and two boundary circles
  (`TauCeti.GridDiagram.alphaComponentEuler_heegaardRegionSystem`,
  `TauCeti.GridDiagram.alphaComponentBoundaryCount_heegaardRegionSystem`), so its domain has Maslov
  index two (`TauCeti.GridDiagram.maslovIndex_alphaComponentDomain_heegaardRegionSystem`).
* **Balanced.** Pointed at the squares `(c, σ c)` of a grid state `σ`, one in each row and one in
  each column, the diagram is balanced of genus one with `n` basepoints
  (`TauCeti.GridDiagram.isBalanced_withBasepoints`): it has `n = 1 + n - 1` curves of each kind,
  Euler measure `n² - n² = 0`, and one basepoint in each row and in each column. The `O`-markings
  (`σ = G.O`) and the `X`-markings (`σ = G.X`) are such pointings, so the diagram has one `w`-`z`
  pair in each component of `Σ - α` and in each component of `Σ - β`.
* **Admissible.** A periodic domain `P` of the diagram pointed at `σ` is a sum of horizontal and
  vertical annuli, `P(c, r) = a(r) + b(c)` with `∑ a + ∑ b = ∑ c, P(c, σ c) = 0`. So its total
  area is `n (∑ a + ∑ b) = 0` (`TauCeti.GridDiagram.sum_eq_zero_of_mem_periodicDomains`) and its
  Maslov index is `2 n_O(P) = 2 (∑ a + ∑ b) = 0`
  (`TauCeti.GridDiagram.maslovIndex_eq_zero_of_mem_periodicDomains`). The uniform area form
  therefore makes the diagram weakly admissible
  (`TauCeti.GridDiagram.weaklyAdmissible_withBasepoints`), and since every periodic domain has
  index zero it is strongly admissible at every generator
  (`TauCeti.GridDiagram.stronglyAdmissible_withBasepoints`). The doubly pointed diagram, with
  both the `O`- and the `X`-markings, has fewer periodic domains and is weakly admissible too
  (`TauCeti.GridDiagram.weaklyAdmissible_heegaardRegionSystem`).
* **Finiteness.** As a balanced, strongly admissible diagram whose components of `Σ - α` are
  annuli, the diagram has only finitely many nonnegative domains from `x` to `y` of each Maslov
  index, whatever their multiplicities at the markings
  (`TauCeti.GridDiagram.finite_setOf_isDomainBetween_nonneg_maslovIndex_eq`). This is the
  finiteness behind the differentials that record the multiplicity at each `O`-marking by its own
  variable `U_i`.

## Main results

* `TauCeti.GridDiagram.sameAlphaComponent_heegaardRegionSystem_iff`,
  `TauCeti.GridDiagram.sameBetaComponent_heegaardRegionSystem_iff`: the components of `Σ - α` and
  `Σ - β` are the rows and the columns.
* `TauCeti.GridDiagram.isBalanced_withBasepoints`: the diagram pointed at a grid state is balanced
  of genus one.
* `TauCeti.GridDiagram.weaklyAdmissible_withBasepoints`,
  `TauCeti.GridDiagram.stronglyAdmissible_withBasepoints`,
  `TauCeti.GridDiagram.weaklyAdmissible_heegaardRegionSystem`: admissibility.
* `TauCeti.GridDiagram.finite_setOf_isDomainBetween_nonneg_maslovIndex_eq`: finitely many
  nonnegative domains of each Maslov index.

## References

* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2,
  where a grid diagram is a multi-pointed Heegaard diagram of `S³` with one `O` and one `X` in
  each component of `Σ - α` and of `Σ - β`, and every periodic domain, a sum of row and column
  annuli with `n_O = 0`, has area zero for the uniform area form, so the diagram is admissible.
* P. Ozsváth and Z. Szabó, *Holomorphic disks, link invariants and the multi-variable Alexander
  polynomial*, Algebr. Geom. Topol. **8** (2008),
  [arXiv:math/0512286](https://arxiv.org/abs/math/0512286), §3 (balanced multi-pointed diagrams
  and their admissibility).
-/

public section

namespace TauCeti

open Finset HeegaardRegionSystem

variable {n : ℕ}

namespace GridDiagram

variable [NeZero n] (G : GridDiagram n)

section Components

variable {G}

/-- **The components of `Σ - α` are the rows.** Two squares of a grid diagram lie in the same
component of the torus cut along the horizontal circles exactly when they lie in the same row:
neighbouring squares of a row lie on the two sides of a vertical arc. -/
@[simp]
theorem sameAlphaComponent_heegaardRegionSystem_iff {p q : Fin n × Fin n} :
    G.heegaardRegionSystem.SameAlphaComponent p q ↔ p.2 = q.2 := by
  refine ⟨SameAlphaComponent.apply_eq (f := Prod.snd) fun _ => by simp, fun h => ?_⟩
  -- The squares `(c, r)` and `(c + 1, r)` lie on the two sides of the vertical arc at `(c + 1, r)`.
  have key (k : ℕ) : G.heegaardRegionSystem.SameAlphaComponent p ((finRotate n ^ k) p.1, p.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ih.trans ?_
      have := G.heegaardRegionSystem.sameAlphaComponent_betaLeft_betaRight
        ((finRotate n ^ (k + 1)) p.1, p.2)
      simpa only [heegaardRegionSystem_betaLeft, heegaardRegionSystem_betaRight, pow_succ',
        Equiv.Perm.mul_apply, Equiv.symm_apply_apply] using this
  obtain ⟨k, hk⟩ := (isCycleOn_finRotate (n := n)).exists_pow_eq' Set.finite_univ (Set.mem_univ p.1)
    (Set.mem_univ q.1)
  simpa [hk, h] using key k

/-- **The components of `Σ - β` are the columns.** Two squares of a grid diagram lie in the same
component of the torus cut along the vertical circles exactly when they lie in the same column:
neighbouring squares of a column lie on the two sides of a horizontal arc. -/
@[simp]
theorem sameBetaComponent_heegaardRegionSystem_iff {p q : Fin n × Fin n} :
    G.heegaardRegionSystem.SameBetaComponent p q ↔ p.1 = q.1 := by
  refine ⟨SameBetaComponent.apply_eq (f := Prod.fst) fun _ => by simp, fun h => ?_⟩
  -- The squares `(c, r)` and `(c, r + 1)` lie on the two sides of the horizontal arc at
  -- `(c, r + 1)`.
  have key (k : ℕ) : G.heegaardRegionSystem.SameBetaComponent p (p.1, (finRotate n ^ k) p.2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ih.trans ?_
      have := G.heegaardRegionSystem.sameBetaComponent_alphaLeft_alphaRight
        (p.1, (finRotate n ^ (k + 1)) p.2)
      simp only [heegaardRegionSystem_alphaLeft, heegaardRegionSystem_alphaRight, pow_succ',
        Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at this ⊢
      exact this.symm
  obtain ⟨k, hk⟩ := (isCycleOn_finRotate (n := n)).exists_pow_eq' Set.finite_univ (Set.mem_univ p.2)
    (Set.mem_univ q.2)
  simpa [hk, h] using key k

variable (G)

/-- **A row of squares cut along the horizontal circles has Euler characteristic zero.** With
Euler characteristic `1` for every square, the component of `Σ - α` containing `p` has as many
squares as vertical arcs. -/
@[simp]
theorem alphaComponentEuler_heegaardRegionSystem (p : Fin n × Fin n) :
    G.heegaardRegionSystem.alphaComponentEuler 1 p = 0 := by
  -- The squares to the left of the vertical arcs are all the squares, each once.
  rw [alphaComponentEuler_def, sub_eq_zero]
  simp only [Pi.one_apply, one_mul, heegaardRegionSystem_betaLeft]
  exact (Equiv.sum_comp ((finRotate n).symm.prodCongr (Equiv.refl _))
    (G.heegaardRegionSystem.alphaComponentDomain p)).symm

/-- **A row of squares has two boundary circles.** The row of `p` lies above the horizontal
circle of its own row and below the next one. -/
@[simp]
theorem alphaComponentBoundaryCount_heegaardRegionSystem (p : Fin n × Fin n) :
    G.heegaardRegionSystem.alphaComponentBoundaryCount p = 2 := by
  classical
  rw [alphaComponentBoundaryCount_def]
  have h₁ : ({i | ∃ q, G.heegaardRegionSystem.alpha q = i ∧
      G.heegaardRegionSystem.SameAlphaComponent (G.heegaardRegionSystem.alphaLeft q) p} :
        Finset (Fin n)) = {p.2} := by
    ext i
    simp only [heegaardRegionSystem_alpha, heegaardRegionSystem_alphaLeft,
      sameAlphaComponent_heegaardRegionSystem_iff, mem_filter, mem_univ, true_and,
      mem_singleton]
    exact ⟨fun ⟨_, hq, hqp⟩ => hq ▸ hqp, fun h => ⟨(p.1, i), rfl, h⟩⟩
  have h₂ : ({i | ∃ q, G.heegaardRegionSystem.alpha q = i ∧
      G.heegaardRegionSystem.SameAlphaComponent (G.heegaardRegionSystem.alphaRight q) p} :
        Finset (Fin n)) = {finRotate n p.2} := by
    ext i
    simp only [heegaardRegionSystem_alpha, heegaardRegionSystem_alphaRight,
      sameAlphaComponent_heegaardRegionSystem_iff, mem_filter, mem_univ, true_and,
      mem_singleton, Equiv.symm_apply_eq]
    exact ⟨fun ⟨_, hq, hqp⟩ => hq ▸ hqp, fun h => ⟨(p.1, i), rfl, h⟩⟩
  -- The two sides differ from `h₁` and `h₂` only in their decidability instances.
  convert congrArg₂ (· + ·) (congrArg card h₁) (congrArg card h₂)
  simp

/-- **A row annulus has Maslov index two.** With Euler characteristic `1` for every square, the
domain of a row of squares has Maslov index two at any two generators. -/
theorem maslovIndex_alphaComponentDomain_heegaardRegionSystem
    (x y : G.heegaardRegionSystem.Generator) (p : Fin n × Fin n) :
    G.heegaardRegionSystem.maslovIndex 1 x y (G.heegaardRegionSystem.alphaComponentDomain p) = 2 :=
  G.heegaardRegionSystem.maslovIndex_alphaComponentDomain_eq_two (by simp) x y

end Components

section Balanced

/-- **The grid diagram pointed at a grid state is balanced of genus one.** Pointed at the squares
`(c, σ c)` of a grid state `σ`, one in each row and one in each column, the Heegaard diagram of a
grid diagram is a balanced diagram of genus one with `n` basepoints. The `O`-markings `G.O` and
the `X`-markings `G.X` are such grid states. -/
theorem isBalanced_withBasepoints (σ : GridState n) :
    (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).IsBalanced 1 1 where
  add_one_eq_add_card := by simp [add_comm]
  sum_sub_card_eq := by simp
  eq_of_sameAlphaComponent z z' h := σ.toPerm.injective (by simpa using h)
  exists_sameAlphaComponent r := ⟨σ.toPerm.symm r.2, by simp⟩
  eq_of_sameBetaComponent z z' h := by simpa using h
  exists_sameBetaComponent r := ⟨r.1, by simp⟩

end Balanced

section Admissible

variable {G}

/-- A periodic domain of the grid diagram pointed at a grid state `σ` is a sum of horizontal and
vertical annuli, `P(c, r) = a(r) + b(c)`, with `∑ a + ∑ b = 0`: its multiplicity on the squares of
`σ`, one in each row and each column, is `∑ a + ∑ b`. -/
private theorem exists_eq_add_sum_add_sum_eq_zero (σ : GridState n) {P : Fin n × Fin n → ℤ}
    (hP : P ∈ (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).periodicDomains) :
    ∃ a b : Fin n → ℤ, (∀ c r, P (c, r) = a r + b c) ∧ ∑ r, a r + ∑ c, b c = 0 := by
  obtain ⟨a, b, h⟩ := G.exists_eq_add_of_isDomainBetween_self
    ((isDomainBetween_withBasepoints _).mp
      (isDomainBetween_of_mem_periodicDomains hP (G.gridStateEquivGenerator σ)))
  refine ⟨a, b, h, ?_⟩
  rw [← sum_apply_of_eq_add h σ]
  exact sum_eq_zero fun c _ => basepoint_eq_zero_of_mem_periodicDomains hP c

/-- **Periodic domains of a grid diagram have area zero.** A periodic domain of the Heegaard
diagram of a grid diagram pointed at a grid state has total multiplicity zero: it is
`P(c, r) = a(r) + b(c)` with total multiplicity `n (∑ a + ∑ b)`, and `∑ a + ∑ b` is its
multiplicity on the squares of the grid state. -/
theorem sum_eq_zero_of_mem_periodicDomains (σ : GridState n) {P : Fin n × Fin n → ℤ}
    (hP : P ∈ (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).periodicDomains) :
    ∑ p, P p = 0 := by
  obtain ⟨a, b, h, hab⟩ := exists_eq_add_sum_add_sum_eq_zero σ hP
  rw [Fintype.sum_prod_type]
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← smul_sum, ← smul_add,
    hab, smul_zero]

/-- **Periodic domains of a grid diagram have Maslov index zero.** With Euler characteristic `1`
for every square, a periodic domain of the Heegaard diagram of a grid diagram pointed at a grid
state has Maslov index `2 n_O(P) = 2 (∑ a + ∑ b) = 0`. -/
theorem maslovIndex_eq_zero_of_mem_periodicDomains (σ : GridState n) {P : Fin n × Fin n → ℤ}
    (hP : P ∈ (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).periodicDomains)
    (x : G.heegaardRegionSystem.Generator) :
    G.heegaardRegionSystem.maslovIndex 1 x x P = 0 := by
  obtain ⟨a, b, h, hab⟩ := exists_eq_add_sum_add_sum_eq_zero σ hP
  rw [G.maslovIndex_eq_two_mul_sum_basepoint_inl_of_isDomainBetween_self
    ((isDomainBetween_withBasepoints _).mp (isDomainBetween_of_mem_periodicDomains hP x))]
  simp only [heegaardRegionSystem_basepoint_inl]
  rw [← Int.cast_sum, sum_apply_of_eq_add h G.O, hab, Int.cast_zero, mul_zero]

variable (G)

/-- **The grid diagram is weakly admissible.** Pointed at a grid state, for instance at the
`O`-markings or at the `X`-markings, the Heegaard diagram of a grid diagram is weakly admissible:
the uniform area form gives every periodic domain area zero. -/
theorem weaklyAdmissible_withBasepoints (σ : GridState n) :
    (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).WeaklyAdmissible := by
  refine (weaklyAdmissible_iff_exists_pos_forall_sum_mul_eq_zero _).mpr
    ⟨1, fun _ => one_pos, fun P hP => ?_⟩
  simp only [Pi.one_apply, one_mul]
  exact_mod_cast sum_eq_zero_of_mem_periodicDomains σ hP

/-- **The doubly pointed grid diagram is weakly admissible.** Pointed at both its `O`- and its
`X`-markings, the Heegaard diagram of a grid diagram is weakly admissible: its periodic domains
are periodic for the diagram pointed at the `O`-markings alone. -/
theorem weaklyAdmissible_heegaardRegionSystem : G.heegaardRegionSystem.WeaklyAdmissible := by
  refine weaklyAdmissible_iff.mpr fun P hP hP₀ =>
    weaklyAdmissible_iff.mp (G.weaklyAdmissible_withBasepoints G.O) P ?_ hP₀
  obtain ⟨hD, hz⟩ := (isDomainBetween_self_iff (x := G.gridStateEquivGenerator G.O)).mpr hP
  exact isDomainBetween_self_iff.mp
    ⟨(isDomainBetween_withBasepoints (H := G.heegaardRegionSystem) _).mpr hD,
      fun c => by simpa using hz (Sum.inl c)⟩

/-- **The grid diagram is strongly admissible.** Pointed at a grid state, for instance at the
`O`-markings or at the `X`-markings, the Heegaard diagram of a grid diagram is strongly
admissible at every generator, with Euler characteristic `1` for every square. -/
theorem stronglyAdmissible_withBasepoints (σ : GridState n)
    (x : G.heegaardRegionSystem.Generator) :
    (G.heegaardRegionSystem.withBasepoints fun c => (c, σ c)).StronglyAdmissible 1 x := by
  refine stronglyAdmissible_iff.mpr fun P hP hne _ => ?_
  rw [maslovIndex_withBasepoints, maslovIndex_eq_zero_of_mem_periodicDomains σ hP, zero_div]
  -- Otherwise `-P` would be a nonzero nonnegative periodic domain.
  obtain ⟨r, hr⟩ : ∃ r, 0 < P r := by
    by_contra! hpos
    exact hne (neg_eq_zero.mp (weaklyAdmissible_iff.mp (G.weaklyAdmissible_withBasepoints σ) (-P)
      (neg_mem hP) fun r => neg_nonneg.mpr (hpos r)))
  exact ⟨r, by exact_mod_cast hr⟩

/-- **Finitely many nonnegative domains of each Maslov index.** With Euler characteristic `1` for
every square, the Heegaard diagram of a grid diagram has only finitely many nonnegative domains
from `x` to `y` of Maslov index `m`, whatever their multiplicities at the markings. -/
theorem finite_setOf_isDomainBetween_nonneg_maslovIndex_eq (x y : G.heegaardRegionSystem.Generator)
    (m : ℚ) :
    {D | G.heegaardRegionSystem.IsDomainBetween x y D ∧ 0 ≤ D ∧
      G.heegaardRegionSystem.maslovIndex 1 x y D = m}.Finite := by
  have hH := G.stronglyAdmissible_withBasepoints G.O y
  have := hH.finite_setOf_isDomainBetween_nonneg_index_of_alphaComponent
    (G.isBalanced_withBasepoints G.O).eq_of_sameAlphaComponent (fun c => by simp) x m
  simpa only [isDomainBetween_withBasepoints, maslovIndex_withBasepoints] using this

end Admissible

end GridDiagram

end TauCeti
