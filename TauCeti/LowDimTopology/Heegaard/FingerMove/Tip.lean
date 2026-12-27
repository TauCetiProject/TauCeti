/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FingerMove.HatDifferential
public import TauCeti.LowDimTopology.Heegaard.FingerMove.Nice

/-!
# The new generators of a finger move and the tip of the finger

A finger move (`TauCeti.HeegaardRegionSystem.fingerMove`) pushes a finger of the `α`-arc starting
at `a = P.alphaStart` across the `β`-arc starting at `b = P.betaStart`, creating the two new
intersection points `Sum.inr 0` and `Sum.inr 1`, both on the `α`-curve `A` of `a` and the
`β`-curve `B` of `b`, and the tip of the finger, the bigon `Sum.inr 1` with its corners at the two
new points. The old generators are generators of the new diagram
(`TauCeti.HeegaardRegionSystem.fingerMoveGenerator`), and their hat differential is computed in
`TauCeti.LowDimTopology.Heegaard.FingerMove.HatDifferential`. This file treats the other
generators, which use a new point, and the tip.

**The new generators come in pairs.** A generator `y` of the new diagram matching `A` with `B`
gives two generators `TauCeti.HeegaardRegionSystem.fingerMoveTipGenerator hP y hy 0` and
`… 1`, which agree with `y` away from `A` and use the new point `Sum.inr 0`, respectively
`Sum.inr 1`, on `A`. Every generator of the new diagram is either an old generator or one of these
(`TauCeti.HeegaardRegionSystem.exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator`), and
the two kinds are distinct. The generators using `Sum.inr k` form the set
`TauCeti.HeegaardRegionSystem.fingerMoveTipGenerators hP k`; replacing the new point is a
bijection `TauCeti.HeegaardRegionSystem.fingerMoveTipEquiv` between the two sets, and the
generators using neither new point are exactly the old ones
(`TauCeti.HeegaardRegionSystem.compl_union_fingerMoveTipGenerators`,
`TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`).

**The tip joins each pair.** The tip `Pi.single (Sum.inr 1) 1` is a domain from the generator
using `Sum.inr 1` to the one using `Sum.inr 0`
(`TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_single_inr_one`). It is a bigon with
one corner at each new point, so its Euler measure is `1 - 2/4 = 1/2`, its point measure at each
of the two generators is `1/4`, and its Maslov index is `1`
(`TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_single_inr_one`). Being nonnegative and away
from the basepoints, it is counted by the hat differential.

**Every domain between the new generators is a transported domain plus a multiple of the tip.**
The corner conditions of a domain `D` at the two new points determine its multiplicities on the
tip and on the piece cut off from the region of the finger from those on the old regions. For a
domain from a generator using `Sum.inr k` to one using `Sum.inr l` they say that `D` is the
transport `TauCeti.HeegaardRegionSystem.fingerMoveDomain` of its restriction to the old regions,
plus `k - l` times the tip
(`TauCeti.HeegaardRegionSystem.eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator`).

**The coefficient of the pair.** When the original diagram is weakly admissible, the tip is the
only domain counted by the hat differential from the generator using `Sum.inr 1` to its partner,
so that coefficient is `1`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_one_zero`):
another counted domain differs from the tip by a periodic domain whose restriction to the old
regions is a nonnegative periodic domain of the original diagram, hence zero. In the other
direction no domain is counted
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_zero_one`),
since adding the tip would give a nonnegative periodic domain, nonzero on the tip. These are the
coefficients of the pairs of new generators that are cancelled against each other in the isotopy
invariance of the hat homology; this file does not carry out that cancellation.

**The finger move across a `β`-arc having the finger on its left.** The move
`TauCeti.HeegaardRegionSystem.leftFingerMove` is the finger move of the diagram with the `β`-curves
reversed, with the `β`-curves reversed back. It has the same new points and the same tip, and the
two new points follow each other in the opposite order only along the `β`-curve. Reversing the
`β`-curves changes neither the generators, nor the domains between them, nor their Maslov indices
(`TauCeti.HeegaardRegionSystem.leftFingerMoveGeneratorEquiv`), so all of the above holds for this
move too, with the same direction: the generators using a new point,
`TauCeti.HeegaardRegionSystem.leftFingerMoveTipGenerator hP y hy k`, come in pairs, the tip is a
domain of Maslov index one from the generator using `Sum.inr 1` to the one using `Sum.inr 0`, and
the hat differential joins them with coefficient one in that direction and zero in the other
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_leftFingerMoveTipGenerator_one_zero`,
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_leftFingerMoveTipGenerator_zero_one`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.fingerMoveTipGenerator`: the generator of the new diagram which
  agrees with `y` away from the `α`-curve of the finger and uses a new point on it.
* `TauCeti.HeegaardRegionSystem.fingerMoveTipGenerators`: the generators of the new diagram using
  a given new point.
* `TauCeti.HeegaardRegionSystem.fingerMoveTipEquiv`: exchanging the new point.
* `TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv`: the old generators are the
  generators using neither new point.
* `TauCeti.HeegaardRegionSystem.leftFingerMoveTipGenerator`: the same for the finger move across a
  `β`-arc having the finger on its left.

## Main results

* `TauCeti.HeegaardRegionSystem.exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator`: every
  generator of the new diagram is an old one or uses a new point.
* `TauCeti.HeegaardRegionSystem.isDomainBetween_fingerMove_single_inr_one` and
  `TauCeti.HeegaardRegionSystem.maslovIndex_fingerMove_single_inr_one`: the tip is a domain of
  Maslov index one between the two generators of a pair.
* `TauCeti.HeegaardRegionSystem.eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator`:
  the domains between new generators.
* `TauCeti.HeegaardRegionSystem.apply_inr_zero_eq_of_isDomainBetween_fingerMove`: the
  multiplicity of a domain on the piece cut off from the region of the finger.
* `hatDomains_fingerMoveGenerator_eq_empty_of_mem_fingerMoveTipGenerators`, in the namespace
  `TauCeti.HeegaardRegionSystem`: when the finger leaves into a region containing a basepoint, no
  domain is counted from a generator using the second new point to an old generator.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDomains_fingerMoveTipGenerator_one_zero`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_one_zero`
  and their counterparts `…_zero_one`: the hat differential joins the two generators of a pair
  with coefficient one in one direction and zero in the other.
* `TauCeti.HeegaardRegionSystem.hatDomains_eq_empty_of_mem_fingerMoveTipGenerators_of_mem_range`:
  when the finger leaves into a region containing a basepoint, no domain is counted from a generator
  using the second new point to an old generator.
* `TauCeti.HeegaardRegionSystem.exists_eq_leftFingerMoveGenerator_or_eq_leftFingerMoveTipGenerator`,
  `TauCeti.HeegaardRegionSystem.isDomainBetween_leftFingerMove_single_inr_one`,
  `TauCeti.HeegaardRegionSystem.maslovIndex_leftFingerMove_single_inr_one`,
  `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_leftFingerMoveTipGenerator_one_zero`
  and the other results named with `leftFingerMove` in place of `fingerMove`: the same for the
  finger move across a `β`-arc having the finger on its left.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (isotopy invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  Definition 3.3 (nice isotopies) and §7 (invariance under nice moves).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), [arXiv:math/0502404](https://arxiv.org/abs/math/0502404), §4 (the Maslov index
  `μ(D) = e(D) + n_x(D) + n_y(D)`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

variable [DecidableEq Point] {P : FingerPath Point}

section Right

variable (hP : H.IsFingerPath P)

section Generator

/-- **A generator using a new point.** For a generator `y` of the diagram after the finger move
matching the `α`-curve `A` of the finger with the `β`-curve `B` it crosses, the generator which
agrees with `y` away from `A` and uses the new point `Sum.inr k` on `A`, which lies on `B`. -/
def fingerMoveTipGenerator (y : (H.fingerMove hP).Generator)
    (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2) :
    (H.fingerMove hP).Generator :=
  ⟨y.1, fun i => if h : i = H.alpha P.alphaStart then ⟨Sum.inr k, by simp [h, hy]⟩ else y.2 i⟩

variable {H hP} {y : (H.fingerMove hP).Generator}
  {hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart}

@[simp]
theorem fingerMoveTipGenerator_fst (k : Fin 2) :
    (H.fingerMoveTipGenerator hP y hy k).1 = y.1 :=
  (rfl)

theorem fingerMoveTipGenerator_val (k : Fin 2) (i : Fin n) :
    ((H.fingerMoveTipGenerator hP y hy k).2 i : Point ⊕ Fin 2) =
      if i = H.alpha P.alphaStart then Sum.inr k else y.2 i := by
  unfold fingerMoveTipGenerator
  dsimp only
  split_ifs <;> rfl

/-- On the `α`-curve of the finger, `H.fingerMoveTipGenerator hP y hy k` uses the new point
`Sum.inr k`. -/
@[simp]
theorem fingerMoveTipGenerator_val_alpha (k : Fin 2) :
    ((H.fingerMoveTipGenerator hP y hy k).2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) =
      Sum.inr k := by
  simp [fingerMoveTipGenerator_val]

/-- Away from the `α`-curve of the finger, `H.fingerMoveTipGenerator hP y hy k` agrees with
`y`. -/
@[simp]
theorem fingerMoveTipGenerator_val_of_ne (k : Fin 2) {i : Fin n}
    (hi : i ≠ H.alpha P.alphaStart) :
    ((H.fingerMoveTipGenerator hP y hy k).2 i : Point ⊕ Fin 2) = y.2 i := by
  simp [fingerMoveTipGenerator_val, hi]

/-- Changing the new point used by a generator using a new point only depends on the new point
chosen last. -/
@[simp]
theorem fingerMoveTipGenerator_fingerMoveTipGenerator (k l : Fin 2) :
    H.fingerMoveTipGenerator hP (H.fingerMoveTipGenerator hP y hy k)
        (by rwa [fingerMoveTipGenerator_fst]) l =
      H.fingerMoveTipGenerator hP y hy l := by
  refine (H.fingerMove hP).point_injective (funext fun i => ?_)
  by_cases hi : i = H.alpha P.alphaStart
  · subst hi
    simp
  · simp [hi]

/-- The two generators of a pair are distinct. -/
@[simp]
theorem fingerMoveTipGenerator_inj {k l : Fin 2} :
    H.fingerMoveTipGenerator hP y hy k = H.fingerMoveTipGenerator hP y hy l ↔ k = l := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun g : (H.fingerMove hP).Generator =>
    (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2)) h
  simpa using h'

/-- A generator using a new point is not an old generator. -/
@[simp]
theorem fingerMoveGenerator_ne_fingerMoveTipGenerator (x : H.Generator) (k : Fin 2) :
    H.fingerMoveGenerator hP x ≠ H.fingerMoveTipGenerator hP y hy k := by
  intro h
  have h' := congrArg (fun g : (H.fingerMove hP).Generator =>
    (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2)) h
  simp at h'

variable (H hP) in
/-- **The generators of the diagram after a finger move.** Every generator of the new diagram is
an old generator, or uses one of the two new points on the `α`-curve of the finger and is then
`H.fingerMoveTipGenerator hP y hy k` for itself. -/
theorem exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator
    (y : (H.fingerMove hP).Generator) :
    (∃ x, y = H.fingerMoveGenerator hP x) ∨
      ∃ (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2),
        y = H.fingerMoveTipGenerator hP y hy k := by
  by_cases h : ∃ i k, (y.2 i : Point ⊕ Fin 2) = Sum.inr k
  · obtain ⟨i, k, hik⟩ := h
    have hα := (H.fingerMove hP).alpha_coe y i
    have hβ := (H.fingerMove hP).beta_coe y i
    rw [hik] at hα hβ
    simp only [fingerMove_alpha, Sum.elim_inr] at hα
    subst hα
    simp only [fingerMove_beta, Sum.elim_inr] at hβ
    refine Or.inr ⟨hβ.symm, k, (H.fingerMove hP).point_injective (funext fun j => ?_)⟩
    by_cases hj : j = H.alpha P.alphaStart
    · subst hj
      simp [hik]
    · simp [hj]
  · simp only [not_exists] at h
    have hl (i : Fin n) : ∃ q, (y.2 i : Point ⊕ Fin 2) = Sum.inl q := by
      rcases hq : (y.2 i : Point ⊕ Fin 2) with q | k
      · exact ⟨q, rfl⟩
      · exact absurd hq (h i k)
    choose q hq using hl
    have hα (i : Fin n) : H.alpha (q i) = i := by
      simpa [hq i] using (H.fingerMove hP).alpha_coe y i
    have hβ (i : Fin n) : H.beta (q i) = y.1 i := by
      simpa [hq i] using (H.fingerMove hP).beta_coe y i
    refine Or.inl ⟨H.generatorOf y.1 q hα hβ,
      (H.fingerMove hP).point_injective (funext fun i => ?_)⟩
    simp [hq i]

/-- The `0`-chain of a generator using a new point, at the new points: it is `1` at the new point
used and `0` at the other. -/
theorem generatorChain_fingerMoveTipGenerator_inr (k j : Fin 2) :
    (H.fingerMove hP).generatorChain (H.fingerMoveTipGenerator hP y hy k) (Sum.inr j) =
      if k = j then 1 else 0 := by
  simp [HeegaardIntersectionSystem.generatorChain_apply]

/-- Away from the new points, the `0`-chain of a generator using a new point does not depend on
which of the two new points it uses. -/
theorem generatorChain_fingerMoveTipGenerator_inl (k l : Fin 2) (q : Point) :
    (H.fingerMove hP).generatorChain (H.fingerMoveTipGenerator hP y hy k) (Sum.inl q) =
      (H.fingerMove hP).generatorChain (H.fingerMoveTipGenerator hP y hy l) (Sum.inl q) := by
  simp only [HeegaardIntersectionSystem.generatorChain_apply, fingerMove_alpha, Sum.elim_inl,
    HeegaardIntersectionSystem.point_apply, fingerMoveTipGenerator_val]
  split_ifs <;> simp_all

/-- The `0`-chains of the two generators of a pair differ by the difference of the two new
points. -/
theorem generatorChain_fingerMoveTipGenerator_sub (k l : Fin 2) :
    (H.fingerMove hP).generatorChain (H.fingerMoveTipGenerator hP y hy k) -
        (H.fingerMove hP).generatorChain (H.fingerMoveTipGenerator hP y hy l) =
      Pi.single (Sum.inr k) 1 - Pi.single (Sum.inr l) 1 := by
  ext (q | j)
  · rw [Pi.sub_apply, generatorChain_fingerMoveTipGenerator_inl k l q, sub_self]
    simp
  · rw [Pi.sub_apply, generatorChain_fingerMoveTipGenerator_inr,
      generatorChain_fingerMoveTipGenerator_inr]
    fin_cases k <;> fin_cases l <;> fin_cases j <;> simp

/-- The points of a generator using a new point: those of the generator it is built from, with the
point on the `α`-curve of the finger replaced by the new point. -/
theorem point_fingerMoveTipGenerator (k : Fin 2) :
    (H.fingerMove hP).point (H.fingerMoveTipGenerator hP y hy k) =
      Function.update ((H.fingerMove hP).point y) (H.alpha P.alphaStart) (Sum.inr k) := by
  ext i
  simp [fingerMoveTipGenerator_val, Function.update_apply]

end Generator

section TipGenerators

/-- The generators of the diagram after a finger move using the new point `Sum.inr k` on the
`α`-curve of the finger. -/
def fingerMoveTipGenerators (k : Fin 2) : Set (H.fingerMove hP).Generator :=
  {g | (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) = Sum.inr k}

variable {H hP} {g : (H.fingerMove hP).Generator} {k : Fin 2}

@[simp]
theorem mem_fingerMoveTipGenerators :
    g ∈ H.fingerMoveTipGenerators hP k ↔
      (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) = Sum.inr k :=
  Iff.rfl

/-- A generator using a new point matches the `α`-curve of the finger with the `β`-curve it
crosses, on which the new points lie. -/
theorem fst_alpha_of_mem_fingerMoveTipGenerators (hg : g ∈ H.fingerMoveTipGenerators hP k) :
    g.1 (H.alpha P.alphaStart) = H.beta P.betaStart := by
  have hβ := (H.fingerMove hP).beta_coe g (H.alpha P.alphaStart)
  rw [mem_fingerMoveTipGenerators.mp hg] at hβ
  simpa using hβ.symm

theorem fingerMoveTipGenerator_mem_fingerMoveTipGenerators (y : (H.fingerMove hP).Generator)
    (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2) :
    H.fingerMoveTipGenerator hP y hy k ∈ H.fingerMoveTipGenerators hP k :=
  fingerMoveTipGenerator_val_alpha k

/-- A generator using the new point `Sum.inr k` is the generator using `Sum.inr k` built from
itself. -/
theorem fingerMoveTipGenerator_eq_self (hg : g ∈ H.fingerMoveTipGenerators hP k) :
    H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators hg) k = g := by
  refine (H.fingerMove hP).point_injective (funext fun i => ?_)
  by_cases hi : i = H.alpha P.alphaStart
  · subst hi
    simpa using hg.symm
  · simp [hi]

/-- The `0`-chain of a generator using the new point `Sum.inr k`, at the new points: it is `1` at
`Sum.inr k` and `0` at the other one. -/
theorem generatorChain_inr_of_mem_fingerMoveTipGenerators
    (hg : g ∈ H.fingerMoveTipGenerators hP k) (j : Fin 2) :
    (H.fingerMove hP).generatorChain g (Sum.inr j) = if k = j then 1 else 0 := by
  rw [← fingerMoveTipGenerator_eq_self hg, generatorChain_fingerMoveTipGenerator_inr]

/-- For distinct `k ≠ l`, the generators using `Sum.inr k` and those using `Sum.inr l` are
disjoint. -/
theorem disjoint_fingerMoveTipGenerators {k l : Fin 2} (hkl : k ≠ l) :
    Disjoint (H.fingerMoveTipGenerators hP k) (H.fingerMoveTipGenerators hP l) :=
  Set.disjoint_left.mpr fun _ hk hl => hkl (Sum.inr_injective (hk.symm.trans hl))

variable (H hP) in
/-- **Exchanging the new point.** The generators using the new point `Sum.inr k` correspond to
those using `Sum.inr l`, by replacing the point on the `α`-curve of the finger with `Sum.inr l`.
For `k ≠ l` this exchanges the two new points; for `k = l` it is the identity. -/
def fingerMoveTipEquiv (k l : Fin 2) :
    H.fingerMoveTipGenerators hP k ≃ H.fingerMoveTipGenerators hP l where
  toFun g := ⟨H.fingerMoveTipGenerator hP g
    (fst_alpha_of_mem_fingerMoveTipGenerators g.property) l,
    fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ _ l⟩
  invFun g := ⟨H.fingerMoveTipGenerator hP g
    (fst_alpha_of_mem_fingerMoveTipGenerators g.property) k,
    fingerMoveTipGenerator_mem_fingerMoveTipGenerators _ _ k⟩
  left_inv g := Subtype.ext <| by
    simp only [fingerMoveTipGenerator_fingerMoveTipGenerator]
    exact fingerMoveTipGenerator_eq_self g.property
  right_inv g := Subtype.ext <| by
    simp only [fingerMoveTipGenerator_fingerMoveTipGenerator]
    exact fingerMoveTipGenerator_eq_self g.property

@[simp]
theorem coe_fingerMoveTipEquiv_apply {k l : Fin 2} (g : H.fingerMoveTipGenerators hP k) :
    (H.fingerMoveTipEquiv hP k l g : (H.fingerMove hP).Generator) =
      H.fingerMoveTipGenerator hP g (fst_alpha_of_mem_fingerMoveTipGenerators g.property) l :=
  (rfl)

@[simp]
theorem fingerMoveTipEquiv_symm {k l : Fin 2} :
    (H.fingerMoveTipEquiv hP k l).symm = H.fingerMoveTipEquiv hP l k :=
  (rfl)

variable (H hP) in
/-- **The old generators are the generators using neither new point.** -/
theorem compl_union_fingerMoveTipGenerators :
    (H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ =
      Set.range (H.fingerMoveGenerator hP) := by
  ext g
  simp only [Set.mem_compl_iff, Set.mem_union, mem_fingerMoveTipGenerators, not_or,
    Set.mem_range]
  refine ⟨fun ⟨h₁, h₀⟩ => ?_, ?_⟩
  · rcases H.exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator hP g with
      ⟨x, rfl⟩ | ⟨hy, k, hk⟩
    · exact ⟨x, rfl⟩
    · rw [hk, fingerMoveTipGenerator_val_alpha] at h₁ h₀
      fin_cases k <;> simp_all
  · rintro ⟨x, rfl⟩
    simp

variable (H hP) in
/-- The old generators, as the generators of the diagram after the finger move using neither new
point. -/
noncomputable def fingerMoveGeneratorComplEquiv :
    H.Generator ≃ ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
      Set (H.fingerMove hP).Generator) :=
  (Equiv.ofInjective _ (H.fingerMoveGenerator_injective hP)).trans
    (Equiv.subtypeEquivRight fun g => by rw [compl_union_fingerMoveTipGenerators])

@[simp]
theorem coe_fingerMoveGeneratorComplEquiv_apply (x : H.Generator) :
    (H.fingerMoveGeneratorComplEquiv hP x : (H.fingerMove hP).Generator) =
      H.fingerMoveGenerator hP x := by
  simp [fingerMoveGeneratorComplEquiv]

/-- The inverse of `TauCeti.HeegaardRegionSystem.fingerMoveGeneratorComplEquiv` recovers the old
generator. -/
@[simp]
theorem fingerMoveGenerator_fingerMoveGeneratorComplEquiv_symm_apply
    (g : ((H.fingerMoveTipGenerators hP 1 ∪ H.fingerMoveTipGenerators hP 0)ᶜ :
      Set (H.fingerMove hP).Generator)) :
    H.fingerMoveGenerator hP ((H.fingerMoveGeneratorComplEquiv hP).symm g) = g := by
  rw [← coe_fingerMoveGeneratorComplEquiv_apply, Equiv.apply_symm_apply]

end TipGenerators

section Tip

variable {H hP} in
/-- **The multiplicity on the cut-off piece.** For a domain `D` between any two generators of the
new diagram, the multiplicity on the piece `Sum.inr 0` cut off from the region `R` of the finger is
that on `R`, plus the number of new points used by the final generator, minus the number of those
used by the initial one. -/
theorem apply_inr_zero_eq_of_isDomainBetween_fingerMove {g g' : (H.fingerMove hP).Generator}
    {D : Region ⊕ Fin 2 → ℤ} (hD : (H.fingerMove hP).IsDomainBetween g g' D) :
    D (Sum.inr 0) = D (Sum.inl (H.alphaLeft P.alphaStart)) +
      ∑ k, ((H.fingerMove hP).generatorChain g' (Sum.inr k) -
        (H.fingerMove hP).generatorChain g (Sum.inr k)) := by
  have h (k : Fin 2) := congrFun (isDomainBetween_iff.mp hD).1 (Sum.inr k)
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, fingerMove_alphaNext,
    fingerMove_alphaLeft, fingerMove_alphaRight, Pi.sub_apply] at h
  rw [Fin.sum_univ_two, ← h 0, ← h 1]
  simp [hP.alphaStart_mem_alphaLeftCut, hP.alphaStart_notMem_alphaRightCut]

variable [DecidableEq Region]

/-- The `α`-part of the boundary of the tip of the finger is minus the arc from the first new
point to the second, the only arc having the tip on a side. -/
theorem alphaBoundary_fingerMove_single_inr_one :
    (H.fingerMove hP).alphaBoundary (Pi.single (Sum.inr 1) 1) = -Pi.single (Sum.inr 0) 1 := by
  ext q
  simp only [alphaBoundary_apply, fingerMove_alphaLeft, fingerMove_alphaRight, Pi.neg_apply,
    Pi.single_apply, H.fingerMoveAlphaLeft_ne_inr_one, H.fingerMoveAlphaRight_eq_inr_one_iff,
    ↓reduceIte]
  split_ifs <;> simp

/-- The `β`-part of the boundary of the tip of the finger is the arc from the first new point to
the second, the only arc having the tip on a side. -/
theorem betaBoundary_fingerMove_single_inr_one :
    (H.fingerMove hP).betaBoundary (Pi.single (Sum.inr 1) 1) = Pi.single (Sum.inr 0) 1 := by
  ext (q | k)
  · by_cases h₁ : q ∈ P.betaLeftCut <;> by_cases h₂ : q ∈ P.betaRightCut <;>
      simp [h₁, h₂]
  · fin_cases k <;> simp

/-- The tip of the finger has no corner at an old point, so its point measure there is `0`. -/
theorem pointMeasure_fingerMove_single_inr_one_inl (q : Point) :
    (H.fingerMove hP).pointMeasure (Pi.single (Sum.inr 1) 1) (Sum.inl q) = 0 := by
  simp [Equiv.symm_apply_eq, -fingerMoveAlphaLeft_inl, -fingerMoveAlphaRight_inl]

/-- The tip of the finger fills one of the four corners at each new point, so its point measure
there is `1/4`. -/
theorem pointMeasure_fingerMove_single_inr_one_inr (k : Fin 2) :
    (H.fingerMove hP).pointMeasure (Pi.single (Sum.inr 1) 1) (Sum.inr k) = 1 / 4 := by
  fin_cases k <;> simp [-fingerMoveAlphaLeft_inl, -fingerMoveAlphaRight_inl]

variable {H hP} {y : (H.fingerMove hP).Generator}
  {hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart}

/-- The boundary of the `α`-part of the boundary of the tip. -/
private theorem alphaArcBoundary_alphaBoundary_fingerMove_single_inr_one :
    (H.fingerMove hP).alphaArcBoundary
        ((H.fingerMove hP).alphaBoundary (Pi.single (Sum.inr 1) 1)) =
      Pi.single (Sum.inr 0) 1 - Pi.single (Sum.inr 1) 1 := by
  rw [alphaBoundary_fingerMove_single_inr_one]
  ext q
  simp only [alphaArcBoundary_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply,
    fingerMove_alphaNext, Equiv.symm_apply_eq, fingerMoveAlphaNext_inr_zero]
  split_ifs <;> simp_all

/-- The boundary of the `β`-part of the boundary of the tip. -/
private theorem betaArcBoundary_betaBoundary_fingerMove_single_inr_one :
    (H.fingerMove hP).betaArcBoundary
        ((H.fingerMove hP).betaBoundary (Pi.single (Sum.inr 1) 1)) =
      Pi.single (Sum.inr 1) 1 - Pi.single (Sum.inr 0) 1 := by
  rw [betaBoundary_fingerMove_single_inr_one]
  ext q
  simp only [betaArcBoundary_apply, Pi.sub_apply, Pi.single_apply, fingerMove_betaNext,
    Equiv.symm_apply_eq, fingerMoveBetaNext_inr_zero]

/-- **The tip joins the two generators of a pair.** The tip of the finger is a domain from the
generator using the second new point to the generator using the first. -/
theorem isDomainBetween_fingerMove_single_inr_one :
    (H.fingerMove hP).IsDomainBetween (H.fingerMoveTipGenerator hP y hy 1)
      (H.fingerMoveTipGenerator hP y hy 0) (Pi.single (Sum.inr 1) 1) := by
  rw [isDomainBetween_iff, alphaArcBoundary_alphaBoundary_fingerMove_single_inr_one,
    betaArcBoundary_betaBoundary_fingerMove_single_inr_one,
    generatorChain_fingerMoveTipGenerator_sub, generatorChain_fingerMoveTipGenerator_sub]
  exact ⟨rfl, rfl⟩

/-- **The domains between new generators.** A domain from the generator using the new point
`Sum.inr k` to a generator using `Sum.inr l` is the transport of its restriction to the old regions
plus `k - l` times the tip of the finger. -/
theorem eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator
    {y' : (H.fingerMove hP).Generator} {hy' : y'.1 (H.alpha P.alphaStart) = H.beta P.betaStart}
    {k l : Fin 2} {D : Region ⊕ Fin 2 → ℤ}
    (hD : (H.fingerMove hP).IsDomainBetween (H.fingerMoveTipGenerator hP y hy k)
      (H.fingerMoveTipGenerator hP y' hy' l) D) :
    D = H.fingerMoveDomain P (D ∘ Sum.inl) + ((k : ℤ) - l) • Pi.single (Sum.inr 1) 1 := by
  set c : ℤ := (k : ℤ) - l
  have hα := congrFun (isDomainBetween_iff.mp hD).1 (Sum.inr 1)
  have hβ := congrFun (isDomainBetween_iff.mp hD).2 (Sum.inr 0)
  have hE := H.eq_fingerMoveDomain_of_arcBoundary hP (D := D - c • Pi.single (Sum.inr 1) 1)
    (by
      rw [map_sub, map_zsmul, map_sub, map_zsmul,
        alphaArcBoundary_alphaBoundary_fingerMove_single_inr_one]
      simp only [Pi.sub_apply, Pi.smul_apply, hα, generatorChain_fingerMoveTipGenerator_inr]
      fin_cases k <;> fin_cases l <;> simp [c])
    (by
      rw [map_sub, map_zsmul, map_sub, map_zsmul,
        betaArcBoundary_betaBoundary_fingerMove_single_inr_one]
      simp only [Pi.sub_apply, Pi.smul_apply, hβ, generatorChain_fingerMoveTipGenerator_inr]
      fin_cases k <;> fin_cases l <;> simp [c])
  have hinl : (D - c • Pi.single (Sum.inr 1) 1) ∘ Sum.inl = D ∘ Sum.inl := by
    ext r
    simp
  rw [hinl, sub_eq_iff_eq_add] at hE
  exact hE

/-- The point measure of the tip of the finger at either generator of a pair is `1/4`: the tip has
one corner at each new point, and the generator uses exactly one of them. -/
theorem generatorPointMeasure_fingerMove_single_inr_one (k : Fin 2) :
    (H.fingerMove hP).generatorPointMeasure (H.fingerMoveTipGenerator hP y hy k)
      (Pi.single (Sum.inr 1) 1) = 1 / 4 := by
  rw [generatorPointMeasure_apply, Finset.sum_eq_single (H.alpha P.alphaStart)]
  · rw [HeegaardIntersectionSystem.point_apply, fingerMoveTipGenerator_val_alpha,
      pointMeasure_fingerMove_single_inr_one_inr]
  · intro i _ hi
    have hα := (H.fingerMove hP).alpha_coe (H.fingerMoveTipGenerator hP y hy k) i
    rw [HeegaardIntersectionSystem.point_apply]
    rcases hq : ((H.fingerMoveTipGenerator hP y hy k).2 i : Point ⊕ Fin 2) with q | j
    · exact H.pointMeasure_fingerMove_single_inr_one_inl hP q
    · rw [hq] at hα
      exact absurd (by simpa using hα.symm) hi
  · simp

variable [Fintype Point] [Fintype Region]

/-- **The tip has Maslov index one** between the two generators of a pair: its Euler measure is
`1 - 2/4 = 1/2` and its point measure at each of the two generators is `1/4`. -/
theorem maslovIndex_fingerMove_single_inr_one (χ : Region → ℤ) (e : ℤ) :
    (H.fingerMove hP).maslovIndex (H.fingerMoveEuler P χ e) (H.fingerMoveTipGenerator hP y hy 1)
      (H.fingerMoveTipGenerator hP y hy 0) (Pi.single (Sum.inr 1) 1) = 1 := by
  rw [maslovIndex_apply, eulerMeasure_single, generatorPointMeasure_fingerMove_single_inr_one,
    generatorPointMeasure_fingerMove_single_inr_one, cornerCount_fingerMove_inr_one,
    fingerMoveEuler_inr_one]
  norm_num

/-- The tip of the finger is counted by the hat differential from the generator using the second
new point to the generator using the first. -/
theorem single_inr_one_mem_hatDomains_fingerMove (χ : Region → ℤ) (e : ℤ) :
    Pi.single (Sum.inr 1) 1 ∈ (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e)
      (H.fingerMoveTipGenerator hP y hy 1) (H.fingerMoveTipGenerator hP y hy 0) :=
  mem_hatDomains_iff.mpr ⟨isDomainBetween_fingerMove_single_inr_one, fun z => by simp,
    Pi.single_nonneg.mpr zero_le_one, maslovIndex_fingerMove_single_inr_one χ e⟩

/-- **The tip is the only domain counted from the generator using the second new point to its
partner** when the original diagram is weakly admissible: another counted domain differs from the
tip by a periodic domain whose restriction to the old regions is nonnegative, hence zero. -/
theorem WeaklyAdmissible.hatDomains_fingerMoveTipGenerator_one_zero (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) :
    (H.fingerMove hP).hatDomains (H.fingerMoveEuler P χ e) (H.fingerMoveTipGenerator hP y hy 1)
      (H.fingerMoveTipGenerator hP y hy 0) = {Pi.single (Sum.inr 1) 1} := by
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨single_inr_one_mem_hatDomains_fingerMove χ e, fun D hD => ?_⟩
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have hQ : D - Pi.single (Sum.inr 1) 1 ∈ (H.fingerMove hP).periodicDomains :=
    isDomainBetween_fingerMove_single_inr_one.sub_mem_periodicDomains_iff.mpr
      ⟨hD, fun z => by simpa using hz z⟩
  obtain ⟨hQeq, hQ'⟩ := H.mem_periodicDomains_fingerMove_iff.mp hQ
  have h0 : (D - Pi.single (Sum.inr 1) 1) ∘ Sum.inl = 0 :=
    weaklyAdmissible_iff.mp hW _ hQ' fun r => by simpa using hD0 (Sum.inl r)
  rwa [h0, map_zero, sub_eq_zero] at hQeq

/-- **The hat differential joins the two generators of a pair with coefficient one**, from the
generator using the second new point to the generator using the first, when the original diagram
is weakly admissible. -/
theorem WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_one_zero (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (e : ℤ) :
    (H.fingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e)
      (H.fingerMoveTipGenerator hP y hy 1) (H.fingerMoveTipGenerator hP y hy 0) = 1 := by
  rw [hatCoefficient_def, hW.hatDomains_fingerMoveTipGenerator_one_zero, Set.ncard_singleton,
    Nat.cast_one]

/-- No domain is counted from the generator using the first new point to its partner when the
diagram after the finger move is weakly admissible: adding the tip to such a domain would give a
nonnegative periodic domain which is nonzero on the tip. -/
theorem WeaklyAdmissible.hatDomains_fingerMoveTipGenerator_zero_one
    (hW : (H.fingerMove hP).WeaklyAdmissible) (χ' : Region ⊕ Fin 2 → ℤ) :
    (H.fingerMove hP).hatDomains χ' (H.fingerMoveTipGenerator hP y hy 0)
      (H.fingerMoveTipGenerator hP y hy 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have hQ : D + Pi.single (Sum.inr 1) 1 ∈ (H.fingerMove hP).periodicDomains :=
    isDomainBetween_self_iff.mp
      ⟨hD.add isDomainBetween_fingerMove_single_inr_one, fun z => by simpa using hz z⟩
  have h0 := congrFun (weaklyAdmissible_iff.mp hW _ hQ
    (add_nonneg hD0 (Pi.single_nonneg.mpr zero_le_one))) (Sum.inr 1)
  have h1 := hD0 (Sum.inr 1)
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h0 h1
  omega

/-- The hat differential has coefficient zero from the generator using the first new point to its
partner when the diagram after the finger move is weakly admissible. -/
theorem WeaklyAdmissible.hatCoefficient_fingerMoveTipGenerator_zero_one
    (hW : (H.fingerMove hP).WeaklyAdmissible) (χ' : Region ⊕ Fin 2 → ℤ) :
    (H.fingerMove hP).hatCoefficient χ' (H.fingerMoveTipGenerator hP y hy 0)
      (H.fingerMoveTipGenerator hP y hy 1) = 0 :=
  hatCoefficient_eq_zero_of_hatDomains_eq_empty (hW.hatDomains_fingerMoveTipGenerator_zero_one χ')

/-- When the finger leaves into a region containing a basepoint, no domain is counted from a
generator using the second new point to an old generator: such a domain covers the rest of the
region of the finger, which contains the basepoint. -/
theorem hatDomains_eq_empty_of_mem_fingerMoveTipGenerators_of_mem_range
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (χ' : Region ⊕ Fin 2 → ℤ)
    {g : (H.fingerMove hP).Generator} (hg : g ∈ H.fingerMoveTipGenerators hP 1)
    (y : H.Generator) :
    (H.fingerMove hP).hatDomains χ' g (H.fingerMoveGenerator hP y) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨z, hz'⟩ := hR
  have hR0 : D (Sum.inl (H.alphaLeft P.alphaStart)) = 0 := by simpa [hz'] using hz z
  obtain ⟨h0, h1⟩ := hD.fingerMove_corner_eq
  have hcut := hD0 (Sum.inr 0)
  simp only [generatorChain_fingerMoveGenerator, Sum.elim_inr, Pi.zero_apply,
    generatorChain_inr_of_mem_fingerMoveTipGenerators hg] at h0 h1 hcut
  simp at h0 h1
  omega

/-- **No domain is counted from a generator using the second new point to an old generator** when
the finger leaves into a region containing a basepoint: by
`TauCeti.HeegaardRegionSystem.apply_inr_zero_eq_of_isDomainBetween_fingerMove`, the multiplicity of
such a domain on the piece cut off from that region would be `-1`. -/
theorem hatDomains_fingerMoveGenerator_eq_empty_of_mem_fingerMoveTipGenerators
    (hR : H.alphaLeft P.alphaStart ∈ Set.range H.basepoint) (χ' : Region ⊕ Fin 2 → ℤ)
    {g : (H.fingerMove hP).Generator} (hg : g ∈ H.fingerMoveTipGenerators hP 1)
    (x : H.Generator) :
    (H.fingerMove hP).hatDomains χ' g (H.fingerMoveGenerator hP x) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨z, hz'⟩ := hR
  have hDR : D (Sum.inl (H.alphaLeft P.alphaStart)) = 0 := by simpa [← hz'] using hz z
  have hcut := apply_inr_zero_eq_of_isDomainBetween_fingerMove hD
  rw [← fingerMoveTipGenerator_eq_self hg, hDR, Fin.sum_univ_two,
    generatorChain_fingerMoveTipGenerator_inr, generatorChain_fingerMoveTipGenerator_inr] at hcut
  have h0 := hD0 (Sum.inr 0)
  simp at hcut h0
  omega

end Tip

end Right

/-! ### The finger move across a `β`-arc having the finger on its left -/

section Left

variable (hP : H.reverseBeta.IsFingerPath P)

section Generator

/-- **A generator using a new point after a left finger move.** For a generator `y` of the diagram
after the finger move across a `β`-arc having the finger on its left
(`TauCeti.HeegaardRegionSystem.leftFingerMove`), matching the `α`-curve `A` of the finger with the
`β`-curve `B` it crosses, the generator which agrees with `y` away from `A` and uses the new point
`Sum.inr k` on `A`, which lies on `B`. It is the generator of the finger move of the reversed
diagram using `Sum.inr k`, read in the new diagram. -/
def leftFingerMoveTipGenerator (y : (H.leftFingerMove hP).Generator)
    (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2) :
    (H.leftFingerMove hP).Generator :=
  H.leftFingerMoveGeneratorEquiv hP
    (H.reverseBeta.fingerMoveTipGenerator hP ((H.leftFingerMoveGeneratorEquiv hP).symm y)
      (by simpa using hy) k)

/-- A generator of the finger move of the reversed diagram using a new point is the generator of
the new diagram using the same new point. -/
theorem leftFingerMoveGeneratorEquiv_fingerMoveTipGenerator
    (y : (H.reverseBeta.fingerMove hP).Generator)
    (hy : y.1 (H.reverseBeta.alpha P.alphaStart) = H.reverseBeta.beta P.betaStart) (k : Fin 2) :
    H.leftFingerMoveGeneratorEquiv hP (H.reverseBeta.fingerMoveTipGenerator hP y hy k) =
      H.leftFingerMoveTipGenerator hP (H.leftFingerMoveGeneratorEquiv hP y) (by simpa using hy)
        k := by
  simp only [leftFingerMoveTipGenerator, Equiv.symm_apply_apply]

variable {H hP} {y : (H.leftFingerMove hP).Generator}
  {hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart}

@[simp]
theorem leftFingerMoveTipGenerator_fst (k : Fin 2) :
    (H.leftFingerMoveTipGenerator hP y hy k).1 = y.1 := by
  simp [leftFingerMoveTipGenerator]

theorem leftFingerMoveTipGenerator_val (k : Fin 2) (i : Fin n) :
    ((H.leftFingerMoveTipGenerator hP y hy k).2 i : Point ⊕ Fin 2) =
      if i = H.alpha P.alphaStart then Sum.inr k else y.2 i := by
  simp [leftFingerMoveTipGenerator, fingerMoveTipGenerator_val]

/-- On the `α`-curve of the finger, `H.leftFingerMoveTipGenerator hP y hy k` uses the new point
`Sum.inr k`. -/
@[simp]
theorem leftFingerMoveTipGenerator_val_alpha (k : Fin 2) :
    ((H.leftFingerMoveTipGenerator hP y hy k).2 (H.alpha P.alphaStart) : Point ⊕ Fin 2) =
      Sum.inr k := by
  simp [leftFingerMoveTipGenerator_val]

/-- Away from the `α`-curve of the finger, `H.leftFingerMoveTipGenerator hP y hy k` agrees with
`y`. -/
@[simp]
theorem leftFingerMoveTipGenerator_val_of_ne (k : Fin 2) {i : Fin n}
    (hi : i ≠ H.alpha P.alphaStart) :
    ((H.leftFingerMoveTipGenerator hP y hy k).2 i : Point ⊕ Fin 2) = y.2 i := by
  simp [leftFingerMoveTipGenerator_val, hi]

/-- Changing the new point used by a generator using a new point only depends on the new point
chosen last. -/
@[simp]
theorem leftFingerMoveTipGenerator_leftFingerMoveTipGenerator (k l : Fin 2) :
    H.leftFingerMoveTipGenerator hP (H.leftFingerMoveTipGenerator hP y hy k)
        (by rwa [leftFingerMoveTipGenerator_fst]) l =
      H.leftFingerMoveTipGenerator hP y hy l := by
  refine (H.leftFingerMove hP).point_injective (funext fun i => ?_)
  by_cases hi : i = H.alpha P.alphaStart
  · subst hi
    simp
  · simp [hi]

/-- The two generators of a pair are distinct. -/
@[simp]
theorem leftFingerMoveTipGenerator_inj {k l : Fin 2} :
    H.leftFingerMoveTipGenerator hP y hy k = H.leftFingerMoveTipGenerator hP y hy l ↔ k = l := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun g : (H.leftFingerMove hP).Generator =>
    (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2)) h
  simpa using h'

/-- A generator using a new point is not an old generator. -/
@[simp]
theorem leftFingerMoveGenerator_ne_leftFingerMoveTipGenerator (x : H.Generator) (k : Fin 2) :
    H.leftFingerMoveGenerator hP x ≠ H.leftFingerMoveTipGenerator hP y hy k := by
  intro h
  have h' := congrArg (fun g : (H.leftFingerMove hP).Generator =>
    (g.2 (H.alpha P.alphaStart) : Point ⊕ Fin 2)) h
  simp at h'

variable (H hP) in
/-- **The generators of the diagram after a left finger move.** Every generator of the new diagram
is an old generator, or uses one of the two new points on the `α`-curve of the finger and is then
`H.leftFingerMoveTipGenerator hP y hy k` for itself. -/
theorem exists_eq_leftFingerMoveGenerator_or_eq_leftFingerMoveTipGenerator
    (y : (H.leftFingerMove hP).Generator) :
    (∃ x, y = H.leftFingerMoveGenerator hP x) ∨
      ∃ (hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart) (k : Fin 2),
        y = H.leftFingerMoveTipGenerator hP y hy k := by
  -- Read `y` in the finger move of the reversed diagram.
  rcases H.reverseBeta.exists_eq_fingerMoveGenerator_or_eq_fingerMoveTipGenerator hP
      ((H.leftFingerMoveGeneratorEquiv hP).symm y) with ⟨x, hx⟩ | ⟨hy, k, hk⟩
  · refine Or.inl ⟨H.reverseBetaGeneratorEquiv.symm x, ?_⟩
    rw [← leftFingerMoveGeneratorEquiv_fingerMoveGenerator, ← hx, Equiv.apply_symm_apply]
  · refine Or.inr ⟨by simpa using hy, k, ?_⟩
    rw [leftFingerMoveTipGenerator, ← hk, Equiv.apply_symm_apply]

end Generator

section Tip

variable [DecidableEq Region] {H hP} {y : (H.leftFingerMove hP).Generator}
  {hy : y.1 (H.alpha P.alphaStart) = H.beta P.betaStart}

/-- **The tip joins the two generators of a pair.** After a left finger move, the tip of the finger
is a domain from the generator using the new point `Sum.inr 1` to the generator using
`Sum.inr 0`. -/
theorem isDomainBetween_leftFingerMove_single_inr_one :
    (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveTipGenerator hP y hy 1)
      (H.leftFingerMoveTipGenerator hP y hy 0) (Pi.single (Sum.inr 1) 1) :=
  H.isDomainBetween_leftFingerMove_leftFingerMoveGeneratorEquiv.mpr
    isDomainBetween_fingerMove_single_inr_one

/-- **The domains between new generators after a left finger move.** A domain from the generator
using the new point `Sum.inr k` to a generator using `Sum.inr l` is the transport of its
restriction to the old regions plus `k - l` times the tip of the finger. -/
theorem eq_fingerMoveDomain_add_of_isDomainBetween_leftFingerMoveTipGenerator
    {y' : (H.leftFingerMove hP).Generator}
    {hy' : y'.1 (H.alpha P.alphaStart) = H.beta P.betaStart} {k l : Fin 2}
    {D : Region ⊕ Fin 2 → ℤ}
    (hD : (H.leftFingerMove hP).IsDomainBetween (H.leftFingerMoveTipGenerator hP y hy k)
      (H.leftFingerMoveTipGenerator hP y' hy' l) D) :
    D = H.reverseBeta.fingerMoveDomain P (D ∘ Sum.inl) + ((k : ℤ) - l) • Pi.single (Sum.inr 1) 1 :=
  eq_fingerMoveDomain_add_of_isDomainBetween_fingerMoveTipGenerator
    (H.isDomainBetween_leftFingerMove_leftFingerMoveGeneratorEquiv.mp hD)

variable [Fintype Point] [Fintype Region]

/-- **The tip has Maslov index one** between the two generators of a pair after a left finger
move. -/
theorem maslovIndex_leftFingerMove_single_inr_one (χ : Region → ℤ) (e : ℤ) :
    (H.leftFingerMove hP).maslovIndex (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveTipGenerator hP y hy 1) (H.leftFingerMoveTipGenerator hP y hy 0)
      (Pi.single (Sum.inr 1) 1) = 1 := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (DFunLike.congr_fun (H.maslovIndex_leftFingerMove_leftFingerMoveGeneratorEquiv hP _ _ _)
    _).trans (maslovIndex_fingerMove_single_inr_one χ e)

/-- After a left finger move, the tip of the finger is counted by the hat differential from the
generator using the new point `Sum.inr 1` to the generator using `Sum.inr 0`. -/
theorem single_inr_one_mem_hatDomains_leftFingerMove (χ : Region → ℤ) (e : ℤ) :
    Pi.single (Sum.inr 1) 1 ∈ (H.leftFingerMove hP).hatDomains (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveTipGenerator hP y hy 1) (H.leftFingerMoveTipGenerator hP y hy 0) :=
  mem_hatDomains_iff.mpr ⟨isDomainBetween_leftFingerMove_single_inr_one, fun z => by simp,
    Pi.single_nonneg.mpr zero_le_one, maslovIndex_leftFingerMove_single_inr_one χ e⟩

/-- **The tip is the only domain counted from the generator using the new point `Sum.inr 1` to
its partner** after a left finger move, when the original diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatDomains_leftFingerMoveTipGenerator_one_zero
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (e : ℤ) :
    (H.leftFingerMove hP).hatDomains (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveTipGenerator hP y hy 1) (H.leftFingerMoveTipGenerator hP y hy 0) =
      {Pi.single (Sum.inr 1) 1} := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv hP _ _ _).trans
    (((weaklyAdmissible_reverseBeta H).mpr hW).hatDomains_fingerMoveTipGenerator_one_zero χ e)

/-- **The hat differential joins the two generators of a pair with coefficient one** after a left
finger move, from the generator using the new point `Sum.inr 1` to the generator using
`Sum.inr 0`, when the original diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatCoefficient_leftFingerMoveTipGenerator_one_zero
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (e : ℤ) :
    (H.leftFingerMove hP).hatCoefficient (H.fingerMoveEuler P χ e)
      (H.leftFingerMoveTipGenerator hP y hy 1) (H.leftFingerMoveTipGenerator hP y hy 0) = 1 := by
  rw [← fingerMoveEuler_reverseBeta]
  exact (hatCoefficient_leftFingerMove_leftFingerMoveGeneratorEquiv hP _ _ _).trans
    (((weaklyAdmissible_reverseBeta H).mpr hW).hatCoefficient_fingerMoveTipGenerator_one_zero χ e)

/-- After a left finger move, no domain is counted from the generator using the new point
`Sum.inr 0` to its partner when the new diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatDomains_leftFingerMoveTipGenerator_zero_one
    (hW : (H.leftFingerMove hP).WeaklyAdmissible) (χ' : Region ⊕ Fin 2 → ℤ) :
    (H.leftFingerMove hP).hatDomains χ' (H.leftFingerMoveTipGenerator hP y hy 0)
      (H.leftFingerMoveTipGenerator hP y hy 1) = ∅ :=
  (hatDomains_leftFingerMove_leftFingerMoveGeneratorEquiv hP _ _ _).trans
    (((H.weaklyAdmissible_leftFingerMove_iff hP).mp hW).hatDomains_fingerMoveTipGenerator_zero_one
      χ')

/-- After a left finger move, the hat differential has coefficient zero from the generator using
the new point `Sum.inr 0` to its partner when the new diagram is weakly admissible. -/
theorem WeaklyAdmissible.hatCoefficient_leftFingerMoveTipGenerator_zero_one
    (hW : (H.leftFingerMove hP).WeaklyAdmissible) (χ' : Region ⊕ Fin 2 → ℤ) :
    (H.leftFingerMove hP).hatCoefficient χ' (H.leftFingerMoveTipGenerator hP y hy 0)
      (H.leftFingerMoveTipGenerator hP y hy 1) = 0 :=
  hatCoefficient_eq_zero_of_hatDomains_eq_empty
    (hW.hatDomains_leftFingerMoveTipGenerator_zero_one χ')

end Tip

end Left

end HeegaardRegionSystem

end TauCeti
