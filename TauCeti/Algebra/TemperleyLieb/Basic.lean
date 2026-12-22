/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
-- Supplies `CommSemiring.strongRankCondition_of_nontrivial` for `finrank_two`.
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Module
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The Temperley-Lieb algebra

The Temperley-Lieb algebra `TemperleyLieb R δ n` on `n` strands, over a commutative semiring `R` and
with loop value `δ : R`, is the associative unital `R`-algebra on generators `e 0, …, e (n - 2)`
subject to

* `e i * e i = δ • e i`,
* `e i * e j * e i = e i` when the two generators share a strand, that is `|i - j| = 1`, and
* `e i * e j = e j * e i` when they are disjoint, that is `|i - j| ≥ 2`.

Geometrically `e i` is the planar tangle that caps off the strands `i` and `i + 1` at the top and
at the bottom, the first relation records that closing a loop multiplies by `δ`, and the second
records the isotopy that straightens a zig-zag.

The algebra is built here as a quotient of the free algebra by the relations, which is what makes
the universal property `TauCeti.TemperleyLieb.lift` available: an assignment of the
generators satisfying the three relations extends uniquely to an algebra map out of
`TemperleyLieb R δ n`. That universal property is the whole point of the construction.

## Indexing convention

`TemperleyLieb R δ n` is indexed by the number `n` of *strands*, so its generators are indexed by
`Fin (n - 1)`. In particular `TemperleyLieb R δ 0` and `TemperleyLieb R δ 1` are the base ring `R`
(`TauCeti.TemperleyLieb.algEquivOfLeOne`), and the adjacency relation is vacuous for `n ≤ 2`.

## Non-degeneracy

A presentation is only worth having if it does not collapse. Two theorems here rule that out:
the base ring embeds (`TauCeti.TemperleyLieb.algebraMap_injective`, from the
augmentation killing every generator), and the generator of the two-strand algebra is nonzero over a
nontrivial base ring (`TauCeti.TemperleyLieb.e_ne_zero_two`, from an explicit
two-dimensional representation). The latter assumes `[Nontrivial R]`, as it must: over the zero
ring the whole algebra is zero.

On at most one strand, `algEquivOfLeOne` transports the singleton basis of `R` to a singleton free
`R`-basis `TauCeti.TemperleyLieb.basisOfLeOne` (`TauCeti.TemperleyLieb.finrank_of_le_one`), and on
two strands `twoStrandRep` certifies that `1` and `e 0` are `R`-linearly independent
(`TauCeti.TemperleyLieb.linearIndependent_two`), yielding the free `R`-basis
`TauCeti.TemperleyLieb.basisTwo` (`TauCeti.TemperleyLieb.finrank_two`). That `e i ≠ 0` for *every*
`n` over a nontrivial base ring — indeed that `TemperleyLieb R δ n` is free of rank the Catalan
number `catalan n` on the planar-matching diagrams — is the fundamental structure theorem of the
algebra, which needs the diagram basis developed separately.

## Main definitions

* `TauCeti.TemperleyLieb.Rel`: the three defining relations, as a relation on the free
  algebra.
* `TauCeti.TemperleyLieb`: the Temperley-Lieb algebra on `n` strands with loop value
  `δ`.
* `TauCeti.TemperleyLieb.e`: the generators.
* `TauCeti.TemperleyLieb.lift`: the universal property.
* `TauCeti.TemperleyLieb.strandIncl`: the inclusion adding a straight last strand.
* `TauCeti.TemperleyLieb.strandShift` adds a straight first strand. On zero strands it
  agrees with `strandInclAll`, the extension of `strandIncl` to the whole tower.
* `TauCeti.TemperleyLieb.aug`: the augmentation killing every generator.
* `TauCeti.TemperleyLieb.algEquivOfLeOne`: the algebra on at most one strand is the
  base ring.
* `TauCeti.TemperleyLieb.basisOfLeOne`: the singleton free `R`-basis on at most one
  strand.
* `TauCeti.TemperleyLieb.basisTwo`: the free `R`-basis `![1, e δ 0]` on two strands.
* `TauCeti.TemperleyLieb.mapRingHom`: the coefficient change along a ring homomorphism `φ` with
  `φ δ = δ'`.
* `TauCeti.TemperleyLieb.crossing`: the Kauffman-bracket expansion `α • 1 + β • e i`
  of a crossing.

## Main results

* `TauCeti.TemperleyLieb.e_mul_self`, `TauCeti.TemperleyLieb.e_mul_e_mul_e` and
  `TauCeti.TemperleyLieb.commute_e`: the three defining relations.
* `TauCeti.TemperleyLieb.lift_e` and `TauCeti.TemperleyLieb.hom_ext`: the
  computation rule and uniqueness half of the universal property.
* `TauCeti.TemperleyLieb.adjoin_range_e`: the generators generate.
* `TauCeti.TemperleyLieb.ringHom_ext`: ring homomorphisms out of the algebra are determined by the
  scalars and the generators.
* `TauCeti.TemperleyLieb.eq_mapRingHom_of_map_e`, `TauCeti.TemperleyLieb.mapRingHom_id` and
  `TauCeti.TemperleyLieb.mapRingHom_mapRingHom`: uniqueness, identity and composition of
  coefficient changes along ring homomorphisms.
* `TauCeti.TemperleyLieb.algebraMap_injective`: the base ring embeds.
* `TauCeti.TemperleyLieb.crossing_mul_crossing_swap_eq_one` and
  `TauCeti.TemperleyLieb.crossing_braid`: a crossing is invertible and crossings satisfy the braid
  relation under their respective scalar hypotheses.
* `TauCeti.TemperleyLieb.finrank_of_le_one`: the algebra on at most one strand has `finrank` equal
  to `1`.
* `TauCeti.TemperleyLieb.linearIndependent_two`, `TauCeti.TemperleyLieb.finrank_two`, and
  `TauCeti.TemperleyLieb.e_ne_zero_two`: linear independence of `![1, e δ 0]`, exact `finrank`
  equal to `2`, and non-degeneracy on two strands.
* `TauCeti.TemperleyLieb.eq_of_algHom_e_two`: parameter rigidity on two strands.

## References

* H. N. V. Temperley, E. H. Lieb, *Relations between the "percolation" and "colouring" problem …*,
  Proc. Roy. Soc. London Ser. A 322 (1971), 251-280.
* V. F. R. Jones, *A polynomial invariant for knots via von Neumann algebras*, Bull. Amer. Math.
  Soc. 12 (1985), 103-111.
* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapter 3
  (the Kauffman bracket and Jones polynomial).
* L. H. Kauffman, *State models and the Jones polynomial*, Topology 26 (1987), 395-407.
* The quotient presentation and universal-property API follow the construction pattern in
  `Mathlib.LinearAlgebra.CliffordAlgebra.Basic`.
-/

public section

namespace TauCeti

variable (R : Type*) (δ : R) (n : ℕ)

namespace TemperleyLieb

/-- The defining relations of the Temperley-Lieb algebra on `n` strands with loop value `δ`, as a
relation on the free algebra over the generators `Fin (n - 1)`: a generator is idempotent up to
`δ`, two generators sharing a strand satisfy `e i * e j * e i = e i`, and two disjoint generators
commute. -/
inductive Rel [CommSemiring R] : FreeAlgebra R (Fin (n - 1)) → FreeAlgebra R (Fin (n - 1)) → Prop
  | mul_self (i : Fin (n - 1)) :
      Rel (FreeAlgebra.ι R i * FreeAlgebra.ι R i) (δ • FreeAlgebra.ι R i)
  | adjacent {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i) (FreeAlgebra.ι R i)
  | distant {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      Rel (FreeAlgebra.ι R i * FreeAlgebra.ι R j) (FreeAlgebra.ι R j * FreeAlgebra.ι R i)

end TemperleyLieb

/-- The Temperley-Lieb algebra on `n` strands over `R` with loop value `δ`: the free `R`-algebra
on `Fin (n - 1)` modulo `TauCeti.TemperleyLieb.Rel`. -/
@[expose] def TemperleyLieb [CommSemiring R] : Type _ := RingQuot (TemperleyLieb.Rel R δ n)

instance [CommSemiring R] : Semiring (TemperleyLieb R δ n) :=
  inferInstanceAs (Semiring (RingQuot (TemperleyLieb.Rel R δ n)))

instance [CommRing R] : Ring (TemperleyLieb R δ n) :=
  inferInstanceAs (Ring (RingQuot (TemperleyLieb.Rel R δ n)))

/-- The `R`-algebra structure on the Temperley–Lieb algebra restricts along an algebra `S → R`. -/
instance {S : Type*} [CommSemiring S] [CommSemiring R] [Algebra S R] :
    Algebra S (TemperleyLieb R δ n) :=
  inferInstanceAs (Algebra S (RingQuot (TemperleyLieb.Rel R δ n)))

/-- The restricted `S`-algebra structure is compatible with the original `R`-algebra structure. -/
instance {S : Type*} [CommSemiring S] [CommSemiring R] [Algebra S R] :
    IsScalarTower S R (TemperleyLieb R δ n) :=
  inferInstanceAs (IsScalarTower S R (RingQuot (TemperleyLieb.Rel R δ n)))

namespace TemperleyLieb

variable [CommSemiring R]

/-- The quotient map from the free algebra to the Temperley-Lieb algebra. -/
def mkAlgHom : FreeAlgebra R (Fin (n - 1)) →ₐ[R] TemperleyLieb R δ n :=
  RingQuot.mkAlgHom R (Rel R δ n)

variable {R n}

/-- The generator `e i` of the Temperley-Lieb algebra, the planar tangle capping off the strands
`i` and `i + 1` at the top and at the bottom. -/
def e (i : Fin (n - 1)) : TemperleyLieb R δ n :=
  mkAlgHom R δ n (FreeAlgebra.ι R i)

variable {δ}

/-- The quotient map takes each free-algebra generator to the corresponding Temperley-Lieb
generator. -/
@[simp]
theorem mkAlgHom_ι (i : Fin (n - 1)) : mkAlgHom R δ n (FreeAlgebra.ι R i) = e δ i := (rfl)

/-- Every element of the Temperley-Lieb algebra is represented by a free-algebra element. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom R δ n) :=
  RingQuot.mkAlgHom_surjective _ _

/-- Related elements of the free algebra have the same image in the Temperley-Lieb algebra. -/
theorem mkAlgHom_rel {x y : FreeAlgebra R (Fin (n - 1))} (h : Rel R δ n x y) :
    mkAlgHom R δ n x = mkAlgHom R δ n y :=
  RingQuot.mkAlgHom_rel R h

/-- A generator is idempotent up to the loop value: closing a loop multiplies by `δ`. -/
@[simp]
theorem e_mul_self (i : Fin (n - 1)) : e δ i * e δ i = δ • e δ i := by
  simpa only [map_mul, map_smul, mkAlgHom_ι] using mkAlgHom_rel (Rel.mul_self (δ := δ) i)

/-- Two generators sharing a strand straighten a zig-zag. -/
theorem e_mul_e_mul_e {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e δ i * e δ j * e δ i = e δ i := by
  simpa only [map_mul, mkAlgHom_ι] using mkAlgHom_rel (Rel.adjacent (R := R) (δ := δ) h)

/-- Two disjoint generators commute. -/
theorem commute_e {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    Commute (e δ i) (e δ j) := by
  rw [commute_iff_eq]
  simpa only [map_mul, mkAlgHom_ι] using mkAlgHom_rel (Rel.distant (R := R) (δ := δ) h)

section Lift

variable {A : Type*} [Semiring A] [Algebra R A]

/-- The universal property of the Temperley-Lieb presentation: a family in an `R`-algebra
satisfying the three defining relations extends to an algebra map out of `TemperleyLieb R δ n`. -/
def lift (f : Fin (n - 1) → A) (hself : ∀ i, f i * f i = δ • f i)
    (hadj : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → f i * f j * f i = f i)
    (hdist : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i) :
    TemperleyLieb R δ n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (i | @⟨i, j, h⟩ | @⟨i, j, h⟩)
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hself i
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hadj h
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hdist h⟩

/-- The algebra map built by `TauCeti.TemperleyLieb.lift` takes each generator to its
prescribed value. -/
@[simp]
theorem lift_e (f : Fin (n - 1) → A) (hself) (hadj) (hdist) (i : Fin (n - 1)) :
    lift (δ := δ) f hself hadj hdist (e δ i) = f i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two algebra maps out of the Temperley-Lieb algebra agreeing on the generators are equal. -/
@[ext high]
theorem hom_ext {F G : TemperleyLieb R δ n →ₐ[R] A} (h : ∀ i, F (e δ i) = G (e δ i)) :
    F = G :=
  RingQuot.ringQuot_ext' R F G <| FreeAlgebra.hom_ext (funext h)

end Lift

/-- The generators generate. -/
theorem adjoin_range_e : Algebra.adjoin R (Set.range (e δ (n := n))) = ⊤ := by
  have hrange : Set.range (e δ (n := n))
      = mkAlgHom R δ n '' Set.range (FreeAlgebra.ι R (X := Fin (n - 1))) := by
    simp only [← Set.range_comp, Function.comp_def, mkAlgHom_ι]
  rw [hrange, Algebra.adjoin_image_eq_range _ (FreeAlgebra.adjoin_range_ι R _),
    AlgHom.range_eq_top]
  exact mkAlgHom_surjective

/-- Induction on Temperley–Lieb elements using generators, scalars, addition and multiplication. -/
@[elab_as_elim]
theorem induction {P : TemperleyLieb R δ n → Prop}
    (e : ∀ i, P (e δ i))
    (algebraMap : ∀ r, P (algebraMap R (TemperleyLieb R δ n) r))
    (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) (x : TemperleyLieb R δ n) : P x := by
  have hx : x ∈ Algebra.adjoin R (Set.range (TemperleyLieb.e δ (n := n))) := by
    rw [adjoin_range_e]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact e i
  | algebraMap r => exact algebraMap r
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- Two ring homomorphisms out of the Temperley–Lieb algebra that agree on the scalars and on the
generators are equal. Unlike `TauCeti.TemperleyLieb.hom_ext`, neither map need be `R`-linear. -/
theorem ringHom_ext {A : Type*} [Semiring A] {f g : TemperleyLieb R δ n →+* A}
    (halg : ∀ r, f (algebraMap R (TemperleyLieb R δ n) r) = g (algebraMap R _ r))
    (he : ∀ i, f (e δ i) = g (e δ i)) : f = g := by
  ext x
  induction x using TemperleyLieb.induction with
  | e i => exact he i
  | algebraMap r => exact halg r
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- The algebra map from `TemperleyLieb R δ (n + 1)` to `TemperleyLieb R δ (n + 2)` that adds a
last strand and leaves it straight: each generator is sent to the generator of the same index,
and the new strand is never capped. This is the inclusion along which the Markov property of a
trace is stated. -/
def strandIncl : TemperleyLieb R δ (n + 1) →ₐ[R] TemperleyLieb R δ (n + 2) :=
  lift (fun i : Fin n ↦ e δ i.castSucc) (fun _ ↦ e_mul_self _)
    (fun h ↦ e_mul_e_mul_e (by simpa using h)) (fun h ↦ (commute_e (by simpa using h)).eq)

/-- The strand inclusion sends each generator to the generator of the same index. -/
@[simp]
theorem strandIncl_e (i : Fin n) : strandIncl (e δ i) = e δ i.castSucc := by
  rw [strandIncl, lift_e]

/-- The last generator commutes with every element coming from two stages earlier in the strand
tower: such an element lives on the first `n + 1` strands, disjoint from the strands `n + 1` and
`n + 2` that the last generator caps. -/
theorem commute_e_last_strandIncl_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    Commute (e δ (Fin.last (n + 1))) (strandIncl (strandIncl x)) := by
  have hx : strandIncl (strandIncl x) ∈ (strandIncl.comp (strandIncl (R := R) (δ := δ))).range :=
    ⟨x, rfl⟩
  rw [← Algebra.adjoin_image_eq_range _ adjoin_range_e, ← Set.range_comp] at hx
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
  rintro _ ⟨i, rfl⟩
  simp only [Function.comp_apply, AlgHom.comp_apply, strandIncl_e]
  exact commute_e (Or.inr (by simp))

section Augmentation

/-- The augmentation of the Temperley-Lieb algebra, killing every generator. It is a retraction of
the structure map, so it witnesses that the presentation does not collapse the base ring. -/
def aug : TemperleyLieb R δ n →ₐ[R] R :=
  lift (fun _ => 0) (by simp) (by simp) (by simp)

/-- The augmentation kills every generator. -/
@[simp]
theorem aug_e (i : Fin (n - 1)) : aug (e δ i) = (0 : R) :=
  lift_e _ _ _ _ i

/-- Adding a straight strand does not change the augmentation. -/
@[simp]
theorem aug_strandIncl (x : TemperleyLieb R δ (n + 1)) : aug (strandIncl x) = aug x := by
  have : (aug : TemperleyLieb R δ (n + 2) →ₐ[R] R).comp strandIncl = aug :=
    hom_ext fun i ↦ by simp
  exact AlgHom.congr_fun this x

/-- The base ring embeds into the Temperley-Lieb algebra. -/
theorem algebraMap_injective : Function.Injective (algebraMap R (TemperleyLieb R δ n)) := by
  intro x y hxy
  simpa using congrArg (aug (δ := δ) (n := n)) hxy

instance [Nontrivial R] : Nontrivial (TemperleyLieb R δ n) :=
  algebraMap_injective.nontrivial

end Augmentation

section SmallCases

variable (δ)

/-- On at most one strand there are no generators, so the Temperley-Lieb algebra is the base
ring. This matches the triviality of `TauCeti.BraidGroup 0` and `TauCeti.BraidGroup 1`. -/
def algEquivOfLeOne (h : n ≤ 1) : TemperleyLieb R δ n ≃ₐ[R] R :=
  have : IsEmpty (Fin (n - 1)) := ⟨fun i => absurd i.isLt (by omega)⟩
  AlgEquiv.ofAlgHom aug (Algebra.ofId R _) (AlgHom.ext fun x => by simp)
    (hom_ext fun i => isEmptyElim i)

/-- On at most one strand, the forward map of `algEquivOfLeOne` is the augmentation. -/
@[simp]
theorem algEquivOfLeOne_apply (h : n ≤ 1) (x : TemperleyLieb R δ n) :
    algEquivOfLeOne δ h x = aug x := by
  simp only [algEquivOfLeOne, AlgEquiv.ofAlgHom_apply]

/-- On at most one strand, the inverse of `algEquivOfLeOne` is the algebra structure map. -/
@[simp]
theorem algEquivOfLeOne_symm_apply (h : n ≤ 1) (r : R) :
    (algEquivOfLeOne δ h).symm r = algebraMap R (TemperleyLieb R δ n) r := by
  simp only [algEquivOfLeOne, AlgEquiv.ofAlgHom_symm_apply, Algebra.ofId_apply]

/-- On at most one strand, every element of `TemperleyLieb R δ n` is the scalar image of its
augmentation. -/
theorem eq_algebraMap_aug_of_le_one {δ : R} {n : ℕ} (hn : n ≤ 1) (x : TemperleyLieb R δ n) :
    x = algebraMap R (TemperleyLieb R δ n) (aug x) := by
  have h := ((algEquivOfLeOne δ hn).symm_apply_apply x).symm
  rwa [algEquivOfLeOne_apply, algEquivOfLeOne_symm_apply] at h

/-- Strand inclusion `TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ (n + 1)` defined for every
`n ≥ 0`, extending `strandIncl` by the augmentation-scalar map at `n = 0`. -/
def strandInclAll {δ : R} : ∀ n : ℕ, TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ (n + 1)
  | 0 => (Algebra.ofId R _).comp aug
  | _ + 1 => strandIncl

/-- On zero strands, `strandInclAll 0` sends an element to the scalar image of its augmentation. -/
@[simp]
theorem strandInclAll_zero {δ : R} (x : TemperleyLieb R δ 0) :
    strandInclAll 0 x = algebraMap R (TemperleyLieb R δ 1) (aug x) := (rfl)

/-- On at least one strand, `strandInclAll (n + 1)` agrees with `strandIncl`. -/
@[simp]
theorem strandInclAll_succ {δ : R} (n : ℕ) :
    strandInclAll (R := R) (δ := δ) (n + 1) = strandIncl := (rfl)

/-- On at most one strand, `1` forms a singleton free `R`-basis of `TemperleyLieb R δ n`. -/
noncomputable def basisOfLeOne (hn : n ≤ 1) :
    Module.Basis (Fin 1) R (TemperleyLieb R δ n) :=
  (Module.Basis.singleton (Fin 1) R).map (algEquivOfLeOne δ hn).symm.toLinearEquiv

/-- The single basis vector of `basisOfLeOne` is `1`. -/
@[simp]
theorem basisOfLeOne_apply (hn : n ≤ 1) (i : Fin 1) :
    basisOfLeOne (R := R) δ hn i = 1 := by
  simp [basisOfLeOne]

/-- On at most one strand, `TemperleyLieb R δ n` has `finrank` equal to `1` over every commutative
semiring `R`. -/
theorem finrank_of_le_one (hn : n ≤ 1) :
    Module.finrank R (TemperleyLieb R δ n) = 1 :=
  (algEquivOfLeOne δ hn).toLinearEquiv.finrank_eq.trans (CommSemiring.finrank_self R)

/-- A two-dimensional representation of the two-strand Temperley-Lieb algebra, sending the
generator to `!![0, 0; 1, δ]`, the matrix of left multiplication by the generator in the pair
`(1, e)`. On two strands there is a single generator and the adjacency and distance relations are
vacuous, so the sole condition to check is that the matrix be idempotent up to `δ`. -/
def twoStrandRep : TemperleyLieb R δ 2 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift (fun _ => !![0, 0; 1, δ])
    (fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (fun h => by omega) (fun h => by omega)

/-- The two-dimensional representation takes the single generator to the two-strand matrix. -/
@[simp]
theorem twoStrandRep_e (i : Fin (2 - 1)) : twoStrandRep δ (e δ i) = !![0, 0; 1, δ] :=
  lift_e _ _ _ _ i

/-- On two strands, `![1, e δ 0]` is `R`-linearly independent over every commutative
semiring `R`. -/
theorem linearIndependent_two :
    LinearIndependent R ![1, e (R := R) (n := 2) δ 0] := by
  intro g₁ g₂ hg
  have hrep := congrArg (twoStrandRep δ) hg
  have hcol (x : Fin 2 →₀ R) :
      twoStrandRep δ (Finsupp.linearCombination R ![1, e (R := R) (n := 2) δ 0] x) =
        x 0 • (1 : Matrix (Fin 2) (Fin 2) R) + x 1 • !![0, 0; 1, δ] := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [twoStrandRep_e]
  rw [hcol, hcol] at hrep
  ext i
  fin_cases i
  · simpa using congr_fun₂ hrep 0 0
  · simpa using congr_fun₂ hrep 1 0

/-- On two strands, `![1, e δ 0]` is a free `R`-basis of `TemperleyLieb R δ 2` over every
commutative semiring `R`. -/
noncomputable def basisTwo : Module.Basis (Fin 2) R (TemperleyLieb R δ 2) :=
  Module.Basis.mk (linearIndependent_two δ) <| by
    let S := Submodule.span R (Set.range ![1, e (R := R) (n := 2) δ 0])
    have h1 : (1 : TemperleyLieb R δ 2) ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have he : e (R := R) (n := 2) δ 0 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := Submodule.mul_le.mp <| by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      fin_cases i <;> fin_cases j
      · simpa using h1
      · simpa using he
      · simpa using he
      · simpa [e_mul_self] using Submodule.smul_mem S δ he
    suffices ∀ x : TemperleyLieb R δ 2, x ∈ S from fun x _ ↦ this x
    intro x
    induction x using TemperleyLieb.induction with
    | e i => fin_cases i; exact he
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem S r h1
    | add _ _ hx hy => exact Submodule.add_mem S hx hy
    | mul _ _ hx hy => exact hmul _ hx _ hy

/-- The `0`-th vector of `basisTwo` is `1`. -/
@[simp]
theorem basisTwo_zero : basisTwo (R := R) δ 0 = 1 := by
  simp [basisTwo]

/-- The `1`-st vector of `basisTwo` is `e δ 0`. -/
@[simp]
theorem basisTwo_one : basisTwo (R := R) δ 1 = e δ 0 := by
  simp [basisTwo]

/-- On two strands over a nontrivial commutative semiring `R`, `TemperleyLieb R δ 2` has `finrank`
equal to `2`. Nontriviality is required because `Module.finrank_subsingleton` equals `1` over a
trivial semiring. -/
theorem finrank_two [Nontrivial R] :
    Module.finrank R (TemperleyLieb R δ 2) = 2 := by
  rw [Module.finrank_eq_card_basis (basisTwo δ), Fintype.card_fin]

variable {δ}

/-- The generator of the two-strand Temperley-Lieb algebra is nonzero: the presentation does not
collapse. -/
theorem e_ne_zero_two [Nontrivial R] (i : Fin (2 - 1)) : e δ i ≠ 0 := fun h => by
  simpa [h] using congr_fun₂ (twoStrandRep_e δ i) 1 0

/-- On two strands, distinct scalar multiples of the generator are distinct: the coefficient of
`r • e i` is read off from the two-dimensional representation. -/
theorem smul_left_injective_e_two (i : Fin (2 - 1)) :
    Function.Injective fun r : R ↦ r • e δ i := by
  intro r s h
  have h' := congrArg (fun x ↦ twoStrandRep δ x 1 0) h
  simpa using h'

/-- On two strands, an `R`-algebra map sending `e δ 0` to `e δ' 0` forces `δ = δ'`, since
`e 0 ^ 2 = δ • e 0` and scalar multiples of the two-strand generator are distinct. -/
theorem eq_of_algHom_e_two {δ' : R}
    (f : TemperleyLieb R δ 2 →ₐ[R] TemperleyLieb R δ' 2)
    (hf : f (e δ 0) = e δ' 0) : δ = δ' := by
  apply smul_left_injective_e_two (R := R) (δ := δ') 0
  calc
    δ • e δ' 0 = f (δ • e δ 0) := by rw [map_smul, hf]
    _ = f (e δ 0 * e δ 0) := by rw [e_mul_self]
    _ = e δ' 0 * e δ' 0 := by rw [map_mul, hf]
    _ = δ' • e δ' 0 := e_mul_self 0

end SmallCases

/-! ### Adding a first strand and reflecting the tower

Reflection interchanges the two inclusions. At positive strand counts the first-strand
shift preserves and reflects membership in the trace radical of a Markov trace
(`IsMarkovTrace.strandShift_mem_traceRadical_iff`).
-/

/-- Reflection in a vertical axis reverses the order of the strands. -/
def reflect (n : ℕ) : TemperleyLieb R δ n ≃ₐ[R] TemperleyLieb R δ n :=
  let f : TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ n :=
    lift (fun i ↦ e δ i.rev) (fun _ ↦ e_mul_self _)
      (fun h ↦ e_mul_e_mul_e (by simp only [Fin.val_rev]; omega))
      (fun h ↦ (commute_e (by simp only [Fin.val_rev]; omega)).eq)
  have h : f.comp f = AlgHom.id _ _ := hom_ext fun i ↦ by simp [f]
  AlgEquiv.ofAlgHom f f h h

/-- Reflection reverses the generator indices. -/
@[simp]
theorem reflect_e (i : Fin (n - 1)) : reflect n (e δ i) = e δ i.rev := by
  simp [reflect]

/-- Reflection is its own inverse. -/
@[simp]
theorem reflect_symm (n : ℕ) : (reflect (R := R) (δ := δ) n).symm = reflect n := (rfl)

/-- Reflecting the strands twice restores their order. -/
@[simp]
theorem reflect_reflect (x : TemperleyLieb R δ n) : reflect n (reflect n x) = x := by
  simpa only [reflect_symm] using (reflect n).symm_apply_apply x

/-- Reversing the strand order preserves the augmentation. -/
@[simp]
theorem aug_reflect (x : TemperleyLieb R δ n) : aug (reflect n x) = aug x := by
  have h : (aug (δ := δ)).comp (reflect n).toAlgHom = aug := hom_ext fun i ↦ by simp
  exact AlgHom.congr_fun h x

/-- Add a straight strand at the left of an element on `n` strands. -/
def strandShift : ∀ n : ℕ, TemperleyLieb R δ n →ₐ[R] TemperleyLieb R δ (n + 1)
  | 0 => strandInclAll 0
  | n + 1 => (reflect (n + 2)).toAlgHom.comp (strandIncl.comp (reflect (n + 1)).toAlgHom)

/-- On zero strands the two ways of adjoining a strand agree. -/
@[simp]
theorem strandShift_zero : strandShift (R := R) (δ := δ) 0 = strandInclAll 0 := (rfl)

/-- Adding a first strand increases each generator index by one. -/
@[simp]
theorem strandShift_e (i : Fin n) :
    strandShift (n + 1) (e δ i) = e δ i.succ := by
  simp [strandShift, Fin.rev_castSucc]

/-- Adding a straight first strand preserves the augmentation. -/
@[simp]
theorem aug_strandShift (x : TemperleyLieb R δ n) : aug (strandShift n x) = aug x := by
  cases n <;> simp [strandShift]

/-- Adjoining straight strands on opposite sides commutes. -/
@[simp]
theorem strandShift_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    strandShift (n + 2) (strandIncl x) = strandIncl (strandShift (n + 1) x) := by
  have h : (strandShift (R := R) (δ := δ) (n + 2)).comp strandIncl =
      strandIncl.comp (strandShift (n + 1)) :=
    hom_ext fun i ↦ by simp [Fin.castSucc_succ]
  simpa only [AlgHom.comp_apply] using DFunLike.congr_fun h x

/-- Adjoining strands on opposite sides commutes also at the bottom of the tower. -/
@[simp]
theorem strandShift_strandInclAll (n : ℕ) (x : TemperleyLieb R δ n) :
    strandShift (n + 1) (strandInclAll n x) = strandInclAll (n + 1) (strandShift n x) := by
  cases n with
  | zero => simp
  | succ n => simp

/-- Reflection turns a straight last strand into a straight first strand. -/
@[simp]
theorem reflect_strandIncl (x : TemperleyLieb R δ (n + 1)) :
    reflect (n + 2) (strandIncl x) = strandShift (n + 1) (reflect (n + 1) x) := by
  simp [strandShift]

/-- Reflection turns a straight first strand into a straight last strand. -/
@[simp]
theorem reflect_strandShift (x : TemperleyLieb R δ (n + 1)) :
    reflect (n + 2) (strandShift (n + 1) x) = strandIncl (reflect (n + 1) x) := by
  rw [← reflect_reflect x, ← reflect_strandIncl, reflect_reflect, reflect_reflect]

section Kauffman

variable (δ) in
/-- The Kauffman-bracket expansion `α • 1 + β • e i` of a crossing: `α` times the identity tangle
plus `β` times the tangle that caps off the two strands. -/
def crossing (α β : R) (i : Fin (n - 1)) : TemperleyLieb R δ n := α • 1 + β • e δ i

/-- A crossing is the indicated linear combination of the identity and one generator. -/
@[simp]
theorem crossing_def (α β : R) (i : Fin (n - 1)) :
    crossing δ α β i = α • 1 + β • e δ i := (rfl)

/-- The product of two crossings, expanded in the four terms `1`, `e i`, `e j`, `e i * e j`. -/
theorem crossing_mul_crossing (x y z w : R) (i j : Fin (n - 1)) :
    crossing δ x y i * crossing δ z w j
      = (x * z) • 1 + (x * w) • e δ j + (y * z) • e δ i + (y * w) • (e δ i * e δ j) := by
  rw [crossing_def, crossing_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

variable {α β : R}

/-- Crossings with arbitrary coefficients on disjoint pairs of strands commute. -/
theorem crossing_mul_crossing_comm (x y z w : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    crossing δ x y i * crossing δ z w j = crossing δ z w j * crossing δ x y i := by
  rw [crossing_mul_crossing, crossing_mul_crossing, (commute_e h).eq]
  module

/-- Swapping the two coefficients inverts a crossing when the coefficients are inverse and obey
the indicated polynomial relation with the loop value. -/
theorem crossing_mul_crossing_swap_eq_one_of_polynomial (hαβ : α * β = 1)
    (hpoly : α ^ 2 + α * β * δ + β ^ 2 = 0)
    (i : Fin (n - 1)) : crossing δ α β i * crossing δ β α i = 1 := by
  rw [crossing_mul_crossing, e_mul_self, smul_smul]
  match_scalars
  · simpa only [mul_one] using hαβ
  · calc
      α * α + β * β + β * α * δ = α ^ 2 + α * β * δ + β ^ 2 := by
        ring
      _ = 0 := hpoly

/-- The triple product of crossings on two adjacent pairs of strands, reduced using the
Temperley-Lieb relations to a linear combination of five standard monomials. -/
theorem crossing_mul_crossing_mul_crossing {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    crossing δ α β i * crossing δ α β j * crossing δ α β i
      = (α ^ 3) • 1 + (2 * α ^ 2 * β + α * β ^ 2 * δ + β ^ 3) • e δ i
        + (α ^ 2 * β) • e δ j + (α * β ^ 2) • (e δ i * e δ j)
        + (α * β ^ 2) • (e δ j * e δ i) := by
  have hEF : e δ i * e δ j * e δ i = e δ i := e_mul_e_mul_e h
  rw [crossing_mul_crossing, crossing_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    hEF, e_mul_self]
  module

/-- Crossings on two strands sharing a strand satisfy the braid relation when their coefficients
obey the natural polynomial relation. -/
theorem crossing_braid (hpoly : β * (α ^ 2 + α * β * δ + β ^ 2) = 0)
    {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    crossing δ α β i * crossing δ α β j * crossing δ α β i
      = crossing δ α β j * crossing δ α β i * crossing δ α β j := by
  have hcoeff : 2 * α ^ 2 * β + α * β ^ 2 * δ + β ^ 3 = α ^ 2 * β := by
    calc
      2 * α ^ 2 * β + α * β ^ 2 * δ + β ^ 3
          = α ^ 2 * β + β * (α ^ 2 + α * β * δ + β ^ 2) := by ring
      _ = α ^ 2 * β := by rw [hpoly, add_zero]
  rw [crossing_mul_crossing_mul_crossing h, crossing_mul_crossing_mul_crossing h.symm, hcoeff]
  abel

end Kauffman

section MapRingHom

variable {S : Type*} [CommSemiring S] {δ' : S}

variable (n) in
/-- The coefficient change along a ring homomorphism `φ : R →+* S`, when `φ δ = δ'`: it applies
`φ` to scalars and sends each generator to the generator with the same index. Unlike
`TauCeti.TemperleyLieb.map`, `φ` need not be the structure map of an `R`-algebra, so this also
covers semilinear coefficient changes such as conjugation. It is built by
`TauCeti.TemperleyLieb.lift` into `TemperleyLieb S δ' n` with the algebra structure twisted by
`φ`. -/
def mapRingHom (φ : R →+* S) (hδ : φ δ = δ') : TemperleyLieb R δ n →+* TemperleyLieb S δ' n :=
  have hself (i : Fin (n - 1)) :
      e δ' i * e δ' i = algebraMap S (TemperleyLieb S δ' n) (φ δ) * e δ' i := by
    rw [hδ, e_mul_self, Algebra.smul_def]
  letI : Algebra R (TemperleyLieb S δ' n) := Algebra.compHom _ φ
  (lift (e δ')
    (fun i ↦ by
      rw [Algebra.smul_def, Algebra.compHom_algebraMap_apply]
      exact hself i)
    (fun hadj ↦ e_mul_e_mul_e hadj)
    (fun hdist ↦ (commute_e hdist).eq)).toRingHom

/-- The coefficient change along a ring homomorphism preserves Temperley–Lieb generators. -/
@[simp]
theorem mapRingHom_e (φ : R →+* S) (hδ : φ δ = δ') (i : Fin (n - 1)) :
    mapRingHom n φ hδ (e δ i) = e δ' i := by
  simp [mapRingHom]

/-- The coefficient change along `φ` applies `φ` to the scalars `algebraMap R _ r`. -/
@[simp]
theorem mapRingHom_algebraMap (φ : R →+* S) (hδ : φ δ = δ') (r : R) :
    mapRingHom n φ hδ (algebraMap R (TemperleyLieb R δ n) r) =
      algebraMap S (TemperleyLieb S δ' n) (φ r) := by
  simp [mapRingHom, Algebra.compHom_algebraMap_apply]

/-- The coefficient change along `φ` is `φ`-semilinear. -/
@[simp]
theorem mapRingHom_smul (φ : R →+* S) (hδ : φ δ = δ') (r : R) (x : TemperleyLieb R δ n) :
    mapRingHom n φ hδ (r • x) = φ r • mapRingHom n φ hδ x := by
  rw [Algebra.smul_def, map_mul, mapRingHom_algebraMap, ← Algebra.smul_def]

/-- The coefficient change along `φ` is the unique `φ`-semilinear ring homomorphism fixing every
generator. -/
theorem eq_mapRingHom_of_map_e (φ : R →+* S) (hδ : φ δ = δ')
    {f : TemperleyLieb R δ n →+* TemperleyLieb S δ' n}
    (hsmul : ∀ (r : R) x, f (r • x) = φ r • f x) (he : ∀ i, f (e δ i) = e δ' i) :
    f = mapRingHom n φ hδ :=
  ringHom_ext (fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, hsmul]) fun i ↦ by simp [he]

/-- The coefficient change along the identity is the identity. -/
@[simp]
theorem mapRingHom_id : mapRingHom n (RingHom.id R) (δ := δ) rfl = RingHom.id _ :=
  (eq_mapRingHom_of_map_e _ rfl (fun _ _ ↦ rfl) fun _ ↦ rfl).symm

/-- Coefficient changes compose: changing coefficients along `φ` and then along `ψ` is changing
them along `ψ.comp φ`. -/
@[simp]
theorem mapRingHom_mapRingHom {T : Type*} [CommSemiring T] {δ'' : T} (φ : R →+* S)
    (ψ : S →+* T) (hδ : φ δ = δ') (hδ' : ψ δ' = δ'') (x : TemperleyLieb R δ n) :
    mapRingHom n ψ hδ' (mapRingHom n φ hδ x) =
      mapRingHom n (ψ.comp φ) (by rw [RingHom.comp_apply, hδ, hδ']) x :=
  RingHom.congr_fun (eq_mapRingHom_of_map_e (f := (mapRingHom n ψ hδ').comp (mapRingHom n φ hδ))
    _ _ (fun _ _ ↦ by simp) fun _ ↦ by simp) x

/-- The coefficient change along a ring homomorphism commutes with adding a straight strand. -/
@[simp]
theorem mapRingHom_strandIncl (φ : R →+* S) (hδ : φ δ = δ') (x : TemperleyLieb R δ (n + 1)) :
    mapRingHom (n + 2) φ hδ (strandIncl x) = strandIncl (mapRingHom (n + 1) φ hδ x) := by
  have h : (mapRingHom (n + 2) φ hδ).comp (strandIncl (δ := δ) (n := n)).toRingHom =
      (strandIncl (δ := δ') (n := n)).toRingHom.comp (mapRingHom (n + 1) φ hδ) :=
    ringHom_ext (fun r ↦ by simp) fun i ↦ by simp
  exact RingHom.congr_fun h x

/-- The coefficient change along `φ` applies `φ` to the augmentation. -/
@[simp]
theorem aug_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') (x : TemperleyLieb R δ n) :
    aug (mapRingHom n φ hδ x) = φ (aug x) := by
  have h : (aug (δ := δ') (n := n)).toRingHom.comp (mapRingHom n φ hδ) =
      φ.comp (aug (δ := δ) (n := n)).toRingHom :=
    ringHom_ext (fun r ↦ by simp) fun i ↦ by simp
  exact RingHom.congr_fun h x

/-- The coefficient change along a ring homomorphism commutes with `strandInclAll` at every level
`n ≥ 0`. -/
@[simp]
theorem mapRingHom_strandInclAll (φ : R →+* S) (hδ : φ δ = δ') (n : ℕ)
    (x : TemperleyLieb R δ n) :
    mapRingHom (n + 1) φ hδ (strandInclAll n x) = strandInclAll n (mapRingHom n φ hδ x) := by
  cases n with
  | zero => rw [eq_algebraMap_aug_of_le_one (Nat.zero_le 1) x]; simp
  | succ n => simp

/-- Changing coefficients along a ring homomorphism commutes with adding a first strand. -/
@[simp]
theorem mapRingHom_strandShift (φ : R →+* S) (hδ : φ δ = δ') (n : ℕ)
    (x : TemperleyLieb R δ n) :
    mapRingHom (n + 1) φ hδ (strandShift n x) = strandShift n (mapRingHom n φ hδ x) := by
  cases n with
  | zero => simp
  | succ n =>
    induction x using TemperleyLieb.induction <;> simp_all

/-- On at most one strand, where both algebras are identified with their base rings, the
coefficient change along `φ` is `φ`. -/
theorem algEquivOfLeOne_mapRingHom (φ : R →+* S) (hδ : φ δ = δ') (hn : n ≤ 1)
    (x : TemperleyLieb R δ n) :
    algEquivOfLeOne δ' hn (mapRingHom n φ hδ x) = φ (algEquivOfLeOne δ hn x) := by
  simp [algEquivOfLeOne_apply]

/-- The coefficient change along `φ` applies `φ` to both coefficients of a Kauffman crossing. -/
theorem mapRingHom_crossing (φ : R →+* S) (hδ : φ δ = δ') (α β : R) (i : Fin (n - 1)) :
    mapRingHom n φ hδ (crossing δ α β i) = crossing δ' (φ α) (φ β) i := by
  simp [crossing_def]

end MapRingHom

section Map

variable {S : Type*} [CommSemiring S] [Algebra R S] {δ' : S}

variable (n) in
/-- The coefficient-change map along an `R`-algebra `S`, when `δ` maps to `δ'`: the coefficient
change `TauCeti.TemperleyLieb.mapRingHom` along `algebraMap R S`, which is `R`-linear.
Each generator is sent to the generator with the same index. -/
def map (hδ : algebraMap R S δ = δ') : TemperleyLieb R δ n →ₐ[R] TemperleyLieb S δ' n :=
  { mapRingHom n (algebraMap R S) hδ with
    commutes' := fun r ↦ (mapRingHom_algebraMap _ hδ r).trans
      (IsScalarTower.algebraMap_apply R S _ r).symm }

/-- The coefficient-change map along an `R`-algebra is the coefficient change along its structure
map. -/
theorem toRingHom_map (hδ : algebraMap R S δ = δ') :
    (map n hδ).toRingHom = mapRingHom n (algebraMap R S) hδ :=
  (rfl)

/-- The coefficient-change map preserves Temperley–Lieb generators. -/
@[simp]
theorem map_e (hδ : algebraMap R S δ = δ') (i : Fin (n - 1)) :
    map n hδ (e δ i) = e δ' i :=
  mapRingHom_e _ hδ i

/-- The coefficient-change map commutes with the strand inclusion. -/
@[simp]
theorem map_strandIncl (hδ : algebraMap R S δ = δ') (x : TemperleyLieb R δ (n + 1)) :
    map (n + 2) hδ (strandIncl x) = strandIncl (map (n + 1) hδ x) :=
  mapRingHom_strandIncl _ hδ x

-- Simplify before strandShift_zero expands the inner map into the scalar inclusion.
/-- The coefficient-change map commutes with adding a first strand at every level. -/
@[simp↓]
theorem map_strandShift (hδ : algebraMap R S δ = δ') (n : ℕ) (x : TemperleyLieb R δ n) :
    map (n + 1) hδ (strandShift n x) = strandShift n (map n hδ x) :=
  mapRingHom_strandShift _ hδ n x

end Map

end TemperleyLieb

namespace TemperleyLieb

variable {R δ n} [CommRing R] {α β : R}

/-- Swapping the two coefficients inverts a crossing, provided the coefficients are inverse to
one another and the loop value is `-(α ^ 2 + β ^ 2)`. -/
theorem crossing_mul_crossing_swap_eq_one (hαβ : α * β = 1) (hδ : δ = -(α ^ 2 + β ^ 2))
    (i : Fin (n - 1)) : crossing δ α β i * crossing δ β α i = 1 := by
  apply crossing_mul_crossing_swap_eq_one_of_polynomial hαβ
  rw [hδ, hαβ]
  ring

end TemperleyLieb

end TauCeti
