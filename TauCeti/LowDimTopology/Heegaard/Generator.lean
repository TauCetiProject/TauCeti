/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Pi

import TauCeti.Logic.Equiv.Basic

/-!
# Generators from finite Heegaard intersection data

The generators of a pointed Heegaard diagram choose one intersection point on each `α`-curve
and each `β`-curve. This file records incidence data by assigning each intersection point its
`α`- and `β`-curve labels. A generator is the matching datum in the domain of
`Sym.matchingTuple`, specialized through `Sym.piInterEquiv` to the two label
fibers: a permutation of the curve indices and an intersection point in each paired fiber.

The curve count `n` is independent of surface genus. For a multi-pointed diagram of genus `g`
with `k` basepoints on each side, the usual curve count is `g + k - 1`; this file records only
that count and the incidence data. Abstract region incidence data, basepoints, domains, and
admissibility are recorded on top of it in `TauCeti.LowDimTopology.Heegaard.Domain`; they are
needed to define the differential.

## Main definitions

* `TauCeti.HeegaardIntersectionSystem`: finite intersection data with two curve labels.
* `TauCeti.HeegaardIntersectionSystem.Generator`: a permutation of the curve indices together
  with one intersection point in each paired `α`- and `β`-label fiber.
* `TauCeti.HeegaardIntersectionSystem.generatorEquivPiInter`: the identification with common
  points of the two symmetric products.
* `TauCeti.HeegaardIntersectionSystem.generator_card`: the permanent count of generators.
* `TauCeti.HeegaardIntersectionSystem.generatorOf`: the low-level constructor from a chosen
  permutation and point choice.
* `TauCeti.HeegaardIntersectionSystem.generatorOfPointChoice`: the point-choice constructor from
  bijective `β`-labels.
* `TauCeti.HeegaardIntersectionSystem.point` and `TauCeti.HeegaardIntersectionSystem.betaEquiv`:
  accessors for the chosen point and its curve matching; a generator is determined by its chosen
  points (`TauCeti.HeegaardIntersectionSystem.point_injective`).
* `TauCeti.HeegaardIntersectionSystem.generatorChain`: the `0`-chain of the points of a
  generator.
* `TauCeti.HeegaardIntersectionSystem.betaPoint` and
  `TauCeti.HeegaardIntersectionSystem.generatorEquivBetaPoint`: a generator read along the
  `β`-curves, as one point on each `β`-curve whose `α`-curves are all different; this is the form
  in which generators of glued bordered diagrams are assembled.

## References

The generator convention is the one used in P. Ozsváth and Z. Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Ann. of Math. **159** (2004),
[arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1.
-/

public section

namespace TauCeti

universe u

/-- Finite intersection data for two equally sized curve systems. The finite enumeration records
the point set, and each point has one `α`-curve label and one `β`-curve label; geometric surface
and region data are additional structure. -/
@[ext]
structure HeegaardIntersectionSystem (n : ℕ) (Point : Type u) where
  /-- A finite enumeration of the intersection points. -/
  pointFintype : Fintype Point
  /-- The `α`-curve containing an intersection point. -/
  alpha : Point → Fin n
  /-- The `β`-curve containing an intersection point. -/
  beta : Point → Fin n

namespace HeegaardIntersectionSystem

variable {n : ℕ} {Point : Type u}
  (D : HeegaardIntersectionSystem n Point)

/-- The generators of `D` as matchings between the fibers of its `α`- and `β`-labels. -/
abbrev Generator : Type u :=
  (σ : Equiv.Perm (Fin n)) ×
    ∀ i, ↥({p | D.alpha p = i} ∩ {p | D.beta p = σ i})

/-- The generators are finite because the intersection point type has a finite enumeration. -/
instance : Fintype D.Generator := by
  letI := D.pointFintype
  infer_instance

/-- The generators are the common points of the symmetric products of the `α`- and `β`-label
fibers. -/
noncomputable def generatorEquivPiInter : D.Generator ≃
    ↥(Sym.pi (fun i => {p | D.alpha p = i}) ∩ Sym.pi (fun j => {p | D.beta p = j})) :=
  Sym.piInterEquiv (A := fun i => {p | D.alpha p = i})
    (B := fun j => {p | D.beta p = j}) (pairwise_disjoint_fiber D.alpha)
    (pairwise_disjoint_fiber D.beta)

/-- The generator equivalence sends a matching to its unordered tuple of intersection points. -/
@[simp]
theorem generatorEquivPiInter_apply (g : D.Generator) :
    D.generatorEquivPiInter g = Sym.matchingTuple g := by
  simpa only [generatorEquivPiInter] using
    (Sym.piInterEquiv_apply (A := fun i => {p | D.alpha p = i})
      (B := fun j => {p | D.beta p = j}) (pairwise_disjoint_fiber D.alpha)
      (pairwise_disjoint_fiber D.beta) g)

/-- The number of generators is the permanent of the matrix of labeled intersection counts. -/
theorem generator_card :
    Fintype.card D.Generator =
      (Matrix.of (fun i j => Nat.card {p // D.alpha p = i ∧ D.beta p = j})).permanent := by
  have hPoint : (Set.univ : Set Point).Finite :=
    @Set.finite_univ Point (@Finite.of_fintype Point D.pointFintype)
  classical
  rw [Fintype.card_eq_nat_card]
  rw [Nat.card_congr D.generatorEquivPiInter]
  exact Sym.natCard_pi_inter_pi (A := fun i => {p | D.alpha p = i})
    (B := fun j => {p | D.beta p = j}) (pairwise_disjoint_fiber D.alpha)
    (pairwise_disjoint_fiber D.beta) (by
      intro i j
      exact hPoint.subset (by
        intro p _
        exact Set.mem_univ p))

/-- Construct a generator from a point choice and its two curve-label conditions. -/
def generatorOf (σ : Equiv.Perm (Fin n)) (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i) (hβ : ∀ i, D.beta (p i) = σ i) :
    D.Generator :=
  ⟨σ, fun i => ⟨p i, hα i, hβ i⟩⟩

/-- The curve-index permutation stored by `generatorOf`. -/
@[simp]
theorem generatorOf_fst (σ : Equiv.Perm (Fin n)) (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i) (hβ : ∀ i, D.beta (p i) = σ i) :
    (D.generatorOf σ p hα hβ).1 = σ := by
  simp [generatorOf]

/-- The point stored by `generatorOf` at index `i`. -/
@[simp]
theorem generatorOf_val (σ : Equiv.Perm (Fin n)) (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i) (hβ : ∀ i, D.beta (p i) = σ i)
    (i : Fin n) : ((D.generatorOf σ p hα hβ).2 i : Point) = p i := by
  simp [generatorOf]

/-- Construct a generator from a point choice whose `β`-labels are bijective. -/
noncomputable def generatorOfPointChoice (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i)
    (hβ : Function.Bijective (D.beta ∘ p)) : D.Generator :=
  ⟨Equiv.ofBijective (D.beta ∘ p) hβ, fun i =>
    ⟨p i, hα i, by
      rw [Equiv.coe_ofBijective, Function.comp_apply]
      rfl⟩⟩

/-- The curve-index matching stored by `generatorOfPointChoice`. -/
@[simp]
theorem generatorOfPointChoice_fst (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i)
    (hβ : Function.Bijective (D.beta ∘ p)) :
    (D.generatorOfPointChoice p hα hβ).1 = Equiv.ofBijective (D.beta ∘ p) hβ := by
  simp [generatorOfPointChoice]

/-- The point stored by `generatorOfPointChoice` at index `i`. -/
@[simp]
theorem generatorOfPointChoice_val (p : Fin n → Point)
    (hα : ∀ i, D.alpha (p i) = i)
    (hβ : Function.Bijective (D.beta ∘ p)) (i : Fin n) :
    ((D.generatorOfPointChoice p hα hβ).2 i : Point) = p i := by
  simp [generatorOfPointChoice]

/-- The chosen point over `i`. -/
def point (g : D.Generator) (i : Fin n) : Point := g.2 i

/-- The curve-index matching stored by a generator. -/
def betaEquiv (g : D.Generator) : Equiv.Perm (Fin n) := g.1

/-- The chosen-point accessor is the second projection of a matching. -/
@[simp]
theorem point_apply (g : D.Generator) (i : Fin n) : D.point g i = g.2 i := by
  simp [point]

/-- The matching of a generator is the permutation it stores. -/
theorem betaEquiv_eq_fst (g : D.Generator) : D.betaEquiv g = g.1 :=
  (rfl)

/-- The matching index is the `β`-label of the chosen point. -/
@[simp]
theorem betaEquiv_apply (g : D.Generator) (i : Fin n) :
    D.betaEquiv g i = D.beta (D.point g i) := by
  simpa [betaEquiv, point] using (g.2 i).property.2.symm

/-- A generator is determined by its chosen points: their `β`-labels recover the matching. -/
theorem point_injective : Function.Injective D.point := by
  rintro ⟨σ, f⟩ ⟨τ, g⟩ h
  obtain rfl : σ = τ := Equiv.ext fun i => by
    simpa [point] using (f i).property.2.symm.trans (congrArg D.beta (congrFun h i)) |>.trans
      (g i).property.2
  exact congrArg (Sigma.mk σ) (funext fun i => Subtype.ext (congrFun h i))

/-- The chosen point over `i` has `α`-label `i`. -/
@[simp]
theorem alpha_coe (g : D.Generator) (i : Fin n) : D.alpha (g.2 i) = i :=
  (g.2 i).property.1

/-- The chosen point over `i` has `β`-label given by the matching permutation. -/
@[simp]
theorem beta_coe (g : D.Generator) (i : Fin n) : D.beta (g.2 i) = g.1 i :=
  (g.2 i).property.2

/-- An intersection point occurs in a generator exactly when it is the generator's point on its
own `α`-curve. -/
@[simp]
theorem exists_point_iff (g : D.Generator) (q : Point) :
    (∃ i, (g.2 i : Point) = q) ↔ D.point g (D.alpha q) = q := by
  constructor
  · rintro ⟨i, rfl⟩
    simp
  · intro h
    exact ⟨_, h⟩

/-- **Moving one point of a generator.** If the generator `g` matches the `α`-curve of `q` with the
`β`-curve of `q`, then replacing its point on that `α`-curve by `q` gives a generator. -/
theorem exists_point_eq_update (g : D.Generator) {q : Point} (hq : g.1 (D.alpha q) = D.beta q) :
    ∃ g' : D.Generator, D.point g' = Function.update (D.point g) (D.alpha q) q := by
  refine ⟨D.generatorOf g.1 (Function.update (D.point g) (D.alpha q) q) (fun i => ?_) fun i => ?_,
    funext fun i => by simp⟩ <;>
  · by_cases hi : i = D.alpha q
    · subst hi
      simp [hq]
    · simp [hi]

/-- Generators which agree away from two `α`-curves `a` and `b` exchange the `β`-curves of their
points on these: if the point of `g'` on `b` is on the `β`-curve of the point of `g` on `a`, then
the point of `g` on `b` is on the `β`-curve of the point of `g'` on `a`. -/
theorem fst_eq_of_forall_ne {g g' : D.Generator} {a b : Fin n}
    (hgg' : ∀ i, i ≠ a → i ≠ b → D.point g i = D.point g' i) (h : g'.1 b = g.1 a) :
    g.1 b = g'.1 a :=
  Equiv.apply_eq_apply_of_forall_ne (fun i hia hib => by
    simpa only [point_apply, beta_coe] using congrArg D.beta (hgg' i hia hib)) h

/-- The `0`-chain of a generator: the indicator function of its intersection points. -/
noncomputable def generatorChain (g : D.Generator) : Point → ℤ :=
  (Set.range (D.point g)).indicator 1

@[simp]
theorem generatorChain_apply [DecidableEq Point] (g : D.Generator) (q : Point) :
    D.generatorChain g q = if D.point g (D.alpha q) = q then 1 else 0 := by
  simp only [generatorChain, Set.indicator_apply, Set.mem_range, point_apply, exists_point_iff,
    Pi.one_apply]

/-- Every coefficient of the `0`-chain of a generator is `0` or `1`. -/
theorem generatorChain_eq_zero_or_eq_one (g : D.Generator) (q : Point) :
    D.generatorChain g q = 0 ∨ D.generatorChain g q = 1 :=
  Set.indicator_eq_zero_or_self _ _ _

/-- The `0`-chain of a generator is `1` at each of its intersection points. -/
theorem generatorChain_point (g : D.Generator) (i : Fin n) :
    D.generatorChain g (D.point g i) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self i) _

/-- The `0`-chain of a generator is the sum of the unit chains at its intersection points. -/
theorem generatorChain_eq_sum_single [DecidableEq Point] (g : D.Generator) :
    D.generatorChain g = ∑ i, Pi.single (D.point g i) 1 := by
  funext q
  rw [generatorChain_apply, Finset.sum_apply, Finset.sum_eq_single (D.alpha q)]
  · simp [Pi.single_apply, eq_comm]
  · intro i _ hi
    have : q ≠ D.point g i := fun h => hi (by simp [h])
    exact Pi.single_eq_of_ne this 1
  · simp

/-- **The `0`-chain after moving one point.** If `g'` is obtained from `g` by replacing its point
on the `α`-curve of `q` by `q`, their `0`-chains differ by the unit chain at `q` minus the one at
the replaced point. -/
theorem generatorChain_sub_generatorChain_of_point_eq_update [DecidableEq Point]
    {g g' : D.Generator} {q : Point}
    (h : D.point g' = Function.update (D.point g) (D.alpha q) q) :
    D.generatorChain g' - D.generatorChain g =
      Pi.single q 1 - Pi.single (D.point g (D.alpha q)) 1 := by
  rw [generatorChain_eq_sum_single, generatorChain_eq_sum_single, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (D.alpha q) (fun i _ hi => by rw [h, Function.update_of_ne hi, sub_self])
      (by simp), h, Function.update_self]

/-- A generator is determined by its `0`-chain: its point on each `α`-curve is the unique point of
that curve where the chain is nonzero. -/
theorem generatorChain_injective : Function.Injective D.generatorChain := by
  classical
  intro g g' h
  refine D.point_injective (funext fun i => ?_)
  have := congrFun h (g.2 i)
  simp only [generatorChain_apply, point_apply, alpha_coe, ite_true] at this
  split_ifs at this with h'
  · simpa using h'.symm
  · exact absurd this one_ne_zero

/-- Pairing the `0`-chain of a generator with a function on intersection points sums the
function over the points of the generator. Only the zero and one scalar laws are needed, so
the values may lie in any commutative additive monoid with a zero-preserving `ℤ`-action. -/
theorem sum_generatorChain_smul [Fintype Point] {M : Type*} [AddCommMonoid M]
    [MulActionWithZero ℤ M] (g : D.Generator) (f : Point → M) :
    ∑ q, D.generatorChain g q • f q = ∑ i, f (D.point g i) := by
  classical
  simp only [generatorChain_apply, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_fiberwise Finset.univ D.alpha]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2],
    Finset.sum_ite_eq]
  simp

/-- Pairing the `0`-chain of a generator with a ring-valued function on intersection points sums
the function over the points of the generator. -/
theorem sum_generatorChain_mul [Fintype Point] {R : Type*} [Ring R] (g : D.Generator)
    (f : Point → R) : ∑ q, (D.generatorChain g q : R) * f q = ∑ i, f (D.point g i) := by
  simp_rw [← zsmul_eq_mul]
  exact D.sum_generatorChain_smul g f

/-- Two generators with the same chosen points are equal. -/
@[ext]
theorem Generator.ext {g g' : D.Generator} (h : ∀ i, (g.2 i : Point) = g'.2 i) : g = g' :=
  Sym.matching_ext (A := fun i => {p | D.alpha p = i})
    (B := fun j => {p | D.beta p = j}) (pairwise_disjoint_fiber D.beta) h

/-! ### Generators indexed by the `β`-curves -/

/-- The point of a generator on the `β`-curve `j`. -/
def betaPoint (g : D.Generator) (j : Fin n) : Point :=
  g.2 (g.1.symm j)

/-- The point of a generator on the `β`-curve `j` lies on `j`. -/
@[simp]
theorem beta_betaPoint (g : D.Generator) (j : Fin n) : D.beta (D.betaPoint g j) = j := by
  simp [betaPoint]

/-- The point of a generator on the `β`-curve `j` lies on the `α`-curve matched with `j`. -/
@[simp]
theorem alpha_betaPoint (g : D.Generator) (j : Fin n) : D.alpha (D.betaPoint g j) = g.1.symm j := by
  simp [betaPoint]

/-- A point lies in a generator, as its point on its own `α`-curve, exactly when it is the
generator's point on its own `β`-curve. -/
theorem point_alpha_eq_iff_betaPoint_beta_eq (g : D.Generator) (q : Point) :
    D.point g (D.alpha q) = q ↔ D.betaPoint g (D.beta q) = q := by
  constructor
  · intro h
    have hb : g.1.symm (D.beta q) = D.alpha q := by
      rw [Equiv.symm_apply_eq, ← D.beta_coe g, ← point_apply, h]
    simpa [betaPoint, ← point_apply, hb] using h
  · intro h
    have ha : D.alpha q = g.1.symm (D.beta q) := by
      rw [← h, alpha_betaPoint, beta_betaPoint]
    simpa [betaPoint, ← point_apply, ha] using h

/-- The `α`-curves of the points of a generator on the `β`-curves are all different and exhaust
the `α`-curves. -/
theorem alpha_comp_betaPoint_bijective (g : D.Generator) :
    Function.Bijective (D.alpha ∘ D.betaPoint g) := by
  convert g.1.symm.bijective
  ext
  simp

/-- A generator is determined by its points on the `β`-curves. -/
theorem betaPoint_injective : Function.Injective D.betaPoint := by
  rintro ⟨σ, f⟩ ⟨τ, f'⟩ h
  obtain rfl : σ = τ := Equiv.symm_bijective.injective
    (Equiv.ext fun j ↦ by simpa using congrArg D.alpha (congrFun h j))
  refine Generator.ext D fun i ↦ ?_
  have hi := congrFun h (σ i)
  rwa [betaPoint, betaPoint, Equiv.symm_apply_apply] at hi

/-- The `0`-chain of a generator is the sum of the unit chains at its points on the
`β`-curves. -/
theorem generatorChain_eq_sum_single_betaPoint [DecidableEq Point] (g : D.Generator) :
    D.generatorChain g = ∑ j, Pi.single (D.betaPoint g j) 1 := by
  rw [D.generatorChain_eq_sum_single, ← Equiv.sum_comp g.1.symm]
  simp only [betaPoint, point_apply]

/-- Construct a generator from one intersection point on each `β`-curve, provided that the
`α`-curves of these points are all different and exhaust the `α`-curves. -/
noncomputable def generatorOfBetaPoint (q : Fin n → Point) (hβ : ∀ j, D.beta (q j) = j)
    (hα : Function.Bijective (D.alpha ∘ q)) : D.Generator :=
  ⟨(Equiv.ofBijective _ hα).symm, fun i ↦
    ⟨q ((Equiv.ofBijective _ hα).symm i), by
      simpa using Equiv.ofBijective_apply_symm_apply _ hα i, hβ _⟩⟩

/-- The points on the `β`-curves of the generator built from `q` are those of `q`. -/
@[simp]
theorem betaPoint_generatorOfBetaPoint (q : Fin n → Point) (hβ : ∀ j, D.beta (q j) = j)
    (hα : Function.Bijective (D.alpha ∘ q)) :
    D.betaPoint (D.generatorOfBetaPoint q hβ hα) = q := by
  ext j
  have hj := Equiv.ofBijective_symm_apply_apply _ hα j
  simp only [Function.comp_apply] at hj
  simp [betaPoint, generatorOfBetaPoint, hj]

/-- The generators are the choices of one intersection point on each `β`-curve whose `α`-curves
are all different and exhaust the `α`-curves. -/
noncomputable def generatorEquivBetaPoint :
    D.Generator ≃ {q : Fin n → Point // (∀ j, D.beta (q j) = j) ∧
      Function.Bijective (D.alpha ∘ q)} where
  toFun g := ⟨D.betaPoint g, D.beta_betaPoint g, D.alpha_comp_betaPoint_bijective g⟩
  invFun q := D.generatorOfBetaPoint q.val q.property.1 q.property.2
  left_inv g := D.betaPoint_injective (by simp)
  right_inv q := Subtype.ext (by simp)

@[simp]
theorem coe_generatorEquivBetaPoint (g : D.Generator) :
    (D.generatorEquivBetaPoint g : Fin n → Point) = D.betaPoint g :=
  (rfl)

@[simp]
theorem generatorEquivBetaPoint_symm_apply (q : {q : Fin n → Point // (∀ j, D.beta (q j) = j) ∧
      Function.Bijective (D.alpha ∘ q)}) :
    D.generatorEquivBetaPoint.symm q = D.generatorOfBetaPoint q.val q.property.1 q.property.2 :=
  (rfl)

/-- **Exchanging the `β`-curves of two points of a generator.** Let `p` and `q` be the points of `x`
on two different `α`-curves, and let `p'` and `q'` be points on the same `α`-curves as `p` and `q`,
and on the `β`-curves of `q` and `p`. Replacing `p` and `q` by `p'` and `q'` gives a generator. -/
theorem exists_generatorChain_sub_generatorChain_eq_of_beta_eq [DecidableEq Point]
    (x : D.Generator) {p q p' q' : Point}
    (hp : D.point x (D.alpha p) = p) (hq : D.point x (D.alpha q) = q) (hpq : D.alpha p ≠ D.alpha q)
    (hp' : D.alpha p' = D.alpha p) (hq' : D.alpha q' = D.alpha q) (hpq' : D.beta p' = D.beta q)
    (hqp' : D.beta q' = D.beta p) : ∃ y : D.Generator, D.generatorChain y - D.generatorChain x =
      Pi.single p' 1 + Pi.single q' 1 - (Pi.single p 1 + Pi.single q 1) := by
  have hβ (i : Fin n) : x.1 i = D.beta (D.point x i) := by simp
  let f : Fin n → Point := Function.update (Function.update (D.point x) (D.alpha p) p')
    (D.alpha q) q'
  have hf : ∀ i, i ≠ D.alpha p ∧ i ≠ D.alpha q → f i = D.point x i := fun i hi => by
    simp [f, hi.1, hi.2]
  have hfp : f (D.alpha p) = p' := by simp [f, hpq]
  have hfq : f (D.alpha q) = q' := by simp [f]
  refine ⟨D.generatorOf ((Equiv.swap (D.alpha p) (D.alpha q)).trans x.1) f (fun i => ?_)
    fun i => ?_, ?_⟩
  · by_cases h₁ : i = D.alpha p
    · rw [h₁, hfp, hp']
    by_cases h₂ : i = D.alpha q
    · rw [h₂, hfq, hq']
    · rw [hf i ⟨h₁, h₂⟩]
      simp
  · rw [Equiv.trans_apply]
    by_cases h₁ : i = D.alpha p
    · rw [h₁, hfp, Equiv.swap_apply_left, hβ, hq, hpq']
    by_cases h₂ : i = D.alpha q
    · rw [h₂, hfq, Equiv.swap_apply_right, hβ, hp, hqp']
    · rw [hf i ⟨h₁, h₂⟩, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hβ]
  · rw [generatorChain_eq_sum_single, generatorChain_eq_sum_single, ← Finset.sum_sub_distrib,
      Fintype.sum_eq_add _ _ hpq fun i hi => by simp [hf i hi]]
    have hp₁ : (Pi.single (D.point x (D.alpha p)) 1 : Point → ℤ) = Pi.single p 1 := by rw [hp]
    have hq₁ : (Pi.single (D.point x (D.alpha q)) 1 : Point → ℤ) = Pi.single q 1 := by rw [hq]
    rw [hp₁, hq₁]
    simp only [point_apply, generatorOf_val, hfp, hfq]
    abel

/-- If on every `α`-curve at most one of the two steps from `x` to `y` and from `y` to `z` moves the
point, then the two steps can be made in the other order, through the generator `w`. -/
theorem exists_generatorChain_sub_generatorChain_eq_sub_generatorChain {x y z : D.Generator}
    (h : ∀ i, D.point x i = D.point y i ∨ D.point y i = D.point z i) :
    ∃ w : D.Generator, D.generatorChain w - D.generatorChain x =
      D.generatorChain z - D.generatorChain y ∧
      ∀ i, D.point x i = D.point y i → D.point w i = D.point z i := by
  classical
  have hβ (g : D.Generator) (i : Fin n) : D.beta (D.point g i) = g.1 i := by simp
  let p (i : Fin n) : Point := if D.point x i = D.point y i then D.point z i else D.point x i
  have hp₁ {i : Fin n} (hi : D.point x i = D.point y i) : p i = D.point z i := ite_eq_left hi
  have hp₂ {i : Fin n} (hi : D.point x i ≠ D.point y i) : p i = D.point x i := ite_eq_right hi
  have hα (i : Fin n) : D.alpha (p i) = i := by
    by_cases hi : D.point x i = D.point y i
    · rw [hp₁ hi]; simp
    · rw [hp₂ hi]; simp
  have hp (i : Fin n) : D.beta (p i) = (z.1.trans (y.1.symm.trans x.1)) i := by
    simp only [Equiv.trans_apply]
    by_cases hi : D.point x i = D.point y i
    · rw [hp₁ hi, hβ]
      obtain ⟨j, hj⟩ := y.1.surjective (z.1 i)
      rw [← hj, Equiv.symm_apply_apply, ← hβ, ← hβ]
      rcases h j with h' | h'
      · rw [h']
      · have hji : j = i := z.1.injective (by rw [← hj, ← hβ, ← hβ, h'])
        rw [hji, hi]
    · rw [hp₂ hi, hβ, ← hβ z, ← (h i).resolve_left hi, hβ, Equiv.symm_apply_apply]
  refine ⟨D.generatorOf _ p hα hp, ?_, fun i hi => ?_⟩
  · rw [sub_eq_sub_iff_add_eq_add]
    simp only [generatorChain_eq_sum_single, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [point_apply, generatorOf_val]
    by_cases hi : D.point x i = D.point y i
    · rw [hp₁ hi, hi]
    · rw [hp₂ hi, (h i).resolve_left hi, add_comm]
  · rw [point_apply, generatorOf_val, hp₁ hi]

end HeegaardIntersectionSystem

end TauCeti
