/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.GroupWithZero.Regular
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Ring

/-!
# Consequences of Dedekind's independence of characters

Distinct monoid homomorphisms from a monoid `G` into a domain `M` are linearly independent over
`M`; that is Dedekind's theorem, Mathlib's `linearIndependent_monoidHom`. Applied to the maps
`n ↦ a ^ n` from `Multiplicative ℕ`, it gives linear independence of geometric sequences with
distinct bases. This file also records three consequences for counting and comparing homomorphisms.

The first is a count. When `G` is finite, the homomorphisms are linearly independent vectors of
the `M`-module `G → M` of rank `#G`, so there are only finitely many of them, and at most `#G`.
Applied to both sides of a pairing between two finite groups that is nondegenerate on each side,
it shows that the two groups have the same order; this is how the degree of a Kummer extension is
computed.
More precisely, the left kernel of a pairing `A →* (B →* Mˣ)` whose characters are trivial on a
normal subgroup `K` of `B` has index at most `[B : K]`, since `A` modulo the kernel embeds in the
characters of `B ⧸ K`.

The second is the two-term consequence that character computations reach for: if `a + b = c + d`
pointwise for monoid homomorphisms `a b c d : G →* M`, then `{a, b}` and `{c, d}` are the same
unordered pair.
It is the step that turns "the character values of an induced representation depend only on the
orbit of the inducing character" into a parametrization *by* that orbit.

The hypothesis `(2 : M) ≠ 0` cannot be dropped: over a field of characteristic two `a + a = 0`
for every `a`, so any two homomorphisms `a` and `c` whatsoever satisfy `a + a = c + c`. That
degenerate case is exactly the third disjunct of Mathlib's
`Finsupp.single_add_single_eq_single_add_single`, on which the proof runs.

The third is the version for sets: a finite set of homomorphisms is determined by its pointwise
sum. This is what makes the trace of a character over its Galois orbit determine the orbit.

Dedekind's independence argument also works over a commutative ring with zero divisors provided
each pair of characters has a value at which their difference is regular. This formulation
applies to variable substitutions on polynomial rings over arbitrary coefficient rings.
The argument adapts Mathlib's `linearIndependent_monoidHom`: its cancellation of a nonzero
difference in a domain is replaced by cancellation of a regular difference.

## Main results

* `TauCeti.linearIndependent_monoidHom_of_isRegular`: characters separated by regular
  differences are linearly independent over a commutative ring, possibly with zero divisors.
* `TauCeti.linearIndependent_geometric`: geometric sequences with distinct bases are linearly
  independent, including when one base is zero.
* `TauCeti.linearIndependent_algebraMap_comp_algHom`: distinct `R₀`-algebra homomorphisms
  `R →ₐ[R₀] K`, composed with a faithful algebra map `K →+* L` into a domain `L`, are `L`-linearly
  independent.
* `TauCeti.span_range_mul_monoidHom_apply_eq_top`: dually, for finitely many distinct
  homomorphisms `fᵢ : G →* L` into a field and nonzero `cᵢ`, the vectors `(cᵢ fᵢ(g))ᵢ` for
  `g ∈ G` span `L^ι`.
* `TauCeti.finite_monoidHom`, `TauCeti.natCard_monoidHom_le`, and
  `TauCeti.bijective_of_injective_to_monoidHom`: a finite monoid `G` has finitely many
  homomorphisms into a domain `M`, at most `#G` of them, and any injective map from `G` into
  `G →* N` for a monoid `N` embedding multiplicatively into `M` is bijective.
* `MonoidAlgebra.eq_of_forall_lift_mul_flip_eq`: for a pairing `P : G →* X →* A` into a domain that
  is a faithful `R`-algebra, an element `∑ a_g g` of `R[G]` is determined by the sums
  `∑ a_g r(g) P(g, x)`, if `P` separates the elements of the supports and `r` has no zero value.
* `MonoidHom.index_ker_le_index`: for a pairing `A →* (B →* Mˣ)` into the units of a domain whose
  characters are all trivial on a normal subgroup `K` of the finite group `B`, the kernel has index
  at most `[B : K]`.
* `MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add`: from `a + b = c + d` pointwise, either
  `a = c` and `b = d`, or `a = d` and `b = c`.
* `MonoidHom.finset_eq_of_forall_sum_apply_eq`: two finite sets of homomorphisms with the same
  pointwise sum are equal.
-/

public section

namespace TauCeti

/-- Multiplicative characters are linearly independent when every pair can be separated by
a regular difference of values. The coefficient ring may have zero divisors. -/
theorem linearIndependent_monoidHom_of_isRegular {ι G R : Type*} [MulOneClass G] [CommRing R]
    (f : ι → G →* R) (hf : ∀ i j, i ≠ j → ∃ x, IsRegular (f i x - f j x)) :
    LinearIndependent R (fun i ↦ (f i : G → R)) := by
  classical
  apply linearIndependent_iff'.2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c hc
    have hz (x : G) : ∑ i ∈ insert a s, c i * f i x = 0 := by
      simpa using congrFun hc x
    have hd (i : ι) (hi : i ∈ s) (x : G) : c i * (f i x - f a x) = 0 := by
      apply ih (fun j ↦ c j * (f j x - f a x)) ?_ i hi
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc
        ∑ j ∈ s, c j * (f j x - f a x) * f j y =
            ∑ j ∈ insert a s, c j * (f j x - f a x) * f j y := by
          simp [Finset.sum_insert ha]
        _ = (∑ j ∈ insert a s, c j * f j (x * y)) -
            f a x * ∑ j ∈ insert a s, c j * f j y := by
          simp only [map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hz, hz]; ring
    have hs (i : ι) (hi : i ∈ s) : c i = 0 := by
      obtain ⟨x, hx⟩ := hf i a (fun h ↦ ha (h ▸ hi))
      exact hx.right.mul_right_eq_zero_iff.mp (hd i hi x)
    have hca : c a = 0 := by
      have hsum : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero hs
      simpa [Finset.sum_insert ha, hsum] using hz 1
    exact (Finset.forall_mem_insert ..).2 ⟨hca, hs⟩

/-- Geometric sequences with distinct bases in an integral domain are linearly independent.
The bases may include zero. -/
theorem linearIndependent_geometric {R ι : Type*} [CommRing R] [IsDomain R] {a : ι → R}
    (ha : Function.Injective a) : LinearIndependent R (fun i (n : ℕ) ↦ a i ^ n) := by
  let reindex := LinearMap.funLeft R R (@Multiplicative.toAdd ℕ)
  have heq : reindex ∘ (fun i (n : ℕ) ↦ a i ^ n) =
      fun i (n : Multiplicative ℕ) ↦ powersHom R (a i) n := by
    funext i n
    simp only [reindex, Function.comp_apply, LinearMap.funLeft_apply, powersHom_apply]
  apply LinearIndependent.of_comp reindex
  rw [heq]
  exact (linearIndependent_monoidHom (Multiplicative ℕ) R).comp
    (fun i ↦ powersHom R (a i)) ((powersHom R).injective.comp ha)

/-- Distinct `R₀`-algebra homomorphisms `R →ₐ[R₀] K`, composed with a faithful algebra map
`K →+* L` into an integral domain `L`, are `L`-linearly independent as functions `R → L`. -/
theorem linearIndependent_algebraMap_comp_algHom {R₀ R K L : Type*}
    [CommSemiring R₀] [Semiring R] [CommSemiring K] [CommRing L] [IsDomain L]
    [Algebra R₀ R] [Algebra R₀ K] [Algebra K L] [FaithfulSMul K L] :
    LinearIndependent L (fun φ : R →ₐ[R₀] K ↦ (algebraMap K L ∘ φ : R → L)) := by
  let emb : (R →ₐ[R₀] K) → (R →* L) :=
    fun φ ↦ ((algebraMap K L).comp (φ : R →+* K)).toMonoidHom
  exact (linearIndependent_monoidHom R L).comp emb fun _ _ h ↦ AlgHom.ext fun r ↦
    FaithfulSMul.algebraMap_injective K L (DFunLike.congr_fun h r)

/-- **Dedekind's independence of characters, dual form.** For finitely many distinct monoid
homomorphisms `fᵢ : G →* L` into a field and nonzero scalars `cᵢ`, the vectors `(cᵢ fᵢ(g))ᵢ` for
`g ∈ G` span `L^ι`. -/
theorem span_range_mul_monoidHom_apply_eq_top {ι G L : Type*} [Finite ι] [MulOneClass G]
    [Field L] {f : ι → G →* L} (hf : Function.Injective f) {c : ι → L} (hc : ∀ i, c i ≠ 0) :
    Submodule.span L (Set.range fun (g : G) (i : ι) ↦ c i * f i g) = ⊤ :=
  span_flip_eq_top_iff_linearIndependent.2 <|
    ((linearIndependent_monoidHom G L).comp f hf).units_smul fun i ↦ Units.mk0 _ (hc i)

variable (G M : Type*) [MulOneClass G] [Finite G] [CommRing M] [IsDomain M]

/-- A finite monoid has only finitely many homomorphisms into a domain: they are linearly
independent in the finite free module `G → M`. -/
instance finite_monoidHom : Finite (G →* M) :=
  (linearIndependent_monoidHom G M).finite

/-- **Dedekind's bound.** A finite monoid `G` has at most `#G` homomorphisms into a domain `M`,
since they are linearly independent in the `M`-module `G → M` of rank `#G`. -/
theorem natCard_monoidHom_le : Nat.card (G →* M) ≤ Nat.card G := by
  have := Fintype.ofFinite G
  have h := (linearIndependent_monoidHom G M).cardinalMk_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
  rwa [← Nat.cast_le (α := Cardinal), Nat.cast_card]

/-- Any injective map from a finite monoid `G` into `G →* N`, where `N` admits an injective
monoid homomorphism into a domain `M`, is bijective (by Dedekind's bound
`#(G →* N) ≤ #(G →* M) ≤ #G`). -/
theorem bijective_of_injective_to_monoidHom {G N M : Type*} [MulOneClass G] [Finite G]
    [MulOneClass N] [CommRing M] [IsDomain M] {ι : N →* M} (hι : Function.Injective ι)
    {f : G → (G →* N)} (hf : Function.Injective f) :
    Function.Bijective f := by
  have hpost : Function.Injective (fun g : G →* N ↦ ι.comp g) :=
    fun g₁ g₂ h ↦ MonoidHom.ext fun x ↦ hι (DFunLike.congr_fun h x)
  have : Finite (G →* N) := .of_injective _ hpost
  exact hf.bijective_of_nat_card_le
    ((Nat.card_le_card_of_injective _ hpost).trans (natCard_monoidHom_le G M))

end TauCeti

/-- **A separating pairing determines the elements of a monoid algebra.** Let `A` be a domain that
is a faithful algebra over a commutative semiring `R`, let `P : G →* X →* A` be a pairing, and let
`r : G →* A` have no zero value. If `P` separates the elements of the supports of `a = ∑ a_g g` and
`b = ∑ b_g g` in `R[G]`, and `∑ a_g r(g) P(g, x) = ∑ b_g r(g) P(g, x)` for every `x` in `X`, then
`a = b`. -/
theorem MonoidAlgebra.eq_of_forall_lift_mul_flip_eq {R A G X : Type*} [CommSemiring R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Monoid G] [MulOneClass X] {P : G →* X →* A}
    {r : G →* A} (hr : ∀ g, r g ≠ 0) {a b : MonoidAlgebra R G}
    (hP : Set.InjOn P (a.coeff.support ∪ b.coeff.support))
    (h : ∀ x, MonoidAlgebra.lift R A G (r * P.flip x) a =
      MonoidAlgebra.lift R A G (r * P.flip x) b) : a = b := by
  classical
  have hli : LinearIndependent A fun g : ↥(a.coeff.support ∪ b.coeff.support) ↦ (P g : X → A) :=
    (linearIndependent_monoidHom X A).comp (fun g : ↥(a.coeff.support ∪ b.coeff.support) ↦ P g)
      fun g g' hg ↦ Subtype.ext (hP (by rw [← Finset.coe_union]; exact g.property)
        (by rw [← Finset.coe_union]; exact g'.property) hg)
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  by_cases hg : g ∈ a.coeff.support ∪ b.coeff.support
  · have h0 := Fintype.linearIndependent_iff.1 hli
      (fun g ↦ (algebraMap R A (a.coeff g) - algebraMap R A (b.coeff g)) * r g)
      (funext fun x ↦ ?_) ⟨g, hg⟩
    · exact FaithfulSMul.algebraMap_injective R A
        (sub_eq_zero.1 ((mul_eq_zero_iff_right (hr g)).1 h0))
    · have hx := h x
      rw [MonoidAlgebra.lift_apply', MonoidAlgebra.lift_apply',
        Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp), ← sub_eq_zero,
        ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at hx
      simpa [sub_mul, mul_assoc] using hx
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hg
    rw [hg.1, hg.2]

namespace MonoidHom

variable {G M : Type*} [MulOneClass G] [CommRing M] [IsDomain M]

/-- **A sum of two monoid homomorphisms into a domain determines the unordered pair of its
summands.** The four homomorphisms are linearly independent unless they coincide in pairs, so the
only relation `a + b = c + d` can express is a matching of `{a, b}` with `{c, d}`.

The hypothesis `(2 : M) ≠ 0` rules out the characteristic-two degeneracy `a + a = 0 = c + c`. -/
theorem eq_and_eq_or_eq_and_eq_of_add_eq_add {a b c d : G →* M} (h2 : (2 : M) ≠ 0)
    (h : ∀ g, a g + b g = c g + d g) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have key : (Finsupp.single a (1 : M) + Finsupp.single b 1 : (G →* M) →₀ M) =
      Finsupp.single c 1 + Finsupp.single d 1 := by
    refine linearIndependent_iffₛ.mp (linearIndependent_monoidHom G M) _ _ ?_
    simp only [map_add, Finsupp.linearCombination_single, one_smul]
    exact funext h
  rcases (Finsupp.single_add_single_eq_single_add_single (M := M) one_ne_zero one_ne_zero).mp key
    with ⟨hac, hbd⟩ | ⟨-, had, hbc⟩ | ⟨h0, -, -⟩
  · exact Or.inl ⟨hac, hbd⟩
  · exact Or.inr ⟨had, hbc⟩
  · exact absurd (one_add_one_eq_two (R := M) ▸ h0) h2

/-- **A sum of distinct monoid homomorphisms into a domain determines its summands.** Two finite
sets of homomorphisms with the same pointwise sum are equal, since the homomorphisms are linearly
independent. -/
theorem finset_eq_of_forall_sum_apply_eq {s t : Finset (G →* M)}
    (h : ∀ g, ∑ a ∈ s, a g = ∑ a ∈ t, a g) : s = t := by
  classical
  have key : (∑ a ∈ s, Finsupp.single a (1 : M)) = ∑ a ∈ t, Finsupp.single a 1 := by
    refine linearIndependent_iffₛ.mp (linearIndependent_monoidHom G M) _ _ ?_
    simp only [map_sum, Finsupp.linearCombination_single, one_smul]
    exact funext fun g ↦ by simpa only [Finset.sum_apply] using h g
  ext a
  have ha := DFunLike.congr_fun key a
  simp only [sum_apply, Finsupp.single_apply, Finset.sum_ite_eq] at ha
  split_ifs at ha with hs ht ht <;> simp_all

/-- **Dedekind's bound for a pairing.** Let `P : A →* (B →* Mˣ)` be a pairing of groups with values
in the units of a domain `M`, with `B` finite, such that every character `P a` is trivial on a
normal subgroup `K` of `B`. Then the left kernel of `P` has index at most `[B : K]`. -/
theorem index_ker_le_index {A B : Type*} [Group A] [Group B] [Finite B] (P : A →* B →* Mˣ)
    (K : Subgroup B) [K.Normal] (hK : ∀ a, ∀ b ∈ K, P a b = 1) : P.ker.index ≤ K.index := by
  have hinj : Function.Injective fun χ : B ⧸ K →* Mˣ ↦ (Units.coeHom M).comp χ :=
    fun χ χ' h ↦ MonoidHom.ext fun b ↦ Units.ext (DFunLike.congr_fun h b)
  have : Finite (B ⧸ K →* Mˣ) := .of_injective _ hinj
  -- Each character in the range of `P` descends to `B ⧸ K`, injectively.
  let F : P.range → (B ⧸ K →* Mˣ) := fun χ ↦ QuotientGroup.lift K χ.val fun b hb ↦ by
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 χ.property
    rw [MonoidHom.mem_ker, ← ha]
    exact hK a b hb
  have hF : Function.Injective F := fun χ χ' h ↦ Subtype.ext <| MonoidHom.ext fun b ↦ by
    simpa [F] using DFunLike.congr_fun h (b : B ⧸ K)
  rw [Subgroup.index_ker, K.index_eq_card]
  exact (Nat.card_le_card_of_injective F hF).trans <|
    (Nat.card_le_card_of_injective _ hinj).trans (TauCeti.natCard_monoidHom_le _ _)

end MonoidHom
