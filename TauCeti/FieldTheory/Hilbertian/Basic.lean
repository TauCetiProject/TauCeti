/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.FieldTheory.RatFunc.Specialization
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XPowSubCX

/-!
# Hilbert sets and Hilbertian fields

A field `K` is *Hilbertian* if every finite family of irreducible separable polynomials
`p(T, Y) ∈ K(T)[Y]` has a common parameter `t ∈ K` at which every coefficient is regular, the
degree in `Y` is preserved, and every specialization `p(t, Y) ∈ K[Y]` is irreducible. This is the
polynomial form, on the affine line, of the Hilbert property used to pass from regular Galois
extensions of `K(T)` to Galois extensions of `K` with the same group. Hilbert's irreducibility
theorem says that number fields are Hilbertian, and rational function fields `K(T)` are Hilbertian
over every field `K`; neither theorem is proved here.

This file defines the Hilbert set of a family of polynomials and the predicate `IsHilbertian`, and
proves the elementary consequences of the definition. A nonzero polynomial `g ∈ K[T]` can be
adjoined to any family through the linear polynomial `Y - 1/g`, whose Hilbert set is exactly the
set where `g` does not vanish. Hence over a Hilbertian field the Hilbert set of a family meets
the complement of the zeros of any nonzero `g` and of any finite set, so it is infinite, and a
Hilbertian field is infinite. For `n ≠ 1`, the Hilbert set of `Y ^ n - T` is contained in the set
of parameters that are not `n`-th powers (and equals it for prime `n`), so a separably closed field
is not Hilbertian.

## Main definitions

* `TauCeti.RationalSpecialization.hilbertSet s`: the parameters `t ∈ K` at which every member of
  `s ⊆ K(T)[Y]` has regular coefficients, keeps its degree and has irreducible specialization.
* `TauCeti.IsHilbertian K`: every finite family of irreducible separable polynomials in `K(T)[Y]`
  has nonempty Hilbert set.

## Main results

* `TauCeti.RationalSpecialization.mem_hilbertSet_singleton_iff`: `t` lies in the Hilbert set of
  `p` exactly when the specialization guard of `p` does not vanish at `t` and `p(t, Y)` is
  irreducible.
* `TauCeti.RationalSpecialization.hilbertSet_singleton_X_sub_C`: the Hilbert set of `Y - f` is
  the set where `f` is regular.
* `TauCeti.RationalSpecialization.mem_hilbertSet_singleton_X_pow_sub_C_X_iff_of_prime`: for a
  prime `q`, the Hilbert set of `Y ^ q - T` is the set of non-`q`-th powers.
* `TauCeti.IsHilbertian.exists_notMem_eval_ne_zero_mem_hilbertSet`: over a Hilbertian field,
  every admissible family has a common parameter outside a prescribed finite set at which a
  prescribed nonzero polynomial does not vanish.
* `TauCeti.isHilbertian_iff_forall_infinite_hilbertSet`: a field is Hilbertian exactly when every
  admissible family has an infinite Hilbert set; in particular a Hilbertian field is infinite
  (`TauCeti.IsHilbertian.infinite`).
* `TauCeti.IsHilbertian.of_finite_extension`: finite extensions of characteristic-zero
  Hilbertian fields are Hilbertian, using the specialization API in `RatFunc.Specialization`.
* `TauCeti.isHilbertian_iff_of_charZero`: in characteristic zero the separability condition is
  automatic.
* `TauCeti.IsHilbertian.infinite_setOf_forall_pow_ne` and
  `TauCeti.not_isHilbertian_of_isSepClosed`: a Hilbertian field has infinitely many non-`n`-th
  powers for every `n ≠ 1` invertible in it, and a separably closed field is not Hilbertian.

## References

* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.1, Définition 5.2.2.
* J.-P. Serre, *Topics in Galois Theory*, §3.1.
* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §§12.1 and 13.4.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

namespace RationalSpecialization

variable {K : Type*} [Field K]

/-- The **Hilbert set** of a family `s` of polynomials in `K(T)[Y]`: the parameters `t ∈ K` at
which every member of `s` has coefficients regular at `t`, keeps its degree in `Y` under
specialization, and has irreducible specialization `p(t, Y) ∈ K[Y]`. -/
def hilbertSet (s : Set (RatFunc K)[X]) : Set K :=
  {t | ∀ p ∈ s, (∀ n, (p.coeff n).denom.eval t ≠ 0) ∧
    (specialize t p).natDegree = p.natDegree ∧ Irreducible (specialize t p)}

@[simp]
theorem mem_hilbertSet {s : Set (RatFunc K)[X]} {t : K} :
    t ∈ hilbertSet s ↔ ∀ p ∈ s, (∀ n, (p.coeff n).denom.eval t ≠ 0) ∧
      (specialize t p).natDegree = p.natDegree ∧ Irreducible (specialize t p) :=
  Iff.rfl

@[simp]
theorem hilbertSet_empty : hilbertSet (∅ : Set (RatFunc K)[X]) = Set.univ := by
  ext; simp

/-- Enlarging the family shrinks its Hilbert set. -/
theorem hilbertSet_antitone : Antitone (hilbertSet (K := K)) :=
  fun _ _ hst _ ht p hp ↦ ht p (hst hp)

theorem hilbertSet_union (s s' : Set (RatFunc K)[X]) :
    hilbertSet (s ∪ s') = hilbertSet s ∩ hilbertSet s' := by
  ext t
  simp only [Set.mem_inter_iff, mem_hilbertSet, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩,
    fun h p hp ↦ hp.elim (h.1 p) (h.2 p)⟩

theorem hilbertSet_insert (p : (RatFunc K)[X]) (s : Set (RatFunc K)[X]) :
    hilbertSet (insert p s) = hilbertSet {p} ∩ hilbertSet s := by
  rw [Set.insert_eq, hilbertSet_union]

/-- **The polynomial Hilbert set and the specialization guard.** A parameter `t` lies in the
Hilbert set of `p` exactly when the guard `D(p) · num(lc(p))` does not vanish at `t` and the
specialization `p(t, Y)` is irreducible. -/
theorem mem_hilbertSet_singleton_iff {p : (RatFunc K)[X]} {t : K} :
    t ∈ hilbertSet {p} ↔ (specializationGuard p).eval t ≠ 0 ∧ Irreducible (specialize t p) := by
  simp only [mem_hilbertSet, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun ⟨hden, hdeg, hirr⟩ ↦ ⟨?_, hirr⟩, fun ⟨hg, hirr⟩ ↦
    ⟨eval_denom_coeff_ne_zero_of_eval_specializationGuard_ne_zero hg,
      natDegree_specialize_of_eval_specializationGuard_ne_zero hg, hirr⟩⟩
  -- The value of the leading coefficient of `p` is the leading coefficient of `p(t, Y)`, which
  -- is nonzero, so the numerator of `lc(p)` does not vanish at `t`.
  have hlc : RatFunc.eval (RingHom.id K) t p.leadingCoeff ≠ 0 := by
    rw [leadingCoeff, ← coeff_specialize, ← hdeg]
    exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  rw [RatFunc.eval_id_eq_div] at hlc
  rw [specializationGuard_def, eval_mul]
  exact mul_ne_zero (eval_denomProduct_ne_zero_iff.mpr hden) fun h ↦ hlc (by rw [h, zero_div])

/-- The Hilbert set of the linear polynomial `Y - f` is the set of parameters at which `f` is
regular. -/
theorem hilbertSet_singleton_X_sub_C (f : RatFunc K) :
    hilbertSet {X - C f} = {t | f.denom.eval t ≠ 0} := by
  ext t
  simp only [mem_hilbertSet, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq,
    natDegree_X_sub_C]
  -- The leading coefficient `1` has value `1`, so the specialization has degree one.
  have hdeg : (specialize t (X - C f)).natDegree = 1 := by
    rw [natDegree_specialize_of_eval_leadingCoeff_ne_zero (by simp), natDegree_X_sub_C]
  have hirr : Irreducible (specialize t (X - C f)) :=
    irreducible_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr hdeg)
  simp_rw [← mem_regularSubring_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun n ↦ ?_, hdeg, hirr⟩⟩
  · simpa using h.1 0
  · rw [coeff_sub]
    refine sub_mem ?_ ?_
    · rw [coeff_X]
      split_ifs <;> simp
    · rw [coeff_C]
      split_ifs
      exacts [h, zero_mem _]

/-- The Hilbert set of `Y - 1/h` for a nonzero polynomial `h ∈ K[T]` is the set of parameters at
which `h` does not vanish. Adjoining this polynomial to a family imposes the condition
`h(t) ≠ 0`. -/
theorem hilbertSet_singleton_X_sub_C_inv_algebraMap {h : K[X]} (hh : h ≠ 0) :
    hilbertSet {X - C (algebraMap K[X] (RatFunc K) h)⁻¹} = {t | h.eval t ≠ 0} := by
  ext t
  rw [hilbertSet_singleton_X_sub_C, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← mem_regularSubring_iff, inv_algebraMap_mem_regularSubring_iff hh]

/-- The Hilbert set of `Y ^ n - T` is the set of parameters `t` for which `Y ^ n - t` is
irreducible. -/
theorem mem_hilbertSet_singleton_X_pow_sub_C_X_iff {n : ℕ} {t : K} :
    t ∈ hilbertSet {X ^ n - C (RatFunc.X : RatFunc K)} ↔ Irreducible (X ^ n - C t) := by
  have hmap : (X ^ n - C (RatFunc.X : RatFunc K)) =
      (X ^ n - C X : K[X][X]).map (algebraMap K[X] (RatFunc K)) := by
    simp [RatFunc.algebraMap_X]
  -- The coefficients are polynomials in `T`, regular everywhere, and both degrees are `n`.
  simp only [mem_hilbertSet, Set.mem_singleton_iff, forall_eq, hmap, coeff_map,
    RatFunc.denom_algebraMap, eval_one, specialize_map_algebraMap]
  simp

/-- For a prime `q`, the Hilbert set of `Y ^ q - T` is the set of parameters that are not `q`-th
powers in `K`. -/
theorem mem_hilbertSet_singleton_X_pow_sub_C_X_iff_of_prime {q : ℕ} (hq : q.Prime) {t : K} :
    t ∈ hilbertSet {X ^ q - C (RatFunc.X : RatFunc K)} ↔ ∀ b : K, b ^ q ≠ t := by
  rw [mem_hilbertSet_singleton_X_pow_sub_C_X_iff, irreducible_X_pow_sub_C_iff_of_prime hq]

end RationalSpecialization

open RationalSpecialization

/-- A field `K` is **Hilbertian** if every finite family of irreducible separable polynomials in
`K(T)[Y]` has a common parameter `t ∈ K` at which every coefficient of every member is regular,
the degree in `Y` is preserved, and every specialization is irreducible in `K[Y]`. This is the
polynomial form, on the affine line, of the Hilbert property; positivity of the degrees is
automatic for irreducible polynomials. A finite set of excluded parameters and a nonzero guard
`g(t) ≠ 0` can be imposed as well (`IsHilbertian.exists_notMem_eval_ne_zero_mem_hilbertSet`). -/
def IsHilbertian (K : Type*) [Field K] : Prop :=
  ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p ∧ p.Separable) →
    (hilbertSet (s : Set (RatFunc K)[X])).Nonempty

variable {K : Type*} [Field K]

theorem isHilbertian_iff : IsHilbertian K ↔ ∀ s : Finset (RatFunc K)[X],
    (∀ p ∈ s, Irreducible p ∧ p.Separable) → (hilbertSet (s : Set (RatFunc K)[X])).Nonempty :=
  Iff.rfl

/-- In characteristic zero every irreducible polynomial over `K(T)` is separable, so `K` is
Hilbertian exactly when every finite family of irreducible polynomials has nonempty Hilbert
set. -/
theorem isHilbertian_iff_of_charZero [CharZero K] : IsHilbertian K ↔
    ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p) →
      (hilbertSet (s : Set (RatFunc K)[X])).Nonempty :=
  ⟨fun hK s hs ↦ hK s fun p hp ↦ ⟨hs p hp, (hs p hp).separable⟩,
    fun hK s hs ↦ hK s fun p hp ↦ (hs p hp).1⟩

open scoped _root_.RatFunc
attribute [local instance] Polynomial.algebra

section FiniteExtension

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Over `L`, a positive-degree polynomial `p` dividing `(g.map _).comp b` is irreducible
if the irreducible `K`-polynomial `g` has degree at least `[L : K] * p.natDegree`. -/
theorem irreducible_of_dvd_map_comp {p b : L[X]} {g : K[X]}
    (hp : 0 < p.natDegree) (hg : Irreducible g)
    (hdeg : Module.finrank K L * p.natDegree ≤ g.natDegree)
    (hdvd : p ∣ (g.map (algebraMap K L)).comp b) : Irreducible p := by
  rw [irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hp)
    (fun hu ↦ hp.ne' (natDegree_eq_zero_of_isUnit hu))]
  intro q hq hqdeg hqp
  obtain ⟨hqpos, hqle⟩ := Finset.mem_Ioc.mp hqdeg
  have : Nontrivial (AdjoinRoot q) :=
    (AdjoinRoot.nontrivial_iff_of_monic hq).mpr (natDegree_pos_iff_degree_pos.mp hqpos)
  let a := AdjoinRoot.root q
  have hz : aeval (aeval a b) g = 0 := by
    have hz' : aeval a ((g.map (algebraMap K L)).comp b) = 0 :=
      (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr (hqp.trans hdvd))
    simpa only [aeval_comp, aeval_map_algebraMap] using hz'
  have hmin := minpoly.eq_of_irreducible hg hz
  have : Module.Finite L (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have : Module.Finite K (AdjoinRoot q) := Module.Finite.trans L (AdjoinRoot q)
  have hqrank : Module.finrank L (AdjoinRoot q) = q.natDegree := finrank_quotient_span_eq_natDegree
  have hle := minpoly.natDegree_le (A := K) (x := aeval a b)
  rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)),
    ← Module.finrank_mul_finrank K L (AdjoinRoot q), hqrank] at hle
  have := Nat.le_of_mul_le_mul_left (hdeg.trans hle) (Module.finrank_pos (R := K) (M := L))
  omega

/-- For irreducible `p` over `L(T)`, a primitive element of `AdjoinRoot p / K(T)`
provides an irreducible polynomial `g` of degree `[L : K] * p.natDegree` and a
composition `(g.map _).comp b` divisible by `p`. -/
theorem exists_irreducible_dvd_map_comp [CharZero K]
    {p : (RatFunc L)[X]} (hp : Irreducible p) :
    ∃ (g : (RatFunc K)[X]) (b q : (RatFunc L)[X]), Irreducible g ∧
      g.natDegree = Module.finrank K L * p.natDegree ∧
      (g.map (algebraMap (RatFunc K) (RatFunc L))).comp b = p * q := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let E := AdjoinRoot p
  have : FiniteDimensional (RatFunc L) E := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have : FiniteDimensional (RatFunc K) (RatFunc L) :=
    Module.finite_of_finrank_pos (RatFunc.finrank_ratFunc_ratFunc K L ▸ Module.finrank_pos)
  have : FiniteDimensional (RatFunc K) E := FiniteDimensional.trans (RatFunc K) (RatFunc L) E
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (RatFunc K) E
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective a
  have haint : IsIntegral (RatFunc K) a := IsIntegral.of_finite _ _
  have hprank : Module.finrank (RatFunc L) E = p.natDegree := finrank_quotient_span_eq_natDegree
  have hgen : (minpoly (RatFunc K) a).natDegree = Module.finrank (RatFunc K) E := by
    rw [← IntermediateField.adjoin.finrank haint, ha, IntermediateField.finrank_top']
  have hdeg : (minpoly (RatFunc K) a).natDegree = Module.finrank K L * p.natDegree := by
    rw [hgen, ← Module.finrank_mul_finrank (RatFunc K) (RatFunc L) E,
      RatFunc.finrank_ratFunc_ratFunc, hprank]
  have hz : AdjoinRoot.mk p (((minpoly (RatFunc K) a).map
      (algebraMap (RatFunc K) (RatFunc L))).comp b) = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, aeval_map_algebraMap, AdjoinRoot.aeval_eq, hb]
    exact minpoly.aeval _ _
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hz
  exact ⟨_, b, q, minpoly.irreducible haint, hdeg, hq⟩

end FiniteExtension

namespace IsHilbertian

/-- **Finite avoidance and guards.** Over a Hilbertian field, every finite family of irreducible
separable polynomials in `K(T)[Y]` has a common parameter `t`, outside any prescribed finite set
`A`, at which a prescribed nonzero polynomial `g ∈ K[T]` does not vanish, every coefficient is
regular, every degree is preserved and every specialization is irreducible. -/
theorem exists_notMem_eval_ne_zero_mem_hilbertSet (hK : IsHilbertian K)
    {s : Finset (RatFunc K)[X]} (hs : ∀ p ∈ s, Irreducible p ∧ p.Separable) {g : K[X]}
    (hg : g ≠ 0) {A : Set K} (hA : A.Finite) :
    ∃ t ∉ A, g.eval t ≠ 0 ∧ t ∈ hilbertSet (s : Set (RatFunc K)[X]) := by
  classical
  -- The guard `h = g · ∏_{a ∈ A} (T - a)` vanishes on `A` and at the roots of `g`; adjoin the
  -- linear polynomial `Y - 1/h`, whose Hilbert set is the complement of the zeros of `h`.
  set h : K[X] := g * ∏ a ∈ hA.toFinset, (X - C a) with h_def
  have hh : h ≠ 0 :=
    mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun a _ ↦ X_sub_C_ne_zero a)
  set q : (RatFunc K)[X] := X - C (algebraMap K[X] (RatFunc K) h)⁻¹
  obtain ⟨t, ht⟩ := hK (insert q s) (by
    simpa [q, irreducible_X_sub_C, separable_X_sub_C] using hs)
  rw [Finset.coe_insert, hilbertSet_insert, hilbertSet_singleton_X_sub_C_inv_algebraMap hh] at ht
  obtain ⟨hht, hts⟩ := ht
  rw [Set.mem_ofPred_eq, h_def, eval_mul, eval_prod] at hht
  refine ⟨t, fun htA ↦ ?_, left_ne_zero_of_mul hht, hts⟩
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hht) t (hA.mem_toFinset.mpr htA)
    (by simp)

/-- Over a Hilbertian field the Hilbert set of every finite family of irreducible separable
polynomials in `K(T)[Y]` is infinite. -/
theorem infinite_hilbertSet (hK : IsHilbertian K) {s : Finset (RatFunc K)[X]}
    (hs : ∀ p ∈ s, Irreducible p ∧ p.Separable) :
    (hilbertSet (s : Set (RatFunc K)[X])).Infinite := fun hfin ↦ by
  obtain ⟨t, htA, -, ht⟩ := hK.exists_notMem_eval_ne_zero_mem_hilbertSet hs one_ne_zero hfin
  exact htA ht

/-- A Hilbertian field is infinite: the Hilbert set of the empty family is the whole field. -/
theorem infinite (hK : IsHilbertian K) : Infinite K :=
  Set.infinite_univ_iff.mp (by simpa using hK.infinite_hilbertSet (s := ∅) (by simp))

/-- A Hilbertian field has infinitely many elements that are not `n`-th powers, for every
`n ≠ 1` invertible in it: they contain the Hilbert set of `Y ^ n - T`. -/
theorem infinite_setOf_forall_pow_ne (hK : IsHilbertian K) {n : ℕ} (hn : n ≠ 1)
    (hnK : (n : K) ≠ 0) : {t : K | ∀ b : K, b ^ n ≠ t}.Infinite := by
  have := NeZero.mk (fun h : n = 0 ↦ hnK (by rw [h, Nat.cast_zero]))
  have hsep : (X ^ n - C (RatFunc.X : RatFunc K)).Separable := by
    refine separable_X_pow_sub_C _ ?_ RatFunc.X_ne_zero
    rwa [← map_natCast (algebraMap K (RatFunc K)), _root_.map_ne_zero]
  refine (hK.infinite_hilbertSet (s := {X ^ n - C RatFunc.X})
    (by simpa using ⟨irreducible_X_pow_sub_C_X K n, hsep⟩)).mono fun t ht ↦ ?_
  rw [Finset.coe_singleton, mem_hilbertSet_singleton_X_pow_sub_C_X_iff] at ht
  exact pow_ne_of_irreducible_X_pow_sub_C ht dvd_rfl hn

/-- A finite extension `L/K` of a characteristic-zero Hilbertian field is Hilbertian.
See Serre, *Topics in Galois Theory*, §3.2.1. -/
theorem of_finite_extension (hK : IsHilbertian K) [CharZero K]
    (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] : IsHilbertian L := by
  classical
  intro s hs
  have hex (p : s) := exists_irreducible_dvd_map_comp (K := K) (hs p p.property).1
  choose g b q hg hdeg he using hex
  let f := algebraMap K L
  let G (p : s) := (g p).map (algebraMap (RatFunc K) (RatFunc L))
  let B (r : (RatFunc L)[X]) : Set L :=
    {u | (∃ n, (r.coeff n).denom.eval u = 0) ∨ (specialize u r).natDegree ≠ r.natDegree}
  have hB (r : (RatFunc L)[X]) : (f ⁻¹' B r).Finite :=
    (finite_setOf_exists_eval_denom_coeff_eq_zero_or_natDegree_ne r).preimage f.injective.injOn
  let A : Set K := ⋃ p : s, f ⁻¹' B p ∪ f ⁻¹' B (G p) ∪ f ⁻¹' B (b p) ∪ f ⁻¹' B (q p)
  have hA : A.Finite := Set.finite_iUnion fun p ↦
    (((hB p).union (hB (G p))).union (hB (b p))).union (hB (q p))
  let S := s.attach.image g
  have hS (r : (RatFunc K)[X]) (hr : r ∈ S) : Irreducible r ∧ r.Separable := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨hg p, (hg p).separable⟩
  obtain ⟨t, htA, _, htS⟩ := hK.exists_notMem_eval_ne_zero_mem_hilbertSet hS one_ne_zero hA
  refine ⟨f t, mem_hilbertSet.mpr fun p hp ↦ ?_⟩
  let i : s := ⟨p, hp⟩
  have hi : g i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_attach s i, rfl⟩
  obtain ⟨_, htd, hti⟩ := mem_hilbertSet.mp htS _ hi
  have htB (r : (RatFunc L)[X]) (hr : f ⁻¹' B r ⊆ A) :
      (∀ n, (r.coeff n).denom.eval (f t) ≠ 0) ∧ (specialize (f t) r).natDegree = r.natDegree :=
    ⟨fun n hn ↦ htA (hr (Or.inl ⟨n, hn⟩)), not_not.mp fun hd ↦ htA (hr (Or.inr hd))⟩
  have htp := htB p fun _ h ↦ Set.mem_iUnion.mpr ⟨i, Or.inl (Or.inl (Or.inl h))⟩
  have htG := htB (G i) fun _ h ↦ Set.mem_iUnion.mpr ⟨i, Or.inl (Or.inl (Or.inr h))⟩
  have htb := htB (b i) fun _ h ↦ Set.mem_iUnion.mpr ⟨i, Or.inl (Or.inr h)⟩
  have htq := htB (q i) fun _ h ↦ Set.mem_iUnion.mpr ⟨i, Or.inr h⟩
  refine ⟨htp.1, htp.2, irreducible_of_dvd_map_comp (b := specialize (f t) (b i))
    (htp.2.symm ▸ (hs p hp).1.natDegree_pos)
    hti ((htd.trans (hdeg i)).trans (congrArg (_ * ·) htp.2.symm)).ge ?_⟩
  have hcomp : (G i).comp (b i) = p * q i := he i
  have hdiv : specialize (f t) p ∣
      (specialize (f t) (G i)).comp (specialize (f t) (b i)) := by
    refine ⟨specialize (f t) (q i), ?_⟩
    rw [← specialize_comp htG.1 htb.1, hcomp, specialize_mul htp.1 htq.1]
  simpa only [G, f, specialize_map_ratFunc] using hdiv

end IsHilbertian

/-- A field is Hilbertian exactly when the Hilbert set of every finite family of irreducible
separable polynomials in `K(T)[Y]` is infinite. -/
theorem isHilbertian_iff_forall_infinite_hilbertSet : IsHilbertian K ↔
    ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p ∧ p.Separable) →
      (hilbertSet (s : Set (RatFunc K)[X])).Infinite :=
  ⟨fun hK _ hs ↦ hK.infinite_hilbertSet hs, fun h s hs ↦ (h s hs).nonempty⟩

/-- A separably closed field is not Hilbertian; in particular algebraically closed fields such as
`ℂ` are not. Every element of a separably closed field is an `n`-th power for each `n` invertible in
it, so the Hilbert set of `Y ^ n - T` is empty for such `n ≠ 1`. -/
theorem not_isHilbertian_of_isSepClosed [IsSepClosed K] : ¬ IsHilbertian K := by
  intro hK
  -- One of `2` and `3` is invertible in `K`, since `3 - 2 = 1`.
  obtain ⟨n, hn, hnK⟩ : ∃ n : ℕ, n ≠ 1 ∧ (n : K) ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · refine ⟨3, by norm_num, fun h3 ↦ one_ne_zero (α := K) ?_⟩
      linear_combination (norm := (push_cast; ring_nf)) h3 - h2
    · exact ⟨2, by norm_num, by exact_mod_cast h2⟩
  have := NeZero.mk hnK
  obtain ⟨t, ht⟩ := (hK.infinite_setOf_forall_pow_ne hn hnK).nonempty
  obtain ⟨b, hb⟩ := IsSepClosed.exists_pow_nat_eq t n
  exact ht b hb

end TauCeti
