/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.FieldTheory.Perfect
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.DedekindDomain.SInteger.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Polynomial
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.Factor

/-!
# The hyperelliptic equation over `S`-integers

Let `K` be a number field, `S` a finite set of primes of `𝓞 K`, `b ∈ K` nonzero and `f ∈ K[X]` a
polynomial with at least three distinct roots of odd multiplicity in an algebraic closure of `K`.
This file proves Siegel's theorem that the hyperelliptic equation `b y² = f(x)` has only finitely
many solutions in `S`-integers `x, y`. Neither `b` nor the coefficients of `f` need be `S`-integral,
and it is enough that `x` is an `S`-integer: `y` ranges over all of `K` in the statements.

## Main results

* `TauCeti.NumberField.finite_setOf_forall_isSquare_sub`: for distinct `α₀, α₁, α₂ ∈ K`, only
  finitely many `S`-integers `x` make all three `x - αᵢ` squares in `K`;
* `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval_of_three_le_card_roots`: the hyperelliptic
  equation when three roots of odd multiplicity lie in `K`, for instance when `f` splits;
* `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval`: the hyperelliptic equation in general;
* `TauCeti.NumberField.finite_setOf_mul_sq_eq_eval_of_squarefree`: the case of a squarefree `f`
  of degree at least three;
* `TauCeti.NumberField.finite_setOf_sq_eq_cube_add`: **Mordell's equation** `y² = x³ + k` with
  `k ≠ 0`.

## Proof

If `x - αᵢ = δᵢ²` for `i = 0, 1, 2`, then `(δᵢ - δⱼ)(δᵢ + δⱼ) = αⱼ - αᵢ`, so after enlarging `S` the
differences `δᵢ - δⱼ` are `S`-units, and Siegel's identity
`(δ₀ - δ₁) / (δ₀ - δ₂) + (δ₁ - δ₂) / (δ₀ - δ₂) = 1` is a unit equation in two variables. It has
finitely many solutions, and `t = (δ₀ - δ₁) / (δ₀ - δ₂)` determines `x`.

At a solution of `b y² = f(x)` and for a root `α ≠ x` of `f` of odd multiplicity, the class
of `x - α` modulo squares lies in a finite Selmer group. Hence each `x - α` is a square after
adjoining the square roots of finitely many elements, and the previous paragraph applies over this
extension.

Three roots are needed: `y² = 2 x² + 1` is a Pell equation with infinitely many integer solutions.
So is odd multiplicity: `y² = x² (x - 1)` has the solutions `(t² + 1, t (t² + 1))`.

## References

* C. L. Siegel (under the pseudonym X), *The integer solutions of the equation
  `y² = axⁿ + bxⁿ⁻¹ + ⋯ + k`*, J. London Math. Soc. 1 (1926), 66–68.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4,
  Cambridge University Press (2006), Theorem 5.3.5.
-/

public section

open IsDedekindDomain Polynomial _root_.NumberField

namespace TauCeti.NumberField

section Field

variable {K : Type*} [Field K]

/-- If `x - αᵢ = δᵢ²` for three distinct `αᵢ`, then `x` is a rational function of
`t = (δ₀ - δ₁) / (δ₀ - δ₂)`: the expression `Q` below is `(δ₀ - δ₂)²`, and
`2 δ₀ = (δ₀ - δ₂) + (α₂ - α₀) / (δ₀ - δ₂)`. -/
private theorem eq_of_sub_eq_sq [NeZero (2 : K)] {α₀ α₁ α₂ x δ₀ δ₁ δ₂ : K} (h₀ : x - α₀ = δ₀ ^ 2)
    (h₁ : x - α₁ = δ₁ ^ 2) (h₂ : x - α₂ = δ₂ ^ 2) (h₀₁ : δ₀ - δ₁ ≠ 0) (h₀₂ : δ₀ - δ₂ ≠ 0)
    (h₁₂ : δ₁ - δ₂ ≠ 0) {t Q : K} (ht : t = (δ₀ - δ₁) / (δ₀ - δ₂))
    (hQ : Q = ((α₂ - α₀) * t - (α₁ - α₀)) / (t * (t - 1))) :
    x = α₀ + (Q + 2 * (α₂ - α₀) + (α₂ - α₀) ^ 2 / Q) / 2 ^ 2 := by
  have hA : α₁ - α₀ = (δ₀ - δ₁) * (δ₀ + δ₁) := by linear_combination h₀ - h₁
  have hB : α₂ - α₀ = (δ₀ - δ₂) * (δ₀ + δ₂) := by linear_combination h₀ - h₂
  have ht1 : t - 1 = -(δ₁ - δ₂) / (δ₀ - δ₂) := by rw [ht]; field_simp; ring
  have hQ' : Q = (δ₀ - δ₂) ^ 2 := by
    rw [hQ, ht1, hA, hB, ht]
    field_simp
    ring
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [hQ', hB]
  field_simp
  linear_combination 2 ^ 2 * h₀

end Field

variable {K : Type*} [Field K] [NumberField K]

/-- **Three simultaneous squares** (Siegel). For distinct elements `α 0`, `α 1`, `α 2` of a number
field, there are only finitely many `S`-integers `x` for which each `x - α i` is a square. -/
theorem finite_setOf_forall_isSquare_sub (S : Finset (HeightOneSpectrum (𝓞 K))) {α : Fin 3 → K}
    (hα : Function.Injective α) :
    {x : K | x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      ∀ i, IsSquare (x - α i)}.Finite := by
  classical
  -- Enlarge `S` so that the `α i` are integral and their differences are units.
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := 𝓞 K)
    (Finset.univ.image α ∪ Finset.univ.image fun p : Fin 3 × Fin 3 ↦ (α p.1 - α p.2)⁻¹)
  set T : Set (HeightOneSpectrum (𝓞 K)) := ↑(S ∪ S₀)
  have hST : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ T := by simp [T]
  have hT := hS₀ T (by simp [T])
  have hαT (i : Fin 3) : α i ∈ T.integer K := hT (by simp)
  have hdiff {i j : Fin 3} (hij : i ≠ j) :
      Units.mk0 (α i - α j) (sub_ne_zero.mpr (hα.ne hij)) ∈ T.unit K := by
    refine Set.mem_unit_of_mul_mem_unit T (y := (Units.mk0 _ (sub_ne_zero.mpr (hα.ne hij)))⁻¹)
      (sub_mem (hαT i) (hαT j)) (hT ?_) (by rw [mul_inv_cancel]; exact one_mem _)
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Finset.coe_union, Finset.coe_image]
    exact .inr ⟨(i, j), by simp, rfl⟩
  -- The unit equation satisfied by the differences of the square roots.
  let Q (t : K) : K := ((α 2 - α 0) * t - (α 1 - α 0)) / (t * (t - 1))
  refine ((finite_setOf_unit_add_unit_eq_one (S ∪ S₀) (1 : Kˣ) 1).image fun p ↦
    α 0 + (Q p.1 + 2 * (α 2 - α 0) + (α 2 - α 0) ^ 2 / Q p.1) / 2 ^ 2).subset ?_
  rintro x ⟨hx, hsq⟩
  choose δ hδ using fun i ↦ (isSquare_iff_exists_sq _).mp (hsq i)
  have hδT (i : Fin 3) : δ i ∈ T.integer K := (Set.mem_integer_iff K T).2 fun v hv ↦ by
    have h : δ i ^ 2 ∈ T.integer K := hδ i ▸ sub_mem (Set.integer_mono K hST hx) (hαT i)
    have h2 := (Set.mem_integer_iff K T).1 h v hv
    rw [map_pow] at h2
    exact (pow_le_one_iff two_ne_zero).mp h2
  have hmul (i j : Fin 3) : (δ i - δ j) * (δ i + δ j) = α j - α i := by
    linear_combination hδ j - hδ i
  have hne {i j : Fin 3} (hij : i ≠ j) : (δ i - δ j) * (δ i + δ j) ≠ 0 := by
    rw [hmul]
    exact sub_ne_zero.mpr (hα.ne hij.symm)
  have hunit {i j : Fin 3} (hij : i ≠ j) :
      Units.mk0 (δ i - δ j) (left_ne_zero_of_mul (hne hij)) ∈ T.unit K := by
    refine Set.mem_unit_of_mul_mem_unit T (y := Units.mk0 _ (right_ne_zero_of_mul (hne hij)))
      (sub_mem (hδT i) (hδT j)) (add_mem (hδT i) (hδT j)) ?_
    convert hdiff hij.symm using 1
    ext
    exact hmul i j
  have h₀₁ : δ 0 - δ 1 ≠ 0 := left_ne_zero_of_mul (hne (by decide))
  have h₀₂ : δ 0 - δ 2 ≠ 0 := left_ne_zero_of_mul (hne (by decide))
  have h₁₂ : δ 1 - δ 2 ≠ 0 := left_ne_zero_of_mul (hne (by decide))
  refine ⟨(Units.mk0 _ h₀₁ / Units.mk0 _ h₀₂, Units.mk0 _ h₁₂ / Units.mk0 _ h₀₂),
    ⟨div_mem (hunit (by decide)) (hunit (by decide)),
      div_mem (hunit (by decide)) (hunit (by decide)), ?_⟩, ?_⟩
  · simp only [Units.val_one, one_mul, Units.val_div_eq_div_val, Units.val_mk0]
    field_simp
    ring
  · exact (eq_of_sub_eq_sq (hδ 0) (hδ 1) (hδ 2) h₀₁ h₀₂ h₁₂ (by simp) rfl).symm

/-- For distinct elements `α 0`, `α 1`, `α 2` of a number field and a finite set `E`, there are only
finitely many `S`-integers `x` for which each `x - α i` is a square times an element of `E`: adjoin
the square roots of the elements of `E`. -/
private theorem finite_setOf_forall_exists_sub_eq_mul_sq (S : Finset (HeightOneSpectrum (𝓞 K)))
    {α : Fin 3 → K} (hα : Function.Injective α) (E : Finset K) :
    {x : K | x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      ∀ i, ∃ e ∈ E, ∃ z, x - α i = e * z ^ 2}.Finite := by
  let g : K[X] := ∏ e ∈ E, (X ^ 2 - C e)
  let L := g.SplittingField
  let φ := algebraMap K L
  have hsq (e : K) (he : e ∈ E) : IsSquare (φ e) := by
    have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ X_pow_sub_C_ne_zero two_pos e
    have hs : ((X ^ 2 - C e).map φ).Splits := (SplittingField.splits g).of_dvd
      (Polynomial.map_ne_zero hg) (Polynomial.map_dvd φ (Finset.dvd_prod_of_mem _ he))
    obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map, degree_X_pow_sub_C two_pos]
      exact two_ne_zero)
    have hz' : z ^ 2 = φ e := by simpa [sub_eq_zero] using hz
    exact (isSquare_iff_exists_sq _).mpr ⟨z, hz'.symm⟩
  have hT := HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet
  have h := finite_setOf_forall_isSquare_sub hT.toFinset (φ.injective.comp hα)
  rw [hT.coe_toFinset] at h
  refine (h.preimage φ.injective.injOn).subset fun x ⟨hx, hxE⟩ ↦ ⟨?_, fun i ↦ ?_⟩
  · exact (algebraMap_mem_integer_primesAbove_iff (B := 𝓞 L) L _).mpr hx
  · obtain ⟨e, he, z, hz⟩ := hxE i
    rw [Function.comp_apply, ← map_sub, hz, map_mul, map_pow]
    exact (hsq e he).mul (IsSquare.sq _)

/-- At the solutions of `b y² = f(x)` with `x` an `S`-integer, the values `x - a` for a root `a` of
`f` of odd multiplicity are squares times elements of a finite set. -/
private theorem exists_finset_forall_exists_sub_eq_mul_sq (S : Finset (HeightOneSpectrum (𝓞 K)))
    {f : K[X]} {a : K} (ha : Odd (f.rootMultiplicity a)) (b : K) :
    ∃ E : Finset K, ∀ x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K, ∀ y : K,
      b * y ^ 2 = f.eval x → ∃ e ∈ E, ∃ z, x - a = e * z ^ 2 := by
  classical
  obtain ⟨T, hT⟩ :=
    exists_finset_forall_mk_mem_selmerGroup S (Nat.coprime_two_right.mpr ha) b
  have hfin : (selmerGroup (R := 𝓞 K) (K := K) (S := (T : Set (HeightOneSpectrum (𝓞 K))))
      (n := 2) : Set (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range)).Finite :=
    finite_selmerGroup_of_numberField K _ 2 T.finite_toSet
  refine ⟨insert 1 (hfin.toFinset.image fun c ↦ (c.out : K)), fun x hx y hxy ↦ ?_⟩
  by_cases hxa : x - a = 0
  · exact ⟨1, Finset.mem_insert_self _ _, 0, by simp [hxa]⟩
  have hc := hT x hx y hxy (Units.mk0 _ hxa) rfl
  obtain ⟨⟨_, z, rfl⟩, hz⟩ :=
    QuotientGroup.mk_out_eq_mul (powMonoidHom 2 : Kˣ →* Kˣ).range (Units.mk0 _ hxa)
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hc)),
    ((z⁻¹ : Kˣ) : K), ?_⟩
  rw [hz]
  simp

/-- **The hyperelliptic equation with three roots in `K`** (Siegel 1926). If `f ∈ K[X]` has at
least three distinct roots of odd multiplicity in the number field `K`, for instance if `f` splits
and has three such roots, and `b ≠ 0`, then `b y² = f(x)` has only finitely many solutions with `x`
an `S`-integer and `y ∈ K`. -/
theorem finite_setOf_mul_sq_eq_eval_of_three_le_card_roots [DecidableEq K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {f : K[X]}
    (hf : 3 ≤ (f.roots.toFinset.filter fun r ↦ Odd (f.rootMultiplicity r)).card) {b : K}
    (hb : b ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      b * p.2 ^ 2 = f.eval p.1}.Finite := by
  obtain ⟨α, hα⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3) (by simpa using hf)
  have hodd (i : Fin 3) : Odd (f.rootMultiplicity (α i)) :=
    (Finset.mem_filter.mp (hα ⟨i, rfl⟩)).2
  choose E hE using fun i ↦ exists_finset_forall_exists_sub_eq_mul_sq S (hodd i) b
  have hX := finite_setOf_forall_exists_sub_eq_mul_sq S α.injective (Finset.univ.biUnion E)
  -- Each `x` belongs to finitely many `y`.
  refine (hX.biUnion fun x _ ↦ (((X ^ 2 - C (f.eval x / b)).roots.toFinset.finite_toSet).image
    (Prod.mk x))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hxy⟩
  refine Set.mem_iUnion₂.mpr ⟨x, ⟨hx, fun i ↦ ?_⟩, y, ?_, rfl⟩
  · obtain ⟨e, he, z, hz⟩ := hE i x hx y hxy
    exact ⟨e, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩, z, hz⟩
  · have hy : y ^ 2 - f.eval x / b = 0 := by
      rw [← hxy, mul_div_cancel_left₀ _ hb, sub_self]
    simpa [X_pow_sub_C_ne_zero two_pos] using hy

/-- **The hyperelliptic equation over `S`-integers** (Siegel 1926; Bombieri–Gubler, Theorem 5.3.5).
Let `f ∈ K[X]` have at least three distinct roots of odd multiplicity in an algebraic closure of
the number field `K`, and let `b ≠ 0`. Then `b y² = f(x)` has only finitely many solutions with `x`
an `S`-integer and `y ∈ K`; in particular, only finitely many in `S`-integers `x`, `y`. -/
theorem finite_setOf_mul_sq_eq_eval [DecidableEq (AlgebraicClosure K)]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {f : K[X]}
    (hf : 3 ≤ ((f.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.filter fun r ↦
      Odd ((f.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity r)).card)
    {b : K} (hb : b ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      b * p.2 ^ 2 = f.eval p.1}.Finite := by
  classical
  set F := f.map (algebraMap K (AlgebraicClosure K))
  set A := F.roots.toFinset.filter fun r ↦ Odd (F.rootMultiplicity r)
  -- The number field generated by the roots of odd multiplicity.
  let L := IntermediateField.adjoin K (A : Set (AlgebraicClosure K))
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    Algebra.IsIntegral.isIntegral x
  have : NumberField L := NumberField.of_module_finite K L
  let φ := algebraMap K L
  have hF : F = (f.map φ).map (algebraMap L (AlgebraicClosure K)) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hL : 3 ≤ ((f.map φ).roots.toFinset.filter fun r ↦
      Odd ((f.map φ).rootMultiplicity r)).card := by
    refine hf.trans
      (Finset.card_le_card_of_surjOn (algebraMap L (AlgebraicClosure K)) fun r hr ↦ ?_)
    have hrL : r ∈ L := IntermediateField.subset_adjoin K _ hr
    have hodd : Odd ((f.map φ).rootMultiplicity ⟨r, hrL⟩) := by
      rw [eq_rootMultiplicity_map (algebraMap L (AlgebraicClosure K)).injective, ← hF]
      exact (Finset.mem_filter.mp hr).2
    refine ⟨⟨r, hrL⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Multiset.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨mem_roots'.mpr (rootMultiplicity_pos'.mp hodd.pos), hodd⟩
  have hT := HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet
  have h := finite_setOf_mul_sq_eq_eval_of_three_le_card_roots hT.toFinset hL
    ((map_ne_zero φ).mpr hb)
  rw [hT.coe_toFinset] at h
  refine (h.preimage (φ.injective.prodMap φ.injective).injOn).subset fun p ⟨hx, hxy⟩ ↦ ⟨?_, ?_⟩
  · exact (algebraMap_mem_integer_primesAbove_iff (B := 𝓞 L) L _).mpr hx
  · simp [← hxy, eval_map_apply]

/-- **The hyperelliptic equation for a squarefree polynomial** (Siegel 1926; Bombieri–Gubler,
Theorem 5.3.5). If `f ∈ K[X]` is squarefree of degree at least three over the number field `K` and
`b ≠ 0`, then `b y² = f(x)` has only finitely many solutions with `x` an `S`-integer and
`y ∈ K`. -/
theorem finite_setOf_mul_sq_eq_eval_of_squarefree (S : Finset (HeightOneSpectrum (𝓞 K)))
    {f : K[X]} (hf : Squarefree f) (hdeg : 3 ≤ f.natDegree) {b : K} (hb : b ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      b * p.2 ^ 2 = f.eval p.1}.Finite := by
  classical
  refine finite_setOf_mul_sq_eq_eval S ?_ hb
  set F := f.map (algebraMap K (AlgebraicClosure K))
  have hsep : F.Separable := (PerfectField.separable_iff_squarefree.mpr hf).map
  have hnodup : F.roots.Nodup := nodup_roots hsep
  -- Every root is simple.
  rw [Finset.filter_true_of_mem fun r hr ↦ ?_, Multiset.toFinset_card_of_nodup hnodup,
    ← (IsAlgClosed.splits F).natDegree_eq_card_roots, natDegree_map]
  · exact hdeg
  · rw [← count_roots, Multiset.count_eq_one_of_mem hnodup (Multiset.mem_toFinset.mp hr)]
    exact odd_one

/-- **Mordell's equation** `y² = x³ + k` with `k ≠ 0` has only finitely many solutions over
a number field with `x` an `S`-integer. -/
theorem finite_setOf_sq_eq_cube_add (S : Finset (HeightOneSpectrum (𝓞 K))) {k : K} (hk : k ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      p.2 ^ 2 = p.1 ^ 3 + k}.Finite := by
  have hsq : Squarefree (X ^ 3 + C k : K[X]) := by
    simpa using (separable_X_pow_sub_C (-k) (n := 3) (by norm_num) (neg_ne_zero.mpr hk)).squarefree
  simpa using finite_setOf_mul_sq_eq_eval_of_squarefree S hsq
    (natDegree_X_pow_add_C (n := 3) (r := k)).ge one_ne_zero

end TauCeti.NumberField
