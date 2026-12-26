/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.MvPolynomial.SignSets
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.RingTheory.MvPolynomial.Bezout.Points
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.Topology.Algebra.MvPolynomial.SignSets

/-!
# Lines against the zero set of a polynomial

A line that is not contained in the zero set of a polynomial `f` meets it in at most `deg f`
points, and it meets at most `1 + ∑ j, deg (f j)` sign classes of a finite family of real
polynomials `f j`. In the plane, the zero set of a nonzero polynomial `f` contains at most `deg f`
lines. In the polynomial partitioning method these three counts control the incidences of points
with lines: the sign classes that a line meets, the points of the line on the partitioning zero
set, and the lines inside that set.

## Main results

* `MvPolynomial.encard_line_inter_zeroSet_le`: a line not contained in the zero set of `f` meets it
  in at most `deg f` points, over any field and in any number of variables.
* `MvPolynomial.encard_setOf_line_inter_signClass_nonempty_le`: a line meets at most
  `∑ j, deg (f j) + 1` sign classes of a finite family `f` of real polynomials.
* `MvPolynomial.card_lines_le_totalDegree`: over an infinite field, at most `deg f` lines of the
  plane lie in the zero set of `f ≠ 0`.

## Implementation notes

A line is an affine subspace `ℓ` whose direction has dimension `1`, of any affine space `P`, and a
polynomial is evaluated at a point of `P` through an affine map `φ : P →ᵃ[K] (σ → K)`, the
coordinates of the point. So the statements apply to lines of `σ → K`, with `φ` the identity, and to
lines of `EuclideanSpace ℝ σ`, with `φ` the map to the coordinate function.

## References

* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  499–517, Lemma 2.1 and Lemma 2.2, for polynomials in two variables.
-/

public section

open Module Set
open scoped Finset

namespace MvPolynomial

section Field

variable {K V P σ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- The values of a polynomial `f` along the line `t ↦ t • v +ᵥ p` are those of a polynomial in
`t` of degree at most `deg f`. -/
private theorem exists_polynomial_eval_eq_eval_line (φ : P →ᵃ[K] (σ → K)) (p : P) (v : V)
    (f : MvPolynomial σ K) :
    ∃ g : Polynomial K, g.natDegree ≤ f.totalDegree ∧
      ∀ t : K, g.eval t = eval (φ (t • v +ᵥ p)) f := by
  refine ⟨aeval (fun i => Polynomial.C (φ p i) + Polynomial.C (φ.linear v i) * Polynomial.X) f, ?_,
    fun t => ?_⟩
  · simpa [aeval_def, Polynomial.algebraMap_eq] using
      f.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id K) (φ p) (φ.linear v)
  · rw [eval_aeval_C_add_C_mul_X, AffineMap.map_vadd, map_smul, vadd_eq_add, add_comm]

/-- A line that is not contained in the zero set of a polynomial `f` meets it in at most `deg f`
points. The line is a line `ℓ` of an affine space with coordinates `φ`. -/
theorem encard_line_inter_zeroSet_le (φ : P →ᵃ[K] (σ → K)) {ℓ : AffineSubspace K P}
    (hℓ : finrank K ℓ.direction = 1) {f : MvPolynomial σ K}
    (hf : ¬ (ℓ : Set P) ⊆ φ ⁻¹' zeroSet f) :
    ((ℓ : Set P) ∩ φ ⁻¹' zeroSet f).encard ≤ f.totalDegree := by
  classical
  obtain ⟨p, v, -, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  obtain ⟨g, hgdeg, hg⟩ := exists_polynomial_eval_eq_eval_line φ p v f
  have hg0 : g ≠ 0 := by
    rintro rfl
    refine hf fun q hq => ?_
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact mem_zeroSet.2 ((hg t).symm.trans Polynomial.eval_zero)
  have hsub : ((AffineSubspace.mk' p (K ∙ v) : Set P) ∩ φ ⁻¹' zeroSet f) ⊆
      (fun t : K => t • v +ᵥ p) '' (g.roots.toFinset : Set K) := by
    rintro q ⟨hq, hqf⟩
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact ⟨t, by simpa [hg0, hg] using hqf, rfl⟩
  calc _ ≤ (g.roots.toFinset : Set K).encard := (encard_le_encard hsub).trans (encard_image_le _ _)
    _ ≤ f.totalDegree := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' g).trans hgdeg)

/-- The equation `a * (x₀ - b) - a' * (x₁ - b') = 0` of a line of the plane, with `a` and `a'` not
both zero, has total degree `1`. -/
private theorem totalDegree_C_mul_X_sub_C_sub_eq_one {a a' : K} (b b' : K)
    (h : a ≠ 0 ∨ a' ≠ 0) :
    (C a * (X 0 - C b) - C a' * (X 1 - C b') : MvPolynomial (Fin 2) K).totalDegree = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  · have hle (a b : K) (i : Fin 2) : (C a * (X i - C b)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by
        simpa using (totalDegree_sub_C_le (X i : MvPolynomial (Fin 2) K) b).trans
          (TauCeti.totalDegree_X_le i))
    exact (totalDegree_sub _ _).trans (max_le (hle _ _ _) (hle _ _ _))
  · -- A constant polynomial takes the same value at `(b, b')`, `(b + 1, b')` and `(b, b' + 1)`.
    obtain ⟨k, hk⟩ : ∃ k : K,
        (C a * (X 0 - C b) - C a' * (X 1 - C b') : MvPolynomial (Fin 2) K) = C k :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 h0⟩
    have h₀ : 0 = k := by simpa using congrArg (eval ![b, b']) hk
    have h₁ : a = k := by simpa using congrArg (eval ![b + 1, b']) hk
    have h₂ : -a' = k := by simpa using congrArg (eval ![b, b' + 1]) hk
    exact h.elim (fun h => h (h₁.trans h₀.symm)) fun h => h (neg_eq_zero.1 (h₂.trans h₀.symm))

/-- Every line of the plane `K²` is the zero set of an irreducible polynomial of degree `1`. -/
theorem _root_.AffineSubspace.exists_irreducible_zeroSet_eq
    (ℓ : AffineSubspace K (Fin 2 → K)) (hℓ : finrank K ℓ.direction = 1) :
    ∃ L : MvPolynomial (Fin 2) K, Irreducible L ∧ L.totalDegree = 1 ∧ zeroSet L = ℓ := by
  obtain ⟨p, v, hv, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  let L : MvPolynomial (Fin 2) K := C (v 1) * (X 0 - C (p 0)) - C (v 0) * (X 1 - C (p 1))
  have hL (x : Fin 2 → K) : eval x L = v 1 * (x 0 - p 0) - v 0 * (x 1 - p 1) := by simp [L]
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    contrapose! hv
    exact _root_.funext (Fin.forall_fin_two.2 hv)
  have hdeg : L.totalDegree = 1 := totalDegree_C_mul_X_sub_C_sub_eq_one _ _ hv'.symm
  refine ⟨L, irreducible_of_totalDegree_eq_one hdeg fun x hx => ?_, hdeg, ?_⟩
  · refine isUnit_iff_ne_zero.2 ?_
    rintro rfl
    have : L = 0 := MvPolynomial.ext _ _ fun m => by simpa using hx m
    simp [this] at hdeg
  · ext x
    rw [mem_zeroSet, hL, SetLike.mem_coe, AffineSubspace.mem_mk'_span_singleton_iff]
    constructor
    · intro hx
      rcases hv' with h | h
      · have h0 : (x 0 - p 0) / v 0 * v 0 + p 0 = x 0 := by rw [div_mul_cancel₀ _ h]; ring
        have h1 : (x 0 - p 0) / v 0 * v 1 + p 1 = x 1 := by field_simp; linear_combination hx
        exact ⟨(x 0 - p 0) / v 0, _root_.funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)⟩
      · have h0 : (x 1 - p 1) / v 1 * v 0 + p 0 = x 0 := by field_simp; linear_combination -hx
        have h1 : (x 1 - p 1) / v 1 * v 1 + p 1 = x 1 := by rw [div_mul_cancel₀ _ h]; ring
        exact ⟨(x 1 - p 1) / v 1, _root_.funext (Fin.forall_fin_two.2 ⟨h0, h1⟩)⟩
    · rintro ⟨t, rfl⟩
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- Over an infinite field, at most `deg f` lines of the plane lie in the zero set of a nonzero
polynomial `f`. The plane is an affine space with coordinates `φ`. -/
theorem card_lines_le_totalDegree [Infinite K] (φ : P ≃ᵃ[K] (Fin 2 → K))
    {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) {S : Finset (AffineSubspace K P)}
    (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1)
    (hSf : ∀ ℓ ∈ S, (ℓ : Set P) ⊆ φ ⁻¹' zeroSet f) : #S ≤ f.totalDegree := by
  have h (ℓ : AffineSubspace K P) (hℓ : ℓ ∈ S) : ∃ L : MvPolynomial (Fin 2) K,
      Irreducible L ∧ L.totalDegree = 1 ∧ zeroSet L = φ '' ℓ := by
    have hfin : finrank K (ℓ.map (φ : P →ᵃ[K] (Fin 2 → K))).direction = 1 := by
      rw [AffineSubspace.map_direction]
      exact (LinearEquiv.finrank_map_eq φ.linear _).trans (hS ℓ hℓ)
    simpa using AffineSubspace.exists_irreducible_zeroSet_eq _ hfin
  choose! L hLirr hLdeg hL using h
  have hinf (ℓ) (hℓ : ℓ ∈ S) : (zeroSet (L ℓ)).Infinite := by
    rw [hL ℓ hℓ, infinite_image_iff φ.injective.injOn]
    obtain ⟨p, v, hv, h⟩ := AffineSubspace.exists_eq_mk'_span_singleton (hS ℓ hℓ)
    refine (infinite_range_of_injective (TauCeti.smul_vadd_left_injective (k := K) hv p)).mono ?_
    rintro _ ⟨t, rfl⟩
    rw [h]
    exact AffineSubspace.mem_mk'_span_singleton_iff.2 ⟨t, rfl⟩
  have key := sum_totalDegree_le_of_zeroSet_subset hf hLirr hinf (fun ℓ hℓ ℓ' hℓ' h => by
    refine SetLike.coe_injective (φ.injective.image_injective ?_)
    simpa only [hL ℓ hℓ, hL ℓ' hℓ'] using h) fun ℓ hℓ => by
      rw [hL ℓ hℓ]
      exact image_subset_iff.2 (hSf ℓ hℓ)
  rwa [Finset.sum_congr rfl hLdeg, Finset.sum_const, smul_eq_mul, mul_one] at key

end Field

section Real

variable {V P σ ι : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] [Fintype ι]

/-- A line meets at most `∑ j, deg (f j) + 1` sign classes of a finite family `f` of real
polynomials. The line is a line `ℓ` of a real affine space with coordinates `φ`. A line that is
contained in the zero set of a member of the family meets no sign class. -/
theorem encard_setOf_line_inter_signClass_nonempty_le (φ : P →ᵃ[ℝ] (σ → ℝ))
    {ℓ : AffineSubspace ℝ P} (hℓ : finrank ℝ ℓ.direction = 1) (f : ι → MvPolynomial σ ℝ) :
    {ε | ((ℓ : Set P) ∩ φ ⁻¹' signClass f ε).Nonempty}.encard ≤
      (∑ j, (f j).totalDegree + 1 : ℕ) := by
  classical
  obtain ⟨p, v, -, rfl⟩ := AffineSubspace.exists_eq_mk'_span_singleton hℓ
  choose g hgdeg hg using fun j => exists_polynomial_eval_eq_eval_line φ p v (f j)
  by_cases h0 : ∀ j, g j ≠ 0
  · -- The parameters at which some `f j` vanishes are the roots of the polynomials `g j`.
    have hγ : Continuous fun t : ℝ => φ (t • v +ᵥ p) := by
      simp only [AffineMap.map_vadd, map_smul, vadd_eq_add]
      fun_prop
    have key := encard_setOf_exists_mem_signClass_le ordConnected_univ hγ.continuousOn f
      (Finset.univ.biUnion fun j => (g j).roots.toFinset) fun t _ j ht =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
          Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h0 j)).2 ((hg j t).trans ht))⟩
    refine (encard_le_encard ?_).trans (key.trans (Nat.cast_le.2 (Nat.add_le_add_right ?_ 1)))
    · rintro ε ⟨q, hq, hqε⟩
      obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
      exact ⟨t, mem_univ t, hqε⟩
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (g j)).trans (hgdeg j)))
  · push Not at h0
    obtain ⟨j, hj⟩ := h0
    suffices h :
        {ε | ((AffineSubspace.mk' p (ℝ ∙ v) : Set P) ∩ φ ⁻¹' signClass f ε).Nonempty} = ∅ by
      simp [h]
    refine eq_empty_of_forall_notMem fun ε ⟨q, hq, hqε⟩ => ?_
    obtain ⟨t, rfl⟩ := AffineSubspace.mem_mk'_span_singleton_iff.1 hq
    exact Set.disjoint_left.1 (disjoint_signClass_zeroSet f ε j) hqε
      (mem_zeroSet.2 ((hg j t).symm.trans (by rw [hj, Polynomial.eval_zero])))

end Real

end MvPolynomial
