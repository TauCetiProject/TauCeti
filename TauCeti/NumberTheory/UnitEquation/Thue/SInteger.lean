/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Algebra.Polynomial.Homogenize.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Dual.TriangularlyConnected
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.UnitEquation.DecomposableForm

/-!
# Thue and Thue–Mahler equations over `S`-integers

Let `K` be a number field, `S` a finite set of primes of `𝓞 K`, and `g ∈ K[X]` a polynomial with
`natDegree g ≤ d` and at least three distinct roots in an algebraic closure of `K`, the point at
infinity counting as a root when `natDegree g < d`. Let `G(X₀, X₁)` be the homogenization of `g`
in degree `d`, so that `G(x, 1) = g(x)`. This file proves:

* `TauCeti.NumberField.finite_setOf_eval_homogenize_eq`: **Thue's theorem**: for `m ≠ 0`, the
  equation `G(x, y) = m` has only finitely many solutions in `S`-integers `x, y`;
* `TauCeti.NumberField.exists_finite_forall_exists_eq_smul_of_eval_homogenize_mem_unit`:
  **Mahler's theorem**: the pairs of `S`-integers at which `G` takes an `S`-unit value are
  `S`-unit multiples of finitely many of them.

Over the splitting field `L` of `g`, the form `G` is a constant times a product of powers of
pairwise non-proportional linear forms: `X₀ - α X₁` for each root `α` of `g`, and `X₁` when
`natDegree g < d`. On the plane, three pairwise independent linear forms are triangularly
connected, since any two of them span the dual and the third is a combination of them with both
coefficients nonzero. The theorems are therefore the case of binary forms of the decomposable
form theorems with linear factors over an extension,
`TauCeti.NumberField.finite_setOf_mul_prod_algebraMap_eq` and
`TauCeti.NumberField.exists_finite_forall_exists_eq_smul_of_mul_prod_algebraMap_mem_unit`, whose
only Diophantine input is the unit equation in two variables.

Without the third root the statements fail: `x² - 2 y² = 1` is Pell's equation, with infinitely
many integer solutions.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4,
  Cambridge University Press (2006), Theorems 5.3.1 and 5.3.2.
* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics 146, Cambridge University Press (2015), Chapter 9.
-/

public section

open Finset IsDedekindDomain Module Module.Dual Polynomial _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

open Classical in
/-- Over its splitting field, the homogenization of `g` in degree `d` is a constant times a
product of powers of pairwise non-proportional linear forms, at least three of them when `g`
has three distinct roots counting the point at infinity. -/
private theorem exists_algebraMap_eval_homogenize_eq_mul_prod {g : K[X]} {d : ℕ}
    (hd : g.natDegree ≤ d)
    (hg : 3 ≤ (g.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card +
      if g.natDegree < d then 1 else 0) :
    ∃ (T : Finset (g.SplittingField × g.SplittingField))
      (e : g.SplittingField × g.SplittingField → ℕ) (c : g.SplittingField), 2 < #T ∧
      (T : Set (g.SplittingField × g.SplittingField)).Pairwise
        (fun ℓ ℓ' ↦ ℓ.1 * ℓ'.2 - ℓ.2 * ℓ'.1 ≠ 0) ∧
      (∀ ℓ ∈ T, e ℓ ≠ 0) ∧ ∀ x y : K,
        algebraMap K g.SplittingField (MvPolynomial.eval ![x, y] (g.homogenize d)) =
          c * ∏ ℓ ∈ T, (ℓ.1 * algebraMap K _ x + ℓ.2 * algebraMap K _ y) ^ e ℓ := by
  set L := g.SplittingField
  set φ := algebraMap K L
  set gL := g.map φ
  have hsplit : gL.Splits := SplittingField.splits g
  have hdeg : gL.natDegree = g.natDegree := natDegree_map φ
  have hroots : Multiset.card gL.roots = gL.natDegree := hsplit.natDegree_eq_card_roots.symm
  -- The linear factors `X₀ - α X₁`, one for each root `α` counted with multiplicity, and
  -- `d - natDegree g` copies of `X₁`.
  set f : L → L × L := fun α ↦ (1, -α)
  set s : Multiset (L × L) := gL.roots.map f + Multiset.replicate (d - g.natDegree) (0, 1)
  have hmem : ∀ ℓ ∈ s, (∃ α, ℓ = f α) ∨ ℓ = (0, 1) := fun ℓ hℓ ↦ by
    rcases Multiset.mem_add.1 hℓ with h | h
    · obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 h
      exact Or.inl ⟨α, rfl⟩
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  refine ⟨s.toFinset, s.count, gL.leadingCoeff, ?_, ?_, fun ℓ hℓ ↦ ?_, fun x y ↦ ?_⟩
  · -- The distinct roots of `g` in `L` correspond to those in an algebraic closure.
    have hf : Function.Injective f := fun α β h ↦ neg_injective (Prod.ext_iff.1 h).2
    let ψ : L →ₐ[K] AlgebraicClosure K := SplittingField.lift g (IsAlgClosed.splits _)
    have hmap : g.map (algebraMap K (AlgebraicClosure K)) = gL.map (ψ : L →+* _) := by
      rw [Polynomial.map_map, AlgHom.comp_algebraMap]
    rw [hmap, hsplit.roots_map, Multiset.toFinset_map,
      card_image_of_injective _ (ψ : L →+* AlgebraicClosure K).injective] at hg
    have hdisj : Disjoint (gL.roots.map f).toFinset
        (Multiset.replicate (d - g.natDegree) ((0 : L), (1 : L))).toFinset := by
      refine Finset.disjoint_left.2 fun ℓ h1 h2 ↦ ?_
      obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h1)
      exact one_ne_zero (Prod.ext_iff.1 (Multiset.eq_of_mem_replicate
        (Multiset.mem_toFinset.1 h2))).1
    rw [Multiset.toFinset_add, card_union_of_disjoint hdisj, Multiset.toFinset_map,
      card_image_of_injective _ hf, Multiset.toFinset_replicate]
    split_ifs at hg ⊢ with h1 h2 h2 <;> simp <;> omega
  · intro ℓ hℓ ℓ' hℓ' hne
    rcases hmem ℓ (Multiset.mem_toFinset.1 hℓ) with ⟨α, rfl⟩ | rfl <;>
      rcases hmem ℓ' (Multiset.mem_toFinset.1 hℓ') with ⟨β, rfl⟩ | rfl
    · intro h
      exact hne (by rw [show α = β by simp [f] at h; linear_combination h])
    all_goals simp_all [f]
  · exact Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.1 hℓ)
  · rw [← Finset.prod_multiset_map_count, MvPolynomial.map_eval, ← homogenize_map,
      homogenize_eq_C_mul_X_pow_mul_prod (hdeg ▸ hd) hroots, hdeg]
    simp [s, f, map_multiset_prod, Multiset.map_map, Function.comp_def, sub_eq_add_neg]
    ring

open Classical in
/-- The homogenization of `g` in degree `d`, read over the splitting field of `g`, as a
decomposable form whose linear factors are triangularly connected with trivial common kernel. -/
private theorem exists_algebraMap_eval_homogenize_eq_mul_prod_dual {g : K[X]} {d : ℕ}
    (hd : g.natDegree ≤ d)
    (hg : 3 ≤ (g.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card +
      if g.natDegree < d then 1 else 0) :
    ∃ (T : Finset (g.SplittingField × g.SplittingField)) (e : T → ℕ) (c : g.SplittingField),
      IsTriangularlyConnected (fun ℓ : T ↦ dotProductEquiv _ (Fin 2) ![ℓ.val.1, ℓ.val.2]) ∧
      ⨅ ℓ : T, LinearMap.ker (dotProductEquiv _ (Fin 2) ![ℓ.val.1, ℓ.val.2]) = ⊥ ∧
      (∀ ℓ, e ℓ ≠ 0) ∧ ∀ x : Fin 2 → K,
        algebraMap K g.SplittingField (MvPolynomial.eval x (g.homogenize d)) =
          c * ∏ ℓ : T,
            dotProductEquiv _ (Fin 2) ![ℓ.val.1, ℓ.val.2] (algebraMap K _ ∘ x) ^ e ℓ := by
  obtain ⟨T, e, c, hT, hdet, he, heval⟩ := exists_algebraMap_eval_homogenize_eq_mul_prod hd hg
  have hrank : finrank g.SplittingField (Fin 2 → g.SplittingField) = 2 := Module.finrank_fin_fun _
  -- Distinct factors have independent coefficient vectors, hence independent forms.
  have hind {ℓ ℓ' : T} (hne : ℓ ≠ ℓ') : LinearIndependent g.SplittingField
      ![dotProductEquiv _ (Fin 2) ![ℓ.val.1, ℓ.val.2],
        dotProductEquiv _ (Fin 2) ![ℓ'.val.1, ℓ'.val.2]] := by
    have hA := Matrix.linearIndependent_rows_of_det_ne_zero
      (A := !![ℓ.val.1, ℓ.val.2; ℓ'.val.1, ℓ'.val.2]) (by
        rw [Matrix.det_fin_two_of]
        exact hdet ℓ.property ℓ'.property (Subtype.coe_injective.ne hne))
    convert hA.map' _ (dotProductEquiv g.SplittingField (Fin 2)).ker using 1
    ext i : 1
    fin_cases i <;> simp
  refine ⟨T, fun ℓ ↦ e ℓ, c, isTriangularlyConnected_of_pairwise_linearIndependent hrank
    (fun _ _ ↦ hind) (by simpa using hT), ?_, fun ℓ ↦ he ℓ ℓ.property, fun x ↦ ?_⟩
  · -- Two of the forms are independent, so they have no common zero but `0`.
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #T)
    refine eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot _).mpr ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hz
    refine (hind (ℓ := ⟨a, ha⟩) (ℓ' := ⟨b, hb⟩) fun h ↦ hab (congrArg Subtype.val h))
      |>.eq_zero_of_forall_apply_eq_zero (by simp [hrank]) fun i ↦ ?_
    fin_cases i
    exacts [hz _, hz _]
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> simp
  rw [hx, heval, ← Finset.prod_coe_sort T]
  simp [Fin.sum_univ_two, dotProduct]

variable [NumberField K]

open Classical in
/-- **Thue's equation over `S`-integers** (Thue 1909; Mahler 1933; Bombieri–Gubler, Theorem
5.3.1). Let `g ∈ K[X]` with `natDegree g ≤ d` have at least three distinct roots in an algebraic
closure of `K`, the point at infinity counting as a root when `natDegree g < d`, and let
`G(X₀, X₁)` be its homogenization in degree `d`. For `m ≠ 0`, the equation `G(x, y) = m` has
only finitely many solutions with `x` and `y` both `S`-integers. -/
theorem finite_setOf_eval_homogenize_eq (S : Finset (HeightOneSpectrum (𝓞 K))) {g : K[X]}
    {d : ℕ} (hd : g.natDegree ≤ d)
    (hg : 3 ≤ (g.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card +
      if g.natDegree < d then 1 else 0)
    {m : K} (hm : m ≠ 0) :
    {p : K × K | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
      MvPolynomial.eval ![p.1, p.2] (g.homogenize d) = m}.Finite := by
  obtain ⟨T, e, c, hl, hker, he, heval⟩ := exists_algebraMap_eval_homogenize_eq_mul_prod_dual hd hg
  refine ((finite_setOf_mul_prod_algebraMap_eq S _ hl hker c e he
    ((map_ne_zero (algebraMap K g.SplittingField)).mpr hm)).preimage
    (f := fun p : K × K ↦ ![p.1, p.2]) (Function.Injective.injOn fun p q hpq ↦ ?_)).subset ?_
  · exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  refine ⟨fun i ↦ ?_, by rw [← heval, hxy]⟩
  fin_cases i
  exacts [hx, hy]

open Classical in
/-- **The Thue–Mahler equation over `S`-integers** (Mahler 1933; Bombieri–Gubler 5.3.1–5.3.2).
In the setting of `TauCeti.NumberField.finite_setOf_eval_homogenize_eq`, the pairs `(x, y)` of
`S`-integers at which `G(x, y)` is an `S`-unit are `S`-unit multiples of finitely many of them. -/
theorem exists_finite_forall_exists_eq_smul_of_eval_homogenize_mem_unit
    (S : Finset (HeightOneSpectrum (𝓞 K))) {g : K[X]} {d : ℕ} (hd : g.natDegree ≤ d)
    (hg : 3 ≤ (g.map (algebraMap K (AlgebraicClosure K))).roots.toFinset.card +
      if g.natDegree < d then 1 else 0) :
    ∃ F : Set (K × K), F.Finite ∧
      F ⊆ {p | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
        p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K ∧
        ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          (u : K) = MvPolynomial.eval ![p.1, p.2] (g.homogenize d)} ∧
      ∀ p : K × K, p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K →
        p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K →
        (∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          (u : K) = MvPolynomial.eval ![p.1, p.2] (g.homogenize d)) →
        ∃ q ∈ F, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ p = (u : K) • q := by
  obtain ⟨T, e, c, hl, hker, he, heval⟩ := exists_algebraMap_eval_homogenize_eq_mul_prod_dual hd hg
  obtain ⟨F, hF, hFsol, hFx⟩ :=
    exists_finite_forall_exists_eq_smul_of_mul_prod_algebraMap_mem_unit S _ hl hker c e he
  refine ⟨(fun v ↦ (v 0, v 1)) '' F, hF.image _, ?_, fun p hx hy ⟨u, hu, hup⟩ ↦ ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvi, u, hu, hvu⟩ := hFsol hv
    have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> simp
    refine ⟨hvi 0, hvi 1, u, hu, (algebraMap K g.SplittingField).injective ?_⟩
    rw [hvu, ← heval, ← hv']
  obtain ⟨v, hv, w, hw, hpv⟩ := hFx ![p.1, p.2] (fun i ↦ by fin_cases i; exacts [hx, hy])
    ⟨u, hu, by rw [hup, heval]⟩
  refine ⟨(v 0, v 1), ⟨v, hv, rfl⟩, w, hw, Prod.ext ?_ ?_⟩
  · simpa using congrFun hpv 0
  · simpa using congrFun hpv 1

end TauCeti.NumberField
