/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.LinearAlgebra.Dual.TriangularlyConnected

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Pi
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.Factor
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.FiniteSupport

/-!
# Triangularly connected decomposable form equations

Let `K` be a number field, `S` a finite set of finite places of `K`, and `l : κ → Module.Dual K V` a
finite family of linear forms that is triangularly connected (`Module.Dual.IsTriangularlyConnected`)
and has trivial common kernel. Along a triangle `l k = a • l j + b • l j'`, at a point `x` where the
three forms take `S`-unit values, `a (l j x / l k x) + b (l j' x / l k x) = 1` is a unit equation in
two variables, so the ratio `l j' x / l j x` takes only finitely many values; along a chain of
triangles the ratios multiply. Since the forms have trivial common kernel, the ratios determine the
point up to a scalar. This gives:

* `TauCeti.NumberField.exists_finite_forall_exists_eq_smul_of_isTriangularlyConnected`: the points
  of `V` at which every `l j` takes an `S`-unit value are `S`-unit multiples of finitely many such
  points.

For a decomposable form `G = c * ∏ j, l j ^ e j` on `K^ι` with every `e j ≠ 0`, enlarging `S` makes
`c` a unit and the coefficients of the forms integral; then at an `S`-integral point where `G` is an
`S`-unit every factor `l j x` is an `S`-unit. Together with `G (t • y) = t ^ (∑ j, e j) * G y`:

* `TauCeti.NumberField.exists_finite_forall_exists_eq_smul_of_mul_prod_mem_unit`: the `S`-integral
  `x` with `G x` an `S`-unit are `S`-unit multiples of finitely many of them;
* `TauCeti.NumberField.finite_setOf_mul_prod_eq`: for `m ≠ 0`, the equation `G x = m` has only
  finitely many `S`-integral solutions.

The only Diophantine input is the unit equation in two variables,
`TauCeti.NumberField.finite_setOf_unit_add_unit_eq_one`. The linear factors are required to be
defined over `K`; a binary form whose factors are defined only over an extension of `K`, as in
Thue's equation, has to be handled over that extension first.

## References

* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics 146, Cambridge University Press (2015), Chapter 9, which presents the
  triangularly connected decomposable forms of Győry and Papp.
-/

public section

open Finset IsDedekindDomain Module Module.Dual Polynomial _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

/-- A point at which every form of a family with trivial common kernel vanishes is zero. -/
private theorem eq_zero_of_forall_apply_eq_zero {V κ : Type*} [AddCommGroup V] [Module K V]
    {l : κ → Dual K V} (hker : ⨅ j, LinearMap.ker (l j) = ⊥) {x : V} (hx : ∀ j, l j x = 0) :
    x = 0 := by
  rw [← Submodule.mem_bot K, ← hker, Submodule.mem_iInf]
  exact hx

/-- Finitely many linear forms on `K^ι` with trivial common kernel force `ι` to be finite. -/
private theorem finite_of_iInf_ker_eq_bot {ι κ : Type*} [Finite κ] {l : κ → Dual K (ι → K)}
    (hker : ⨅ j, LinearMap.ker (l j) = ⊥) : Finite ι := by
  have hinj : Function.Injective (LinearMap.pi l) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_pi, hker]
  have := FiniteDimensional.of_injective (LinearMap.pi l) hinj
  classical
  exact (Pi.linearIndependent_single_one ι K).finite

/-- The decomposable form `c * ∏ j, l j ^ e j` is homogeneous of degree `∑ j, e j`. -/
private theorem mul_prod_apply_smul_pow {ι κ : Type*} [Fintype κ] (l : κ → Dual K (ι → K)) (c : K)
    (e : κ → ℕ) (t : K) (y : ι → K) :
    c * ∏ j, l j (t • y) ^ e j = t ^ (∑ j, e j) * (c * ∏ j, l j y ^ e j) := by
  simp only [map_smul, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

variable [NumberField K]

section Ratios

variable {V κ : Type*} [AddCommGroup V] [Module K V]

/-- Along a triangle, the ratio of two forms takes finitely many values on a set of points at which
every form takes an `S`-unit value. -/
private theorem finite_image_div_of_triangleAdj (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K V} {P : Set V}
    (hP : ∀ x ∈ P, ∀ j, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x)
    {j j' : κ} (h : TriangleAdj l j j') : ((fun x ↦ l j' x / l j x) '' P).Finite := by
  obtain ⟨k, a, b, ha, hb, hk⟩ := triangleAdj_iff.mp h
  refine ((finite_setOf_unit_add_unit_eq_one S (Units.mk0 a ha) (Units.mk0 b hb)).image
    fun p ↦ (p.2 : K) / p.1).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hux⟩ := hP x hx j
  obtain ⟨u', hu', hux'⟩ := hP x hx j'
  obtain ⟨w, hw, hwx⟩ := hP x hx k
  have hkx : l k x = a * l j x + b * l j' x := by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using congrArg (· x) hk
  refine ⟨(u / w, u' / w), ⟨div_mem hu hw, div_mem hu' hw, ?_⟩, ?_⟩
  · simp only [Units.val_mk0, Units.val_div_eq_div_val, hux, hux', hwx]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, ← hkx, div_self (hwx ▸ w.ne_zero)]
  · simp only [Units.val_div_eq_div_val, hux, hux']
    rw [div_div_div_cancel_right₀ (hwx ▸ w.ne_zero)]

/-- Along a chain of triangles, the ratio of two forms takes finitely many values on a set of points
at which every form takes an `S`-unit value. -/
private theorem finite_image_div_of_reflTransGen (S : Finset (HeightOneSpectrum (𝓞 K)))
    {l : κ → Dual K V} {P : Set V}
    (hP : ∀ x ∈ P, ∀ j, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x)
    {j j' : κ} (h : Relation.ReflTransGen (TriangleAdj l) j j') :
    ((fun x ↦ l j' x / l j x) '' P).Finite := by
  induction h with
  | refl =>
    refine (Set.finite_singleton 1).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, -, hux⟩ := hP x hx j
    exact div_self (hux ▸ u.ne_zero)
  | @tail i i' _ hadj ih =>
    refine ((finite_image_div_of_triangleAdj S hP hadj).image2 (· * ·) ih).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, -, hux⟩ := hP x hx i
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, ?_⟩
    exact div_mul_div_cancel₀ (hux ▸ u.ne_zero)

/-- **Triangularly connected forms at `S`-unit values** (Győry–Papp; Evertse–Győry, Chapter 9).
For a finite triangularly connected family of linear forms on a vector space over a number field,
with trivial common kernel, there is a finite set `F` of points at which every form takes an
`S`-unit value, such that every such point is an `S`-unit multiple of a point of `F`. -/
theorem exists_finite_forall_exists_eq_smul_of_isTriangularlyConnected
    (S : Finset (HeightOneSpectrum (𝓞 K))) [Finite κ] (l : κ → Dual K V)
    (hl : IsTriangularlyConnected l) (hker : ⨅ j, LinearMap.ker (l j) = ⊥) :
    ∃ F : Set V, F.Finite ∧
      F ⊆ {x | ∀ j, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x} ∧
      ∀ x : V, (∀ j, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x) →
        ∃ y ∈ F, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ x = (u : K) • y := by
  classical
  set P : Set V :=
    {x | ∀ j, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x}
  have hP : ∀ x ∈ P, ∀ j, ∃ u : Kˣ,
      u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x := fun _ hx ↦ hx
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · -- Without forms, the trivial common kernel forces `V = 0`.
    refine ⟨{0}, Set.finite_singleton 0, fun _ _ j ↦ isEmptyElim j,
      fun x _ ↦ ⟨0, rfl, 1, one_mem _, ?_⟩⟩
    rw [smul_zero]
    exact eq_zero_of_forall_apply_eq_zero hker isEmptyElim
  -- A point of `P` is determined up to a scalar by its ratios to the form `l j₀`.
  let φ : V → κ → K := fun x j ↦ l j x / l j₀ x
  have hφ : (φ '' P).Finite :=
    (Set.Finite.pi fun j ↦ finite_image_div_of_reflTransGen S hP
      (isTriangularlyConnected_iff.mp hl j₀ j)).subset
      (by rintro _ ⟨x, hx, rfl⟩ j -; exact ⟨x, hx, rfl⟩)
  refine ⟨Function.invFunOn φ P '' (φ '' P), hφ.image _, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Function.invFunOn_mem ⟨x, hx, rfl⟩
  have hy : Function.invFunOn φ P (φ x) ∈ P := Function.invFunOn_mem ⟨x, hx, rfl⟩
  have hφy : φ (Function.invFunOn φ P (φ x)) = φ x := Function.invFunOn_eq ⟨x, hx, rfl⟩
  set y := Function.invFunOn φ P (φ x)
  obtain ⟨u, hu, hux⟩ := hx j₀
  obtain ⟨w, hw, hwy⟩ := hy j₀
  refine ⟨y, ⟨φ x, ⟨x, hx, rfl⟩, rfl⟩, u / w, div_mem hu hw, ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_apply_eq_zero hker fun j ↦ ?_
  have hj : l j y / l j₀ y = l j x / l j₀ x := congrFun hφy j
  rw [map_sub, map_smul, smul_eq_mul, Units.val_div_eq_div_val, hux, hwy, sub_eq_zero,
    div_mul_eq_mul_div, eq_div_iff (hwy ▸ w.ne_zero), mul_comm (l j₀ x)]
  rw [div_eq_div_iff (hwy ▸ w.ne_zero) (hux ▸ u.ne_zero)] at hj
  exact hj.symm

end Ratios

section DecomposableForm

variable {ι κ : Type*} [Fintype κ]

/-- After enlarging `S` so that `c` is a unit and the coefficients of the forms are integral, every
factor of the decomposable form `c * ∏ j, l j ^ e j` takes an `S`-unit value at an `S`-integral
point at which the form does. -/
private theorem exists_superset_forall_apply_mem_unit [Finite ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (l : κ → Dual K (ι → K)) {c : K} (hc : c ≠ 0)
    {e : κ → ℕ} (he : ∀ j, e j ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ T ∧ ∀ x : ι → K,
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      (∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (u : K) = c * ∏ j, l j x ^ e j) →
      ∀ j, ∃ u : Kˣ, u ∈ (T : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = l j x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S₀, hS₀⟩ := Finset.exists_finset_forall_subset_integer (R := 𝓞 K)
    (univ.image fun p : κ × ι ↦ l p.1 fun k ↦ if p.2 = k then 1 else 0)
  obtain ⟨T₀, hT₀⟩ := Subgroup.FG.exists_finset_le_unit (𝓞 K)
    (inferInstance : (Subgroup.zpowers (Units.mk0 c hc)).FG)
  refine ⟨S ∪ S₀ ∪ T₀, subset_union_left.trans subset_union_left,
    fun x hx ⟨u, hu, hxu⟩ j ↦ ?_⟩
  have hST : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ ↑(S ∪ S₀ ∪ T₀) := by
    simp only [coe_union]
    exact Set.subset_union_left.trans Set.subset_union_left
  -- Every form takes an integral value, its coefficients being integral.
  have hint (j : κ) :
      l j x ∈ ((S ∪ S₀ ∪ T₀ : Finset _) : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine sum_mem fun i _ ↦ mul_mem (Set.integer_mono K hST (hx i)) (hS₀ _ ?_ ?_)
    · simp only [coe_union]
      exact Set.subset_union_right.trans Set.subset_union_left
    · exact mem_coe.mpr (mem_image_of_mem _ (mem_univ (j, i)))
  have hne (j : κ) : l j x ≠ 0 := by
    have h := hxu ▸ u.ne_zero
    exact pow_ne_zero_iff (he j) |>.mp ((prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) j
      (mem_univ j))
  -- The product of the factors is `c⁻¹` times an `S`-unit.
  have hprod : ∏ j, Units.mk0 (l j x) (hne j) ^ e j =
      (Units.mk0 c hc)⁻¹ * u := by
    ext
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mul,
      Units.val_inv_eq_inv_val, hxu]
    rw [inv_mul_cancel_left₀ hc]
  have hmem : ∏ j, Units.mk0 (l j x) (hne j) ^ e j ∈
      ((S ∪ S₀ ∪ T₀ : Finset _) : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [hprod]
    refine mul_mem (inv_mem (Set.unit_mono K ?_ (hT₀ (Subgroup.mem_zpowers _))))
      (Set.unit_mono K hST hu)
    simp only [coe_union]
    exact Set.subset_union_right
  exact ⟨Units.mk0 (l j x) (hne j),
    Set.mem_unit_of_prod_pow_mem_unit _ (fun i _ ↦ hint i) hmem (mem_univ j) (he j), rfl⟩

/-- **Decomposable forms at `S`-unit values** (Győry–Papp; Evertse–Győry, Chapter 9). Let
`G = c * ∏ j, l j ^ e j` be a decomposable form on `K^ι` over a number field, whose linear factors
are triangularly connected with trivial common kernel and occur with nonzero exponents. Then the
`S`-integral points at which `G` takes an `S`-unit value are `S`-unit multiples of finitely many of
them. -/
theorem exists_finite_forall_exists_eq_smul_of_mul_prod_mem_unit
    (S : Finset (HeightOneSpectrum (𝓞 K))) (l : κ → Dual K (ι → K))
    (hl : IsTriangularlyConnected l) (hker : ⨅ j, LinearMap.ker (l j) = ⊥) (c : K) (e : κ → ℕ)
    (he : ∀ j, e j ≠ 0) :
    ∃ F : Set (ι → K), F.Finite ∧
      F ⊆ {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
        ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          (u : K) = c * ∏ j, l j x ^ e j} ∧
      ∀ x : ι → K, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        (∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          (u : K) = c * ∏ j, l j x ^ e j) →
        ∃ y ∈ F, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ x = (u : K) • y := by
  classical
  set Sol : Set (ι → K) := {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
    ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = c * ∏ j, l j x ^ e j}
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · -- Without forms, the trivial common kernel forces `K^ι = 0`.
    have h0 (x : ι → K) : x = 0 := eq_zero_of_forall_apply_eq_zero hker isEmptyElim
    refine ⟨Sol, Set.Subsingleton.finite fun x _ y _ ↦ (h0 x).trans (h0 y).symm, subset_rfl,
      fun x hx hxu ↦ ⟨x, ⟨hx, hxu⟩, 1, one_mem _, by rw [Units.val_one, one_smul]⟩⟩
  have := finite_of_iInf_ker_eq_bot hker
  by_cases hc : c = 0
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, fun x _ ⟨u, _, hu⟩ ↦ ?_⟩
    exact absurd (hu.trans (by rw [hc, zero_mul])) u.ne_zero
  obtain ⟨T, -, hT⟩ := exists_superset_forall_apply_mem_unit S l hc he
  obtain ⟨F', hF', -, hF'x⟩ :=
    exists_finite_forall_exists_eq_smul_of_isTriangularlyConnected T l hl hker
  -- Choose one solution on each line through a point of `F'` that carries solutions.
  let Q : Set (ι → K) := {y ∈ F' | ∃ z ∈ Sol, ∃ t : Kˣ, z = (t : K) • y}
  let rep : (ι → K) → ι → K := fun y ↦
    if h : ∃ z ∈ Sol, ∃ t : Kˣ, z = (t : K) • y then h.choose else y
  refine ⟨rep '' Q, (hF'.subset (Set.sep_subset _ _)).image _, ?_, fun x hx hxu ↦ ?_⟩
  · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    simp only [rep, dite_eq_left hy]
    exact hy.choose_spec.1
  obtain ⟨y, hy, s, -, rfl⟩ := hF'x x (hT x hx hxu)
  have hQ : ∃ z ∈ Sol, ∃ t : Kˣ, z = (t : K) • y := ⟨_, ⟨hx, hxu⟩, s, rfl⟩
  obtain ⟨⟨-, w, hw, hwz⟩, t, hzt⟩ := hQ.choose_spec
  have hrep : rep y = hQ.choose := dite_eq_left hQ
  refine ⟨rep y, ⟨y, ⟨hy, hQ⟩, rfl⟩, s / t, ?_, ?_⟩
  · -- Two solutions on one line differ by a scalar whose `(∑ j, e j)`-th power is an `S`-unit.
    obtain ⟨u, hu, hus⟩ := hxu
    rw [hzt, mul_prod_apply_smul_pow] at hwz
    rw [mul_prod_apply_smul_pow] at hus
    have hE : ∑ j, e j ≠ 0 := fun h ↦ he j₀ (sum_eq_zero_iff.mp h j₀ (mem_univ j₀))
    have hG : c * ∏ j, l j y ^ e j ≠ 0 := right_ne_zero_of_mul (hwz ▸ w.ne_zero)
    refine (Set.pow_mem_unit_iff _ K hE).mp ?_
    have hpow : (s / t) ^ (∑ j, e j) = u / w := by
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_div_eq_div_val, hus, hwz,
        mul_div_mul_right _ _ hG, div_pow]
    rw [hpow]
    exact div_mem hu hw
  · rw [hrep, hzt, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ t.ne_zero]

/-- **Decomposable form equations** (Győry–Papp; Evertse–Győry, Chapter 9). Let
`G = c * ∏ j, l j ^ e j` be a decomposable form on `K^ι` over a number field, whose linear factors
are triangularly connected with trivial common kernel and occur with nonzero exponents. For
`m ≠ 0`, the equation `G x = m` has only finitely many `S`-integral solutions. -/
theorem finite_setOf_mul_prod_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    (l : κ → Dual K (ι → K)) (hl : IsTriangularlyConnected l)
    (hker : ⨅ j, LinearMap.ker (l j) = ⊥) (c : K) (e : κ → ℕ) (he : ∀ j, e j ≠ 0) {m : K}
    (hm : m ≠ 0) :
    {x : ι → K | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      c * ∏ j, l j x ^ e j = m}.Finite := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · have h0 (x : ι → K) : x = 0 := eq_zero_of_forall_apply_eq_zero hker isEmptyElim
    exact Set.Subsingleton.finite fun x _ y _ ↦ (h0 x).trans (h0 y).symm
  -- Enlarge `S` so that `m` is a unit; the solutions are then unit multiples of finitely many.
  obtain ⟨T₀, hT₀⟩ := Subgroup.FG.exists_finset_le_unit (𝓞 K)
    (inferInstance : (Subgroup.zpowers (Units.mk0 m hm)).FG)
  have hST : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ ↑(S ∪ T₀) := by
    rw [coe_union]
    exact Set.subset_union_left
  have hm' : Units.mk0 m hm ∈ ((S ∪ T₀ : Finset _) : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    refine Set.unit_mono K ?_ (hT₀ (Subgroup.mem_zpowers _))
    rw [coe_union]
    exact Set.subset_union_right
  obtain ⟨F, hF, hFsol, hFx⟩ :=
    exists_finite_forall_exists_eq_smul_of_mul_prod_mem_unit (S ∪ T₀) l hl hker c e he
  have hE : 0 < ∑ j, e j :=
    Nat.pos_of_ne_zero fun h ↦ he j₀ (sum_eq_zero_iff.mp h j₀ (mem_univ j₀))
  -- On the line through `y`, the scalar is an `(∑ j, e j)`-th root of `m / G y`.
  refine (hF.biUnion fun y _ ↦ ((nthRoots (∑ j, e j) (m / (c * ∏ j, l j y ^ e j))).toFinset
    |>.finite_toSet.image fun t ↦ t • y)).subset ?_
  rintro x ⟨hx, hxm⟩
  obtain ⟨y, hy, s, -, rfl⟩ :=
    hFx x (fun i ↦ Set.integer_mono K hST (hx i)) ⟨Units.mk0 m hm, hm', hxm.symm⟩
  obtain ⟨-, w, -, hwy⟩ := hFsol hy
  have hG : c * ∏ j, l j y ^ e j ≠ 0 := hwy ▸ w.ne_zero
  refine Set.mem_iUnion₂.mpr ⟨y, hy, s, ?_, rfl⟩
  rw [mem_coe, Multiset.mem_toFinset, mem_nthRoots hE, eq_div_iff hG, ← hxm,
    mul_prod_apply_smul_pow]

end DecomposableForm

end TauCeti.NumberField
