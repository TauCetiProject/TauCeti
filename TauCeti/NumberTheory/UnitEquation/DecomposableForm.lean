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
import TauCeti.Algebra.Module.Submodule.IInfKer
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.UnitEquation.TwoVariables
import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.DedekindDomain.SInteger.IntegralClosure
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

The same holds when the linear factors are defined only over a finite extension `L` of `K`, as for
the binary forms of Thue's equation, while the points stay in `K^ι`: the images of the solutions
are solutions over `L` at the primes above `S`, and two solutions over `K` on one line of `L^ι`
differ by an `S`-unit of `K`.

* `TauCeti.NumberField.finite_setOf_mul_prod_algebraMap_eq` and
  `TauCeti.NumberField.exists_finite_forall_exists_eq_smul_of_mul_prod_algebraMap_mem_unit`: the
  two theorems above for points of `K^ι` and linear factors over `L`.

The only Diophantine input is the unit equation in two variables,
`TauCeti.NumberField.finite_setOf_unit_add_unit_eq_one`.

## References

* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics 146, Cambridge University Press (2015), Chapter 9, which presents the
  triangularly connected decomposable forms of Győry and Papp.
-/

public section

open Finset IsDedekindDomain Module Module.Dual Polynomial _root_.NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K]

/-- The decomposable form `c * ∏ j, l j ^ e j` is homogeneous of degree `∑ j, e j`. -/
private theorem mul_prod_apply_smul_pow {ι κ : Type*} [Fintype κ] (l : κ → Dual K (ι → K)) (c : K)
    (e : κ → ℕ) (t : K) (y : ι → K) :
    c * ∏ j, l j (t • y) ^ e j = t ^ (∑ j, e j) * (c * ∏ j, l j y ^ e j) := by
  simp only [map_smul, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

/-- If every point of `Sol` is related by `r` to one of finitely many points of `F'`, then finitely
many points of `Sol` suffice: every point of `Sol` shares a related point of `F'` with one of them.
This chooses one solution on each line through a point of `F'` that carries solutions. -/
private theorem exists_finite_subset_forall_exists_rel {α β : Type*} {Sol : Set α} {F' : Set β}
    (hF' : F'.Finite) {r : α → β → Prop} (h : ∀ x ∈ Sol, ∃ y ∈ F', r x y) :
    ∃ F ⊆ Sol, F.Finite ∧ ∀ x ∈ Sol, ∃ z ∈ F, ∃ y, r x y ∧ r z y := by
  rcases Sol.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, by simp⟩
  have : Nonempty β := let ⟨y₀, _⟩ := h x₀ hx₀; ⟨y₀⟩
  choose! f hfF hf using h
  obtain ⟨F, hFSol, hF, hFim⟩ :=
    (hF'.subset (Set.image_subset_iff.2 hfF)).exists_subset_finite_image_eq subset_rfl
  refine ⟨F, hFSol, hF, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hzx⟩ : f x ∈ f '' F := hFim ▸ Set.mem_image_of_mem f hx
  exact ⟨z, hz, f x, hf x hx, hzx ▸ hf z (hFSol hz)⟩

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
  have h0 (x : V) (hx : ∀ j, l j x = 0) : x = 0 :=
    eq_zero_of_iInf_ker_eq_bot (T := fun j ↦ {l j}) (by simpa using hker) (by simpa using hx)
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · -- Without forms, the trivial common kernel forces `V = 0`.
    refine ⟨{0}, Set.finite_singleton 0, fun _ _ j ↦ isEmptyElim j,
      fun x _ ↦ ⟨0, rfl, 1, one_mem _, ?_⟩⟩
    rw [smul_zero]
    exact h0 x isEmptyElim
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
  refine h0 _ fun j ↦ ?_
  have hj : l j y / l j₀ y = l j x / l j₀ x := congrFun hφy j
  have hx₀ : l j₀ x ≠ 0 := hux ▸ u.ne_zero
  have hy₀ : l j₀ y ≠ 0 := hwy ▸ w.ne_zero
  rw [map_sub, map_smul, smul_eq_mul, Units.val_div_eq_div_val, hux, hwy, sub_eq_zero]
  field_simp at hj ⊢
  linear_combination -hj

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
  set Sol : Set (ι → K) := {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
    ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (u : K) = c * ∏ j, l j x ^ e j}
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j₀⟩⟩
  · -- Without forms, the trivial common kernel forces `K^ι = 0`.
    have h0 (x : ι → K) : x = 0 := eq_zero_of_iInf_ker_eq_bot (T := fun j ↦ {l j})
      (by simpa using hker) (by simp)
    refine ⟨Sol, Set.Subsingleton.finite fun x _ y _ ↦ (h0 x).trans (h0 y).symm, subset_rfl,
      fun x hx hxu ↦ ⟨x, ⟨hx, hxu⟩, 1, one_mem _, by rw [Units.val_one, one_smul]⟩⟩
  have := finite_of_iInf_ker_eq_bot l hker
  by_cases hc : c = 0
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, fun x _ ⟨u, _, hu⟩ ↦ ?_⟩
    exact absurd (hu.trans (by rw [hc, zero_mul])) u.ne_zero
  obtain ⟨T, -, hT⟩ := exists_superset_forall_apply_mem_unit S l hc he
  obtain ⟨F', hF', -, hF'x⟩ :=
    exists_finite_forall_exists_eq_smul_of_isTriangularlyConnected T l hl hker
  -- Choose one solution on each line through a point of `F'` that carries solutions.
  obtain ⟨F, hFSol, hF, hFx⟩ := exists_finite_subset_forall_exists_rel (Sol := Sol) hF'
    (r := fun x y ↦ ∃ s : Kˣ, x = (s : K) • y) fun x ⟨hx, hxu⟩ ↦ by
      obtain ⟨y, hy, s, -, hs⟩ := hF'x x (hT x hx hxu)
      exact ⟨y, hy, s, hs⟩
  refine ⟨F, hF, hFSol, fun x hx hxu ↦ ?_⟩
  obtain ⟨z, hz, y, ⟨s, rfl⟩, t, hzt⟩ := hFx _ ⟨hx, hxu⟩
  obtain ⟨-, w, hw, hwz⟩ := hFSol hz
  refine ⟨z, hz, s / t, ?_, ?_⟩
  · -- Two solutions on one line differ by a scalar whose `(∑ j, e j)`-th power is an `S`-unit.
    obtain ⟨u, hu, hus⟩ := hxu
    rw [hzt, mul_prod_apply_smul_pow] at hwz
    rw [mul_prod_apply_smul_pow] at hus
    have hE : ∑ j, e j ≠ 0 := fun h ↦ he j₀ (sum_eq_zero_iff.mp h j₀ (mem_univ j₀))
    have hG : c * ∏ j, l j y ^ e j ≠ 0 := right_ne_zero_of_mul (hwz ▸ w.ne_zero)
    refine (Set.pow_mem_unit_iff _ K hE).mp ?_
    have hpow : (s / t) ^ (∑ j, e j) = u / w := by
      ext
      have := t.ne_zero
      have := right_ne_zero_of_mul hG
      simp only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, div_pow, hus, hwz]
      field_simp
    rw [hpow]
    exact div_mem hu hw
  · rw [hzt, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ t.ne_zero]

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
  · have h0 (x : ι → K) : x = 0 := eq_zero_of_iInf_ker_eq_bot (T := fun j ↦ {l j})
      (by simpa using hker) (by simp)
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

section Extension

/-! ### Linear factors defined over an extension

The points stay in `K^ι` while the linear factors have coefficients in an extension `L`. A point
of `K^ι` is `S`-integral exactly when its image in `L^ι` is integral at the primes of `L` above `S`
(`IsDedekindDomain.algebraMap_mem_integer_primesAbove_iff`), so the theorems over `L` apply to
the images. For the unit version, two solutions over `K` on one line of `L^ι` differ by a scalar of
`K` that is a unit at the primes above `S`, hence an `S`-unit
(`IsDedekindDomain.map_mem_unit_primesAbove_iff`). -/

variable {L ι κ : Type*} [Field L] [NumberField L] [Algebra K L] [Fintype κ]

/-- **Decomposable form equations with factors over an extension.** Let `L / K` be an extension
of number fields and `G = c * ∏ j, l j ^ e j` a decomposable form on `L^ι` whose linear factors are
triangularly connected with trivial common kernel and occur with nonzero exponents. For `m ≠ 0`,
only finitely many `S`-integral points `x` of `K^ι` satisfy `G x = m`. -/
theorem finite_setOf_mul_prod_algebraMap_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    (l : κ → Dual L (ι → L)) (hl : IsTriangularlyConnected l)
    (hker : ⨅ j, LinearMap.ker (l j) = ⊥) (c : L) (e : κ → ℕ) (he : ∀ j, e j ≠ 0) {m : L}
    (hm : m ≠ 0) :
    {x : ι → K | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      c * ∏ j, l j (algebraMap K L ∘ x) ^ e j = m}.Finite := by
  have hT := HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet
  have h := finite_setOf_mul_prod_eq hT.toFinset l hl hker c e he hm
  rw [hT.coe_toFinset] at h
  refine (h.preimage (Function.Injective.injOn fun x y hxy ↦ _root_.funext fun i ↦
    (algebraMap K L).injective (congrFun hxy i))).subset fun x ⟨hx, hxm⟩ ↦ ⟨fun i ↦ ?_, hxm⟩
  exact (algebraMap_mem_integer_primesAbove_iff (B := 𝓞 L) L _).mpr (hx i)

/-- If over `L` the point `x` of `K^ι` is a multiple of `z` by a unit at the primes above `S`, then
it is a multiple of `z` by an `S`-unit of `K`. -/
private theorem exists_mem_unit_eq_smul_of_algebraMap_comp_eq_smul
    (S : Finset (HeightOneSpectrum (𝓞 K))) {x z : ι → K} {s : Lˣ}
    (hs : s ∈ (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L)
      (S : Set (HeightOneSpectrum (𝓞 K)))).unit L)
    (h : algebraMap K L ∘ x = (s : L) • (algebraMap K L ∘ z)) :
    ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ x = (u : K) • z := by
  set φ := algebraMap K L
  have hcoord (i : ι) : φ (x i) = s * φ (z i) := congrFun h i
  by_cases hz : z = 0
  · exact ⟨1, one_mem _, _root_.funext fun i ↦ φ.injective (by simp [hcoord, hz])⟩
  -- The scalar `s` is the image of `x i / z i ∈ K` for any `i` with `z i ≠ 0`.
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hr : φ (x i / z i) = s := by
    rw [map_div₀, hcoord, mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hi)]
  have hr0 : x i / z i ≠ 0 := fun h0 ↦ s.ne_zero (by rw [← hr, h0, map_zero])
  refine ⟨Units.mk0 _ hr0, ?_, _root_.funext fun j ↦ φ.injective ?_⟩
  · rw [← map_mem_unit_primesAbove_iff (B := 𝓞 L) L]
    convert hs using 1
    ext
    simp [φ, hr]
  · simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0, map_mul, hr, hcoord]

/-- **Decomposable forms with factors over an extension at `S`-unit values.** Let `L / K` be an
extension of number fields and `G = c * ∏ j, l j ^ e j` a decomposable form on `L^ι` whose linear
factors are triangularly connected with trivial common kernel and occur with nonzero exponents.
Then the `S`-integral points of `K^ι` at which `G` takes the value of an `S`-unit of `K` are
`S`-unit multiples of finitely many of them. -/
theorem exists_finite_forall_exists_eq_smul_of_mul_prod_algebraMap_mem_unit
    (S : Finset (HeightOneSpectrum (𝓞 K))) (l : κ → Dual L (ι → L))
    (hl : IsTriangularlyConnected l) (hker : ⨅ j, LinearMap.ker (l j) = ⊥) (c : L) (e : κ → ℕ)
    (he : ∀ j, e j ≠ 0) :
    ∃ F : Set (ι → K), F.Finite ∧
      F ⊆ {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
        ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          algebraMap K L u = c * ∏ j, l j (algebraMap K L ∘ x) ^ e j} ∧
      ∀ x : ι → K, (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        (∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          algebraMap K L u = c * ∏ j, l j (algebraMap K L ∘ x) ^ e j) →
        ∃ y ∈ F, ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
          x = (u : K) • y := by
  set φ := algebraMap K L
  set Sol : Set (ι → K) := {x | (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
    ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      φ u = c * ∏ j, l j (φ ∘ x) ^ e j}
  have hT := HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet
  obtain ⟨F', hF', -, hF'x⟩ :=
    exists_finite_forall_exists_eq_smul_of_mul_prod_mem_unit hT.toFinset l hl hker c e he
  set T := HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (S : Set (HeightOneSpectrum (𝓞 K)))
  rw [hT.coe_toFinset] at hF'x
  -- The images of the solutions over `K` are solutions over `L`.
  have himage (x : ι → K) (hx : x ∈ Sol) :
      ∃ y ∈ F', ∃ s : Lˣ, s ∈ T.unit L ∧ φ ∘ x = (s : L) • y := by
    obtain ⟨hxi, u, hu, hxu⟩ := hx
    refine hF'x (φ ∘ x) (fun i ↦ ?_) ⟨Units.map φ u, ?_, by simpa using hxu⟩
    · exact (algebraMap_mem_integer_primesAbove_iff (B := 𝓞 L) L _).mpr (hxi i)
    · exact (map_mem_unit_primesAbove_iff (B := 𝓞 L) L _).mpr hu
  -- Choose one solution over `K` on each line through a point of `F'` that carries one.
  obtain ⟨F, hFSol, hF, hFx⟩ := exists_finite_subset_forall_exists_rel hF'
    (r := fun x y ↦ ∃ s : Lˣ, s ∈ T.unit L ∧ φ ∘ x = (s : L) • y) himage
  refine ⟨F, hF, hFSol, fun x hx hxu ↦ ?_⟩
  obtain ⟨z, hz, y, ⟨s, hsT, hs⟩, t, htT, hzt⟩ := hFx x ⟨hx, hxu⟩
  refine ⟨z, hz, exists_mem_unit_eq_smul_of_algebraMap_comp_eq_smul S (div_mem hsT htT) ?_⟩
  rw [hs, hzt, smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ t.ne_zero]

end Extension

end TauCeti.NumberField
