/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.Integrability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Box inner products and box norms

Let `X 0, …, X (k - 1)` be spaces carrying measures `μ i`, usually probability measures, and write
`P = Measure.pi μ`. For a family `F : (Fin k → Bool) → (∀ i, X i) → ℂ` indexed by the vertices of
the discrete cube, the *box inner product* is

`boxInner μ F = ∫∫ ∏ ω, C^{|ω|} F ω (select ω x⁰ x¹) dP(x⁰) dP(x¹)`,

an average over the boxes spanned by two independent points `x⁰, x¹` of the product, where `C` is
complex conjugation and `|ω|` the weight of `ω`. The *box norm* of `F : (∀ i, X i) → ℂ` is the
`2 ^ k`-th root of the real part of the box inner product of the constant family `fun _ ↦ F`.
For finite sets with uniform measures these are the box norms of Gowers, and the box inner
products of Green and Tao. Directional box norms and Gowers norms on a measured abelian group are
box norms of functions of the form `y ↦ f (x + y 0 + ⋯ + y (k - 1))`.

This file sets up the definitions and the computations that later inequalities run on:

* `TauCeti.MeasureTheory.boxInner_update_smul`, `TauCeti.MeasureTheory.boxInner_update_add`: the
  box inner product is additive in each `F ω`, and linear or conjugate-linear according to the
  parity of the weight of `ω`;
* `TauCeti.MeasureTheory.boxInner_conj`, `TauCeti.MeasureTheory.boxInner_smul`: conjugating
  every member of a family conjugates its box inner product, and in positive dimension scaling
  every member by `c` scales it by `‖c‖ ^ 2 ^ k`;
* `TauCeti.MeasureTheory.boxInner_add`: the **multilinear expansion** of the box inner product of
  a sum of two families into the `2 ^ (2 ^ k)` box inner products of their mixtures;
* `TauCeti.MeasureTheory.boxInner_eq_integral_boxInner`: **splitting off the first
  coordinate**, the box inner product in dimension `k + 1` is the average over pairs `(a, a')`
  of first coordinates of a box inner product in dimension `k`, of the family
  `y ↦ F (Fin.cons false ω) (Fin.cons a y) * conj (F (Fin.cons true ω) (Fin.cons a' y))`,
  which is integrable in `(a, a')` (`TauCeti.MeasureTheory.integrable_boxInner_cons`);
* `TauCeti.MeasureTheory.boxInner_eq_integral_mul_conj`: integrating out the first coordinate
  instead writes it as an average, over the boxes of the other coordinates, of `A * conj B`,
  where `A` and `B` are first-coordinate averages built from the halves
  `F (Fin.cons false ·)` and `F (Fin.cons true ·)` of the family;
* `TauCeti.MeasureTheory.boxInner_const_eq_integral_norm_sq`,
  `TauCeti.MeasureTheory.re_boxInner_const_nonneg`, `TauCeti.MeasureTheory.im_boxInner_const`:
  for a constant family `A = B`, so the box inner product is an average of squared norms; for
  σ-finite `μ i`, in every positive dimension it is real and nonnegative, with no integrability
  assumption;
* `TauCeti.MeasureTheory.boxNorm_pow_eq_integral_boxNorm_pow`: the **inductive formula**
  `boxNorm μ F ^ 2 ^ (k + 1) = ∫∫ boxNorm (Fin.tail μ) (F (a, ·) * conj (F (a', ·))) ^ 2 ^ k`;
* `TauCeti.MeasureTheory.boxNorm_eq_norm_integral`: in dimension one,
  `boxNorm μ F = ‖∫ F dP‖`.

Theorems about integrals over the box assume that the functions lie in `L^(2 ^ k)(P)`, which by
Hölder's inequality makes every product over the cube integrable
(`TauCeti.DiscreteCube.integrable_prod_conjPow_select`).

## References

* W. T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B: Definition B.1 and (B.2).
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

section Defs

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]

/-- The **box inner product** of a family `F` of functions on `∀ i, X i` indexed by the vertices of
the cube `Fin k → Bool`: the integral, over two independent points `x⁰, x¹` of the product
measure `Measure.pi μ`, of `∏ ω, conjPow ω (F ω (select ω x⁰ x¹))`. -/
noncomputable def boxInner (μ : ∀ i, Measure (X i)) (F : (Fin k → Bool) → (∀ i, X i) → ℂ) : ℂ :=
  ∫ x : (∀ i, X i) × (∀ i, X i), ∏ ω, conjPow ω (F ω (select ω x.1 x.2))
    ∂((Measure.pi μ).prod (Measure.pi μ))

/-- The **box norm** of `F : (∀ i, X i) → ℂ`: the `2 ^ k`-th root of the real part of the box
inner product of the constant family `fun _ ↦ F`. In positive dimension and for σ-finite `μ i`,
that inner product is real and nonnegative (`TauCeti.MeasureTheory.ofReal_boxNorm_pow_eq_boxInner`).
-/
noncomputable def boxNorm (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℂ) : ℝ :=
  (boxInner μ fun _ ↦ F).re ^ ((2 ^ k : ℝ)⁻¹)

variable (μ : ∀ i, Measure (X i))

theorem boxInner_def (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ F = ∫ x : (∀ i, X i) × (∀ i, X i), ∏ ω, conjPow ω (F ω (select ω x.1 x.2))
      ∂((Measure.pi μ).prod (Measure.pi μ)) :=
  (rfl)

theorem boxNorm_def (F : (∀ i, X i) → ℂ) :
    boxNorm μ F = (boxInner μ fun _ ↦ F).re ^ ((2 ^ k : ℝ)⁻¹) :=
  (rfl)

omit [∀ i, MeasurableSpace (X i)] in
/-- Replacing the function at the vertex `ω` by `G` replaces the factor at `ω` of the product
over the cube. -/
private theorem prod_conjPow_update (F : (Fin k → Bool) → (∀ i, X i) → ℂ) (ω : Fin k → Bool)
    (G : (∀ i, X i) → ℂ) (x : (∀ i, X i) × (∀ i, X i)) :
    ∏ ω', conjPow ω' (Function.update F ω G ω' (select ω' x.1 x.2)) =
      conjPow ω (G (select ω x.1 x.2)) *
        ∏ ω' ∈ univ \ {ω}, conjPow ω' (F ω' (select ω' x.1 x.2)) := by
  have h : (fun ω' ↦ conjPow ω' (Function.update F ω G ω' (select ω' x.1 x.2))) =
      Function.update (fun ω' ↦ conjPow ω' (F ω' (select ω' x.1 x.2))) ω
        (conjPow ω (G (select ω x.1 x.2))) :=
    funext <| Function.apply_update
      (fun ω' (H : (∀ i, X i) → ℂ) ↦ conjPow ω' (H (select ω' x.1 x.2))) F ω G
  rw [h, prod_update_of_mem (mem_univ ω)]

/-- Scaling the function at the vertex `ω` by `c` scales the box inner product by `conjPow ω c`:
the box inner product is linear in `F ω` when the weight of `ω` is even and conjugate-linear when
it is odd. -/
theorem boxInner_update_smul (F : (Fin k → Bool) → (∀ i, X i) → ℂ) (ω : Fin k → Bool)
    (G : (∀ i, X i) → ℂ) (c : ℂ) :
    boxInner μ (Function.update F ω (c • G)) =
      conjPow ω c * boxInner μ (Function.update F ω G) := by
  simp only [boxInner, ← integral_const_mul, prod_conjPow_update, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_assoc]

/-- Conjugating every member of a family conjugates its box inner product. -/
theorem boxInner_conj (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω x ↦ conj (F ω x)) = conj (boxInner μ F) := by
  simp only [boxInner_def, ← integral_conj, map_prod, conjPow_conj]

/-- In positive dimension, scaling every member of a family by `c` scales its box inner product
by `‖c‖ ^ 2 ^ k`. -/
theorem boxInner_smul (hk : k ≠ 0) (c : ℂ) (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ (fun ω ↦ c • F ω) = ((‖c‖ ^ 2 ^ k : ℝ) : ℂ) * boxInner μ F := by
  simp only [boxInner_def, Pi.smul_apply, smul_eq_mul, map_mul, prod_mul_distrib,
    prod_conjPow_eq_norm_pow hk, integral_const_mul]

end Defs

section Additive

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- The box inner product is additive in the function at each vertex, when all the functions
involved lie in `L^(2 ^ k)`. -/
theorem boxInner_update_add {F : (Fin k → Bool) → (∀ i, X i) → ℂ} (ω : Fin k → Bool)
    {G₁ G₂ : (∀ i, X i) → ℂ} (hF : ∀ ω', ω' ≠ ω → MemLp (F ω') (2 ^ k) (Measure.pi μ))
    (hG₁ : MemLp G₁ (2 ^ k) (Measure.pi μ)) (hG₂ : MemLp G₂ (2 ^ k) (Measure.pi μ)) :
    boxInner μ (Function.update F ω (G₁ + G₂)) =
      boxInner μ (Function.update F ω G₁) + boxInner μ (Function.update F ω G₂) := by
  have hint (G : (∀ i, X i) → ℂ) (hG : MemLp G (2 ^ k) (Measure.pi μ)) :=
    integrable_prod_conjPow_select (Fintype.card_fin k) (F := Function.update F ω G) fun ω' ↦ by
      rcases eq_or_ne ω' ω with rfl | h
      · simpa using hG
      · simpa [h] using hF ω' h
  simp only [boxInner]
  rw [← integral_add (hint G₁ hG₁) (hint G₂ hG₂)]
  simp only [prod_conjPow_update, Pi.add_apply, map_add, add_mul]

/-- **The multilinear expansion of the box inner product.** For families `F` and `G` in
`L^(2 ^ k)`, the box inner product of the family `F + G` is the sum, over the ways `S` of choosing
at each vertex `ω` between `F ω` and `G ω`, of the box inner products of the resulting families. -/
theorem boxInner_add {F G : (Fin k → Bool) → (∀ i, X i) → ℂ}
    (hF : ∀ ω, MemLp (F ω) (2 ^ k) (Measure.pi μ))
    (hG : ∀ ω, MemLp (G ω) (2 ^ k) (Measure.pi μ)) :
    boxInner μ (fun ω ↦ F ω + G ω) =
      ∑ S : (Fin k → Bool) → Bool, boxInner μ fun ω ↦ if S ω then G ω else F ω := by
  have hFG (S : (Fin k → Bool) → Bool) (ω : Fin k → Bool) :
      MemLp (if S ω then G ω else F ω) (2 ^ k) (Measure.pi μ) := by
    split_ifs
    exacts [hG ω, hF ω]
  simp only [boxInner_def]
  rw [← integral_finsetSum _ fun S _ ↦ integrable_prod_conjPow_select (Fintype.card_fin k)
    (hFG S)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  calc ∏ ω, conjPow ω ((F ω + G ω) (select ω x.1 x.2))
      = ∏ ω, ∑ b : Bool, conjPow ω ((if b then G ω else F ω) (select ω x.1 x.2)) := by
        simp [add_comm]
    _ = _ := Fintype.prod_sum _

end Additive

section Split

/-! ### Splitting off the first coordinate -/

variable {k : ℕ} {X : Fin (k + 1) → Type*}

/-- Splitting a box along its first coordinate: the product over the cube `Fin (k + 1) → Bool` at
the box spanned by `Fin.cons a y` and `Fin.cons a' y'` is the product over the half
`Fin.cons false ω` at first coordinate `a`, times the conjugate of the product over the half
`Fin.cons true ω` at first coordinate `a'`, both at the vertices of the box spanned by `y, y'`. -/
private theorem prod_conjPow_select_cons (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (a a' : X 0) (y y' : ∀ i : Fin k, X i.succ) :
    ∏ ω, conjPow ω (F ω (select ω (Fin.cons a y) (Fin.cons a' y'))) =
      (∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y y')))) *
        conj (∏ ω : Fin k → Bool,
          conjPow ω (F (Fin.cons true ω) (Fin.cons a' (select ω y y')))) := by
  rw [DiscreteCube.prod_cons, map_prod]
  simp [select_cons, conjPow_cons]

/-- The same splitting, with the two halves combined vertex by vertex into the family
`y ↦ F (Fin.cons false ω) (Fin.cons a y) * conj (F (Fin.cons true ω) (Fin.cons a' y))`. -/
private theorem prod_conjPow_select_cons' (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (a a' : X 0) (y y' : ∀ i : Fin k, X i.succ) :
    ∏ ω, conjPow ω (F ω (select ω (Fin.cons a y) (Fin.cons a' y'))) =
      ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y y')) *
        conj (F (Fin.cons true ω) (Fin.cons a' (select ω y y')))) := by
  rw [prod_conjPow_select_cons, map_prod, ← prod_mul_distrib]
  simp [map_mul]

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- `Measure.measurePreserving_finCons_prod` for the family `μ`, written as
`Fin.cons (μ 0) (Fin.tail μ)`. -/
private theorem measurePreserving_cons_cons :
    MeasurePreserving
      (fun z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) ↦
        ((Fin.cons z.1.1 z.2.1 : ∀ i, X i), (Fin.cons z.1.2 z.2.2 : ∀ i, X i)))
      (((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  simpa only [Fin.cons_self_tail] using Measure.measurePreserving_finCons_prod (μ 0) (Fin.tail μ)

/-- An integrable function over the box space is integrable after prepending first
coordinates. -/
private theorem integrable_comp_cons_cons {g : (∀ i, X i) × (∀ i, X i) → ℂ}
    (hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) ↦
        g (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2))
      (((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ)))) :=
  (measurePreserving_cons_cons μ).integrable_comp_of_integrable hg

/-- The integral over the box space as an integral over the product of the space of pairs of
first coordinates and the space of pairs of remaining coordinates. -/
private theorem integral_eq_integral_cons_cons {g : (∀ i, X i) × (∀ i, X i) → ℂ}
    (hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ x, g x ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)),
        g (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2)
        ∂(((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ)))) := by
  have hΨ := measurePreserving_cons_cons μ
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable]
  rw [hΨ.map_eq]
  exact hg.aestronglyMeasurable

/-- Splitting off the first coordinate, with the pair `(a, a')` of first coordinates outside, for
an integrable integrand. -/
private theorem boxInner_eq_integral_boxInner_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ F = ∫ a : X 0 × X 0, boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))
      ∂((μ 0).prod (μ 0)) := by
  rw [boxInner, integral_eq_integral_cons_cons μ hF,
    integral_prod _ (integrable_comp_cons_cons μ hF)]
  simp only [boxInner, prod_conjPow_select_cons']

/-- For an integrable integrand, the box inner products in the remaining coordinates of the
families obtained by fixing the pair `(a, a')` of first coordinates are integrable in `(a, a')`. -/
private theorem integrable_boxInner_cons_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun a : X 0 × X 0 ↦ boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y))))
      ((μ 0).prod (μ 0)) := by
  refine ((integrable_comp_cons_cons μ hF).integral_prod_left).congr (ae_of_all _ fun a ↦ ?_)
  simp only [boxInner, prod_conjPow_select_cons']

/-- Splitting off the first coordinate, with the pair `(a, a')` of first coordinates inside, for
an integrable integrand. -/
private theorem boxInner_eq_integral_mul_conj_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ F = ∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0) *
      conj (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons true ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0)
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) := by
  rw [boxInner, integral_eq_integral_cons_cons μ hF,
    integral_prod_symm _ (integrable_comp_cons_cons μ hF)]
  simp only [prod_conjPow_select_cons, ← integral_conj, ← integral_prod_mul]

/-- For a constant family and an integrable integrand, the box inner product is the average over
the boxes of the remaining coordinates of the squared norm of a first-coordinate average. -/
private theorem boxInner_const_eq_integral_norm_sq_of_integrable (F : (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω : Fin (k + 1) → Bool, conjPow ω (F (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ (fun _ ↦ F) = ((∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ ^ 2
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) : ℝ) : ℂ) := by
  rw [boxInner_eq_integral_mul_conj_of_integrable μ _ hF, ← integral_complex_ofReal]
  simp only [Complex.mul_conj', Complex.ofReal_pow]

/-- In dimension `k + 1`, the box inner product of a constant family is a nonnegative real number:
an average of squared norms when the integrand is integrable, and `0` otherwise. No integrability
is assumed. -/
private theorem exists_nonneg_boxInner_const_eq_ofReal_succ (F : (∀ i, X i) → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ boxInner μ (fun _ ↦ F) = r := by
  by_cases hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω : Fin (k + 1) → Bool, conjPow ω (F (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))
  · exact ⟨_, integral_nonneg fun _ ↦ by positivity,
      boxInner_const_eq_integral_norm_sq_of_integrable μ F hF⟩
  · exact ⟨0, le_rfl, by rw [boxInner, integral_undef hF, Complex.ofReal_zero]⟩

section Probability

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **Splitting off the first coordinate.** For functions in `L^(2 ^ (k + 1))`, the box inner
product in dimension `k + 1` is the average, over pairs `(a, a')` of first coordinates, of the box
inner product in the remaining `k` coordinates of the family whose function at `ω` is
`y ↦ F (Fin.cons false ω) (Fin.cons a y) * conj (F (Fin.cons true ω) (Fin.cons a' y))`. -/
theorem boxInner_eq_integral_boxInner (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ F = ∫ a : X 0 × X 0, boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))
      ∂((μ 0).prod (μ 0)) :=
  boxInner_eq_integral_boxInner_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- For functions in `L^(2 ^ (k + 1))`, the box inner product in the remaining `k` coordinates of
the family whose function at `ω` is
`y ↦ F (Fin.cons false ω) (Fin.cons a y) * conj (F (Fin.cons true ω) (Fin.cons a' y))` is
integrable in the pair `(a, a')` of first coordinates. -/
theorem integrable_boxInner_cons (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    Integrable (fun a : X 0 × X 0 ↦ boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y))))
      ((μ 0).prod (μ 0)) :=
  integrable_boxInner_cons_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- **Integrating out the first coordinate.** For functions in `L^(2 ^ (k + 1))`, the box inner
product in dimension `k + 1` is the average, over the boxes spanned by two points `y, y'` of the
remaining coordinates, of `A * conj B`, where `A` and `B` are the averages over the first
coordinate `a` of the products over the cube `Fin k → Bool` of the halves
`F (Fin.cons false ω)` and `F (Fin.cons true ω)` of the family, evaluated at
`Fin.cons a (select ω y y')`. -/
theorem boxInner_eq_integral_mul_conj (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ F = ∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0) *
      conj (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons true ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0)
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) :=
  boxInner_eq_integral_mul_conj_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- For `F` in `L^(2 ^ (k + 1))`, the box inner product of the constant family `fun _ ↦ F` is the
average, over the boxes spanned by two points `y, y'` of the remaining coordinates, of the squared
norm of the average over the first coordinate `a` of
`∏ ω, conjPow ω (F (Fin.cons a (select ω y y')))`. -/
theorem boxInner_const_eq_integral_norm_sq (F : (∀ i, X i) → ℂ)
    (hF : MemLp F (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ (fun _ ↦ F) = ((∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ ^ 2
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) : ℝ) : ℂ) :=
  boxInner_const_eq_integral_norm_sq_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) fun _ ↦ hF)

end Probability

end Split

section Positivity

/-! ### Positivity and the box norm -/

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)]

/-- In positive dimension, the box inner product of a constant family has nonnegative real part.
No integrability is assumed. -/
theorem re_boxInner_const_nonneg (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    0 ≤ (boxInner μ fun _ ↦ F).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, hr, h⟩ := exists_nonneg_boxInner_const_eq_ofReal_succ μ F
  rwa [h, Complex.ofReal_re]

/-- In positive dimension, the box inner product of a constant family is real. No integrability
is assumed. -/
theorem im_boxInner_const (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    (boxInner μ fun _ ↦ F).im = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, -, h⟩ := exists_nonneg_boxInner_const_eq_ofReal_succ μ F
  rw [h, Complex.ofReal_im]

/-- In positive dimension, the box norm is nonnegative. -/
theorem boxNorm_nonneg (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) : 0 ≤ boxNorm μ F :=
  Real.rpow_nonneg (re_boxInner_const_nonneg μ hk F) _

/-- The `2 ^ k`-th power of the box norm is the real part of the box inner product of the
constant family. In dimension `0` the root is the first power, so no positivity is needed
there. -/
theorem boxNorm_pow_eq_re_boxInner (F : (∀ i, X i) → ℂ) :
    boxNorm μ F ^ 2 ^ k = (boxInner μ fun _ ↦ F).re := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [boxNorm]
  rw [boxNorm, ← Real.rpow_mul_natCast (re_boxInner_const_nonneg μ hk F)]
  simp

/-- In positive dimension, the `2 ^ k`-th power of the box norm is the box inner product of the
constant family. -/
theorem ofReal_boxNorm_pow_eq_boxInner (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    ((boxNorm μ F ^ 2 ^ k : ℝ) : ℂ) = boxInner μ fun _ ↦ F := by
  rw [boxNorm_pow_eq_re_boxInner, Complex.ext_iff]
  simp [im_boxInner_const μ hk F]

end Positivity

section Inductive

/-! ### The inductive formula -/

variable {k : ℕ} {X : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **The inductive formula for box norms.** For `F` in `L^(2 ^ (k + 1))`, the `2 ^ (k + 1)`-th
power of the box norm of `F` is the average, over pairs `(a, a')` of first coordinates, of the
`2 ^ k`-th power of the box norm in the remaining coordinates of
`y ↦ F (Fin.cons a y) * conj (F (Fin.cons a' y))`. -/
theorem boxNorm_pow_eq_integral_boxNorm_pow (F : (∀ i, X i) → ℂ)
    (hF : MemLp F (2 ^ (k + 1)) (Measure.pi μ)) :
    boxNorm μ F ^ 2 ^ (k + 1) = ∫ a : X 0 × X 0,
      boxNorm (Fin.tail μ) (fun y ↦ F (Fin.cons a.1 y) * conj (F (Fin.cons a.2 y))) ^ 2 ^ k
      ∂((μ 0).prod (μ 0)) := by
  simp_rw [boxNorm_pow_eq_re_boxInner]
  rw [boxInner_eq_integral_boxInner μ _ fun _ ↦ hF]
  exact (integral_re (integrable_boxInner_cons μ _ fun _ ↦ hF)).symm

end Inductive

section DimensionOne

/-! ### Dimension one -/

variable {X : Fin 1 → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)]

omit [∀ i, MeasurableSpace (X i)] in
/-- In dimension one, the product over the cube at the box spanned by `x⁰, x¹` is
`F x⁰ * conj (F x¹)`. -/
private theorem prod_conjPow_select_fin_one (F : (∀ i, X i) → ℂ) (x₀ x₁ : ∀ i, X i) :
    ∏ ω : Fin 1 → Bool, conjPow ω (F (select ω x₀ x₁)) = F x₀ * conj (F x₁) := by
  have h (b : Bool) (ω : Fin 0 → Bool) :
      select (Fin.cons b ω : Fin 1 → Bool) x₀ x₁ = bif b then x₁ else x₀ := by
    ext i
    cases b <;> simp [select_apply, Fin.fin_one_eq_zero i]
  rw [DiscreteCube.prod_cons, Fintype.prod_subsingleton _ 0, Fintype.prod_subsingleton _ 0]
  simp only [h, conjPow_cons, conjPow_zero, Bool.cond_false, Bool.cond_true, Bool.false_eq_true,
    ↓reduceIte]

/-- In dimension one, the box inner product of a constant family is `‖∫ F‖ ^ 2`. No integrability
is assumed. -/
theorem boxInner_const_eq_norm_integral_sq (F : (∀ i, X i) → ℂ) :
    boxInner μ (fun _ ↦ F) = ((‖∫ x, F x ∂Measure.pi μ‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_prod_mul (μ := Measure.pi μ) (ν := Measure.pi μ) F fun x ↦ conj (F x)
  simp only [boxInner, prod_conjPow_select_fin_one, h, integral_conj, RCLike.mul_conj]
  simp

/-- In dimension one, the box norm of `F` is the norm of its integral. -/
theorem boxNorm_eq_norm_integral (F : (∀ i, X i) → ℂ) :
    boxNorm μ F = ‖∫ x, F x ∂Measure.pi μ‖ := by
  rw [boxNorm, boxInner_const_eq_norm_integral_sq, Complex.ofReal_re,
    show ((2 : ℝ) ^ 1)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) two_ne_zero

end DimensionOne

end TauCeti.MeasureTheory
