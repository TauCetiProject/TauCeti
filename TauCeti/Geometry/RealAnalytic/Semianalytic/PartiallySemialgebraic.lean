/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Basic
import TauCeti.Algebra.MvPolynomial.AffineMap

/-!
# Partially semialgebraic sets

Write points of `E × (ι → ℝ)` as `(u, x)`, with *base point* `u` in a real normed space `E` and
*fibre coordinates* `x`. Following Łojasiewicz, a set `s ⊆ E × (ι → ℝ)` is *partially
semialgebraic* (with respect to the fibre coordinates) if every base point `u₀` has a neighbourhood
`U` such that, over `U`, the set `s` is a finite Boolean combination of the zero sets and positivity
sets of functions `(u, x) ↦ ∑ₘ aₘ(u) xᵐ` that are polynomial in `x` with coefficients `aₘ` analytic
on `U`. The neighbourhood is taken in the base only: the description holds on the whole cylinder
`U × (ι → ℝ)`, so it is semialgebraic in the fibre direction, uniformly over `U`.

In Łojasiewicz's triangulation of semianalytic sets this class controls the vertical direction:
bounded semianalytic sets with a nonsingular vertical direction are shown there to be partially
semialgebraic, through their local Weierstrass polynomial descriptions, and property (A) of the
triangulating homeomorphism asks that its graph be partially semialgebraic with respect to the
source coordinates. This file develops the closure properties that follow directly from the
definition. Closure under projection along the fibre needs quantifier elimination with
parameters; it is proved in
`TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic.Projection` from the
substitution lemma `TauCeti.IsSemialgebraic.isAnalyticCoeffBooleanCombination_preimage_sumElim`
below.

## Main declarations

* `TauCeti.IsAnalyticCoeffPolynomialOn U f`: `f (u, x)` is a polynomial in `x` with coefficients
  analytic on `U`.
* `TauCeti.IsAnalyticCoeffBooleanCombination U t`: `t` is a finite Boolean combination of the zero
  sets and positivity sets of such functions.
* `TauCeti.PartiallySemialgebraicAt s u`: `s` is partially semialgebraic over the base point `u`.
* `TauCeti.IsPartiallySemialgebraic s`: `s` is partially semialgebraic over every base point.

## Main results

* Finite Boolean operations: `TauCeti.isSetAlgebra_setOf_partiallySemialgebraicAt` and
  `TauCeti.isSetAlgebra_setOf_isPartiallySemialgebraic`, with the named consequences, and
  `LocallyFinite.isPartiallySemialgebraic_iUnion` for families whose projections to the base are
  locally finite.
* `TauCeti.PartiallySemialgebraicAt.exists_subset`: a presentation exists over every sufficiently
  small neighbourhood of the base point.
* `TauCeti.PartiallySemialgebraicAt.preimage_prodMap` and
  `TauCeti.IsPartiallySemialgebraic.preimage_prodMap`: preimages under analytic changes of the
  base.
* `TauCeti.PartiallySemialgebraicAt.preimage_fiberwise` and
  `TauCeti.IsPartiallySemialgebraic.preimage_fiberwise`: preimages under changes of the fibre
  coordinates that are polynomial in the fibre with analytic coefficients
  (`TauCeti.IsAnalyticCoeffPolynomialOn.comp_fiberwise`), and in particular
  `TauCeti.IsPartiallySemialgebraic.preimage_affineMap` and
  `TauCeti.IsPartiallySemialgebraic.image_affineEquiv` for affine changes of the fibre. With the
  analytic changes of the base, this gives invariance under affine changes of the base and of the
  fibre separately (not under affine changes mixing them), so the graph of a map stays partially
  semialgebraic under such changes of the coordinates of its source and target.
* `TauCeti.IsSemianalytic.isPartiallySemialgebraic_preimage_fst` and
  `TauCeti.IsSemialgebraic.isPartiallySemialgebraic_preimage_snd`: cylinders over semianalytic sets
  of the base and over semialgebraic sets of the fibre are partially semialgebraic.
* `TauCeti.IsSemianalytic.isPartiallySemialgebraic_graphOn`: the graph of an analytic map over a
  semianalytic set, with the source as base and the target as fibre, is partially semialgebraic.
* `TauCeti.IsPartiallySemialgebraic.isSemialgebraic_preimage_prodMk`: every fibre of a partially
  semialgebraic set is semialgebraic.
* `TauCeti.IsPartiallySemialgebraic.isSemianalytic`: partially semialgebraic sets are semianalytic.
* `TauCeti.IsSemialgebraic.isAnalyticCoeffBooleanCombination_preimage_sumElim`: substituting
  analytic functions of the base for some of the coordinates of a semialgebraic set gives a Boolean
  combination of analytic-coefficient polynomial sign conditions.

## References

S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di Pisa
(3) 18 (1964), 449–474, §1, for partially semialgebraic sets and their closure properties.
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

/-! ### Polynomials in the fibre with analytic coefficients -/

/-- A function `f : E × (ι → ℝ) → ℝ` is a *polynomial in the fibre with coefficients analytic on
`U`* if `f (u, x) = ∑ₘ aₘ(u) xᵐ` for finitely many real functions `aₘ` analytic on `U`. The
polynomial is recorded as `P : MvPolynomial ι (E → ℝ)`, evaluated at `(u, x)` by evaluating its
coefficients at `u` and its variables at `x`. -/
def IsAnalyticCoeffPolynomialOn (U : Set E) (f : E × (ι → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial ι (E → ℝ), (∀ m, AnalyticOnNhd ℝ (P.coeff m) U) ∧
    ∀ p, f p = P.eval₂ (Pi.evalRingHom (fun _ : E => ℝ) p.1) p.2

/-- A function is a polynomial in the fibre with coefficients analytic on `U` if and only if it is
the evaluation of a polynomial whose coefficients are analytic on `U`. -/
theorem isAnalyticCoeffPolynomialOn_def {U : Set E} {f : E × (ι → ℝ) → ℝ} :
    IsAnalyticCoeffPolynomialOn U f ↔ ∃ P : MvPolynomial ι (E → ℝ),
      (∀ m, AnalyticOnNhd ℝ (P.coeff m) U) ∧
        ∀ p, f p = P.eval₂ (Pi.evalRingHom (fun _ : E => ℝ) p.1) p.2 :=
  Iff.rfl

/-- The evaluation of a polynomial whose coefficients are analytic on `U` is a polynomial in the
fibre with coefficients analytic on `U`. -/
theorem isAnalyticCoeffPolynomialOn_eval₂ {U : Set E} (P : MvPolynomial ι (E → ℝ))
    (hP : ∀ m, AnalyticOnNhd ℝ (P.coeff m) U) :
    IsAnalyticCoeffPolynomialOn U fun p => P.eval₂ (Pi.evalRingHom (fun _ : E => ℝ) p.1) p.2 :=
  ⟨P, hP, fun _ => rfl⟩

/-- A function of the base point alone, analytic on `U`, is a polynomial in the fibre (of degree
zero) with coefficients analytic on `U`. -/
theorem _root_.AnalyticOnNhd.isAnalyticCoeffPolynomialOn_comp_fst {U : Set E} {a : E → ℝ}
    (ha : AnalyticOnNhd ℝ a U) :
    IsAnalyticCoeffPolynomialOn (ι := ι) U fun p => a p.1 := by
  classical
  refine ⟨C a, fun m => ?_, fun p => by simp⟩
  rw [coeff_C]
  split_ifs
  exacts [ha, analyticOnNhd_const]

/-- A real polynomial in the fibre coordinates alone is a polynomial in the fibre with coefficients
analytic on every set. -/
theorem isAnalyticCoeffPolynomialOn_eval_snd (U : Set E) (q : MvPolynomial ι ℝ) :
    IsAnalyticCoeffPolynomialOn U fun p : E × (ι → ℝ) => eval p.2 q := by
  refine ⟨q.map (algebraMap ℝ (E → ℝ)), fun m => ?_, fun p => ?_⟩
  · rw [coeff_map, Pi.algebraMap_def]
    exact analyticOnNhd_const
  · have h : (Pi.evalRingHom (fun _ : E => ℝ) p.1).comp (algebraMap ℝ (E → ℝ)) = RingHom.id ℝ :=
      RingHom.ext fun _ => by simp
    rw [eval₂_map, h, eval₂_id]

namespace IsAnalyticCoeffPolynomialOn

variable {U V : Set E} {f : E × (ι → ℝ) → ℝ}

/-- A polynomial in the fibre with coefficients analytic on `U` also has coefficients analytic on
every smaller set. -/
theorem mono (hf : IsAnalyticCoeffPolynomialOn U f) (hVU : V ⊆ U) :
    IsAnalyticCoeffPolynomialOn V f :=
  let ⟨P, hP, hfP⟩ := hf
  ⟨P, fun m => (hP m).mono hVU, hfP⟩

/-- Precomposing a polynomial in the fibre with an analytic change `g` of the base point, which maps
`V` into `U`, gives a polynomial in the fibre with coefficients analytic on `V`. -/
theorem comp_prodMap (hf : IsAnalyticCoeffPolynomialOn U f) {V : Set F} {g : F → E}
    (hg : AnalyticOnNhd ℝ g V) (hgVU : MapsTo g V U) :
    IsAnalyticCoeffPolynomialOn V (f ∘ Prod.map g id) := by
  obtain ⟨P, hP, hfP⟩ := hf
  let φ : (E → ℝ) →+* (F → ℝ) := RingHom.pi fun y => Pi.evalRingHom (fun _ : E => ℝ) (g y)
  refine ⟨P.map φ, fun m => ?_, fun p => ?_⟩
  · rw [coeff_map]
    exact (hP m).comp hg hgVU
  · have h : (Pi.evalRingHom (fun _ : F => ℝ) p.1).comp φ =
        Pi.evalRingHom (fun _ : E => ℝ) (Prod.map g id p).1 :=
      RingHom.ext fun _ => by simp [φ]
    rw [eval₂_map, h, Function.comp_apply, hfP, Prod.map_snd, id_eq]

/-- Over a fixed base point `u`, a polynomial in the fibre is a real polynomial in the fibre
coordinates. -/
theorem exists_eval_eq (hf : IsAnalyticCoeffPolynomialOn U f) (u : E) :
    ∃ q : MvPolynomial ι ℝ, ∀ x, f (u, x) = eval x q := by
  obtain ⟨P, -, hfP⟩ := hf
  exact ⟨P.map (Pi.evalRingHom (fun _ : E => ℝ) u), fun x => by rw [hfP, eval_map]⟩

/-- A polynomial in the fibre with coefficients analytic on `U` is analytic on the cylinder
`U × (ι → ℝ)`. -/
theorem analyticOnNhd [Fintype ι] (hf : IsAnalyticCoeffPolynomialOn U f) :
    AnalyticOnNhd ℝ f (Prod.fst ⁻¹' U) := by
  obtain ⟨P, hP, hfP⟩ := hf
  have hfP' : f = ∑ d ∈ P.support, fun p => P.coeff d p.1 * ∏ i, p.2 i ^ d i := by
    ext p
    simp only [Finset.sum_apply, hfP, eval₂_eq', Pi.evalRingHom_apply]
  rw [hfP']
  refine Finset.analyticOnNhd_sum _ fun d _ p hp => ?_
  have hcoord (i : ι) : AnalyticAt ℝ (fun q : E × (ι → ℝ) => q.2 i) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _).comp analyticAt_snd
  exact ((hP d p.1 hp).comp analyticAt_fst).mul
    (Finset.analyticAt_fun_prod _ fun i _ => (hcoord i).pow _)

/-- The sum of two polynomials in the fibre with coefficients analytic on `U` is one. -/
protected theorem add {g : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn U f)
    (hg : IsAnalyticCoeffPolynomialOn U g) : IsAnalyticCoeffPolynomialOn U fun p => f p + g p := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  refine ⟨P + Q, fun m => ?_, fun p => by simp [hfP, hgQ]⟩
  simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using (hP m).add (hQ m)

/-- The product of two polynomials in the fibre with coefficients analytic on `U` is one. -/
protected theorem mul {g : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn U f)
    (hg : IsAnalyticCoeffPolynomialOn U g) : IsAnalyticCoeffPolynomialOn U fun p => f p * g p := by
  classical
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  refine ⟨P * Q, fun m => ?_, fun p => by simp [hfP, hgQ]⟩
  rw [coeff_mul]
  exact Finset.analyticOnNhd_sum _ fun d _ => (hP d.1).mul (hQ d.2)

/-- A power of a polynomial in the fibre with coefficients analytic on `U` is one. -/
protected theorem pow (hf : IsAnalyticCoeffPolynomialOn U f) (n : ℕ) :
    IsAnalyticCoeffPolynomialOn U fun p => f p ^ n := by
  induction n with
  | zero => simpa using (analyticOnNhd_const (v := (1 : ℝ))).isAnalyticCoeffPolynomialOn_comp_fst
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- A finite sum of polynomials in the fibre with coefficients analytic on `U` is one. -/
protected theorem sum {α : Type*} (s : Finset α) {f : α → E × (ι → ℝ) → ℝ}
    (hf : ∀ a ∈ s, IsAnalyticCoeffPolynomialOn U (f a)) :
    IsAnalyticCoeffPolynomialOn U fun p => ∑ a ∈ s, f a p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const (v := (0 : ℝ))).isAnalyticCoeffPolynomialOn_comp_fst
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- A finite product of polynomials in the fibre with coefficients analytic on `U` is one. -/
protected theorem prod {α : Type*} (s : Finset α) {f : α → E × (ι → ℝ) → ℝ}
    (hf : ∀ a ∈ s, IsAnalyticCoeffPolynomialOn U (f a)) :
    IsAnalyticCoeffPolynomialOn U fun p => ∏ a ∈ s, f a p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const (v := (1 : ℝ))).isAnalyticCoeffPolynomialOn_comp_fst
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- **Polynomial changes of the fibre coordinates.** Substituting, for the fibre coordinates of a
polynomial in the fibre with coefficients analytic on `U`, polynomials `g i` in new fibre
coordinates with coefficients analytic on `U` gives a polynomial in the new fibre coordinates with
coefficients analytic on `U`. The base point is unchanged, but the substituted coordinates may
depend analytically on it. -/
theorem comp_fiberwise {κ : Type*} (hf : IsAnalyticCoeffPolynomialOn U f)
    {g : ι → E × (κ → ℝ) → ℝ} (hg : ∀ i, IsAnalyticCoeffPolynomialOn U (g i)) :
    IsAnalyticCoeffPolynomialOn U fun p : E × (κ → ℝ) => f (p.1, fun i => g i p) := by
  obtain ⟨P, hP, hfP⟩ := hf
  -- Expand `P` into its monomials `P.coeff d u * ∏ i ∈ d.support, x i ^ d i`.
  have hexp : (fun p : E × (κ → ℝ) => f (p.1, fun i => g i p)) = fun p =>
      ∑ d ∈ P.support, P.coeff d p.1 * ∏ i ∈ d.support, g i p ^ d i := by
    ext p
    simp only [hfP, eval₂_eq, Pi.evalRingHom_apply]
  rw [hexp]
  exact .sum _ fun d _ => (hP d).isAnalyticCoeffPolynomialOn_comp_fst.mul
    (.prod _ fun i _ => (hg i).pow _)

/-- Selecting or repeating fibre coordinates preserves polynomial dependence on the fibre
with analytic coefficients. -/
theorem comp_snd {κ : Type*} (hf : IsAnalyticCoeffPolynomialOn U f) (r : ι → κ) :
    IsAnalyticCoeffPolynomialOn U (fun p : E × (κ → ℝ) => f (p.1, p.2 ∘ r)) := by
  simpa only [eval_X, Function.comp_def] using
    hf.comp_fiberwise fun i => isAnalyticCoeffPolynomialOn_eval_snd U (X (r i))

end IsAnalyticCoeffPolynomialOn

/-- Evaluating a real polynomial in the variables `A ⊕ ι` at the values `c u a` of functions
analytic on `U` and at the fibre coordinates gives a polynomial in the fibre with coefficients
analytic on `U`. -/
theorem isAnalyticCoeffPolynomialOn_eval_sumElim {A : Type*} {U : Set E} {c : E → A → ℝ}
    (hc : ∀ a, AnalyticOnNhd ℝ (c · a) U) (q : MvPolynomial (A ⊕ ι) ℝ) :
    IsAnalyticCoeffPolynomialOn U fun p : E × (ι → ℝ) => eval (Sum.elim (c p.1) p.2) q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [eval_C]
    exact analyticOnNhd_const.isAnalyticCoeffPolynomialOn_comp_fst
  | add q q' hq hq' =>
    simp only [map_add]
    exact hq.add hq'
  | mul_X q a hq =>
    simp only [map_mul, eval_X]
    rcases a with a | i
    · exact hq.mul (hc a).isAnalyticCoeffPolynomialOn_comp_fst
    · simpa using hq.mul (isAnalyticCoeffPolynomialOn_eval_snd U (X i))

/-! ### Finite Boolean combinations -/

/-- A set `t ⊆ E × (ι → ℝ)` is a *finite Boolean combination of analytic-coefficient polynomial
sign conditions on `U`* if it belongs to the algebra of sets generated by the zero sets
`{p | f p = 0}` and the positivity sets `{p | 0 < f p}` of the polynomials `f` in the fibre with
coefficients analytic on `U`. Only the part of `t` over `U` is meaningful. -/
def IsAnalyticCoeffBooleanCombination (U : Set E) (t : Set (E × (ι → ℝ))) : Prop :=
  t ∈ generateSetAlgebra
    ({t | ∃ f, IsAnalyticCoeffPolynomialOn U f ∧ t = {p | f p = 0}} ∪
      {t | ∃ f, IsAnalyticCoeffPolynomialOn U f ∧ t = {p | 0 < f p}})

/-- A set is a finite Boolean combination of analytic-coefficient polynomial sign conditions on `U`
if and only if it belongs to the algebra of sets generated by the zero sets and positivity sets of
the polynomials in the fibre with coefficients analytic on `U`. -/
theorem isAnalyticCoeffBooleanCombination_def {U : Set E} {t : Set (E × (ι → ℝ))} :
    IsAnalyticCoeffBooleanCombination U t ↔ t ∈ generateSetAlgebra
      ({t | ∃ f, IsAnalyticCoeffPolynomialOn U f ∧ t = {p | f p = 0}} ∪
        {t | ∃ f, IsAnalyticCoeffPolynomialOn U f ∧ t = {p | 0 < f p}}) :=
  Iff.rfl

/-- The zero set of a polynomial in the fibre with coefficients analytic on `U` is a Boolean
combination of analytic-coefficient polynomial sign conditions on `U`. -/
theorem IsAnalyticCoeffPolynomialOn.isAnalyticCoeffBooleanCombination_setOf_eq_zero {U : Set E}
    {f : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn U f) :
    IsAnalyticCoeffBooleanCombination U {p | f p = 0} :=
  self_subset_generateSetAlgebra (Or.inl ⟨f, hf, rfl⟩)

/-- The positivity set of a polynomial in the fibre with coefficients analytic on `U` is a Boolean
combination of analytic-coefficient polynomial sign conditions on `U`. -/
theorem IsAnalyticCoeffPolynomialOn.isAnalyticCoeffBooleanCombination_setOf_pos {U : Set E}
    {f : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn U f) :
    IsAnalyticCoeffBooleanCombination U {p | 0 < f p} :=
  self_subset_generateSetAlgebra (Or.inr ⟨f, hf, rfl⟩)

variable (ι) in
/-- The finite Boolean combinations of analytic-coefficient polynomial sign conditions on `U` form
an algebra of sets. -/
theorem isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination (U : Set E) :
    IsSetAlgebra {t : Set (E × (ι → ℝ)) | IsAnalyticCoeffBooleanCombination U t} :=
  isSetAlgebra_generateSetAlgebra

/-- The finite Boolean combinations of analytic-coefficient polynomial sign conditions on `U` form
the smallest algebra of sets containing the zero set and the positivity set of every polynomial in
the fibre with coefficients analytic on `U`. -/
theorem setOf_isAnalyticCoeffBooleanCombination_subset {U : Set E}
    {ℬ : Set (Set (E × (ι → ℝ)))} (hℬ : IsSetAlgebra ℬ)
    (pos : ∀ f, IsAnalyticCoeffPolynomialOn U f → {p | 0 < f p} ∈ ℬ) :
    {t | IsAnalyticCoeffBooleanCombination U t} ⊆ ℬ := by
  refine hℬ.generateSetAlgebra_subset <| union_subset (fun _ ⟨f, hf, h⟩ => ?_)
    (fun _ ⟨f, hf, h⟩ => h ▸ pos f hf)
  have hneg : IsAnalyticCoeffPolynomialOn U fun p => -1 * f p :=
    (analyticOnNhd_const (v := (-1 : ℝ))).isAnalyticCoeffPolynomialOn_comp_fst.mul hf
  have : {p | f p = 0} = ({p | 0 < f p} ∪ {p | 0 < -1 * f p})ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_lt]
    constructor
    · intro hp
      simp [hp]
    · rintro ⟨h₁, h₂⟩
      linarith
  exact h ▸ this ▸ hℬ.compl_mem ((hℬ.union_mem (pos f hf) (pos _ hneg)))

/-- The empty set is a Boolean combination of analytic-coefficient polynomial sign conditions. -/
@[simp]
theorem isAnalyticCoeffBooleanCombination_empty (U : Set E) :
    IsAnalyticCoeffBooleanCombination U (∅ : Set (E × (ι → ℝ))) :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).empty_mem

/-- The whole space is a Boolean combination of analytic-coefficient polynomial sign conditions. -/
@[simp]
theorem isAnalyticCoeffBooleanCombination_univ (U : Set E) :
    IsAnalyticCoeffBooleanCombination U (univ : Set (E × (ι → ℝ))) :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).univ_mem

namespace IsAnalyticCoeffBooleanCombination

variable {U V : Set E} {t t' : Set (E × (ι → ℝ))}

/-- The complement of a Boolean combination of analytic-coefficient polynomial sign conditions is
one. -/
theorem compl (ht : IsAnalyticCoeffBooleanCombination U t) :
    IsAnalyticCoeffBooleanCombination U tᶜ :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).compl_mem ht

/-- The union of two Boolean combinations of analytic-coefficient polynomial sign conditions is
one. -/
theorem union (ht : IsAnalyticCoeffBooleanCombination U t)
    (ht' : IsAnalyticCoeffBooleanCombination U t') :
    IsAnalyticCoeffBooleanCombination U (t ∪ t') :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).union_mem ht ht'

/-- The intersection of two Boolean combinations of analytic-coefficient polynomial sign conditions
is one. -/
theorem inter (ht : IsAnalyticCoeffBooleanCombination U t)
    (ht' : IsAnalyticCoeffBooleanCombination U t') :
    IsAnalyticCoeffBooleanCombination U (t ∩ t') :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).inter_mem ht ht'

/-- The difference of two Boolean combinations of analytic-coefficient polynomial sign conditions
is one. -/
theorem sdiff (ht : IsAnalyticCoeffBooleanCombination U t)
    (ht' : IsAnalyticCoeffBooleanCombination U t') :
    IsAnalyticCoeffBooleanCombination U (t \ t') :=
  (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).sdiff_mem ht ht'

/-- A finite union of Boolean combinations of analytic-coefficient polynomial sign conditions is
one. -/
protected theorem biUnion {κ : Type*} {I : Set κ} (hI : I.Finite) {t : κ → Set (E × (ι → ℝ))}
    (ht : ∀ i ∈ I, IsAnalyticCoeffBooleanCombination U (t i)) :
    IsAnalyticCoeffBooleanCombination U (⋃ i ∈ I, t i) := by
  simpa using (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).biUnion_mem
    hI.toFinset fun i hi => ht i (hI.mem_toFinset.1 hi)

/-- A finite intersection of Boolean combinations of analytic-coefficient polynomial sign
conditions is one. -/
protected theorem biInter {κ : Type*} {I : Set κ} (hI : I.Finite) {t : κ → Set (E × (ι → ℝ))}
    (ht : ∀ i ∈ I, IsAnalyticCoeffBooleanCombination U (t i)) :
    IsAnalyticCoeffBooleanCombination U (⋂ i ∈ I, t i) := by
  simpa using (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).biInter_mem
    hI.toFinset fun i hi => ht i (hI.mem_toFinset.1 hi)

/-- A Boolean combination of analytic-coefficient polynomial sign conditions on `U` is also one on
every smaller set `V ⊆ U`. -/
theorem mono (ht : IsAnalyticCoeffBooleanCombination U t) (hVU : V ⊆ U) :
    IsAnalyticCoeffBooleanCombination V t :=
  setOf_isAnalyticCoeffBooleanCombination_subset
    (isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι V)
    (fun _ hf => (hf.mono hVU).isAnalyticCoeffBooleanCombination_setOf_pos) ht

/-- The preimage of a Boolean combination of analytic-coefficient polynomial sign conditions on `U`
under an analytic change `g` of the base point, which maps `V` into `U`, is a Boolean combination of
analytic-coefficient polynomial sign conditions on `V`. -/
theorem preimage_prodMap (ht : IsAnalyticCoeffBooleanCombination U t) {V : Set F} {g : F → E}
    (hg : AnalyticOnNhd ℝ g V) (hgVU : MapsTo g V U) :
    IsAnalyticCoeffBooleanCombination V (Prod.map g id ⁻¹' t) :=
  setOf_isAnalyticCoeffBooleanCombination_subset
    ((isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι V).preimage (Prod.map g id))
    (fun _ hf => (hf.comp_prodMap hg hgVU).isAnalyticCoeffBooleanCombination_setOf_pos) ht

/-- **Polynomial changes of the fibre coordinates.** The preimage of a Boolean combination of
analytic-coefficient polynomial sign conditions on `U` under the map `(u, y) ↦ (u, g (u, y))`, whose
coordinates `g i` are polynomials in the fibre with coefficients analytic on `U`, is a Boolean
combination of analytic-coefficient polynomial sign conditions on `U`. -/
theorem preimage_fiberwise {κ : Type*} (ht : IsAnalyticCoeffBooleanCombination U t)
    {g : ι → E × (κ → ℝ) → ℝ} (hg : ∀ i, IsAnalyticCoeffPolynomialOn U (g i)) :
    IsAnalyticCoeffBooleanCombination U
      ((fun p : E × (κ → ℝ) => (p.1, fun i => g i p)) ⁻¹' t) :=
  setOf_isAnalyticCoeffBooleanCombination_subset
    ((isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination κ U).preimage
      (fun p : E × (κ → ℝ) => (p.1, fun i => g i p)))
    (fun _ hf => (hf.comp_fiberwise hg).isAnalyticCoeffBooleanCombination_setOf_pos) ht

/-- Pulling back a finite Boolean presentation by a reindexing of the fibre preserves it. -/
theorem preimage_comp_snd {κ : Type*} (ht : IsAnalyticCoeffBooleanCombination U t) (r : ι → κ) :
    IsAnalyticCoeffBooleanCombination U
      ((fun p : E × (κ → ℝ) => (p.1, p.2 ∘ r)) ⁻¹' t) := by
  simpa only [eval_X, Function.comp_def] using
    ht.preimage_fiberwise fun i => isAnalyticCoeffPolynomialOn_eval_snd U (X (r i))

/-- Over a fixed base point `u`, a Boolean combination of analytic-coefficient polynomial sign
conditions is a semialgebraic subset of the fibre. -/
theorem isSemialgebraic_preimage_prodMk (ht : IsAnalyticCoeffBooleanCombination U t) (u : E) :
    IsSemialgebraic (Prod.mk u ⁻¹' t) := by
  refine setOf_isAnalyticCoeffBooleanCombination_subset
    (isSetAlgebra_setOf_isSemialgebraic.preimage (Prod.mk u)) (fun f hf => ?_) ht
  obtain ⟨q, hq⟩ := hf.exists_eval_eq u
  simp only [mem_ofPred_eq, preimage_ofPred_eq, hq]
  exact isSemialgebraic_eval_pos q

/-- A Boolean combination of analytic-coefficient polynomial sign conditions on `U` is a Boolean
combination of analytic sign conditions on the cylinder `U × (ι → ℝ)`. -/
theorem isAnalyticBooleanCombination [Fintype ι] (ht : IsAnalyticCoeffBooleanCombination U t) :
    IsAnalyticBooleanCombination (Prod.fst ⁻¹' U) t :=
  setOf_isAnalyticCoeffBooleanCombination_subset
    (isSetAlgebra_setOf_isAnalyticBooleanCombination _)
    (fun _ hf => isAnalyticBooleanCombination_setOf_pos hf.analyticOnNhd) ht

/-- **Sign-condition normal form.** A Boolean combination of analytic-coefficient polynomial sign
conditions on `U` is described by a condition on the signs of finitely many polynomials in the
fibre with coefficients analytic on `U`. -/
theorem exists_eq_setOf_sign (ht : IsAnalyticCoeffBooleanCombination U t) :
    ∃ (m : ℕ) (f : Fin m → E × (ι → ℝ) → ℝ), (∀ i, IsAnalyticCoeffPolynomialOn U (f i)) ∧
      ∃ Φ : (Fin m → SignType) → Prop, t = {p | Φ fun i => SignType.sign (f i p)} :=
  exists_eq_setOf_sign_of_mem_generateSetAlgebra ht

end IsAnalyticCoeffBooleanCombination

/-- The cylinder over a Boolean combination of analytic sign conditions on `U` in the base is a
Boolean combination of analytic-coefficient polynomial sign conditions on `U`. -/
theorem IsAnalyticBooleanCombination.isAnalyticCoeffBooleanCombination_preimage_fst {U t : Set E}
    (ht : IsAnalyticBooleanCombination U t) :
    IsAnalyticCoeffBooleanCombination U (Prod.fst ⁻¹' t : Set (E × (ι → ℝ))) :=
  setOf_isAnalyticBooleanCombination_subset
    ((isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).preimage Prod.fst)
    (fun _ ha =>
      ha.isAnalyticCoeffPolynomialOn_comp_fst.isAnalyticCoeffBooleanCombination_setOf_pos)
    ht

/-- The cylinder over a semialgebraic subset of the fibre is a Boolean combination of
analytic-coefficient polynomial sign conditions on every set. -/
theorem IsSemialgebraic.isAnalyticCoeffBooleanCombination_preimage_snd {t : Set (ι → ℝ)}
    (ht : IsSemialgebraic t) (U : Set E) :
    IsAnalyticCoeffBooleanCombination U (Prod.snd ⁻¹' t : Set (E × (ι → ℝ))) :=
  setOf_isSemialgebraic_subset
    ((isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).preimage Prod.snd)
    (fun q =>
      (isAnalyticCoeffPolynomialOn_eval_snd U q).isAnalyticCoeffBooleanCombination_setOf_eq_zero)
    (fun q =>
      (isAnalyticCoeffPolynomialOn_eval_snd U q).isAnalyticCoeffBooleanCombination_setOf_pos)
    ht

/-- **Substituting analytic coefficients.** For a semialgebraic set `S ⊆ A ⊕ ι → ℝ` and functions
`c · a` analytic on `U`, the set of points `(u, x)` such that `(c u, x) ∈ S` is a Boolean
combination of analytic-coefficient polynomial sign conditions on `U`. -/
theorem IsSemialgebraic.isAnalyticCoeffBooleanCombination_preimage_sumElim {A : Type*}
    {S : Set (A ⊕ ι → ℝ)} (hS : IsSemialgebraic S) {U : Set E} {c : E → A → ℝ}
    (hc : ∀ a, AnalyticOnNhd ℝ (c · a) U) :
    IsAnalyticCoeffBooleanCombination U {p : E × (ι → ℝ) | Sum.elim (c p.1) p.2 ∈ S} :=
  setOf_isSemialgebraic_subset
    ((isSetAlgebra_setOf_isAnalyticCoeffBooleanCombination ι U).preimage
      fun p : E × (ι → ℝ) => Sum.elim (c p.1) p.2)
    (fun q => IsAnalyticCoeffPolynomialOn.isAnalyticCoeffBooleanCombination_setOf_eq_zero
      (isAnalyticCoeffPolynomialOn_eval_sumElim hc q))
    (fun q => IsAnalyticCoeffPolynomialOn.isAnalyticCoeffBooleanCombination_setOf_pos
      (isAnalyticCoeffPolynomialOn_eval_sumElim hc q))
    hS

/-! ### Partial semialgebraicity over a base point -/

/-- A set `s ⊆ E × (ι → ℝ)` is *partially semialgebraic over* the base point `u` if, over some
neighbourhood `U` of `u`, it agrees with a finite Boolean combination of zero sets and positivity
sets of polynomials in the fibre with coefficients analytic on `U`. The agreement holds on the whole
cylinder `U × (ι → ℝ)`. -/
def PartiallySemialgebraicAt (s : Set (E × (ι → ℝ))) (u : E) : Prop :=
  ∃ U ∈ 𝓝 u, ∃ t, IsAnalyticCoeffBooleanCombination U t ∧
    s ∩ Prod.fst ⁻¹' U = t ∩ Prod.fst ⁻¹' U

/-- A set is partially semialgebraic over `u` if and only if, over some neighbourhood `U` of `u`,
it agrees with a finite Boolean combination of analytic-coefficient polynomial sign conditions
on `U`. -/
theorem partiallySemialgebraicAt_def {s : Set (E × (ι → ℝ))} {u : E} :
    PartiallySemialgebraicAt s u ↔ ∃ U ∈ 𝓝 u, ∃ t, IsAnalyticCoeffBooleanCombination U t ∧
      s ∩ Prod.fst ⁻¹' U = t ∩ Prod.fst ⁻¹' U :=
  Iff.rfl

section PartiallySemialgebraicAt

variable {s s' : Set (E × (ι → ℝ))} {u : E}

/-- **Shrinking invariance.** If `s` is partially semialgebraic over `u`, then it has a
presentation over a neighbourhood of `u` inside any prescribed neighbourhood `V` of `u`. -/
theorem PartiallySemialgebraicAt.exists_subset (hs : PartiallySemialgebraicAt s u) {V : Set E}
    (hV : V ∈ 𝓝 u) :
    ∃ U ∈ 𝓝 u, U ⊆ V ∧ ∃ t, IsAnalyticCoeffBooleanCombination U t ∧
      s ∩ Prod.fst ⁻¹' U = t ∩ Prod.fst ⁻¹' U := by
  obtain ⟨U, hU, t, ht, hst⟩ := hs
  refine ⟨U ∩ V, inter_mem hU hV, inter_subset_right, t, ht.mono inter_subset_left, ?_⟩
  rw [preimage_inter, ← inter_assoc, hst, inter_assoc]

/-- Being partially semialgebraic over `u` only depends on the part of the set over a
neighbourhood of `u`. -/
theorem PartiallySemialgebraicAt.congr (hs : PartiallySemialgebraicAt s u) {V : Set E}
    (hV : V ∈ 𝓝 u) (h : s ∩ Prod.fst ⁻¹' V = s' ∩ Prod.fst ⁻¹' V) :
    PartiallySemialgebraicAt s' u := by
  obtain ⟨U, hU, hUV, t, ht, hst⟩ := hs.exists_subset hV
  refine ⟨U, hU, t, ht, ?_⟩
  have hUV' : Prod.fst ⁻¹' U ⊆ (Prod.fst ⁻¹' V : Set (E × (ι → ℝ))) := preimage_mono hUV
  rw [← hst, ← inter_eq_right.2 hUV', ← inter_assoc, ← inter_assoc, h]

variable (ι) in
/-- The sets partially semialgebraic over a base point form an algebra of sets. -/
theorem isSetAlgebra_setOf_partiallySemialgebraicAt (u : E) :
    IsSetAlgebra {s : Set (E × (ι → ℝ)) | PartiallySemialgebraicAt s u} where
  empty_mem := ⟨univ, univ_mem, ∅, isAnalyticCoeffBooleanCombination_empty univ, by simp⟩
  compl_mem := by
    rintro s ⟨U, hU, t, ht, hst⟩
    refine ⟨U, hU, tᶜ, ht.compl, ?_⟩
    ext p
    have := Set.ext_iff.1 hst p
    simp only [mem_inter_iff, mem_compl_iff] at this ⊢
    tauto
  union_mem := by
    rintro s s' hs ⟨U', hU', t', ht', hst'⟩
    obtain ⟨U, hU, hUU', t, ht, hst⟩ := hs.exists_subset hU'
    refine ⟨U, hU, t ∪ t', ht.union (ht'.mono hUU'), ?_⟩
    ext p
    have h₁ := Set.ext_iff.1 hst p
    have h₂ := Set.ext_iff.1 hst' p
    have h₃ := @hUU' p.1
    simp only [mem_inter_iff, mem_union, mem_preimage] at h₁ h₂ ⊢
    tauto

/-- The empty set is partially semialgebraic over every base point. -/
@[simp]
theorem partiallySemialgebraicAt_empty : PartiallySemialgebraicAt (∅ : Set (E × (ι → ℝ))) u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).empty_mem

/-- The whole space is partially semialgebraic over every base point. -/
@[simp]
theorem partiallySemialgebraicAt_univ : PartiallySemialgebraicAt (univ : Set (E × (ι → ℝ))) u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).univ_mem

/-- The complement of a set partially semialgebraic over `u` is partially semialgebraic over
`u`. -/
theorem PartiallySemialgebraicAt.compl (hs : PartiallySemialgebraicAt s u) :
    PartiallySemialgebraicAt sᶜ u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).compl_mem hs

/-- A set is partially semialgebraic over `u` if and only if its complement is. -/
@[simp]
theorem partiallySemialgebraicAt_compl_iff :
    PartiallySemialgebraicAt sᶜ u ↔ PartiallySemialgebraicAt s u :=
  ⟨fun hs => compl_compl s ▸ hs.compl, PartiallySemialgebraicAt.compl⟩

/-- The union of two sets partially semialgebraic over `u` is partially semialgebraic over `u`. -/
theorem PartiallySemialgebraicAt.union (hs : PartiallySemialgebraicAt s u)
    (hs' : PartiallySemialgebraicAt s' u) : PartiallySemialgebraicAt (s ∪ s') u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).union_mem hs hs'

/-- The intersection of two sets partially semialgebraic over `u` is partially semialgebraic over
`u`. -/
theorem PartiallySemialgebraicAt.inter (hs : PartiallySemialgebraicAt s u)
    (hs' : PartiallySemialgebraicAt s' u) : PartiallySemialgebraicAt (s ∩ s') u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).inter_mem hs hs'

/-- The difference of two sets partially semialgebraic over `u` is partially semialgebraic over
`u`. -/
theorem PartiallySemialgebraicAt.sdiff (hs : PartiallySemialgebraicAt s u)
    (hs' : PartiallySemialgebraicAt s' u) : PartiallySemialgebraicAt (s \ s') u :=
  (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).sdiff_mem hs hs'

/-- A finite union of sets partially semialgebraic over `u` is partially semialgebraic over `u`. -/
theorem PartiallySemialgebraicAt.biUnion {κ : Type*} {I : Set κ} (hI : I.Finite)
    {s : κ → Set (E × (ι → ℝ))} (hs : ∀ i ∈ I, PartiallySemialgebraicAt (s i) u) :
    PartiallySemialgebraicAt (⋃ i ∈ I, s i) u := by
  simpa using (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).biUnion_mem hI.toFinset
    fun i hi => hs i (hI.mem_toFinset.1 hi)

/-- A finite intersection of sets partially semialgebraic over `u` is partially semialgebraic over
`u`. -/
theorem PartiallySemialgebraicAt.biInter {κ : Type*} {I : Set κ} (hI : I.Finite)
    {s : κ → Set (E × (ι → ℝ))} (hs : ∀ i ∈ I, PartiallySemialgebraicAt (s i) u) :
    PartiallySemialgebraicAt (⋂ i ∈ I, s i) u := by
  simpa using (isSetAlgebra_setOf_partiallySemialgebraicAt ι u).biInter_mem hI.toFinset
    fun i hi => hs i (hI.mem_toFinset.1 hi)

/-- **Analytic changes of the base.** If `s` is partially semialgebraic over `g y` and `g` is
analytic on a neighbourhood `W` of `y`, then `Prod.map g id ⁻¹' s` is partially semialgebraic over
`y`. -/
theorem PartiallySemialgebraicAt.preimage_prodMap {g : F → E} {y : F} {W : Set F}
    (hs : PartiallySemialgebraicAt s (g y)) (hW : W ∈ 𝓝 y) (hg : AnalyticOnNhd ℝ g W) :
    PartiallySemialgebraicAt (Prod.map g id ⁻¹' s) y := by
  obtain ⟨U, hU, t, ht, hst⟩ := hs
  refine ⟨W ∩ g ⁻¹' U,
    inter_mem hW ((hg y (mem_of_mem_nhds hW)).continuousAt.preimage_mem_nhds hU), _,
    ht.preimage_prodMap (hg.mono inter_subset_left) fun _ hz => hz.2, ?_⟩
  have h := congrArg (Prod.map g id ⁻¹' ·) hst
  simp only [preimage_inter] at h
  ext p
  have hp := Set.ext_iff.1 h p
  simp only [mem_inter_iff, mem_preimage, Prod.map_fst] at hp ⊢
  tauto

/-- **Polynomial changes of the fibre coordinates.** If `s` is partially semialgebraic over `u` and
the coordinates `g i` are polynomials in the fibre with coefficients analytic on a neighbourhood `W`
of `u`, then the preimage of `s` under `(v, y) ↦ (v, g (v, y))` is partially semialgebraic over
`u`. -/
theorem PartiallySemialgebraicAt.preimage_fiberwise {κ : Type*} {W : Set E}
    (hs : PartiallySemialgebraicAt s u) (hW : W ∈ 𝓝 u) {g : ι → E × (κ → ℝ) → ℝ}
    (hg : ∀ i, IsAnalyticCoeffPolynomialOn W (g i)) :
    PartiallySemialgebraicAt ((fun p : E × (κ → ℝ) => (p.1, fun i => g i p)) ⁻¹' s) u := by
  obtain ⟨U, hU, hUW, t, ht, hst⟩ := hs.exists_subset hW
  refine ⟨U, hU, _, ht.preimage_fiberwise fun i => (hg i).mono hUW, ?_⟩
  -- The map preserves the base point, so it preserves the cylinder over `U`.
  exact congrArg ((fun p : E × (κ → ℝ) => (p.1, fun i => g i p)) ⁻¹' ·) hst

/-- Partial semialgebraicity over a base point is preserved by selecting or repeating fibre
coordinates. -/
theorem PartiallySemialgebraicAt.preimage_comp_snd {κ : Type*}
    (hs : PartiallySemialgebraicAt s u) (r : ι → κ) :
    PartiallySemialgebraicAt ((fun p : E × (κ → ℝ) => (p.1, p.2 ∘ r)) ⁻¹' s) u := by
  simpa only [eval_X, Function.comp_def] using
    hs.preimage_fiberwise univ_mem fun i => isAnalyticCoeffPolynomialOn_eval_snd univ (X (r i))

/-- Over a base point `u` where `s` is partially semialgebraic, the fibre `{x | (u, x) ∈ s}` is a
semialgebraic set. -/
theorem PartiallySemialgebraicAt.isSemialgebraic_preimage_prodMk
    (hs : PartiallySemialgebraicAt s u) : IsSemialgebraic (Prod.mk u ⁻¹' s) := by
  obtain ⟨U, hU, t, ht, hst⟩ := hs
  have hU' : Prod.mk u ⁻¹' (Prod.fst ⁻¹' U) = (univ : Set (ι → ℝ)) := by
    ext x
    simp [mem_of_mem_nhds hU]
  have h := congrArg (Prod.mk u ⁻¹' ·) hst
  simp only [preimage_inter, hU', inter_univ] at h
  exact h ▸ ht.isSemialgebraic_preimage_prodMk u

/-- A set partially semialgebraic over `u` is semianalytic at every point `(u, x)` over `u`. -/
theorem PartiallySemialgebraicAt.semianalyticAt [Fintype ι] (hs : PartiallySemialgebraicAt s u)
    (x : ι → ℝ) : SemianalyticAt s (u, x) := by
  obtain ⟨U, hU, t, ht, hst⟩ := hs
  exact semianalyticAt_def.2 ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt.preimage_mem_nhds hU, t,
    ht.isAnalyticBooleanCombination, hst⟩

/-- The cylinder over a set semianalytic at `u` is partially semialgebraic over `u`. -/
theorem SemianalyticAt.partiallySemialgebraicAt_preimage_fst {s : Set E}
    (hs : SemianalyticAt s u) :
    PartiallySemialgebraicAt (Prod.fst ⁻¹' s : Set (E × (ι → ℝ))) u := by
  obtain ⟨U, hU, t, ht, hst⟩ := semianalyticAt_def.1 hs
  refine ⟨U, hU, _, ht.isAnalyticCoeffBooleanCombination_preimage_fst, ?_⟩
  rw [← preimage_inter, hst, preimage_inter]

/-- The cylinder over a semialgebraic subset of the fibre is partially semialgebraic over every base
point. -/
theorem IsSemialgebraic.partiallySemialgebraicAt_preimage_snd {t : Set (ι → ℝ)}
    (ht : IsSemialgebraic t) (u : E) :
    PartiallySemialgebraicAt (Prod.snd ⁻¹' t : Set (E × (ι → ℝ))) u :=
  ⟨univ, univ_mem, _, ht.isAnalyticCoeffBooleanCombination_preimage_snd univ, rfl⟩

end PartiallySemialgebraicAt

/-! ### Partially semialgebraic sets -/

/-- A set `s ⊆ E × (ι → ℝ)` is *partially semialgebraic* if it is partially semialgebraic over
every base point: over a neighbourhood `U` of every point of `E`, it agrees with a finite Boolean
combination of zero sets and positivity sets of polynomials in the fibre coordinates with
coefficients analytic on `U`. -/
def IsPartiallySemialgebraic (s : Set (E × (ι → ℝ))) : Prop :=
  ∀ u, PartiallySemialgebraicAt s u

/-- A set is partially semialgebraic if and only if it is partially semialgebraic over every base
point. -/
theorem isPartiallySemialgebraic_iff {s : Set (E × (ι → ℝ))} :
    IsPartiallySemialgebraic s ↔ ∀ u, PartiallySemialgebraicAt s u :=
  Iff.rfl

/-- A partially semialgebraic set is partially semialgebraic over every base point. -/
theorem IsPartiallySemialgebraic.partiallySemialgebraicAt {s : Set (E × (ι → ℝ))}
    (hs : IsPartiallySemialgebraic s) (u : E) : PartiallySemialgebraicAt s u :=
  hs u

/-- A Boolean combination of polynomial zero and positivity sets with coefficients analytic
on the whole base is partially semialgebraic. -/
theorem IsAnalyticCoeffBooleanCombination.isPartiallySemialgebraic
    {s : Set (E × (ι → ℝ))} (hs : IsAnalyticCoeffBooleanCombination univ s) :
    IsPartiallySemialgebraic s :=
  fun _ => ⟨univ, univ_mem, s, hs, rfl⟩

/-- The zero set of a polynomial in the fibre with coefficients analytic on `E` is partially
semialgebraic. -/
theorem IsAnalyticCoeffPolynomialOn.isPartiallySemialgebraic_setOf_eq_zero
    {f : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn univ f) :
    IsPartiallySemialgebraic {p | f p = 0} :=
  hf.isAnalyticCoeffBooleanCombination_setOf_eq_zero.isPartiallySemialgebraic

/-- The positivity set of a polynomial in the fibre with coefficients analytic on `E` is partially
semialgebraic. -/
theorem IsAnalyticCoeffPolynomialOn.isPartiallySemialgebraic_setOf_pos
    {f : E × (ι → ℝ) → ℝ} (hf : IsAnalyticCoeffPolynomialOn univ f) :
    IsPartiallySemialgebraic {p | 0 < f p} :=
  hf.isAnalyticCoeffBooleanCombination_setOf_pos.isPartiallySemialgebraic

variable (E ι) in
/-- The partially semialgebraic sets form an algebra of sets. -/
theorem isSetAlgebra_setOf_isPartiallySemialgebraic :
    IsSetAlgebra {s : Set (E × (ι → ℝ)) | IsPartiallySemialgebraic s} where
  empty_mem _ := partiallySemialgebraicAt_empty
  compl_mem _ hs u := (hs u).compl
  union_mem _ _ hs hs' u := (hs u).union (hs' u)

/-- The empty set is partially semialgebraic. -/
@[simp]
theorem isPartiallySemialgebraic_empty : IsPartiallySemialgebraic (∅ : Set (E × (ι → ℝ))) :=
  (isSetAlgebra_setOf_isPartiallySemialgebraic E ι).empty_mem

/-- The whole space is partially semialgebraic. -/
@[simp]
theorem isPartiallySemialgebraic_univ : IsPartiallySemialgebraic (univ : Set (E × (ι → ℝ))) :=
  (isSetAlgebra_setOf_isPartiallySemialgebraic E ι).univ_mem

namespace IsPartiallySemialgebraic

variable {s s' : Set (E × (ι → ℝ))}

/-- The complement of a partially semialgebraic set is partially semialgebraic. -/
protected theorem compl (hs : IsPartiallySemialgebraic s) : IsPartiallySemialgebraic sᶜ :=
  fun u => (hs u).compl

/-- The union of two partially semialgebraic sets is partially semialgebraic. -/
protected theorem union (hs : IsPartiallySemialgebraic s) (hs' : IsPartiallySemialgebraic s') :
    IsPartiallySemialgebraic (s ∪ s') :=
  fun u => (hs u).union (hs' u)

/-- The intersection of two partially semialgebraic sets is partially semialgebraic. -/
protected theorem inter (hs : IsPartiallySemialgebraic s) (hs' : IsPartiallySemialgebraic s') :
    IsPartiallySemialgebraic (s ∩ s') :=
  fun u => (hs u).inter (hs' u)

/-- The difference of two partially semialgebraic sets is partially semialgebraic. -/
protected theorem sdiff (hs : IsPartiallySemialgebraic s) (hs' : IsPartiallySemialgebraic s') :
    IsPartiallySemialgebraic (s \ s') :=
  fun u => (hs u).sdiff (hs' u)

/-- A finite union of partially semialgebraic sets is partially semialgebraic. -/
protected theorem biUnion {κ : Type*} {I : Set κ} (hI : I.Finite) {s : κ → Set (E × (ι → ℝ))}
    (hs : ∀ i ∈ I, IsPartiallySemialgebraic (s i)) : IsPartiallySemialgebraic (⋃ i ∈ I, s i) :=
  fun u => .biUnion hI fun i hi => hs i hi u

/-- A finite intersection of partially semialgebraic sets is partially semialgebraic. -/
protected theorem biInter {κ : Type*} {I : Set κ} (hI : I.Finite) {s : κ → Set (E × (ι → ℝ))}
    (hs : ∀ i ∈ I, IsPartiallySemialgebraic (s i)) : IsPartiallySemialgebraic (⋂ i ∈ I, s i) :=
  fun u => .biInter hI fun i hi => hs i hi u

/-- The union of a finite family of partially semialgebraic sets is partially semialgebraic. -/
protected theorem iUnion {κ : Type*} [Finite κ] {s : κ → Set (E × (ι → ℝ))}
    (hs : ∀ i, IsPartiallySemialgebraic (s i)) : IsPartiallySemialgebraic (⋃ i, s i) := by
  simpa using IsPartiallySemialgebraic.biUnion finite_univ fun i (_ : i ∈ univ) => hs i

/-- The intersection of a finite family of partially semialgebraic sets is partially
semialgebraic. -/
protected theorem iInter {κ : Type*} [Finite κ] {s : κ → Set (E × (ι → ℝ))}
    (hs : ∀ i, IsPartiallySemialgebraic (s i)) : IsPartiallySemialgebraic (⋂ i, s i) := by
  simpa using IsPartiallySemialgebraic.biInter finite_univ fun i (_ : i ∈ univ) => hs i

/-- **Analytic changes of the base.** The preimage of a partially semialgebraic set under
`Prod.map g id`, for a real analytic map `g` of the bases, is partially semialgebraic. -/
protected theorem preimage_prodMap (hs : IsPartiallySemialgebraic s) {g : F → E}
    (hg : AnalyticOnNhd ℝ g univ) : IsPartiallySemialgebraic (Prod.map g id ⁻¹' s) :=
  fun y => (hs (g y)).preimage_prodMap univ_mem hg

/-- **Polynomial changes of the fibre coordinates.** If the coordinates `g i` are, near every base
point, polynomials in the fibre with analytic coefficients, then the preimage of a partially
semialgebraic set under `(u, y) ↦ (u, g (u, y))` is partially semialgebraic. -/
theorem preimage_fiberwise {κ : Type*} (hs : IsPartiallySemialgebraic s)
    {g : ι → E × (κ → ℝ) → ℝ}
    (hg : ∀ u, ∃ W ∈ 𝓝 u, ∀ i, IsAnalyticCoeffPolynomialOn W (g i)) :
    IsPartiallySemialgebraic ((fun p : E × (κ → ℝ) => (p.1, fun i => g i p)) ⁻¹' s) := by
  intro u
  obtain ⟨W, hW, hgW⟩ := hg u
  exact (hs u).preimage_fiberwise hW hgW

/-- Partial semialgebraicity is preserved by selecting or repeating fibre coordinates. -/
theorem preimage_comp_snd {κ : Type*} (hs : IsPartiallySemialgebraic s) (r : ι → κ) :
    IsPartiallySemialgebraic ((fun p : E × (κ → ℝ) => (p.1, p.2 ∘ r)) ⁻¹' s) := by
  simpa only [eval_X, Function.comp_def] using hs.preimage_fiberwise fun _ =>
    ⟨univ, univ_mem, fun i => isAnalyticCoeffPolynomialOn_eval_snd univ (X (r i))⟩

/-- **Affine changes of the fibre coordinates.** The preimage of a partially semialgebraic set
under `(u, y) ↦ (u, A y)`, for an affine map `A` out of a finite-dimensional coordinate space, is
partially semialgebraic. -/
theorem preimage_affineMap {κ : Type*} [Finite κ] (hs : IsPartiallySemialgebraic s)
    (A : (κ → ℝ) →ᵃ[ℝ] (ι → ℝ)) :
    IsPartiallySemialgebraic ((fun p : E × (κ → ℝ) => (p.1, A p.2)) ⁻¹' s) := by
  obtain ⟨q, hq⟩ := A.exists_mvPolynomial_eval_eq
  have hA : (fun p : E × (κ → ℝ) => (p.1, A p.2)) =
      fun p => (p.1, fun i => eval p.2 (q i)) := funext fun p => by rw [hq]
  rw [hA]
  exact hs.preimage_fiberwise fun _ =>
    ⟨univ, univ_mem, fun i => isAnalyticCoeffPolynomialOn_eval_snd univ (q i)⟩

/-- **Affine changes of the fibre coordinates.** The image of a partially semialgebraic set under
`(u, y) ↦ (u, e y)`, for an affine equivalence `e` of finite-dimensional coordinate spaces, is
partially semialgebraic. With `TauCeti.IsPartiallySemialgebraic.preimage_prodMap` for the base,
this shows that partial semialgebraicity is invariant under affine changes of the base and of the
fibre separately, so the graph of a map stays partially semialgebraic under such changes of the
coordinates of its source and target. -/
theorem image_affineEquiv {κ : Type*} [Finite κ] (hs : IsPartiallySemialgebraic s)
    (e : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)) :
    IsPartiallySemialgebraic ((fun p : E × (ι → ℝ) => (p.1, e p.2)) '' s) := by
  rw [image_eq_preimage_of_inverse (g := fun p : E × (κ → ℝ) => (p.1, e.symm p.2))
    (fun p => by simp) (fun p => by simp)]
  simpa using hs.preimage_affineMap e.symm.toAffineMap

/-- Every fibre `{x | (u, x) ∈ s}` of a partially semialgebraic set is semialgebraic. -/
theorem isSemialgebraic_preimage_prodMk (hs : IsPartiallySemialgebraic s) (u : E) :
    IsSemialgebraic (Prod.mk u ⁻¹' s) :=
  (hs u).isSemialgebraic_preimage_prodMk

/-- A partially semialgebraic set is semianalytic. -/
theorem isSemianalytic [Fintype ι] (hs : IsPartiallySemialgebraic s) : IsSemianalytic s :=
  isSemianalytic_iff.2 fun p => (hs p.1).semianalyticAt p.2

end IsPartiallySemialgebraic

/-- A set is partially semialgebraic if and only if its complement is. -/
@[simp]
theorem isPartiallySemialgebraic_compl_iff {s : Set (E × (ι → ℝ))} :
    IsPartiallySemialgebraic sᶜ ↔ IsPartiallySemialgebraic s :=
  forall_congr' fun _ => partiallySemialgebraicAt_compl_iff

/-- **Locally finite unions.** The union of a family of partially semialgebraic sets whose
projections to the base form a locally finite family is partially semialgebraic. -/
theorem _root_.LocallyFinite.isPartiallySemialgebraic_iUnion {κ : Type*}
    {s : κ → Set (E × (ι → ℝ))} (hfin : LocallyFinite fun i => Prod.fst '' s i)
    (hs : ∀ i, IsPartiallySemialgebraic (s i)) : IsPartiallySemialgebraic (⋃ i, s i) := by
  intro u
  obtain ⟨V, hV, hI⟩ := hfin u
  refine (PartiallySemialgebraicAt.biUnion hI fun i _ => hs i u).congr hV ?_
  ext p
  simp only [mem_inter_iff, mem_iUnion, mem_preimage, exists_prop]
  exact ⟨fun ⟨⟨i, _, hpi⟩, hp⟩ => ⟨⟨i, hpi⟩, hp⟩,
    fun ⟨⟨i, hpi⟩, hp⟩ => ⟨⟨i, ⟨p.1, ⟨p, hpi, rfl⟩, hp⟩, hpi⟩, hp⟩⟩

/-- The cylinder over a semianalytic subset of the base is partially semialgebraic. -/
theorem IsSemianalytic.isPartiallySemialgebraic_preimage_fst {s : Set E} (hs : IsSemianalytic s) :
    IsPartiallySemialgebraic (Prod.fst ⁻¹' s : Set (E × (ι → ℝ))) :=
  fun u => (hs.semianalyticAt u).partiallySemialgebraicAt_preimage_fst

/-- The cylinder over a semialgebraic subset of the fibre is partially semialgebraic. -/
theorem IsSemialgebraic.isPartiallySemialgebraic_preimage_snd {t : Set (ι → ℝ)}
    (ht : IsSemialgebraic t) : IsPartiallySemialgebraic (Prod.snd ⁻¹' t : Set (E × (ι → ℝ))) :=
  ht.partiallySemialgebraicAt_preimage_snd

/-- **Graphs of analytic maps.** The graph over a semianalytic set `s` of a map `g : E → (ι → ℝ)`
analytic on the whole base, read with the source as base and the target as fibre, is partially
semialgebraic: over `s` it is cut out by the equations `x i - g u i = 0`, polynomial in the fibre
with analytic coefficients. -/
theorem IsSemianalytic.isPartiallySemialgebraic_graphOn [Fintype ι] {s : Set E}
    (hs : IsSemianalytic s) {g : E → ι → ℝ} (hg : AnalyticOnNhd ℝ g univ) :
    IsPartiallySemialgebraic (s.graphOn g) := by
  have hgi : ∀ i, AnalyticOnNhd ℝ (fun u => g u i) univ :=
    analyticOnNhd_pi_iff (f := fun i u => g u i).1 hg
  have h : s.graphOn g =
      Prod.fst ⁻¹' s ∩ ⋂ i, {p : E × (ι → ℝ) | eval p.2 (X i) + -g p.1 i = 0} := by
    ext ⟨u, x⟩
    simp [funext_iff, add_neg_eq_zero, eq_comm]
  rw [h]
  exact hs.isPartiallySemialgebraic_preimage_fst.inter (.iInter fun i =>
    ((isAnalyticCoeffPolynomialOn_eval_snd univ (X i)).add
      (hgi i).neg.isAnalyticCoeffPolynomialOn_comp_fst).isPartiallySemialgebraic_setOf_eq_zero)

end TauCeti
