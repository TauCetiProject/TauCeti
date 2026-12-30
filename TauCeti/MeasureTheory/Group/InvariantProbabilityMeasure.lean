/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Prod
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Invariant probability measures on measurable groups

On a measurable group, a finite left-invariant measure is determined by its total mass, so a
left-invariant probability measure `μ` is unique: Mathlib's uniqueness of left-invariant σ-finite
measures up to a scalar (`MeasureTheory.measure_eq_div_smul`) leaves no room for a scalar once both
measures have the same finite mass. A finite group with its uniform measure, and a
compact second-countable group with its Haar probability measure, are the main examples. This
file draws the consequences that averaging arguments over such a group use.

* `μ`, and more generally every finite left-invariant measure, is also right-invariant, since its
  right translates are again left-invariant with the same mass, and hence inversion-invariant.
  These are instances.
* Convolving `μ` with any probability measure, on either side, gives back `μ`; in particular every
  convolution power `μ^{*n}` with `n ≥ 1` is `μ`.
* A measurable surjective homomorphism onto a measurable group carries a left-invariant
  probability measure on its source to the left-invariant probability measure on its target.
* On a compact group there is exactly one right-invariant probability measure, so a measurable
  surjective homomorphism onto a compact group carries every right-invariant probability measure
  on its source to it, and means over the target can be computed on the source. This computes
  means over compact quotients in stages or along a change of variables.
* For a probability space `(Ω, P)` and a measurable `g : Ω → G`, the map `(x, ω) ↦ x * g ω` carries
  `μ ⊗ P` to `μ`, and even `(x, ω) ↦ (x * g ω, ω)` preserves `μ ⊗ P`. Averages of
  `F (x * g ω)` over `x` and `ω` therefore reduce to the average of `F` over `μ`, whatever `g` is.
* If `y⁰` and `y¹` are independent samples of product measures `Measure.pi ν₀` and
  `Measure.pi ν₁` on `ι → G`, the coordinatewise quotient `y¹ / y⁰` has the product law
  `Measure.pi fun i ↦ ν₁ i ∗ₘ (ν₀ i).inv`, and `(x, y⁰, y¹) ↦ (x * g y⁰, y¹ / y⁰)` carries
  `μ ⊗ (Measure.pi ν₀ ⊗ Measure.pi ν₁)` to `μ ⊗ Measure.pi fun i ↦ ν₁ i ∗ₘ (ν₀ i).inv`. In additive
  notation, with `g` the sum of the coordinates, this is the change of variables
  `(x, y⁰, y¹) ↦ (x + ∑ i, y⁰ i, y¹ - y⁰)` that rewrites an average over the cubes spanned by two
  independent points as an average over a base point and the differences `y¹ i - y⁰ i`, as for the
  box norms of Green and Tao (*Linear equations in primes*, Appendix B) and Kravitz, Kuca and Leng
  (*Quantitative concatenation for polynomial box norms*, §3.3).

## Main results

* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_isFiniteMeasure`: two left-invariant measures
  on a measurable group with the same finite total mass are equal.
* `MeasureTheory.Measure.isMulLeftInvariant_eq_of_isProbabilityMeasure`: two left-invariant
  probability measures on a measurable group are equal.
* `MeasureTheory.Measure.IsMulLeftInvariant.isMulRightInvariant_of_isFiniteMeasure`,
  `MeasureTheory.Measure.IsMulLeftInvariant.isInvInvariant_of_isFiniteMeasure`: instances.
* `MeasureTheory.Measure.mconv_eq_right_of_isMulLeftInvariant`,
  `MeasureTheory.Measure.mconv_eq_left_of_isMulRightInvariant`: `ν ∗ₘ μ = μ` and `μ ∗ₘ ν = μ`.
* `MeasureTheory.Measure.mconvolutionPower_eq_self_of_isMulLeftInvariant`: `μ^{*n} = μ` for
  `n ≠ 0`.
* `MonoidHom.measurePreserving_of_isProbabilityMeasure`: surjective measurable homomorphisms are
  measure-preserving.
* `MeasureTheory.Measure.map_eq_of_isMulRightInvariant`,
  `MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant`: a measurable surjective
  homomorphism `f` onto a compact group carries a right-invariant probability measure `μ` to the
  right-invariant probability measure `ν` of the target, and `∫ F (f x) dμ(x) = ∫ F dν`.
* `MeasureTheory.measurePreserving_mul_comp`, `MeasureTheory.measurePreserving_mul_comp_prod`:
  translating by a measurable function of an independent variable.
* `MeasureTheory.Measure.mconv_inv_eq_map_div`, `MeasureTheory.measurePreserving_div_mconv_inv`:
  the law of the quotient of two independent samples.
* `MeasureTheory.measurePreserving_div_prod_mconv_inv`: the law of the quotient of two independent
  pairs of independent samples.
* `MeasureTheory.Measure.pi_mconv_inv_eq_map_div`: the law of the coordinatewise quotient of two
  independent product samples.
* `MeasureTheory.measurePreserving_mul_comp_prod_div`: the change of variables to a base point
  and coordinatewise quotients.

## Provenance

`MeasureTheory.Measure.map_eq_of_isMulRightInvariant` and
`MeasureTheory.Measure.integral_comp_eq_of_isMulRightInvariant` generalise the stage and transport
lemmas `New.quotMean_quotMean` and `New.quotMean_comp` for means over quotients of the adeles in the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

namespace Measure

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]

/-- Convolving a left-invariant measure on the left with a probability measure gives back the
left-invariant measure. -/
@[to_additive /-- Convolving a left-invariant measure on the left with a probability
measure gives back the left-invariant measure. -/]
theorem mconv_eq_right_of_isMulLeftInvariant (ν μ : Measure M) [IsProbabilityMeasure ν]
    [SFinite μ] [μ.IsMulLeftInvariant] : ν ∗ₘ μ = μ := by
  ext s hs
  have hind : Measurable (s.indicator (1 : M → ℝ≥0∞)) := measurable_one.indicator hs
  have htr (x : M) : ∫⁻ y, s.indicator 1 (x * y) ∂μ = ∫⁻ y, s.indicator 1 y ∂μ := by
    rw [← lintegral_map hind (measurable_const_mul x), map_mul_left_eq_self]
  simp_rw [← lintegral_indicator_one hs, lintegral_mconv hind, htr, lintegral_const, measure_univ,
    mul_one]

/-- A left-invariant probability measure is idempotent under convolution: each of its convolution
powers of positive order is the measure itself. -/
@[to_additive convolutionPower_eq_self_of_isAddLeftInvariant
  /-- A left-invariant probability measure is idempotent under convolution: each of its convolution
  powers of positive order is the measure itself. -/]
theorem mconvolutionPower_eq_self_of_isMulLeftInvariant (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {n : ℕ} (hn : n ≠ 0) : μ.mconvolutionPower n = μ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [mconvolutionPower_succ, mconv_eq_right_of_isMulLeftInvariant]

end Monoid

end Measure

section Monoid

variable {M Ω : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M] [MeasurableSpace Ω]

/-- **Translating by a function of an independent variable.** For a right-invariant measure `μ`
and a measurable `g : Ω → M`, the map `(x, ω) ↦ (x * g ω, ω)` preserves `μ.prod P`: for each
`ω` it is a right translation in the first coordinate. -/
@[to_additive measurePreserving_add_comp_prod
/-- **Translating by a function of an independent variable.** For a right-invariant
measure `μ` and a measurable `g : Ω → M`, the map `(x, ω) ↦ (x + g ω, ω)` preserves `μ.prod P`:
for each `ω` it is a right translation in the first coordinate. -/]
theorem measurePreserving_mul_comp_prod (μ : Measure M) [SFinite μ] [μ.IsMulRightInvariant]
    (P : Measure Ω) [SFinite P] {g : Ω → M} (hg : Measurable g) :
    MeasurePreserving (fun z : M × Ω ↦ (z.1 * g z.2, z.2)) (μ.prod P) (μ.prod P) :=
  (Measure.measurePreserving_swap.comp ((MeasurePreserving.id P).skew_product (μd := μ)
    (g := fun ω x ↦ x * g ω) (by fun_prop)
    (.of_forall fun ω ↦ map_mul_right_eq_self μ (g ω)))).comp Measure.measurePreserving_swap

/-- For a right-invariant measure `μ`, a probability measure `P` and a measurable `g : Ω → M`,
the map `(x, ω) ↦ x * g ω` carries `μ.prod P` to `μ`. -/
@[to_additive /-- For a right-invariant measure `μ`, a probability measure `P` and a measurable
`g : Ω → M`, the map `(x, ω) ↦ x + g ω` carries `μ.prod P` to `μ`. -/]
theorem measurePreserving_mul_comp (μ : Measure M) [SFinite μ] [μ.IsMulRightInvariant]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → M} (hg : Measurable g) :
    MeasurePreserving (fun z : M × Ω ↦ z.1 * g z.2) (μ.prod P) μ :=
  measurePreserving_fst.comp (measurePreserving_mul_comp_prod μ P hg)

/-- Convolving a right-invariant measure on the right with a probability measure gives back the
right-invariant measure. -/
@[to_additive /-- Convolving a right-invariant measure on the right with a
probability measure gives back the right-invariant measure. -/]
theorem Measure.mconv_eq_left_of_isMulRightInvariant (μ ν : Measure M) [SFinite μ]
    [μ.IsMulRightInvariant] [IsProbabilityMeasure ν] : μ ∗ₘ ν = μ :=
  (measurePreserving_mul_comp μ ν measurable_id).map_eq

end Monoid

namespace Measure

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- **Uniqueness of finite invariant measures.** Two left-invariant measures on a measurable group
with the same finite total mass are equal. -/
@[to_additive /-- **Uniqueness of finite invariant measures.** Two left-invariant measures on an
additive measurable group with the same finite total mass are equal. -/]
theorem isMulLeftInvariant_eq_of_isFiniteMeasure (μ' μ : Measure G) [IsFiniteMeasure μ]
    [μ'.IsMulLeftInvariant] [μ.IsMulLeftInvariant] (h : μ' univ = μ univ) : μ' = μ := by
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  by_cases h0 : μ univ = 0
  · rw [measure_univ_eq_zero.1 h0, measure_univ_eq_zero.1 (h.trans h0)]
  rw [measure_eq_div_smul μ' μ h0 (measure_ne_top μ univ), h, ENNReal.div_self h0
    (measure_ne_top μ univ), one_smul]

/-- **Uniqueness of invariant probability measures.** Two left-invariant probability measures on
a measurable group are equal. -/
@[to_additive /-- **Uniqueness of invariant probability measures.** Two left-invariant probability
measures on an additive measurable group are equal. -/]
theorem isMulLeftInvariant_eq_of_isProbabilityMeasure (μ' μ : Measure G) [IsProbabilityMeasure μ']
    [IsProbabilityMeasure μ] [μ'.IsMulLeftInvariant] [μ.IsMulLeftInvariant] : μ' = μ :=
  isMulLeftInvariant_eq_of_isFiniteMeasure μ' μ (by simp)

/-- A finite left-invariant measure on a measurable group is right-invariant. -/
@[to_additive /-- A finite left-invariant measure on an additive measurable group is
right-invariant. -/]
instance (priority := 100) IsMulLeftInvariant.isMulRightInvariant_of_isFiniteMeasure
    {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant :=
  ⟨fun g ↦ isMulLeftInvariant_eq_of_isFiniteMeasure _ _ <| by
    rw [map_apply (measurable_mul_const g) .univ, preimage_univ]⟩

/-- A finite left-invariant measure on a measurable group is invariant under inversion. -/
@[to_additive /-- A finite left-invariant measure on an additive measurable group is invariant
under negation. -/]
instance (priority := 100) IsMulLeftInvariant.isInvInvariant_of_isFiniteMeasure
    {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] : μ.IsInvInvariant :=
  isInvInvariant_of_isMulRightInvariant μ

end Group

end Measure

/-- **Homomorphisms preserve invariant probability measures.** A measurable surjective
homomorphism from a monoid with a left-invariant probability measure `μ` onto a measurable group
with a left-invariant probability measure `ν` carries `μ` to `ν`. Examples are quotient maps onto
finite groups with their uniform measures, and automorphisms such as `x ↦ x ^ k` of a finite
commutative group whose order is coprime to `k`. -/
@[to_additive /-- **Homomorphisms preserve invariant probability measures.** A measurable
surjective homomorphism from an additive monoid with a left-invariant probability measure `μ` onto
an additive measurable group with a left-invariant probability measure `ν` carries `μ` to `ν`.
Examples are quotient maps onto finite groups with their uniform measures, and automorphisms such
as multiplication by a unit of `ZMod N`. -/]
theorem _root_.MonoidHom.measurePreserving_of_isProbabilityMeasure {G H : Type*} [Monoid G]
    [MeasurableSpace G] [MeasurableMul G] [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableInv H] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] (f : G →* H)
    (hf : Measurable f) (hsurj : Surjective f) : MeasurePreserving f μ ν where
  measurable := hf
  map_eq := by
    have := isMulLeftInvariant_map (μ := μ) f.toMulHom hf hsurj
    exact Measure.isMulLeftInvariant_eq_of_isProbabilityMeasure _ _

namespace Measure

section CompactImage

variable {G H : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

/-- A measurable surjective homomorphism `f : G → H` onto a compact group carries a
right-invariant probability measure `μ` of `G` to the right-invariant probability measure `ν` of
`H`. -/
@[to_additive /-- A measurable surjective additive homomorphism `f : G → H` onto a compact
additive group carries a right-invariant probability measure `μ` of `G` to the right-invariant
probability measure `ν` of `H`. -/]
theorem map_eq_of_isMulRightInvariant (f : G →* H) (hf : Measurable f)
    (hsurj : Surjective f) : μ.map f = ν := by
  -- The image of the right-invariant `μ` under the surjective `f` is right invariant.
  have := isMulRightInvariant_map (μ := μ) f.toMulHom hf hsurj
  -- After inversion both measures are left invariant probability measures, and the inverse of
  -- `ν` is a Haar measure since `H` is compact.
  have : ν.inv.IsHaarMeasure := isHaarMeasure_of_isCompact_nonempty_interior ν.inv univ
    isCompact_univ (by simp) (by simp) (by simp)
  have : IsFiniteMeasure ν.inv := ⟨by simp⟩
  rw [← (μ.map f).inv_inv, ← ν.inv_inv,
    isMulLeftInvariant_eq_of_measure_univ_eq (μ.map f).inv ν.inv (by simp)]

/-- **Means along a measurable surjective homomorphism**: for right-invariant probability measures
`μ` on `G` and `ν` on a compact group `H` and a measurable surjective homomorphism `f : G → H`,
`∫ F (f x) dμ(x) = ∫ F dν` for every `F` that is a.e. strongly measurable for `ν`. -/
@[to_additive /-- **Means along a measurable surjective additive homomorphism**: for right-invariant
probability measures `μ` on `G` and `ν` on a compact additive group `H` and a measurable
surjective additive homomorphism `f : G → H`, `∫ F (f x) dμ(x) = ∫ F dν` for every `F` that is a.e.
strongly measurable for `ν`. -/]
theorem integral_comp_eq_of_isMulRightInvariant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : G →* H) (hf : Measurable f) (hsurj : Surjective f) {F : H → E}
    (hF : AEStronglyMeasurable F ν) : ∫ x, F (f x) ∂μ = ∫ y, F y ∂ν := by
  rw [← map_eq_of_isMulRightInvariant μ ν f hf hsurj] at hF ⊢
  exact (integral_map hf.aemeasurable hF).symm

end CompactImage

end Measure

section DivisionLaw

variable {G : Type*} [DivInvMonoid G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- **The law of a quotient of independent variables.** If `x` and `y` are independent with laws
`μ` and `ν`, then `x / y` has law `μ ∗ₘ ν.inv`. -/
@[to_additive /-- **The law of a difference of independent variables.** If `x` and `y` are
independent with laws `μ` and `ν`, then `x - y` has law `μ ∗ ν.neg`. -/]
theorem Measure.mconv_inv_eq_map_div (μ ν : Measure G) [SFinite ν] :
    μ ∗ₘ ν.inv = (μ.prod ν).map (fun p ↦ p.1 / p.2) := by
  have h : μ.prod (ν.map Inv.inv) = (μ.prod ν).map (Prod.map id Inv.inv) := by
    simpa using map_prod_map μ ν measurable_id measurable_inv
  rw [mconv, Measure.inv, h, map_map measurable_mul (measurable_id.prodMap measurable_inv)]
  simp [comp_def, div_eq_mul_inv]

/-- The quotient map `(x, y) ↦ x / y` carries `μ.prod ν` to `μ ∗ₘ ν.inv`. -/
@[to_additive /-- The difference map `(x, y) ↦ x - y` carries `μ.prod ν` to `μ ∗ ν.neg`. -/]
theorem measurePreserving_div_mconv_inv (μ ν : Measure G) [SFinite ν] :
    MeasurePreserving (fun p : G × G ↦ p.1 / p.2) (μ.prod ν) (μ ∗ₘ ν.inv) :=
  ⟨by fun_prop, (Measure.mconv_inv_eq_map_div μ ν).symm⟩

/-- **The law of a quotient of independent pairs.** If `x`, `x'`, `y` and `y'` are independent with
laws `μ`, `μ'`, `ν` and `ν'`, then the quotients `x / y` and `x' / y'` are independent with laws
`μ ∗ₘ ν.inv` and `μ' ∗ₘ ν'.inv`. -/
@[to_additive measurePreserving_sub_prod_conv_neg
/-- **The law of a difference of independent pairs.** If `x`, `x'`, `y` and `y'` are independent
with laws `μ`, `μ'`, `ν` and `ν'`, then the differences `x - y` and `x' - y'` are independent with
laws `μ ∗ ν.neg` and `μ' ∗ ν'.neg`. -/]
theorem measurePreserving_div_prod_mconv_inv {H : Type*} [DivInvMonoid H] [MeasurableSpace H]
    [MeasurableMul₂ H] [MeasurableInv H] (μ ν : Measure G) (μ' ν' : Measure H) [SFinite μ]
    [SFinite ν] [SFinite μ'] [SFinite ν'] :
    MeasurePreserving (fun p : (G × H) × (G × H) ↦ (p.1.1 / p.2.1, p.1.2 / p.2.2))
      ((μ.prod μ').prod (ν.prod ν')) ((μ ∗ₘ ν.inv).prod (μ' ∗ₘ ν'.inv)) :=
  ((measurePreserving_div_mconv_inv μ ν).prod (measurePreserving_div_mconv_inv μ' ν')).comp
    (measurePreserving_prodProdProdComm μ μ' ν ν')

/-- **The law of a coordinatewise quotient of independent product samples.** If `x` and `y` are
independent samples of the finite product measures `Measure.pi μ` and `Measure.pi ν`, then the
coordinatewise quotient `x / y` has law `Measure.pi fun i ↦ μ i ∗ₘ (ν i).inv`. -/
@[to_additive /-- **The law of a coordinatewise difference of independent product samples.** If `x`
and `y` are independent samples of the finite product measures `Measure.pi μ` and `Measure.pi ν`,
then the coordinatewise difference `x - y` has law `Measure.pi fun i ↦ μ i ∗ (ν i).neg`. -/]
theorem Measure.pi_mconv_inv_eq_map_div {ι : Type*} [Fintype ι] (μ ν : ι → Measure G)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i ↦ μ i ∗ₘ (ν i).inv) =
      ((Measure.pi μ).prod (Measure.pi ν)).map (fun p ↦ p.1 / p.2) := by
  -- `MeasurableEquiv.arrowProdEquivProdArrow` has no `_apply` simp lemma, so unfold it to reach
  -- the `@[simps]` lemmas of the underlying `Equiv.arrowProdEquivProdArrow`.
  have h : ((fun p : (ι → G) × (ι → G) ↦ p.1 / p.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow G G ι) =
        fun (z : ι → G × G) i ↦ (z i).1 / (z i).2 := by
    funext z i; simp [MeasurableEquiv.arrowProdEquivProdArrow]
  rw [← (measurePreserving_arrowProdEquivProdArrow G G ι μ ν).map_eq,
    map_map (by fun_prop) (MeasurableEquiv.measurable _), h,
    pi_map_pi (f := fun _ (q : G × G) ↦ q.1 / q.2) fun _ ↦ by fun_prop]
  simp_rw [Measure.mconv_inv_eq_map_div]

/-- **Change of variables to a base point and coordinatewise quotients.** Let `μ` be a
right-invariant measure on `G`, and `y⁰`, `y¹` independent samples of the products of the
finite measures `ν₀ i` and `ν₁ i` on `ι → G`. For every measurable `g : (ι → G) → G`, the map
`(x, y⁰, y¹) ↦ (x * g y⁰, y¹ / y⁰)` carries `μ ⊗ (Measure.pi ν₀ ⊗ Measure.pi ν₁)` to
`μ ⊗ Measure.pi fun i ↦ ν₁ i ∗ₘ (ν₀ i).inv`. -/
@[to_additive measurePreserving_add_comp_prod_sub
/-- **Change of variables to a base point and coordinatewise differences.** Let `μ`
be a right-invariant measure on `G`, and `y⁰`, `y¹` independent samples of the products of the
finite measures `ν₀ i` and `ν₁ i` on `ι → G`. For every measurable `g : (ι → G) → G`, the map
`(x, y⁰, y¹) ↦ (x + g y⁰, y¹ - y⁰)` carries `μ ⊗ (Measure.pi ν₀ ⊗ Measure.pi ν₁)` to
`μ ⊗ Measure.pi fun i ↦ ν₁ i ∗ (ν₀ i).neg`. For `g y = ∑ i, y i` this is the change of variables
`(x, y⁰, y¹) ↦ (x + ∑ i, y⁰ i, y¹ - y⁰)`. -/]
theorem measurePreserving_mul_comp_prod_div {ι : Type*} [Fintype ι] (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] (ν₀ ν₁ : ι → Measure G) [∀ i, IsFiniteMeasure (ν₀ i)]
    [∀ i, IsFiniteMeasure (ν₁ i)] {g : (ι → G) → G} (hg : Measurable g) :
    MeasurePreserving (fun z : G × ((ι → G) × (ι → G)) ↦ (z.1 * g z.2.1, z.2.2 / z.2.1))
      (μ.prod ((Measure.pi ν₀).prod (Measure.pi ν₁)))
      (μ.prod (Measure.pi fun i ↦ ν₁ i ∗ₘ (ν₀ i).inv)) := by
  have hlaw : MeasurePreserving (fun y : (ι → G) × (ι → G) ↦ y.2 / y.1)
      ((Measure.pi ν₀).prod (Measure.pi ν₁)) (Measure.pi fun i ↦ ν₁ i ∗ₘ (ν₀ i).inv) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.pi_mconv_inv_eq_map_div, ← Measure.prod_swap,
      Measure.map_map (by fun_prop) measurable_swap, comp_def]
    simp_rw [Prod.fst_swap, Prod.snd_swap]
  exact ((MeasurePreserving.id μ).prod hlaw).comp
    (measurePreserving_mul_comp_prod μ _ (hg.comp measurable_fst))

end DivisionLaw

end MeasureTheory
