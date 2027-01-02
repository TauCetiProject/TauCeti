/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Group.OrbitCutoff.Scaling
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Quotient measures on orbit spaces

Let a group `H` with a right invariant measure `ν` act on a measurable space `X`, and let
`H \ X` be the orbit space `MulAction.orbitRel.Quotient H X` with its quotient σ-algebra. This file
sets up the correspondence between measures on `H \ X` and measures on `X`.

* In one direction, a measure `ρ` on `H \ X` *unfolds* to the measure `ν.orbitUnfold ρ` on `X`
  with `∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ`.
* In the other, a measure `μ` on `X` has the *quotient measure* `ν.quotientMeasure μ`, the image of
  `β μ` for an orbit cutoff `β` (`MeasureTheory.IsOrbitCutoff`), a weight with integral one on
  every orbit.

If the action has an orbit cutoff, then `ν.quotientMeasure (ν.orbitUnfold ρ) = ρ`
(`MeasureTheory.Measure.quotientMeasure_orbitUnfold`). So at most one measure on `H \ X` unfolds
to a given `μ`, and it is `ν.quotientMeasure μ` if it exists. In that case it exists exactly when
`(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`
(`MeasureTheory.Measure.orbitUnfold_quotientMeasure_eq_iff`,
`MeasureTheory.Measure.measurePreserving_smul_orbitUnfold`). That hypothesis holds if `ν` is
inversion invariant and `μ` is `H`-invariant (`MeasureTheory.measurePreserving_cutoffMeasure`), and
if `H` scales `μ` by the modular character
(`MeasureTheory.IsOrbitCutoff.measurePreserving_smul_of_map_smul_eq`). Under it, this file gives
the integration formula for measurable functions with values in `[0, ∞]` and for integrable
functions.

The integral of `f` along the orbit `q` is written `∫ h, f (h • q.out) ∂ν`. By right invariance
of `ν` it does not depend on the representative (`MeasureTheory.lintegral_smul_out`,
`MeasureTheory.integral_smul_out`).

## Main definitions

* `MeasureTheory.Measure.orbitUnfold ν ρ`: the measure on `X` to which `ρ` unfolds.
* `MeasureTheory.Measure.quotientMeasure ν μ`: the quotient measure on `H \ X`.

## Main results

* `MeasureTheory.Measure.lintegral_orbitUnfold`, `MeasureTheory.Measure.integral_orbitUnfold`:
  integrals for the unfolded measure as iterated integrals.
* `MeasureTheory.Measure.setLIntegral_orbitUnfold_comp_mk_le`: the integral over a set `K`, for the
  unfolded measure, of a function on the orbit space is at most the integral over the image of `K`
  times the measure of the set of `h` for which `h • K` meets `K`.
* `MeasureTheory.Measure.lintegral_quotientMeasure_lintegral`,
  `MeasureTheory.Measure.integral_quotientMeasure_integral`: the integration formula.
* `MeasureTheory.Measure.lintegral_quotientMeasure`,
  `MeasureTheory.Measure.integral_quotientMeasure`: integrals for the quotient measure as integrals
  for the cutoff measure.
* `MeasureTheory.Measure.eq_quotientMeasure_iff`: uniqueness, if the action has an orbit cutoff.
* `MeasureTheory.Measure.quotientMeasure_smul_left`,
  `MeasureTheory.Measure.quotientMeasure_smul_right`: scaling in `ν`, by `0 < c < ∞` if the action
  has an orbit cutoff and `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, and in `μ`.
* `MeasureTheory.Measure.measurePreserving_orbitRelQuotientMap_quotientMeasure`,
  `MeasureTheory.Measure.smulInvariantMeasure_quotientMeasure`: if `(x, h) ↦ h • x` carries
  `ν.cutoffMeasure μ × ν` to `μ`, then an equivariant map `X → Y` that preserves the measures, where
  the action on `Y` has an orbit cutoff, induces a map of orbit spaces that preserves the quotient
  measures. The same holds for an action on `X` that commutes with that of `H` and preserves `μ`, if
  the action of `H` has an orbit cutoff.
* `MeasureTheory.Measure.smulInvariantMeasure_orbitUnfold`: conversely, a measure on `H \ X`
  invariant under an action that commutes with that of `H` unfolds to an invariant measure on `X`.
* `MeasureTheory.integral_smul_out_eq_self`: for such a measure on `H \ X`, the integral over
  `H \ X` of an `H`-invariant function on `X` does not change if the function is translated.
* `MeasureTheory.MeasurePreserving.integral_out_eq_of_smul_invariant`: if `ρ` is the image of a
  measure `m` on `X`, the integral over `H \ X` of an `H`-invariant function on `X` is its integral
  for `m`.
* `MeasureTheory.Measure.map_smul_orbitUnfold_eq_modularCharacter_inv_smul`: `H` scales an unfolded
  measure by its modular character. So if it is `H`-invariant, `σ`-finite and not zero, then `ν` is
  left invariant (`MeasureTheory.Measure.isMulLeftInvariant_of_smulInvariantMeasure_orbitUnfold`).

Every definition and result that does not involve the modular character has an additive version, for
an additive group acting by `h +ᵥ x`: `MeasureTheory.Measure.addOrbitUnfold`,
`MeasureTheory.Measure.addQuotientMeasure` and their lemmas.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]

/-! ### Translation of an integral over the orbit space -/

omit [MeasurableSpace H] [MeasurableSpace X] in
/-- **Translation of an integral over `H \ X`**: if an action of `L` on `X` commutes with that of
`H`, and `ρ` is an `L`-invariant measure on `H \ X`, then the integral over `H \ X` of a translate
of an `H`-invariant function `f` on `X` is that of `f`. No measurability or integrability of `f` is
needed. -/
@[to_additive /-- **Translation of an integral over `H \ X`**: if an additive action of `L` on `X`
commutes with that of `H`, and `ρ` is an `L`-invariant measure on `H \ X`, then the integral over
`H \ X` of a translate of an `H`-invariant function `f` on `X` is that of `f`. No measurability or
integrability of `f` is needed. -/]
theorem integral_smul_out_eq_self {L : Type*} [Group L] [MulAction L X] [SMulCommClass L H X]
    [MeasurableSpace (orbitRel.Quotient H X)] [MeasurableConstSMul L (orbitRel.Quotient H X)]
    (ρ : Measure (orbitRel.Quotient H X)) [SMulInvariantMeasure L (orbitRel.Quotient H X) ρ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ∀ (h : H) (x : X), f (h • x) = f x) (l : L) :
    ∫ q, f (l • q.out) ∂ρ = ∫ q, f q.out ∂ρ := by
  simp only [TauCeti.MulAction.apply_smul_out_of_smul_invariant hf]
  exact integral_smul_eq_self (fun q : orbitRel.Quotient H X ↦ f q.out)

omit [MeasurableSpace H] in
/-- If the image of a measure `m` on `X` in `H \ X` is `ρ`, then the integral over `H \ X` of an
`H`-invariant strongly measurable function `f` on `X` is its integral for `m`. -/
@[to_additive /-- If the image of a measure `m` on `X` in `H \ X` is `ρ`, for an additive action of
`H` on `X`, then the integral over `H \ X` of an `H`-invariant strongly measurable function `f` on
`X` is its integral for `m`. -/]
theorem MeasurePreserving.integral_out_eq_of_smul_invariant {m : Measure X}
    {ρ : Measure (orbitRel.Quotient H X)} (hm : MeasurePreserving (Quotient.mk (orbitRel H X)) m ρ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : StronglyMeasurable f)
    (hinv : ∀ (h : H) (x : X), f (h • x) = f x) : ∫ q, f q.out ∂ρ = ∫ x, f x ∂m := by
  rw [← hm.map_eq, integral_map hm.aemeasurable
    (hf.comp_out_of_smul_invariant hinv).aestronglyMeasurable]
  simp only [TauCeti.MulAction.apply_out_mk_of_smul_invariant hinv]

/-! ### Integrals along an orbit -/

section Orbit

variable {ν : Measure H} [ν.IsMulRightInvariant] [MeasurableMul H]

omit [MeasurableSpace X] in
/-- The lower integral of `f` along the orbit of `x` may be computed from the chosen representative
of the orbit. -/
@[to_additive /-- The lower integral of `f` along the orbit of `x` may be computed from the chosen
representative of the orbit. -/]
theorem lintegral_smul_out (f : X → ℝ≥0∞) (x : X) :
    ∫⁻ h, f (h • (Quotient.mk (orbitRel H X) x).out) ∂ν = ∫⁻ h, f (h • x) ∂ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact (lintegral_mul_right_eq_self (fun h ↦ f (h • Quotient.out _)) g).symm

omit [MeasurableSpace X] in
/-- Integrability of `f` along the orbit of `x` may be tested from the chosen representative of the
orbit. -/
@[to_additive /-- Integrability of `f` along the orbit of `x` may be tested from the chosen
representative of the orbit. -/]
theorem integrable_smul_out_iff {E : Type*} [NormedAddCommGroup E] (f : X → E) (x : X) :
    Integrable (fun h ↦ f (h • (Quotient.mk (orbitRel H X) x).out)) ν ↔
      Integrable (fun h ↦ f (h • x)) ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact ((measurePreserving_mul_right ν g).integrable_comp_emb (measurableEmbedding_mulRight g)
    (g := fun h ↦ f (h • Quotient.out _))).symm

omit [MeasurableSpace X] in
/-- The integral of `f` along the orbit of `x` may be computed from the chosen representative of
the orbit. -/
@[to_additive /-- The integral of `f` along the orbit of `x` may be computed from the chosen
representative of the orbit. -/]
theorem integral_smul_out {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E)
    (x : X) :
    ∫ h, f (h • (Quotient.mk (orbitRel H X) x).out) ∂ν = ∫ h, f (h • x) ∂ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact (integral_mul_right_eq_self (fun h ↦ f (h • Quotient.out _)) g).symm

variable [SFinite ν] [MeasurableSMul₂ H X]

/-- The lower integral of a measurable function along the orbits is measurable on the orbit
space. -/
@[to_additive /-- The lower integral of a measurable function along the orbits is measurable on the
orbit space. -/]
theorem _root_.Measurable.lintegral_smul_out {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : orbitRel.Quotient H X ↦ ∫⁻ h, f (h • q.out) ∂ν := by
  refine measurable_from_quotient.2 ?_
  have h : Measurable fun x : X ↦ ∫⁻ h, f (h • x) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p : X × H ↦ f (p.2 • p.1)) (by fun_prop)
  simpa only [Function.comp_def, MeasureTheory.lintegral_smul_out] using h

/-- The integral of a strongly measurable function along the orbits is strongly measurable on the
orbit space. -/
@[to_additive /-- The integral of a strongly measurable function along the orbits is strongly
measurable on the orbit space. -/]
theorem StronglyMeasurable.integral_smul_out {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun q : orbitRel.Quotient H X ↦ ∫ h, f (h • q.out) ∂ν := by
  refine stronglyMeasurable_from_quotient.2 ?_
  have h : StronglyMeasurable fun x : X ↦ ∫ h, f (h • x) ∂ν :=
    StronglyMeasurable.integral_prod_right' (f := fun p : X × H ↦ f (p.2 • p.1))
      (hf.comp_measurable (by fun_prop))
  simpa only [Function.comp_def, MeasureTheory.integral_smul_out] using h

end Orbit

namespace Measure

/-! ### Unfolding a measure on the orbit space -/

/-- The measure on `X` to which a measure `ρ` on the orbit space `H \ X` **unfolds**: the integral
over `ρ` of the images of `ν` on the orbits. For `ν` right invariant,
`∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ`
(`MeasureTheory.Measure.lintegral_orbitUnfold`). -/
@[to_additive addOrbitUnfold /-- The measure on `X` to which a measure `ρ` on the orbit space
`H \ X` **unfolds**: the integral over `ρ` of the images of `ν` on the orbits. For `ν` right
invariant, `∫_X f d(ν.addOrbitUnfold ρ) = ∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) dρ`
(`MeasureTheory.Measure.lintegral_addOrbitUnfold`). -/]
noncomputable def orbitUnfold (ν : Measure H) (ρ : Measure (orbitRel.Quotient H X)) : Measure X :=
  ρ.bind fun q ↦ ν.map (· • q.out)

variable (ν : Measure H)

@[to_additive addOrbitUnfold_def]
theorem orbitUnfold_def (ρ : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold ρ = ρ.bind fun q ↦ ν.map (· • q.out) :=
  (rfl)

/-- The zero measure on the orbit space unfolds to the zero measure. -/
@[to_additive (attr := simp) addOrbitUnfold_zero /-- The zero measure on the orbit space unfolds to
the zero measure. -/]
theorem orbitUnfold_zero : ν.orbitUnfold (0 : Measure (orbitRel.Quotient H X)) = 0 := by
  rw [orbitUnfold_def, bind_zero_left]

/-- The **quotient measure** on the orbit space `H \ X` of a measure `μ` on `X`, for a measure `ν`
on `H`: the image of `μ` weighted by an orbit cutoff. When `ν` is right invariant and s-finite, the
action is measurable and has an orbit cutoff, and `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν`
to `μ`, it is the only measure on `H \ X` with `∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for all
measurable `f ≥ 0` (`MeasureTheory.Measure.eq_quotientMeasure_iff`). -/
@[to_additive /-- The **quotient measure** on the orbit space `H \ X` of a measure `μ` on `X`, for a
measure `ν` on `H`: the image of `μ` weighted by an additive orbit cutoff. When `ν` is right
invariant and s-finite, the additive action is measurable and has an additive orbit cutoff, and
`(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, it is the only measure on `H \ X` with
`∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) = ∫_X f dμ` for all measurable `f ≥ 0`
(`MeasureTheory.Measure.eq_addQuotientMeasure_iff`). -/]
noncomputable def quotientMeasure (μ : Measure X) : Measure (orbitRel.Quotient H X) :=
  (ν.cutoffMeasure μ).map (Quotient.mk (orbitRel H X))

@[to_additive]
theorem quotientMeasure_def (μ : Measure X) :
    ν.quotientMeasure μ = (ν.cutoffMeasure μ).map (Quotient.mk (orbitRel H X)) :=
  (rfl)

/-- The quotient map carries the cutoff measure to the quotient measure. -/
@[to_additive /-- The quotient map carries the cutoff measure to the quotient measure. -/]
theorem measurePreserving_quotient_mk_quotientMeasure (μ : Measure X) :
    MeasurePreserving (Quotient.mk (orbitRel H X)) (ν.cutoffMeasure μ) (ν.quotientMeasure μ) :=
  ⟨measurable_quotient_mk'', (quotientMeasure_def ν μ).symm⟩

@[to_additive (attr := simp)]
theorem quotientMeasure_zero : ν.quotientMeasure (0 : Measure X) = 0 := by
  rw [quotientMeasure_def, cutoffMeasure_zero, Measure.map_zero]

/-- The quotient measure is additive in the measure on `X`. -/
@[to_additive (attr := simp) /-- The quotient measure is additive in the measure on `X`. -/]
theorem quotientMeasure_add (μ μ' : Measure X) :
    ν.quotientMeasure (μ + μ') = ν.quotientMeasure μ + ν.quotientMeasure μ' := by
  rw [quotientMeasure_def, cutoffMeasure_add, Measure.map_add _ _ measurable_quotient_mk'',
    ← quotientMeasure_def, ← quotientMeasure_def]

/-- Scaling the measure on `X` scales the quotient measure by the same factor. -/
@[to_additive (attr := simp) (dont_translate := R) addQuotientMeasure_smul_right /-- Scaling the
measure on `X` scales the quotient measure by the same factor. -/]
theorem quotientMeasure_smul_right {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (μ : Measure X) : ν.quotientMeasure (c • μ) = c • ν.quotientMeasure μ := by
  rw [← smul_one_smul ℝ≥0∞ c μ, quotientMeasure_def, cutoffMeasure_smul,
    Measure.map_smul _ measurable_quotient_mk''.aemeasurable, ← quotientMeasure_def,
    smul_one_smul]

/-- The quotient measure of a measurable set `U` of orbits is the cutoff measure of the union of the
orbits in `U`. This is not a `simp` lemma, since the cutoff measure depends on the choice of an
orbit cutoff, while the quotient measure does not under the hypotheses of
`MeasureTheory.Measure.eq_quotientMeasure_iff`. -/
@[to_additive /-- The quotient measure of a measurable set `U` of orbits is the cutoff measure of
the union of the orbits in `U`. This is not a `simp` lemma, since the cutoff measure depends on the
choice of an additive orbit cutoff, while the quotient measure does not under the hypotheses of
`MeasureTheory.Measure.eq_addQuotientMeasure_iff`. -/]
theorem quotientMeasure_apply (μ : Measure X) {U : Set (orbitRel.Quotient H X)}
    (hU : MeasurableSet U) :
    ν.quotientMeasure μ U = ν.cutoffMeasure μ (Quotient.mk (orbitRel H X) ⁻¹' U) := by
  rw [quotientMeasure_def, map_apply measurable_quotient_mk'' hU]

@[to_additive]
instance sFinite_quotientMeasure (μ : Measure X) [SFinite μ] : SFinite (ν.quotientMeasure μ) := by
  rw [quotientMeasure_def, cutoffMeasure_def]
  infer_instance

variable {ν} {μ : Measure X} {ρ : Measure (orbitRel.Quotient H X)}

/-- The lower integral of an almost everywhere measurable `F` over `H \ X` for the quotient measure
is that of `x ↦ F (H x)` for `ν.cutoffMeasure μ`. No unfolding hypothesis is needed. The
integration formula, for functions on `X`, is
`MeasureTheory.Measure.lintegral_quotientMeasure_lintegral`. -/
@[to_additive /-- The lower integral of an almost everywhere measurable `F` over `H \ X` for the
quotient measure is that of `x ↦ F (H x)` for `ν.addCutoffMeasure μ`. No unfolding hypothesis is
needed. The integration formula, for functions on `X`, is
`MeasureTheory.Measure.lintegral_addQuotientMeasure_lintegral`. -/]
theorem lintegral_quotientMeasure {F : orbitRel.Quotient H X → ℝ≥0∞}
    (hF : AEMeasurable F (ν.quotientMeasure μ)) :
    ∫⁻ q, F q ∂ν.quotientMeasure μ = ∫⁻ x, F (Quotient.mk _ x) ∂ν.cutoffMeasure μ := by
  rw [quotientMeasure_def] at hF ⊢
  exact lintegral_map' hF measurable_quotient_mk''.aemeasurable

/-- The integral of `F` over `H \ X` for the quotient measure is that of `x ↦ F (H x)` for
`ν.cutoffMeasure μ`. No unfolding hypothesis is needed. The integration formula, for functions on
`X`, is `MeasureTheory.Measure.integral_quotientMeasure_integral`. -/
@[to_additive /-- The integral of `F` over `H \ X` for the quotient measure is that of `x ↦ F (H x)`
for `ν.addCutoffMeasure μ`. No unfolding hypothesis is needed. The integration formula, for
functions on `X`, is `MeasureTheory.Measure.integral_addQuotientMeasure_integral`. -/]
theorem integral_quotientMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : orbitRel.Quotient H X → E} (hF : AEStronglyMeasurable F (ν.quotientMeasure μ)) :
    ∫ q, F q ∂ν.quotientMeasure μ = ∫ x, F (Quotient.mk _ x) ∂ν.cutoffMeasure μ := by
  rw [quotientMeasure_def] at hF ⊢
  exact integral_map measurable_quotient_mk''.aemeasurable hF

variable [MeasurableMul H] [ν.IsMulRightInvariant] [SFinite ν] [MeasurableSMul₂ H X]

@[to_additive]
private theorem measurable_map_smul_out :
    Measurable fun q : orbitRel.Quotient H X ↦ ν.map (· • q.out) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h := (measurable_one.indicator hs : Measurable (s.indicator (1 : X → ℝ≥0∞)))
  simpa only [← lintegral_map h (measurable_smul_const _), lintegral_indicator_one hs] using
    h.lintegral_smul_out (H := H) (ν := ν)

/-- **Unfolding**: `∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ` for almost
everywhere measurable `f ≥ 0`. -/
@[to_additive lintegral_addOrbitUnfold /-- **Unfolding**:
`∫_X f d(ν.addOrbitUnfold ρ) = ∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) dρ` for almost everywhere measurable
`f ≥ 0`. -/]
theorem lintegral_orbitUnfold (ρ : Measure (orbitRel.Quotient H X)) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (ν.orbitUnfold ρ)) :
    ∫⁻ x, f x ∂ν.orbitUnfold ρ = ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ρ := by
  rw [orbitUnfold_def] at hf ⊢
  exact lintegral_bind_map measurable_map_smul_out.aemeasurable
    (.of_forall fun q ↦ (measurable_smul_const q.out).aemeasurable) hf

/-- The unfolding of `ρ` gives a measurable set `s` the integral over `ρ` of the mass of the part
of each orbit in `s`. -/
@[to_additive addOrbitUnfold_apply /-- The unfolding of `ρ` gives a measurable set `s` the integral
over `ρ` of the mass of the part of each orbit in `s`. -/]
theorem orbitUnfold_apply (ρ : Measure (orbitRel.Quotient H X)) {s : Set X}
    (hs : MeasurableSet s) :
    ν.orbitUnfold ρ s = ∫⁻ q, ν {h | h • q.out ∈ s} ∂ρ := by
  rw [orbitUnfold_def, bind_apply hs measurable_map_smul_out.aemeasurable]
  exact lintegral_congr fun q ↦ map_apply (measurable_smul_const q.out) hs

/-- The integral over a measurable set `K` in `X`, for the unfolding of `ρ`, of the pullback of a
measurable function `F ≥ 0` on the orbit space is at most the integral of `F` over the image of `K`
times the measure of the set of `h` for which `h • K` meets `K`. -/
@[to_additive setLIntegral_addOrbitUnfold_comp_mk_le /-- The integral over a measurable set `K` in
`X`, for the unfolding of `ρ`, of the pullback of a measurable function `F ≥ 0` on the orbit space
is at most the integral of `F` over the image of `K` times the measure of the set of `h` for which
`h +ᵥ K` meets `K`. -/]
theorem setLIntegral_orbitUnfold_comp_mk_le {K : Set X} (hK : MeasurableSet K)
    (ρ : Measure (orbitRel.Quotient H X)) {F : orbitRel.Quotient H X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in K, F (Quotient.mk (orbitRel H X) x) ∂ν.orbitUnfold ρ ≤
      ν {h : H | ((h • ·) '' K ∩ K).Nonempty} *
        ∫⁻ q in Quotient.mk (orbitRel H X) '' K, F q ∂ρ := by
  set S : Set H := {h : H | ((h • ·) '' K ∩ K).Nonempty}
  have h_le (q : orbitRel.Quotient H X) : ν {h : H | h • q.out ∈ K} * F q ≤
      (Quotient.mk (orbitRel H X) '' K).indicator (fun q ↦ ν S * F q) q := by
    by_cases hq : q ∈ Quotient.mk (orbitRel H X) '' K
    · obtain ⟨x, hx, rfl⟩ := hq
      obtain ⟨a, ha⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
      rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx), ← measure_preimage_mul_right ν a]
      gcongr
      refine fun h hh ↦ ⟨h • x, Set.mem_image_of_mem _ hx, ?_⟩
      rwa [Set.mem_preimage, Set.mem_ofPred_eq, mul_smul, ha] at hh
    · have h_empty : {h : H | h • q.out ∈ K} = ∅ := Set.eq_empty_of_forall_notMem fun h hh ↦
        hq ⟨_, hh, (Quotient.sound (mem_orbit q.out h)).trans q.out_eq⟩
      rw [h_empty, measure_empty, zero_mul]
      exact zero_le
  have hFK : Measurable (K.indicator fun x ↦ F (Quotient.mk (orbitRel H X) x)) :=
    (hF.comp measurable_quotient_mk'').indicator hK
  calc ∫⁻ x in K, F (Quotient.mk (orbitRel H X) x) ∂ν.orbitUnfold ρ
      = ∫⁻ q, ν {h : H | h • q.out ∈ K} * F q ∂ρ := by
        rw [← lintegral_indicator hK, lintegral_orbitUnfold ρ hFK.aemeasurable]
        refine lintegral_congr fun q ↦ ?_
        have hq (h : H) : K.indicator (fun x ↦ F (Quotient.mk (orbitRel H X) x)) (h • q.out) =
            {h : H | h • q.out ∈ K}.indicator (fun _ ↦ F q) h := by
          have : Quotient.mk (orbitRel H X) (h • q.out) = q :=
            (Quotient.sound (mem_orbit q.out h)).trans q.out_eq
          classical simp only [Set.indicator_apply, Set.mem_ofPred_eq, this]
        have hm : MeasurableSet {h : H | h • q.out ∈ K} :=
          measurable_smul_const q.out hK
        simp only [hq, lintegral_indicator_const hm, mul_comm (F q)]
    _ ≤ ∫⁻ q, (Quotient.mk (orbitRel H X) '' K).indicator (fun q ↦ ν S * F q) q ∂ρ :=
        lintegral_mono h_le
    _ ≤ ∫⁻ q in Quotient.mk (orbitRel H X) '' K, ν S * F q ∂ρ := lintegral_indicator_le _ _
    _ = ν S * ∫⁻ q in Quotient.mk (orbitRel H X) '' K, F q ∂ρ := lintegral_const_mul _ hF

/-- Unfolding is additive in the measure on the orbit space. -/
@[to_additive (attr := simp) addOrbitUnfold_add /-- Unfolding is additive in the measure on the
orbit space. -/]
theorem orbitUnfold_add (ρ ρ' : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold (ρ + ρ') = ν.orbitUnfold ρ + ν.orbitUnfold ρ' := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_add_measure, lintegral_orbitUnfold _ hf.aemeasurable]

/-- Unfolding commutes with scaling the measure on the orbit space. -/
@[to_additive (attr := simp) (dont_translate := R) addOrbitUnfold_smul_right /-- Unfolding commutes
with scaling the measure on the orbit space. -/]
theorem orbitUnfold_smul_right {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (ρ : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold (c • ρ) = c • ν.orbitUnfold ρ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_smul_measure, lintegral_orbitUnfold _ hf.aemeasurable]

/-- Unfolding commutes with scaling the measure on `H`. -/
@[to_additive (attr := simp) (dont_translate := R) addOrbitUnfold_smul_left /-- Unfolding commutes
with scaling the measure on `H`. -/]
theorem orbitUnfold_smul_left {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R)
    (ρ : Measure (orbitRel.Quotient H X)) : (c • ν).orbitUnfold ρ = c • ν.orbitUnfold ρ := by
  rw [← smul_one_smul ℝ≥0∞ c ν, ← smul_one_smul ℝ≥0∞ c (ν.orbitUnfold ρ)]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_smul_measure, lintegral_orbitUnfold _ hf.aemeasurable, smul_eq_mul,
    lintegral_const_mul _ (hf.lintegral_smul_out (H := H) (ν := ν))]

/-- For any orbit cutoff `β`, a measure `ρ` on the orbit space is the image of its unfolding
weighted by `β`. -/
@[to_additive map_quotient_mk_withDensity_addOrbitUnfold /-- For any additive orbit cutoff `β`, a
measure `ρ` on the orbit space is the image of its unfolding weighted by `β`. -/]
theorem map_quotient_mk_withDensity_orbitUnfold {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β)
    (ρ : Measure (orbitRel.Quotient H X)) :
    ((ν.orbitUnfold ρ).withDensity β).map (Quotient.mk (orbitRel H X)) = ρ := by
  have hβm := hβ.measurable
  refine ext_of_lintegral _ fun F hF ↦ ?_
  have hFm : Measurable fun x : X ↦ F (Quotient.mk _ x) := hF.comp measurable_quotient_mk''
  rw [lintegral_map hF measurable_quotient_mk'',
    lintegral_withDensity_eq_lintegral_mul _ hβm hFm,
    lintegral_orbitUnfold _ (hβm.mul hFm).aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  have hq (h : H) : Quotient.mk (orbitRel H X) (h • q.out) = q :=
    (Quotient.sound (mem_orbit q.out h)).trans q.out_eq
  simp only [Pi.mul_apply, hq]
  rw [lintegral_mul_const _ (by fun_prop), hβ.lintegral_smul, one_mul]

section Cutoff

variable [HasOrbitCutoff ν X]

/-- If the action has an orbit cutoff for `ν`, then the quotient measure of the unfolding of `ρ` is
`ρ`. -/
@[to_additive (attr := simp) addQuotientMeasure_addOrbitUnfold /-- If the additive action has an
additive orbit cutoff for `ν`, then the quotient measure of the unfolding of `ρ` is `ρ`. -/]
theorem quotientMeasure_orbitUnfold (ρ : Measure (orbitRel.Quotient H X)) :
    ν.quotientMeasure (ν.orbitUnfold ρ) = ρ := by
  rw [quotientMeasure_def, cutoffMeasure_def]
  exact map_quotient_mk_withDensity_orbitUnfold (isOrbitCutoff_orbitCutoff ν) ρ

/-- If the action has an orbit cutoff for `ν`, then a measure on the orbit space is determined by
the measure on `X` to which it unfolds. -/
@[to_additive addOrbitUnfold_injective /-- If the additive action has an additive orbit cutoff for
`ν`, then a measure on the orbit space is determined by the measure on `X` to which it unfolds. -/]
theorem orbitUnfold_injective :
    Function.Injective (ν.orbitUnfold : Measure (orbitRel.Quotient H X) → Measure X) :=
  Function.LeftInverse.injective quotientMeasure_orbitUnfold

end Cutoff

/-- The image of `ν.cutoffMeasure μ × ν` under `(x, h) ↦ h • x` is the unfolding of the quotient
measure of `μ`. -/
@[to_additive map_vadd_addCutoffMeasure_prod /-- The image of `ν.addCutoffMeasure μ × ν` under
`(x, h) ↦ h +ᵥ x` is the unfolding of the quotient measure of `μ`. -/]
theorem map_smul_cutoffMeasure_prod (μ : Measure X) :
    ((ν.cutoffMeasure μ).prod ν).map (fun p : X × H ↦ p.2 • p.1) =
      ν.orbitUnfold (ν.quotientMeasure μ) := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_orbitUnfold _ hf.aemeasurable,
    lintegral_quotientMeasure hf.lintegral_smul_out.aemeasurable,
    lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]
  simp only [lintegral_smul_out]

/-- The quotient measure of `μ` unfolds to `μ` exactly when `(x, h) ↦ h • x` carries
`ν.cutoffMeasure μ × ν` to `μ`. -/
@[to_additive addOrbitUnfold_addQuotientMeasure_eq_iff /-- The quotient measure of `μ` unfolds to
`μ` exactly when `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`. -/]
theorem orbitUnfold_quotientMeasure_eq_iff :
    ν.orbitUnfold (ν.quotientMeasure μ) = μ ↔
      MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ := by
  rw [← map_smul_cutoffMeasure_prod]
  exact ⟨fun h ↦ ⟨by fun_prop, h⟩, fun h ↦ h.map_eq⟩

/-- If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then the quotient measure of `μ`
unfolds to `μ`. -/
@[to_additive addOrbitUnfold_addQuotientMeasure /-- If `(x, h) ↦ h +ᵥ x` carries
`ν.addCutoffMeasure μ × ν` to `μ`, then the quotient measure of `μ` unfolds to `μ`. -/]
theorem orbitUnfold_quotientMeasure
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    ν.orbitUnfold (ν.quotientMeasure μ) = μ :=
  orbitUnfold_quotientMeasure_eq_iff.2 hμ

/-- If the action has an orbit cutoff for `ν`, then an unfolded measure `m = ν.orbitUnfold ρ`
satisfies the hypothesis of the integration formula: `(x, h) ↦ h • x` carries
`ν.cutoffMeasure m × ν` to `m`. -/
@[to_additive measurePreserving_vadd_addOrbitUnfold /-- If the additive action has an additive orbit
cutoff for `ν`, then an unfolded measure `m = ν.addOrbitUnfold ρ` satisfies the hypothesis of the
integration formula: `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure m × ν` to `m`. -/]
theorem measurePreserving_smul_orbitUnfold [HasOrbitCutoff ν X]
    (ρ : Measure (orbitRel.Quotient H X)) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1)
      ((ν.cutoffMeasure (ν.orbitUnfold ρ)).prod ν) (ν.orbitUnfold ρ) :=
  orbitUnfold_quotientMeasure_eq_iff.1 (by rw [quotientMeasure_orbitUnfold])

/-- **The integration formula for nonnegative functions**: if `(x, h) ↦ h • x` carries
`ν.cutoffMeasure μ × ν` to `μ`, then `∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for almost
everywhere measurable `f` with values in `[0, ∞]`. -/
@[to_additive /-- **The integration formula for nonnegative functions**: if `(x, h) ↦ h +ᵥ x`
carries `ν.addCutoffMeasure μ × ν` to `μ`, then `∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) = ∫_X f dμ` for
almost everywhere measurable `f` with values in `[0, ∞]`. -/]
theorem lintegral_quotientMeasure_lintegral
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ν.quotientMeasure μ = ∫⁻ x, f x ∂μ := by
  have h_unfold := orbitUnfold_quotientMeasure hμ
  rw [← lintegral_orbitUnfold _ (h_unfold.symm ▸ hf), h_unfold]

/-- **Uniqueness of the quotient measure**: if the action has an orbit cutoff for `ν` and
`(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then `ν.quotientMeasure μ` is the only
measure on the orbit space for which the integration formula holds for all measurable `f ≥ 0`. -/
@[to_additive /-- **Uniqueness of the quotient measure**: if the additive action has an additive
orbit cutoff for `ν` and `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, then
`ν.addQuotientMeasure μ` is the only measure on the orbit space for which the integration formula
holds for all measurable `f ≥ 0`. -/]
theorem eq_quotientMeasure_iff [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    ρ = ν.quotientMeasure μ ↔ ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ρ = ∫⁻ x, f x ∂μ := by
  refine ⟨fun h f hf ↦ h ▸ lintegral_quotientMeasure_lintegral hμ hf.aemeasurable, fun h ↦ ?_⟩
  have h_unfold : ν.orbitUnfold ρ = μ :=
    ext_of_lintegral _ fun f hf ↦ by rw [lintegral_orbitUnfold _ hf.aemeasurable, h f hf]
  rw [← h_unfold, quotientMeasure_orbitUnfold]

/-- If the action has an orbit cutoff for `ν` and `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν`
to `μ`, then scaling the measure on `H` by `c`, for `0 < c < ∞`, scales the quotient measure by
`c⁻¹`. -/
@[to_additive addQuotientMeasure_smul_left /-- If the additive action has an additive orbit cutoff
for `ν` and `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, then scaling the measure on
`H` by `c`, for `0 < c < ∞`, scales the quotient measure by `c⁻¹`. -/]
theorem quotientMeasure_smul_left [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    (c • ν).quotientMeasure μ = c⁻¹ • ν.quotientMeasure μ := by
  have : HasOrbitCutoff (c • ν) X := by
    obtain ⟨c, rfl⟩ := ENNReal.isUnit_iff.2 ⟨hc, hc'⟩
    exact ((isOrbitCutoff_orbitCutoff ν).inv_smul c).hasOrbitCutoff
  have h_unfold : (c • ν).orbitUnfold (c⁻¹ • ν.quotientMeasure μ) = μ := by
    rw [orbitUnfold_smul_left, orbitUnfold_smul_right, orbitUnfold_quotientMeasure hμ, smul_smul,
      ENNReal.mul_inv_cancel hc hc', one_smul]
  rw [← quotientMeasure_orbitUnfold (ν := c • ν) (c⁻¹ • ν.quotientMeasure μ), h_unfold]

/-! ### Integrable functions -/

/-- A property that holds almost everywhere for the unfolding of `ρ` holds almost everywhere on
`ρ`-almost every orbit. -/
@[to_additive ae_ae_vadd_out_of_ae_addOrbitUnfold /-- A property that holds almost everywhere for
the unfolding of `ρ` holds almost everywhere on `ρ`-almost every orbit. -/]
theorem ae_ae_smul_out_of_ae_orbitUnfold {p : X → Prop} (hp : ∀ᵐ x ∂ν.orbitUnfold ρ, p x) :
    ∀ᵐ q ∂ρ, ∀ᵐ h ∂ν, p (h • q.out) := by
  rw [orbitUnfold_def] at hp
  exact ae_ae_comp_of_ae_bind_map measurable_map_smul_out.aemeasurable
    (.of_forall fun q ↦ (measurable_smul_const q.out).aemeasurable) hp

/-- If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then a property that holds almost
everywhere on `X` holds almost everywhere on almost every orbit. -/
@[to_additive /-- If `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, then a property
that holds almost everywhere on `X` holds almost everywhere on almost every orbit. -/]
theorem ae_ae_smul_out_of_ae
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q ∂ν.quotientMeasure μ, ∀ᵐ h ∂ν, p (h • q.out) := by
  rw [← orbitUnfold_quotientMeasure hμ] at hp
  exact ae_ae_smul_out_of_ae_orbitUnfold hp

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

/-- A function integrable for the unfolding of `ρ` is integrable along `ρ`-almost every orbit. -/
@[to_additive ae_integrable_vadd_out_of_addOrbitUnfold /-- A function integrable for the unfolding
of `ρ` is integrable along `ρ`-almost every orbit. -/]
theorem ae_integrable_smul_out_of_orbitUnfold (hf : Integrable f (ν.orbitUnfold ρ)) :
    ∀ᵐ q ∂ρ, Integrable (fun h ↦ f (h • q.out)) ν := by
  rw [orbitUnfold_def] at hf
  exact ae_integrable_comp_of_bind_map measurable_map_smul_out.aemeasurable
    (.of_forall fun q ↦ (measurable_smul_const q.out).aemeasurable) hf

/-- If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then a function integrable on `X` is
integrable along almost every orbit. -/
@[to_additive /-- If `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, then a function
integrable on `X` is integrable along almost every orbit. -/]
theorem ae_integrable_smul_out
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    ∀ᵐ q ∂ν.quotientMeasure μ, Integrable (fun h ↦ f (h • q.out)) ν := by
  rw [← orbitUnfold_quotientMeasure hμ] at hf
  exact ae_integrable_smul_out_of_orbitUnfold hf

variable [NormedSpace ℝ E]

/-- For a function integrable for the unfolding of `ρ`, the integral along the orbits is integrable
for `ρ`. -/
@[to_additive integrable_integral_vadd_out_of_addOrbitUnfold /-- For a function integrable for the
unfolding of `ρ`, the integral along the orbits is integrable for `ρ`. -/]
theorem integrable_integral_smul_out_of_orbitUnfold (hf : Integrable f (ν.orbitUnfold ρ)) :
    Integrable (fun q ↦ ∫ h, f (h • q.out) ∂ν) ρ := by
  rw [orbitUnfold_def] at hf
  exact integrable_integral_comp_of_bind_map measurable_map_smul_out.aemeasurable
    (.of_forall fun q ↦ (measurable_smul_const q.out).aemeasurable) hf

/-- **Unfolding for integrable functions**:
`∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ`. The inner integral exists on almost
every orbit (`MeasureTheory.Measure.ae_integrable_smul_out_of_orbitUnfold`) and is integrable on the
orbit space (`MeasureTheory.Measure.integrable_integral_smul_out_of_orbitUnfold`). -/
@[to_additive integral_addOrbitUnfold /-- **Unfolding for integrable functions**:
`∫_X f d(ν.addOrbitUnfold ρ) = ∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) dρ`. The inner integral exists on
almost every orbit (`MeasureTheory.Measure.ae_integrable_vadd_out_of_addOrbitUnfold`) and is
integrable on the orbit space
(`MeasureTheory.Measure.integrable_integral_vadd_out_of_addOrbitUnfold`). -/]
theorem integral_orbitUnfold (hf : Integrable f (ν.orbitUnfold ρ)) :
    ∫ x, f x ∂ν.orbitUnfold ρ = ∫ q, ∫ h, f (h • q.out) ∂ν ∂ρ := by
  rw [orbitUnfold_def] at hf ⊢
  exact integral_bind_map measurable_map_smul_out.aemeasurable
    (.of_forall fun q ↦ (measurable_smul_const q.out).aemeasurable) hf

/-- If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then the integral along the orbits
of a function integrable on `X` is integrable for the quotient measure. -/
@[to_additive /-- If `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`, then the integral
along the orbits of a function integrable on `X` is integrable for the quotient measure. -/]
theorem integrable_integral_smul_out
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    Integrable (fun q ↦ ∫ h, f (h • q.out) ∂ν) (ν.quotientMeasure μ) := by
  rw [← orbitUnfold_quotientMeasure hμ] at hf
  exact integrable_integral_smul_out_of_orbitUnfold hf

/-- **The integration formula for integrable functions**: if `(x, h) ↦ h • x` carries
`ν.cutoffMeasure μ × ν` to `μ`, then `∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for `f` integrable
with values in a real normed space.
The inner integral exists on almost every orbit
(`MeasureTheory.Measure.ae_integrable_smul_out`) and is integrable on the orbit space
(`MeasureTheory.Measure.integrable_integral_smul_out`). -/
@[to_additive /-- **The integration formula for integrable functions**: if `(x, h) ↦ h +ᵥ x` carries
`ν.addCutoffMeasure μ × ν` to `μ`, then `∫_{H \ X} ∫_H f (h +ᵥ x) dν(h) = ∫_X f dμ` for `f`
integrable with values in a real normed space. The inner integral exists on almost every orbit
(`MeasureTheory.Measure.ae_integrable_vadd_out`) and is integrable on the orbit space
(`MeasureTheory.Measure.integrable_integral_vadd_out`). -/]
theorem integral_quotientMeasure_integral
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    ∫ q, ∫ h, f (h • q.out) ∂ν ∂ν.quotientMeasure μ = ∫ x, f x ∂μ := by
  have h_unfold := orbitUnfold_quotientMeasure hμ
  rw [← integral_orbitUnfold (by rwa [h_unfold]), h_unfold]

/-! ### Maps of orbit spaces -/

omit [MeasurableMul H] [ν.IsMulRightInvariant] [MeasurableSMul₂ H X] in
/-- Let `σ : H → H'` preserve the measures on the acting groups, and suppose that the action of `H'`
on `Y` has an orbit cutoff for `ν'` and that `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to
`μ`. A `σ`-equivariant map `φ : X → Y` that preserves the measures on `X` and `Y` induces a map
`H \ X → H' \ Y` that preserves the quotient measures. -/
@[to_additive /-- Let `σ : H → H'` preserve the measures on the acting additive groups, and suppose
that the additive action of `H'` on `Y` has an additive orbit cutoff for `ν'` and that
`(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`. A `σ`-equivariant map `φ : X → Y` that
preserves the measures on `X` and `Y` induces a map `H \ X → H' \ Y` that preserves the quotient
measures. -/]
theorem measurePreserving_orbitRelQuotientMap_quotientMeasure {H' Y : Type*} [Group H']
    [MulAction H' Y] [MeasurableSpace H'] [MeasurableSpace Y] [MeasurableSMul₂ H' Y]
    {ν' : Measure H'} [HasOrbitCutoff ν' Y] {μ' : Measure Y} {σ : H → H'}
    (hσ : MeasurePreserving σ ν ν')
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (φ : X →ₑ[σ] Y) (hφ : MeasurePreserving φ μ μ') :
    MeasurePreserving φ.orbitRelQuotientMap (ν.quotientMeasure μ) (ν'.quotientMeasure μ') := by
  have hπ : Measurable (Quotient.mk (orbitRel H X)) := measurable_quotient_mk''
  have hπ' : Measurable (Quotient.mk (orbitRel H' Y)) := measurable_quotient_mk''
  have h_meas : Measurable φ.orbitRelQuotientMap :=
    measurable_from_quotient.2 (φ.orbitRelQuotientMap_comp_mk ▸ hπ'.comp hφ.measurable)
  refine ⟨h_meas, ?_⟩
  -- `(x, h) ↦ σ h • φ x` carries `ν.cutoffMeasure μ × ν` to `μ'`.
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • φ p.1)
      ((ν.cutoffMeasure μ).prod ν) μ' := by
    simpa only [Function.comp_def, map_smulₛₗ] using hφ.comp hμ
  have h_dist := identDistrib_cutoffMeasure_of_measurePreserving hσ h_unfold hπ' hφ.measurable
    fun h y ↦ Quotient.sound (mem_orbit y h)
  rw [quotientMeasure_def, quotientMeasure_def, Measure.map_map h_meas hπ,
    φ.orbitRelQuotientMap_comp_mk]
  exact h_dist.map_eq.symm

omit [MeasurableMul H] [ν.IsMulRightInvariant] in
/-- Suppose that the action of `H` has an orbit cutoff for `ν` and that `(x, h) ↦ h • x` carries
`ν.cutoffMeasure μ × ν` to `μ`. If an action on `X` commutes with the action of `H` and preserves
`μ`, then the induced action on the orbit space preserves the quotient measure. -/
@[to_additive /-- Suppose that the additive action of `H` has an additive orbit cutoff for `ν` and
that `(x, h) ↦ h +ᵥ x` carries `ν.addCutoffMeasure μ × ν` to `μ`. If an additive action on `X`
commutes with the additive action of `H` and preserves `μ`, then the induced additive action on the
orbit space preserves the quotient measure. -/]
theorem smulInvariantMeasure_quotientMeasure [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (L : Type*) [SMul L X] [SMulCommClass L H X] [MeasurableConstSMul L X]
    [SMulInvariantMeasure L X μ] :
    SMulInvariantMeasure L (orbitRel.Quotient H X) (ν.quotientMeasure μ) := by
  refine ⟨fun l s hs ↦ ?_⟩
  have h_map : (SMulCommClass.toMulActionHom H X l).orbitRelQuotientMap = (l • ·) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact MulActionHom.orbitRelQuotientMap_mk _ x
  have h := measurePreserving_orbitRelQuotientMap_quotientMeasure (.id ν) hμ
    (SMulCommClass.toMulActionHom H X l) (measurePreserving_smul l μ)
  rw [h_map] at h
  exact h.measure_preimage hs.nullMeasurableSet

/-- If an action on `X` commutes with the action of `H`, then a measure on the orbit space that is
invariant under the induced action unfolds to an invariant measure on `X`. -/
@[to_additive vaddInvariantMeasure_addOrbitUnfold /-- If an additive action on `X` commutes with the
additive action of `H`, then a measure on the orbit space that is invariant under the induced
additive action unfolds to an invariant measure on `X`. -/]
instance smulInvariantMeasure_orbitUnfold (L : Type*) [SMul L X] [SMulCommClass L H X]
    [MeasurableConstSMul L X] [SMulInvariantMeasure L (orbitRel.Quotient H X) ρ] :
    SMulInvariantMeasure L X (ν.orbitUnfold ρ) := by
  refine .of_measurePreserving fun l ↦ ⟨measurable_const_smul l, ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hfl : Measurable fun x ↦ f (l • x) := hf.comp (measurable_const_smul l)
  rw [lintegral_map hf (measurable_const_smul l), lintegral_orbitUnfold ρ hfl.aemeasurable,
    lintegral_orbitUnfold ρ hf.aemeasurable,
    ← (measurePreserving_smul l ρ).lintegral_comp (hf.lintegral_smul_out (H := H) (ν := ν))]
  refine lintegral_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h x =>
    rw [orbitRel.Quotient.smul_mk, lintegral_smul_out (fun x ↦ f (l • x)), lintegral_smul_out]
    simp only [smul_comm l]

omit [MeasurableMul H] [SFinite ν] in
/-- **`H` scales an unfolded measure by its modular character**: for a right invariant `ν`, the
image of `ν.orbitUnfold ρ` under `x ↦ a • x` is its multiple by `Δ(a⁻¹)`. So an unfolded measure
satisfies the hypothesis of
`MeasureTheory.IsOrbitCutoff.measurePreserving_smul_of_map_smul_eq`. -/
theorem map_smul_orbitUnfold_eq_modularCharacter_inv_smul [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [BorelSpace H] [IsFiniteMeasureOnCompacts ν]
    (ρ : Measure (orbitRel.Quotient H X)) (a : H) :
    (ν.orbitUnfold ρ).map (a • ·) = modularCharacter a⁻¹ • ν.orbitUnfold ρ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hfa : Measurable fun x ↦ f (a • x) := hf.comp (measurable_const_smul a)
  have h_ν (x : X) :
      ∫⁻ b, f (a • b • x) ∂ν = modularCharacter a⁻¹ * ∫⁻ b, f (b • x) ∂ν := by
    have h_map := lintegral_map (μ := ν) (f := fun b ↦ f (b • x)) (g := (a * ·))
      (hf.comp (measurable_smul_const x)) (measurable_const_mul a)
    rw [map_left_mul_eq_modularCharacter_inv_smul, ← coe_nnreal_smul, lintegral_smul_measure,
      smul_eq_mul] at h_map
    simpa only [mul_smul] using h_map.symm
  rw [lintegral_map hf (measurable_const_smul a), lintegral_orbitUnfold ρ hfa.aemeasurable,
    ← coe_nnreal_smul, lintegral_smul_measure, lintegral_orbitUnfold ρ hf.aemeasurable, smul_eq_mul,
    ← lintegral_const_mul _ hf.lintegral_smul_out]
  simp only [h_ν]

/-- If a nonzero measure on `H \ X` unfolds along a right invariant measure `ν` to an `H`-invariant
`σ`-finite measure on `X`, then `ν` is left invariant as well. -/
theorem isMulLeftInvariant_of_smulInvariantMeasure_orbitUnfold [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [BorelSpace H] [IsFiniteMeasureOnCompacts ν] (ρ : Measure (orbitRel.Quotient H X)) [NeZero ρ]
    [SigmaFinite (ν.orbitUnfold ρ)] [SMulInvariantMeasure H X (ν.orbitUnfold ρ)] :
    ν.IsMulLeftInvariant := by
  obtain rfl | hν := eq_or_ne ν 0
  · exact ⟨fun _ ↦ Measure.map_zero _⟩
  have h0 : ν.orbitUnfold ρ univ ≠ 0 := by
    simp [orbitUnfold_apply ρ MeasurableSet.univ, hν, NeZero.ne ρ]
  obtain ⟨s, -, -, hs, hs'⟩ := exists_subset_measure_lt_top MeasurableSet.univ
    (pos_iff_ne_zero.2 h0)
  refine ⟨fun a ↦ ?_⟩
  have h := congr($((measurePreserving_smul a (ν.orbitUnfold ρ)).map_eq) s)
  rw [map_smul_orbitUnfold_eq_modularCharacter_inv_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_eq_right hs.ne' hs'.ne, ENNReal.coe_eq_one] at h
  rw [map_left_mul_eq_modularCharacter_inv_smul, h, one_smul]

end Measure

end MeasureTheory
