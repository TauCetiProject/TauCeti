/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient

/-!
# Integrals over the orbit space of a diagonal action

Let a group `Λ` act on measure spaces `(X, ν)` and `(Y, μ)`, both s-finite, and diagonally on
`X × Y`. Mathlib's quotient measure on an orbit space `Λ \ Z` for a measure `m` on `Z` is a
measure `m'` with `m' = π_* (m|_s)` for every fundamental domain `s`
(`MeasureTheory.QuotientMeasureEqMeasurePreimage m m'`, `π` the quotient map). If `s` is a
fundamental domain in `Y`, then `X × s` is one in `X × Y`, so an integral over `Λ \ (X × Y)` is an
integral over `X × s`; by Fubini's theorem it is the integral over `Λ \ Y` of the integral over
`X` of the fibres:
`∫_{Λ\(X×Y)} F = ∫_{Λ\Y} ∫_X F(x, y) dν(x) dy`, and in the same way, when `Λ` has a
fundamental domain in `X`, `∫_{Λ\(X×Y)} F = ∫_{Λ\X} ∫_Y F(x, y) dμ(y) dx`. These identities
take the quotient measures as hypotheses (a quotient measure need not exist: the images of the
restrictions to two fundamental domains can differ) and the inner integral as a function on the
orbit space. Both are supplied by invariance: for a countable `Λ` acting measurably and measures
invariant under `Λ` the images agree (`MeasureTheory.IsFundamentalDomain.quotientMeasure_eq`),
and the fibre integral over a factor with an invariant measure is constant on orbits
(`MeasureTheory.integral_mk_smul_snd`, `MeasureTheory.integral_mk_smul_fst`). For a subgroup
`Λ` of a second countable locally compact Hausdorff group `R`, discrete in `R` and mapped
injectively onto a discrete subgroup of a second such group `G`, both fundamental domains exist,
and the quotient can be moved from `G` to `R`:
`∫_{Λ\G} ∫_R F(s, x) dν(s) dx = ∫_{Λ\(R×G)} F = ∫_{Λ\R} ∫_G F(s, x) dμ(x) ds`; for measures
invariant under `Λ`, such as left Haar measures, the two inner integrals descend to the orbit
spaces.
This covers a continuous injective homomorphism `ι : R →* G` and a subgroup `Λ` of `R` with
`ι(Λ)` discrete in `G`: then `Λ` is discrete in `R` (`DiscreteTopology.of_continuous_injective`),
and `Λ` acts on `G` through `ι ∘ Λ.subtype`.

The same identity for integrals over orbit spaces computed by orbit cutoffs, with `R` a subgroup
of `G` and left invariant measures, is `MeasureTheory.integral_cutoff_swap`; for a discrete
subgroup the two kinds of integral agree by
`MeasureTheory.IsOrbitCutoff.measurePreserving_quotient_mk`.

The integrands are functions on the orbit spaces, so they are invariant by construction: `F` is a
function on `Λ \ (X × Y)`, and the fibre integral `y ↦ ∫_X F(π(x, y)) dν(x)` is given as a
function `G` on `Λ \ Y` through its composite `G ∘ π`.

## Main results

* `MeasureTheory.integral_quotient_snd_eq_integral_quotient_prod`: for a fundamental domain of `Λ`
  in `Y`, `∫_{Λ\Y} ∫_X F(x, y) dν(x) dy = ∫_{Λ\(X×Y)} F`, with the inner integral integrable over
  `Λ \ Y`, for every strongly measurable `F` integrable over `Λ \ (X × Y)`.
* `MeasureTheory.integral_quotient_fst_eq_integral_quotient_prod`: the same with the roles of the
  factors exchanged.
* `MeasureTheory.integral_mk_smul_snd`, `MeasureTheory.integral_mk_smul_fst`: for an invariant
  measure on one factor, the fibre integral over that factor is constant on orbits.
* `Subgroup.integral_quotient_snd_eq_integral_quotient_fst`: moving the quotient from one factor
  to the other, for a subgroup `Λ` of `R` acting on `G` through an injective homomorphism with
  discrete image, given the inner integrals as functions on the orbit spaces.
* `Subgroup.exists_integral_quotient_snd_eq_integral_quotient_fst`: the same for measures
  invariant under `Λ`, with the descent of the inner integrals proved.
-/

public section

open MeasureTheory Measure MulAction Set

namespace MeasureTheory

section Invariance

variable {Λ X Y E : Type*} [Group Λ] [MulAction Λ X] [MulAction Λ Y] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (F : orbitRel.Quotient Λ (X × Y) → E)

/-- For a measure `ν` on `X` invariant under `Λ` and `F` on `Λ \ (X × Y)` (diagonal action), the
fibre integral `∫_X F(Λ (x, y)) dν(x)` is constant on the orbits of `Λ` in `Y`. -/
theorem integral_mk_smul_snd [MeasurableSpace X] [MeasurableConstSMul Λ X] {ν : Measure X}
    [SMulInvariantMeasure Λ X ν] (l : Λ) (y : Y) :
    ∫ x, F (Quotient.mk _ (x, l • y)) ∂ν = ∫ x, F (Quotient.mk _ (x, y)) ∂ν := by
  rw [← integral_smul_eq_self (fun x ↦ F (Quotient.mk _ (x, l • y))) (g := l)]
  -- `(l • x, l • y)` and `(x, y)` lie in one orbit of the diagonal action
  exact integral_congr_ae (.of_forall fun x ↦ congrArg F (Quotient.sound ⟨l, rfl⟩))

/-- For a measure `μ` on `Y` invariant under `Λ` and `F` on `Λ \ (X × Y)` (diagonal action), the
fibre integral `∫_Y F(Λ (x, y)) dμ(y)` is constant on the orbits of `Λ` in `X`. -/
theorem integral_mk_smul_fst [MeasurableSpace Y] [MeasurableConstSMul Λ Y] {μ : Measure Y}
    [SMulInvariantMeasure Λ Y μ] (l : Λ) (x : X) :
    ∫ y, F (Quotient.mk _ (l • x, y)) ∂μ = ∫ y, F (Quotient.mk _ (x, y)) ∂μ := by
  rw [← integral_smul_eq_self (fun y ↦ F (Quotient.mk _ (l • x, y))) (g := l)]
  -- `(l • x, l • y)` and `(x, y)` lie in one orbit of the diagonal action
  exact integral_congr_ae (.of_forall fun y ↦ congrArg F (Quotient.sound ⟨l, rfl⟩))

end Invariance

variable {Λ X Y E : Type*} [Group Λ] [MulAction Λ X] [MulAction Λ Y] [MeasurableSpace X]
  [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y} [SFinite ν] [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : Measure (orbitRel.Quotient Λ (X × Y)))
  [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ] {F : orbitRel.Quotient Λ (X × Y) → E}

/-- **Integrating out the first factor over an orbit space.** Let `Λ` act on s-finite measure
spaces `(X, ν)` and `(Y, μ)`, with a fundamental domain in `Y`, and let `ρ`, `μ'` be the quotient
measures on `Λ \ (X × Y)` (diagonal action) and on `Λ \ Y`. For `F` on `Λ \ (X × Y)` strongly
measurable and `ρ`-integrable, the function `G` on `Λ \ Y` with
`G(Λ y) = ∫_X F(Λ (x, y)) dν(x)` is `μ'`-integrable and `∫ G dμ' = ∫ F dρ`. -/
theorem integral_quotient_snd_eq_integral_quotient_prod [HasFundamentalDomain Λ Y μ]
    (μ' : Measure (orbitRel.Quotient Λ Y)) [QuotientMeasureEqMeasurePreimage μ μ']
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) {G : orbitRel.Quotient Λ Y → E}
    (hG : ∀ y, G (Quotient.mk _ y) = ∫ x, F (Quotient.mk _ (x, y)) ∂ν) :
    Integrable G μ' ∧ ∫ y, G y ∂μ' = ∫ p, F p ∂ρ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Λ) (α := Y) (ν := μ)
  -- `X × s` is a fundamental domain of the diagonal action, and `ρ` is the image of `ν × μ|_s`
  have hs' : IsFundamentalDomain Λ (Prod.snd ⁻¹' s) (ν.prod μ) :=
    hs.preimage_of_equiv (quasiMeasurePreserving_snd (μ := ν)) Function.bijective_id
      fun l p ↦ Prod.smul_snd l p
  have hπ := hs'.measurePreserving_quotient_mk ρ
  rw [← univ_prod, ← prod_restrict, restrict_univ] at hπ
  have hπY := hs.measurePreserving_quotient_mk μ'
  have hFπ := (hπ.integrable_comp hFi.1).2 hFi
  have hGπ : G ∘ Quotient.mk'' = fun y ↦ ∫ x, F (Quotient.mk _ (x, y)) ∂ν := funext hG
  have hGm : StronglyMeasurable G := stronglyMeasurable_from_quotient.2 <| hGπ ▸
    (hF.comp_measurable measurable_quotient_mk'').integral_prod_left'
  refine ⟨(hπY.integrable_comp hGm.aestronglyMeasurable).1 (hGπ ▸ hFπ.integral_prod_right), ?_⟩
  rw [← hπY.map_eq, ← hπ.map_eq, integral_map hπY.measurable.aemeasurable hGm.aestronglyMeasurable,
    integral_map hπ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp only [hG]
  exact (integral_prod_symm _ hFπ).symm

/-- **Integrating out the second factor over an orbit space.** Let `Λ` act on s-finite measure
spaces `(X, ν)` and `(Y, μ)`, with a fundamental domain in `X`, and let `ρ`, `ν'` be the quotient
measures on `Λ \ (X × Y)` (diagonal action) and on `Λ \ X`. For `F` on `Λ \ (X × Y)` strongly
measurable and `ρ`-integrable, the function `G` on `Λ \ X` with
`G(Λ x) = ∫_Y F(Λ (x, y)) dμ(y)` is `ν'`-integrable and `∫ G dν' = ∫ F dρ`. -/
theorem integral_quotient_fst_eq_integral_quotient_prod [HasFundamentalDomain Λ X ν]
    (ν' : Measure (orbitRel.Quotient Λ X)) [QuotientMeasureEqMeasurePreimage ν ν']
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) {G : orbitRel.Quotient Λ X → E}
    (hG : ∀ x, G (Quotient.mk _ x) = ∫ y, F (Quotient.mk _ (x, y)) ∂μ) :
    Integrable G ν' ∧ ∫ x, G x ∂ν' = ∫ p, F p ∂ρ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Λ) (α := X) (ν := ν)
  -- `s × Y` is a fundamental domain of the diagonal action, and `ρ` is the image of `ν|_s × μ`
  have hs' : IsFundamentalDomain Λ (Prod.fst ⁻¹' s) (ν.prod μ) :=
    hs.preimage_of_equiv (quasiMeasurePreserving_fst (ν := μ)) Function.bijective_id
      fun l p ↦ Prod.smul_fst l p
  have hπ := hs'.measurePreserving_quotient_mk ρ
  rw [← prod_univ, ← prod_restrict, restrict_univ] at hπ
  have hπX := hs.measurePreserving_quotient_mk ν'
  have hFπ := (hπ.integrable_comp hFi.1).2 hFi
  have hGπ : G ∘ Quotient.mk'' = fun x ↦ ∫ y, F (Quotient.mk _ (x, y)) ∂μ := funext hG
  have hGm : StronglyMeasurable G := stronglyMeasurable_from_quotient.2 <| hGπ ▸
    (hF.comp_measurable measurable_quotient_mk'').integral_prod_right'
  refine ⟨(hπX.integrable_comp hGm.aestronglyMeasurable).1 (hGπ ▸ hFπ.integral_prod_left), ?_⟩
  rw [← hπX.map_eq, ← hπ.map_eq, integral_map hπX.measurable.aemeasurable hGm.aestronglyMeasurable,
    integral_map hπ.measurable.aemeasurable hF.aestronglyMeasurable]
  simp only [hG]
  exact (integral_prod _ hFπ).symm

end MeasureTheory

namespace Subgroup

variable {R G E : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] [MeasurableSpace R]
  [OpensMeasurableSpace R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Moving the quotient.** Let `R`, `G` be second countable locally compact Hausdorff groups
with s-finite measures `ν`, `μ`, and let `Λ` be a discrete subgroup of `R` acting on `G` by
`l • x = j l * x` through an injective homomorphism `j : Λ →* G` with discrete image. Let `ν'`,
`μ'`, `ρ` be the quotient measures on `Λ \ R`, `Λ \ G` and `Λ \ (R × G)` (diagonal action). For
`F` on `Λ \ (R × G)` strongly measurable and `ρ`-integrable, let `Fg` on `Λ \ G` and `Fr` on
`Λ \ R` be given by `Fg(Λ x) = ∫_R F(Λ (s, x)) dν(s)` and `Fr(Λ s) = ∫_G F(Λ (s, x)) dμ(x)`. Then
`∫ Fg dμ' = ∫ F dρ = ∫ Fr dν'`. -/
theorem integral_quotient_snd_eq_integral_quotient_fst (Λ : Subgroup R) [DiscreteTopology Λ]
    [MulAction Λ G] (j : Λ →* G) (hj : Function.Injective j) [DiscreteTopology j.range]
    (h_smul : ∀ (l : Λ) (x : G), l • x = j l * x) {ν : Measure R} [SFinite ν] {μ : Measure G}
    [SFinite μ] (ν' : Measure (orbitRel.Quotient Λ R)) [QuotientMeasureEqMeasurePreimage ν ν']
    (μ' : Measure (orbitRel.Quotient Λ G)) [QuotientMeasureEqMeasurePreimage μ μ']
    (ρ : Measure (orbitRel.Quotient Λ (R × G))) [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ]
    {F : orbitRel.Quotient Λ (R × G) → E} (hF : StronglyMeasurable F) (hFi : Integrable F ρ)
    {Fg : orbitRel.Quotient Λ G → E}
    (hFg : ∀ x, Fg (Quotient.mk _ x) = ∫ s, F (Quotient.mk _ (s, x)) ∂ν)
    {Fr : orbitRel.Quotient Λ R → E}
    (hFr : ∀ s, Fr (Quotient.mk _ s) = ∫ x, F (Quotient.mk _ (s, x)) ∂μ) :
    ∫ x, Fg x ∂μ' = ∫ p, F p ∂ρ ∧ ∫ p, F p ∂ρ = ∫ s, Fr s ∂ν' := by
  have := Λ.hasFundamentalDomain_mul_left ν
  have := j.hasFundamentalDomain_mul_left hj h_smul μ
  exact ⟨(integral_quotient_snd_eq_integral_quotient_prod (ν := ν) (μ := μ) ρ μ' hF hFi hFg).2,
    (integral_quotient_fst_eq_integral_quotient_prod (ν := ν) (μ := μ) ρ ν' hF hFi hFr).2.symm⟩

/-- **Moving the quotient, for invariant measures.** Let `R`, `G`, `Λ`, `j`, `ν'`, `μ'`, `ρ` be
as in `Subgroup.integral_quotient_snd_eq_integral_quotient_fst`, with left multiplication
measurable on `R` and `G`, and let the s-finite measures `ν` on `R` and `μ` on `G` be invariant
under `Λ` (for instance left invariant). For `F` on `Λ \ (R × G)` strongly measurable and
`ρ`-integrable, the fibre integrals `x ↦ ∫_R F(Λ (s, x)) dν(s)` and `s ↦ ∫_G F(Λ (s, x)) dμ(x)`
are constant on orbits, so they are functions `Fg` on `Λ \ G` and `Fr` on `Λ \ R`, and
`∫ Fg dμ' = ∫ F dρ = ∫ Fr dν'`. -/
theorem exists_integral_quotient_snd_eq_integral_quotient_fst [MeasurableMul R] [MeasurableMul G]
    (Λ : Subgroup R) [DiscreteTopology Λ] [MulAction Λ G] (j : Λ →* G)
    (hj : Function.Injective j) [DiscreteTopology j.range]
    (h_smul : ∀ (l : Λ) (x : G), l • x = j l * x)
    {ν : Measure R} [SFinite ν] [SMulInvariantMeasure Λ R ν] {μ : Measure G} [SFinite μ]
    [SMulInvariantMeasure Λ G μ] (ν' : Measure (orbitRel.Quotient Λ R))
    [QuotientMeasureEqMeasurePreimage ν ν'] (μ' : Measure (orbitRel.Quotient Λ G))
    [QuotientMeasureEqMeasurePreimage μ μ'] (ρ : Measure (orbitRel.Quotient Λ (R × G)))
    [QuotientMeasureEqMeasurePreimage (ν.prod μ) ρ] {F : orbitRel.Quotient Λ (R × G) → E}
    (hF : StronglyMeasurable F) (hFi : Integrable F ρ) :
    ∃ (Fg : orbitRel.Quotient Λ G → E) (Fr : orbitRel.Quotient Λ R → E),
      (∀ x, Fg (Quotient.mk _ x) = ∫ s, F (Quotient.mk _ (s, x)) ∂ν) ∧
      (∀ s, Fr (Quotient.mk _ s) = ∫ x, F (Quotient.mk _ (s, x)) ∂μ) ∧
      ∫ x, Fg x ∂μ' = ∫ p, F p ∂ρ ∧ ∫ p, F p ∂ρ = ∫ s, Fr s ∂ν' := by
  have : MeasurableConstSMul Λ G :=
    ⟨fun l ↦ by simpa only [h_smul] using measurable_const_mul (j l)⟩
  refine ⟨Quotient.lift (fun x ↦ ∫ s, F (Quotient.mk _ (s, x)) ∂ν) ?_,
    Quotient.lift (fun s ↦ ∫ x, F (Quotient.mk _ (s, x)) ∂μ) ?_, fun _ ↦ rfl, fun _ ↦ rfl,
    Λ.integral_quotient_snd_eq_integral_quotient_fst j hj h_smul ν' μ' ρ hF hFi
      (fun _ ↦ rfl) fun _ ↦ rfl⟩
  · rintro _ x ⟨l, rfl⟩
    exact MeasureTheory.integral_mk_smul_snd F l x
  · rintro _ s ⟨l, rfl⟩
    exact MeasureTheory.integral_mk_smul_fst F l s

end Subgroup
