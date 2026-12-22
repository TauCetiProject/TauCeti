/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Algebra.Star.SelfAdjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Star.SkewAdjoint

/-!
# Places for hermitian analysis

A *place* is the local ring over which hermitian forms are analysed: a locally compact commutative
topological ring `A` with an involution `star` and a Haar measure `volume`, together with the data
that measure theory on quadrics of a hermitian form and Fourier analysis on `A^ι` need. The data are

* an element `τ` with `τ + star τ = 1`, and a unit `δ` with `star δ = -δ`; for a skew element
  `β` the element `δ⁻¹β` is self-adjoint, so `δ⁻¹` identifies skew elements with values of hermitian
  forms;
* a Haar measure `ν` on the additive group `A⁻` of skew elements, normalised so that
  `(a, b) ↦ τδ⁻¹a + b` carries `ν × ν` to `volume`;
* the law that every matrix `M` with unit determinant scales Haar measure of `A^n` by
  `mod (det M)⁻¹`, where the *modulus* `mod u` of a unit `u` is the factor
  `MeasureTheory.distribHaarChar A u` by which multiplication by `u` scales Haar measure of `A`; it
  is invariant under the involution and under negation (`MeasureTheory.distribHaarChar_star`,
  `MeasureTheory.distribHaarChar_neg`);
* a continuous additive character `ψ : A → 𝕊¹`, and a *Plancherel constant* `c ∈ [0, ∞]` bounding
  the `L¹` norm of the transform `w ↦ ∫ G(v) ψ(star v * w) dv` of some continuous integrable damping
  kernel `G ≥ 0` with `G(0) = 1`;

and almost every element of `A` is a unit, with `mod(u)⁻¹ ≤ |g(u)|²` on units for a locally
integrable `g`. The complex numbers with complex conjugation are a place
(`TauCeti.HermitianPlace.complex`), but nothing in the definition is specific to `ℂ`: the same
data make sense at non-archimedean places.

The structure only records the data and their laws. It is stated over a locally compact
topological ring, on which the modulus is defined; the remaining topological hypotheses on `A`
(Hausdorffness, second countability, Borel measurability, and a continuous involution) are
typeclass assumptions of the results that use them, and under them `volume` is an additive Haar
measure by `TauCeti.HermitianPlace.isAddHaarMeasure_volume`.

## Main definitions

* `TauCeti.HermitianPlace A`: a place structure on `A`.
* `TauCeti.HermitianPlace.skewSplitEquiv`: the topological additive equivalence
  `(a, b) ↦ τδ⁻¹a + b` from `skewAdjoint A × skewAdjoint A` to `A`.

## Main results

* `TauCeti.HermitianPlace.measurePreserving_skewSplitEquiv`,
  `TauCeti.HermitianPlace.isAddHaarMeasure_volume`, `TauCeti.HermitianPlace.map_mul_ν`,
  `TauCeti.HermitianPlace.lintegral_eq_lintegral_skewSplit`,
  `TauCeti.HermitianPlace.ν_sq_le_of_sub_mem`: `skewSplitEquiv` carries `P.ν.prod P.ν`
  to `volume`, making `volume` an additive Haar measure, giving the scaling law of `P.ν` under
  multiplication by a self-adjoint unit, giving the affine skew-splitting change-of-variables
  formula for `volume`, and bounding `P.ν S ^ 2` from the volume of a set containing a translate
  of `S ×ˢ S` under `u * skewSplitEquiv`.
* `TauCeti.HermitianPlace.exists_isAddHaarMeasure_map_prod_eq_volume`: conversely, when `volume` is
  a Haar measure, the measure `ν` of a place exists for every `τ` of trace one and skew unit `δ`.
* `TauCeti.HermitianPlace.sigmaFinite_volume`: `volume` is σ-finite.
* `TauCeti.HermitianPlace.volume_pi_ne_zero`: the product measure `volume` on `A^ι` is nonzero.
* `TauCeti.HermitianPlace.map_mulVec_volume`: a matrix with unit determinant, on `A^ι` for any
  finite type `ι`, scales Haar measure by the inverse modulus of its determinant.
* `TauCeti.HermitianPlace.measurePreserving_mulVec_of_gram_mul_self_eq_one`: a basis whose Gram
  matrix for `T` has square one preserves the volume, when `det T` is a unit of modulus one.
* `TauCeti.HermitianPlace.exists_seq_units_tendsto_zero`: there is a sequence of units tending
  to `0`.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Chapters I and II: Haar
  measure on locally compact rings and the modulus of an automorphism.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory* (1967): additive characters and self-dual measures
  at a place.

The structure and the skew-splitting / scaling results (`skewSplitEquiv`, `map_mul_ν`) follow
`New.Floors.Place` and `New.Floors.Place.map_skewMeasure_hermitianMul` in the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Measure/QuadricDisintegration.lean`.
`TauCeti.HermitianPlace.measurePreserving_mulVec_of_gram_mul_self_eq_one` generalizes
`New.Floors.HyperbolicBasis.measurePreserving_mulVec` in
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` of grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` from hyperbolic bases to every basis whose Gram matrix
has square one.
-/

public section

open MeasureTheory Matrix Filter Topology ComplexConjugate
open scoped ENNReal NNReal

namespace TauCeti

/-- A **place**: a locally compact commutative topological ring `A` with involution `star` and a
measure `volume` (an additive Haar measure in every application), with the data of hermitian
analysis over `A`.

* `τ` satisfies `τ + star τ = 1`, and the unit `δ` satisfies `star δ = -δ`.
* `ν` is a Haar measure on the skew elements such that `(a, b) ↦ τδ⁻¹a + b` carries `ν × ν`
  to `volume`.
* For every `n` and every `n × n` matrix `M` whose determinant is a unit `u`, `x ↦ Mx` carries
  Haar measure of `A^n` to `(distribHaarChar A u)⁻¹` times itself, where the modulus
  `distribHaarChar A u` is the factor by which multiplication by `u` scales Haar measure of `A`.
* `ψ` is a continuous additive character with values in the unit circle.
* `plancherelConst` bounds `∫ |∫ G(v) ψ(star v * w) dv| dw` for some continuous integrable
  `G ≥ 0` with `G(0) = 1`.
* Almost every element of `A` is a unit, and `(distribHaarChar A u)⁻¹ ≤ |g(u)|²` on units `u`
  for some locally integrable `g`. -/
structure HermitianPlace (A : Type*) [CommRing A] [StarRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [LocallyCompactSpace A] [MeasureSpace A] where
  /-- An element with `τ + star τ = 1`. -/
  τ : A
  τ_add_star : τ + star τ = 1
  /-- A unit with `star δ = -δ`. -/
  δ : Aˣ
  star_δ : star (δ : A) = -δ
  /-- The Haar measure on the additive group of skew elements. -/
  ν : Measure (skewAdjoint A)
  [isAddHaarMeasure_ν : ν.IsAddHaarMeasure]
  map_prod_ν : (ν.prod ν).map (fun p ↦ τ * ↑δ⁻¹ * ↑p.1 + ↑p.2) = volume
  /-- A matrix whose determinant is a unit `u` scales Haar measure by the inverse modulus of `u`. -/
  map_mulVec_fin (n : ℕ) (M : Matrix (Fin n) (Fin n) A) (u : Aˣ) (hM : M.det = u) :
    (volume : Measure (Fin n → A)).map M.mulVec = (distribHaarChar A u)⁻¹ • volume
  /-- The additive character. -/
  ψ : AddChar A Circle
  continuous_ψ : Continuous ψ
  /-- The Plancherel constant `c_A`. -/
  plancherelConst : ℝ≥0∞
  exists_damping_kernel : ∃ G : A → ℝ, Continuous G ∧ Integrable G ∧ (∀ x, 0 ≤ G x) ∧ G 0 = 1 ∧
    ∫⁻ w, ‖∫ v, (G v : ℂ) * ψ (star v * w)‖ₑ ≤ plancherelConst
  ae_isUnit : ∀ᵐ x ∂(volume : Measure A), IsUnit x
  exists_locallyIntegrable :
    ∃ g : A → ℝ, LocallyIntegrable g ∧ ∀ u : Aˣ, (distribHaarChar A u)⁻¹ ≤ ‖g u‖₊ ^ 2

attribute [simp] HermitianPlace.star_δ

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

instance : P.ν.IsAddHaarMeasure := P.isAddHaarMeasure_ν

/-- `star τ = 1 - τ`. -/
theorem star_τ : star P.τ = 1 - P.τ := by
  rw [← P.τ_add_star, add_sub_cancel_left]

/-- `δ⁻¹` is skew, like `δ`. -/
@[simp]
theorem star_δ_inv : star (↑P.δ⁻¹ : A) = -↑P.δ⁻¹ := by
  have h : (P.δ : A) * star (↑P.δ⁻¹ : A) = -1 := by
    have := congrArg star (Units.inv_mul P.δ)
    rwa [star_mul, P.star_δ, star_one, neg_mul, neg_eq_iff_eq_neg] at this
  calc star (↑P.δ⁻¹ : A) = ↑P.δ⁻¹ * (↑P.δ * star (↑P.δ⁻¹ : A)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = -↑P.δ⁻¹ := by rw [h, mul_neg_one]

/-! ### The character and the hermitian pairing -/

/-- `ψ(x) * conj (ψ(y)) = ψ(x - y)` along the hermitian pairing `v*w = ∑ i, star vᵢ * wᵢ` of
`A^ι`. -/
theorem ψ_mul_dotProduct_mul_conj {ι : Type*} [Fintype ι] (η : A) (v w w' : ι → A) :
    (P.ψ (η * (star v ⬝ᵥ w)) : ℂ) * conj (P.ψ (η * (star v ⬝ᵥ w')) : ℂ) =
      P.ψ (η * (star v ⬝ᵥ (w - w'))) := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, dotProduct_sub, mul_sub, sub_eq_add_neg]

/-- `(v, w) ↦ ψ(η · v*w)` is continuous on `A^ι × A^ι`. -/
theorem continuous_ψ_mul_dotProduct [ContinuousStar A] {ι : Type*} [Fintype ι] (η : A) :
    Continuous fun p : (ι → A) × (ι → A) ↦ (P.ψ (η * (star p.1 ⬝ᵥ p.2)) : ℂ) :=
  continuous_subtypeVal.comp <| P.continuous_ψ.comp <|
    continuous_const.mul ((continuous_star.comp continuous_fst).dotProduct continuous_snd)

/-! ### Matrices with unit determinant -/

include P in
/-- A square matrix whose determinant is a unit `u`, indexed by any finite type `ι`, carries Haar
measure of `A^ι` to `(distribHaarChar A u)⁻¹` times itself. -/
theorem map_mulVec_volume [SecondCountableTopology A] [BorelSpace A]
    [SigmaFinite (volume : Measure A)] {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι A)
    (u : Aˣ) (hM : M.det = u) :
    (volume : Measure (ι → A)).map M.mulVec = (distribHaarChar A u)⁻¹ • volume := by
  -- Transport the statement for `Fin (card ι)` along a reindexing of the coordinates.
  let e := Fintype.equivFin ι
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ A) e.symm
  have hΦ : MeasurePreserving Φ := measurePreserving_piCongrLeft (fun _ : ι ↦ volume) e.symm
  have hΦy (y : Fin (Fintype.card ι) → A) : Φ y = y ∘ e := by
    ext i
    simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  set M' := M.submatrix e.symm e.symm
  have hcomm : M.mulVec ∘ Φ = Φ ∘ M'.mulVec := by
    ext y i
    simp [hΦy, M', submatrix_mulVec_equiv]
  have hM' : M'.det = u := by rwa [det_submatrix_equiv_self]
  have hM'meas : Measurable M'.mulVec :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hMmeas : Measurable M.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  calc (volume : Measure (ι → A)).map M.mulVec
      = ((volume : Measure (Fin (Fintype.card ι) → A)).map M'.mulVec).map Φ := by
        rw [Measure.map_map Φ.measurable hM'meas, ← hcomm,
          ← Measure.map_map hMmeas Φ.measurable, hΦ.map_eq]
    _ = (distribHaarChar A u)⁻¹ • volume := by
        rw [P.map_mulVec_fin _ M' u hM', Measure.map_smul _ Φ.measurable.aemeasurable, hΦ.map_eq]

include P in
/-- There is a sequence of units of `A` tending to `0`: every neighbourhood of `0` has positive
Haar measure, and almost every element of `A` is a unit. -/
theorem exists_seq_units_tendsto_zero [FirstCountableTopology A] [OpensMeasurableSpace A]
    [(volume : Measure A).IsOpenPosMeasure] :
    ∃ u : ℕ → Aˣ, Tendsto (fun n ↦ (u n : A)) atTop (𝓝 0) := by
  have : (comap ((↑) : Aˣ → A) (𝓝 0)).NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨U, hUt, hUo, h0U⟩ := mem_nhds_iff.mp ht
    have : (ae (volume.restrict U)).NeBot :=
      ae_restrict_neBot.2 (hUo.measure_ne_zero volume ⟨0, h0U⟩)
    obtain ⟨x, hxu, hxU⟩ :=
      ((ae_restrict_of_ae P.ae_isUnit).and (ae_restrict_mem hUo.measurableSet)).exists
    exact ⟨hxu.unit, hUt hxU⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (comap ((↑) : Aˣ → A) (𝓝 0))
  exact ⟨u, tendsto_comap_iff.mp hu⟩

/-- The topological additive equivalence `(a, b) ↦ P.τ * P.δ⁻¹ * a + b` from
`skewAdjoint A × skewAdjoint A` to `A`. -/
noncomputable def skewSplitEquiv [ContinuousStar A] : skewAdjoint A × skewAdjoint A ≃ₜ+ A :=
  skewAdjoint.prodEquiv P.τ_add_star P.star_δ

/-- Applying `TauCeti.HermitianPlace.skewSplitEquiv` to `(a, b)` gives `P.τ * P.δ⁻¹ * a + b`. -/
@[simp]
theorem skewSplitEquiv_apply [ContinuousStar A] (p : skewAdjoint A × skewAdjoint A) :
    P.skewSplitEquiv p = P.τ * ↑P.δ⁻¹ * (p.1 : A) + (p.2 : A) :=
  skewAdjoint.prodEquiv_apply _ _ p

/-- The first component of `P.skewSplitEquiv.symm x` is `P.δ * (x + star x)`. -/
@[simp]
theorem coe_skewSplitEquiv_symm_fst [ContinuousStar A] (x : A) :
    ((P.skewSplitEquiv.symm x).1 : A) = P.δ * (x + star x) :=
  skewAdjoint.coe_prodEquiv_symm_fst _ _ x

/-- The second component of `P.skewSplitEquiv.symm x` is `x - P.τ * (x + star x)`. -/
@[simp]
theorem coe_skewSplitEquiv_symm_snd [ContinuousStar A] (x : A) :
    ((P.skewSplitEquiv.symm x).2 : A) = x - P.τ * (x + star x) :=
  skewAdjoint.coe_prodEquiv_symm_snd _ _ x

/-- `TauCeti.HermitianPlace.skewSplitEquiv` carries `P.ν.prod P.ν` to `volume`. -/
theorem measurePreserving_skewSplitEquiv [ContinuousStar A] [MeasurableAdd₂ A] [MeasurableMul A] :
    MeasurePreserving P.skewSplitEquiv (P.ν.prod P.ν) volume := by
  rw [funext P.skewSplitEquiv_apply]
  exact ⟨((measurable_subtypeVal.comp measurable_fst).const_mul _).add
    (measurable_subtypeVal.comp measurable_snd), P.map_prod_ν⟩

/-- Let `τ + star τ = 1`, and let `δ` be a skew unit. There is a Haar measure `ν` on the skew
elements such that `(a, b) ↦ τδ⁻¹a + b` carries `ν × ν` to the volume. -/
theorem exists_isAddHaarMeasure_map_prod_eq_volume [ContinuousStar A] [T2Space A]
    [SecondCountableTopology A] [BorelSpace A] [(volume : Measure A).IsAddHaarMeasure] {τ : A}
    (hτ : τ + star τ = 1) {δ : Aˣ} (hδ : star (δ : A) = -δ) :
    ∃ ν : Measure (skewAdjoint A), ν.IsAddHaarMeasure ∧
      (ν.prod ν).map (fun p ↦ τ * ↑δ⁻¹ * ↑p.1 + ↑p.2) = volume := by
  let e := skewAdjoint.prodEquiv hτ hδ
  let ν₀ : Measure (skewAdjoint A) := Measure.addHaar
  have h_haar : ((ν₀.prod ν₀).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  -- the image of `ν₀ × ν₀` is a multiple `c` of the volume; divide `ν₀` by `√c`
  let c : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure A) ((ν₀.prod ν₀).map e)
  have hc : (volume : Measure A) = c • (ν₀.prod ν₀).map e :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hc₀ : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨NNReal.sqrt c • ν₀, .nnreal_smul _ (by simpa using hc₀), ?_⟩
  have h_prod : (NNReal.sqrt c • ν₀).prod (NNReal.sqrt c • ν₀) = c • ν₀.prod ν₀ := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, NNReal.mul_self_sqrt]
  rw [h_prod, Measure.map_smul _ (by fun_prop), ← funext (skewAdjoint.prodEquiv_apply hτ hδ)]
  exact hc.symm

include P in
/-- On a second-countable Hausdorff Borel space with continuous `star`, `volume` is an additive
Haar measure, since `P.map_prod_ν` transports `P.ν.prod P.ν` along `P.skewSplitEquiv`. -/
theorem isAddHaarMeasure_volume [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
    [BorelSpace A] : (volume : Measure A).IsAddHaarMeasure := by
  rw [← P.measurePreserving_skewSplitEquiv.map_eq]
  exact P.skewSplitEquiv.isAddHaarMeasure_map (P.ν.prod P.ν)

include P in
/-- On a second-countable Borel space with continuous `star`, `volume` is σ-finite. Unlike
`isAddHaarMeasure_volume` this needs no Hausdorffness. -/
theorem sigmaFinite_volume [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A] :
    SigmaFinite (volume : Measure A) := by
  have : SigmaCompactSpace (skewAdjoint A) := by
    have hs : Function.Surjective fun x : A ↦ (P.skewSplitEquiv.symm x).1 :=
      Prod.fst_surjective.comp P.skewSplitEquiv.symm.surjective
    exact ⟨by simpa [hs.range_eq] using
      isSigmaCompact_range (continuous_fst.comp P.skewSplitEquiv.symm.continuous)⟩
  rw [← P.measurePreserving_skewSplitEquiv.map_eq]
  exact P.skewSplitEquiv.toHomeomorph.toMeasurableEquiv.sigmaFinite_map

include P in
/-- On a Polish Borel space with continuous `star`, the product measure `volume` on `A^ι` is
nonzero for every finite type `ι`, as `volume` is an additive Haar measure on `A`. -/
theorem volume_pi_ne_zero [ContinuousStar A] [PolishSpace A] [BorelSpace A] (ι : Type*)
    [Fintype ι] : (volume : Measure (ι → A)) ≠ 0 := by
  have := P.isAddHaarMeasure_volume
  rw [Ne, ← Measure.measure_univ_eq_zero, volume_pi, ← Set.pi_univ, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.2 fun _ _ ↦ Measure.measure_univ_ne_zero.2 (NeZero.ne _)

include P in
/-- If the columns of `E` form a basis whose Gram matrix `G` for `T` has square one, and `det T` is
a unit of modulus `1`, then multiplication by `E` preserves the volume of coordinate vectors. -/
theorem measurePreserving_mulVec_of_gram_mul_self_eq_one [SecondCountableTopology A] [BorelSpace A]
    [ContinuousStar A] {μ κ : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    {T : Matrix μ μ A} {u : Aˣ} (hu : T.det = u) (h_mod : distribHaarChar A u = 1)
    {E : Matrix μ κ A} {G : Matrix κ κ A} (h_card : Fintype.card μ = Fintype.card κ)
    (hE : Eᴴ * T * E = G) (hG : G * G = 1) :
    MeasurePreserving (E *ᵥ ·) := by
  -- Reindex the columns by `e` to get a square matrix `M`. Its Gram matrix has square one.
  have := P.sigmaFinite_volume
  let e : μ ≃ κ := Fintype.equivOfCardEq h_card
  let M : Matrix μ μ A := E.submatrix id e
  have h_sq : (Mᴴ * T * M) * (Mᴴ * T * M) = 1 := by
    rw [conjTranspose_submatrix_id_mul_mul_submatrix_id, hE, submatrix_mul_equiv, hG,
      submatrix_one_equiv]
  have h_det : star M.det * u * M.det * (star M.det * u * M.det) = 1 := by
    simpa [det_mul, det_conjTranspose, hu] using congrArg det h_sq
  have h_unit : IsUnit M.det :=
    IsUnit.of_mul_eq_one (star M.det * u * (star M.det * u * M.det)) (by linear_combination h_det)
  -- Taking moduli, `distribHaarChar A M.det ^ 4 = 1`.
  have h_md : distribHaarChar A h_unit.unit = 1 := by
    have h_one : (star h_unit.unit * u * h_unit.unit) ^ 2 = 1 := by
      ext
      simpa [sq] using h_det
    have h4 : (distribHaarChar A h_unit.unit * distribHaarChar A h_unit.unit) ^ 2 = 1 := by
      simpa [distribHaarChar_star, h_mod] using congrArg (distribHaarChar A) h_one
    exact (pow_eq_one_iff_of_nonneg zero_le four_ne_zero).1 (by rw [← h4]; ring)
  have h_vol : (volume : Measure (μ → A)).map M.mulVec = volume := by
    rw [P.map_mulVec_volume M h_unit.unit rfl, h_md, inv_one, one_smul]
  have h_eq : (E *ᵥ ·) = M.mulVec ∘ fun x ↦ x ∘ e := by
    ext x i
    simp [M, submatrix_mulVec_equiv, Function.comp_def]
  rw [h_eq]
  exact MeasurePreserving.comp ⟨by fun_prop, h_vol⟩
    (measurePreserving_pi_comp_equiv (fun _ ↦ volume) e)

/-- Multiplication by a self-adjoint unit `u` scales `P.ν` by `(distribHaarChar A u) ^ (-1/2)`. -/
theorem map_mul_ν [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]
    (u : Aˣ) (hu : IsSelfAdjoint (u : A)) :
    P.ν.map hu.mulSkewAdjoint =
      ((distribHaarChar A u : ℝ≥0∞) ^ (-(1 / 2 : ℝ))) • P.ν := by
  have := P.isAddHaarMeasure_volume
  have hmul : Measurable hu.mulSkewAdjoint := hu.measurable_mulSkewAdjoint
  have hcomm : P.skewSplitEquiv ∘ Prod.map hu.mulSkewAdjoint hu.mulSkewAdjoint =
      (u • ·) ∘ P.skewSplitEquiv := by
    ext p
    simp [Units.smul_def, mul_add, mul_left_comm]
  have hprod : (P.ν.map hu.mulSkewAdjoint).prod (P.ν.map hu.mulSkewAdjoint) =
      (distribHaarChar A u)⁻¹ • P.ν.prod P.ν := by
    refine P.skewSplitEquiv.toHomeomorph.measurableEmbedding.map_injective ?_
    calc ((P.ν.map hu.mulSkewAdjoint).prod (P.ν.map hu.mulSkewAdjoint)).map P.skewSplitEquiv
        = (P.ν.prod P.ν).map
            (P.skewSplitEquiv ∘ Prod.map hu.mulSkewAdjoint hu.mulSkewAdjoint) := by
          rw [Measure.map_prod_map _ _ hmul hmul,
            Measure.map_map P.measurePreserving_skewSplitEquiv.measurable (hmul.prodMap hmul)]
      _ = (volume : Measure A).map (u • ·) := by
          rw [hcomm, ← Measure.map_map (continuous_const_smul u).measurable
            P.measurePreserving_skewSplitEquiv.measurable,
            P.measurePreserving_skewSplitEquiv.map_eq]
      _ = ((distribHaarChar A u)⁻¹ • P.ν.prod P.ν).map P.skewSplitEquiv := by
          rw [Measure.map_smul_eq_inv_distribHaarChar_smul,
            (P.measurePreserving_skewSplitEquiv.smul_measure _).map_eq]
  refine Measure.ext fun s _ ↦ (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  calc (P.ν.map hu.mulSkewAdjoint s) ^ 2
      = (distribHaarChar A u : ℝ≥0∞)⁻¹ * (P.ν s) ^ 2 := by
        rw [sq, ← Measure.prod_prod, hprod, smul_apply, Measure.prod_prod,
          ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv distribHaarChar_pos.ne', sq]
    _ = (((distribHaarChar A u : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) • P.ν) s) ^ 2 := by
        simp [mul_pow, ← ENNReal.rpow_mul_natCast, ENNReal.rpow_neg_one]

/-- Integrating `G` against `volume` on `A` equals integrating
`G ((star t)⁻¹ * (P.skewSplitEquiv (β, t * star t * a) - shift))` against `P.ν` in both `a` and
`β`. -/
theorem lintegral_eq_lintegral_skewSplit [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
    [BorelSpace A] {G : A → ℝ≥0∞} (hG : Measurable G) (t : Aˣ) (shift : A) :
    ∫⁻ y, G y = ∫⁻ β : skewAdjoint A, ∫⁻ a : skewAdjoint A,
      G ((↑(star t)⁻¹ : A) * (P.skewSplitEquiv
        (β, (IsSelfAdjoint.mul_star_self (t : A)).mulSkewAdjoint a) - shift)) ∂P.ν ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  let starInv : Aˣ := (star t)⁻¹
  let s (β a : skewAdjoint A) : A := (starInv : A) * (P.skewSplitEquiv (β, a) - shift)
  have hscale_meas : Measurable (IsSelfAdjoint.mul_star_self (t : A)).mulSkewAdjoint :=
    (IsSelfAdjoint.mul_star_self (t : A)).measurable_mulSkewAdjoint
  have hs_meas : Measurable fun p : skewAdjoint A × skewAdjoint A ↦ s p.1 p.2 :=
    (continuous_const.mul (P.skewSplitEquiv.continuous.sub continuous_const)).measurable
  have hGs : Measurable fun y : A ↦ G ((starInv : A) * (y - shift)) :=
    hG.comp (continuous_const.mul (continuous_id.sub continuous_const)).measurable
  calc ∫⁻ y, G y
      = (distribHaarChar A starInv : ℝ≥0∞) * ∫⁻ y, G ((starInv : A) * (y - shift)) := by
        rw [lintegral_sub_right_eq_self (fun y ↦ G ((starInv : A) * y)) shift]
        have h := lintegral_map hG (continuous_const_smul starInv).measurable (μ := volume)
        rw [Measure.map_smul_eq_inv_distribHaarChar_smul, lintegral_smul_measure, ENNReal.smul_def,
          smul_eq_mul, ENNReal.coe_inv distribHaarChar_pos.ne'] at h
        simp only [Units.smul_def, smul_eq_mul] at h
        rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel
          (ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne') ENNReal.coe_ne_top, one_mul]
    _ = (distribHaarChar A starInv : ℝ≥0∞) * ∫⁻ a, ∫⁻ β, G (s β a) ∂P.ν ∂P.ν := by
        rw [← P.measurePreserving_skewSplitEquiv.lintegral_comp hGs]
        exact congrArg _ (lintegral_prod_symm
          (fun p : skewAdjoint A × skewAdjoint A ↦ G (s p.1 p.2))
          (hG.comp hs_meas).aemeasurable)
    _ = ∫⁻ a, ∫⁻ β,
          G (s β ((IsSelfAdjoint.mul_star_self (t : A)).mulSkewAdjoint a)) ∂P.ν ∂P.ν := by
        have hinner : Measurable fun a : skewAdjoint A ↦ ∫⁻ β, G (s β a) ∂P.ν :=
          (hG.comp (hs_meas.comp measurable_swap)).lintegral_prod_right'
        have hchar : (distribHaarChar A (t * star t) : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) =
            (distribHaarChar A starInv : ℝ≥0∞) := by
          have hst : distribHaarChar A (star t) = distribHaarChar A t := by simp
          have hmul : (distribHaarChar A (t * star t) : ℝ≥0∞) = (distribHaarChar A t : ℝ≥0∞) ^ 2 :=
            by rw [map_mul, hst, ENNReal.coe_mul, sq]
          rw [hmul, ← ENNReal.rpow_natCast_mul]
          norm_num
          rw [ENNReal.rpow_neg_one, ← ENNReal.coe_inv distribHaarChar_pos.ne', ← hst, ← map_inv]
        have hstep := lintegral_map hinner hscale_meas (μ := P.ν)
        rw [P.map_mul_ν (t * star t) (IsSelfAdjoint.mul_star_self (t : A)), lintegral_smul_measure,
          smul_eq_mul, hchar] at hstep
        exact hstep
    _ = ∫⁻ β, ∫⁻ a,
          G (s β ((IsSelfAdjoint.mul_star_self (t : A)).mulSkewAdjoint a)) ∂P.ν ∂P.ν :=
        lintegral_lintegral_swap
          (hG.comp (hs_meas.comp
            (measurable_snd.prodMk (hscale_meas.comp measurable_fst)))).aemeasurable

/-- If a translate `q` of `S ×ˢ S` satisfies `(u : A) * P.skewSplitEquiv (p - q) ∈ C` for all
`p ∈ S ×ˢ S`, then `P.ν S ^ 2 ≤ (distribHaarChar A u)⁻¹ * volume C`. -/
theorem ν_sq_le_of_sub_mem [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
    [BorelSpace A] {S : Set (skewAdjoint A)} {C : Set A} (u : Aˣ)
    (q : skewAdjoint A × skewAdjoint A)
    (h_sub : ∀ p ∈ S ×ˢ S, (u : A) * P.skewSplitEquiv (p - q) ∈ C) :
    P.ν S ^ 2 ≤ (distribHaarChar A u : ℝ≥0∞)⁻¹ * volume C := by
  have := P.isAddHaarMeasure_volume
  have hsub : S ×ˢ S ⊆ (fun p ↦ p + -q) ⁻¹' (P.skewSplitEquiv ⁻¹' {y | (u : A) * y ∈ C}) :=
    fun p hp ↦ by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, ← sub_eq_add_neg] using h_sub p hp
  calc P.ν S ^ 2
      = (P.ν.prod P.ν) (S ×ˢ S) := by rw [sq, Measure.prod_prod]
    _ ≤ (P.ν.prod P.ν) (P.skewSplitEquiv ⁻¹' {y | (u : A) * y ∈ C}) :=
        (measure_mono hsub).trans (by rw [measure_preimage_add_right])
    _ ≤ volume {y : A | (u : A) * y ∈ C} :=
        P.measurePreserving_skewSplitEquiv.measure_preimage_le _
    _ = (distribHaarChar A u : ℝ≥0∞)⁻¹ * volume C := measure_setOf_units_mul_mem volume u C

end HermitianPlace

end TauCeti
