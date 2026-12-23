/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Charpoly
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound.Irreducible
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
import Mathlib.GroupTheory.GroupAction.ConjAct
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.Data.Matrix.Countable
import TauCeti.GroupTheory.Subgroup.Centralizer
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Orbital integrals on adelic unitary groups

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`, let `k` be a
measurable function on `G_∞(s)` and `φ` a measurable function on the finite adelic unitary group
`G_f`. The **orbital integral** of `k ⊗ φ` at a rational point `γ` is the integral of
`x ↦ (k ⊗ φ)(x⁻¹ γ x)` over `Z_γ \ G(s)`, where `Z_γ` is the centraliser of `γ` in the rational
points. It is defined as the integral of `k ⊗ φ` against the orbital measure of `γ` for the counting
measure on `Z_γ` (`TauCeti.FramedHermitianSpace.orbitalIntegral`), and it depends only on the
rational conjugacy class of `γ` (`TauCeti.FramedHermitianSpace.orbitalIntegral_eq_of_isConj`).

Let `γ` have irreducible characteristic polynomial, let `φ` be bounded with compact support, and let
`|k(z)| ‖z‖ ^ B` be bounded with `B > 4 n³ + 4 n²` (any `B` if `n = 0`), where `‖z‖ = ∏_w ‖z_w‖` is
the size of `z ∈ G_∞(s)` (`TauCeti.infiniteAdelicUnitaryGroup.size`). Then the orbital integral
converges absolutely, and it is the integral over `Γ_V \ G(s)` of the sum of `(k ⊗ φ)(x⁻¹ δ x)` over
the rational conjugates `δ` of `γ`
(`TauCeti.FramedHermitianSpace.integral_partialKernel_conjugatesOf_eq_orbitalIntegral`). The sum is
bounded in `x`, and `Γ_V \ G(s)` has finite volume, so the sum over the conjugates unfolds. For a
set of conjugacy classes of such points, the integral of the sum over all points in these classes is
the sum of the orbital integrals of the classes
(`TauCeti.FramedHermitianSpace.hasSum_orbitalIntegral`), for instance for the points with a given
irreducible characteristic polynomial
(`TauCeti.FramedHermitianSpace.hasSum_orbitalIntegral_charpolyPreimage`).

## Attribution

Adapted from `New.Space.orbitalIntegral`, `New.Space.lintegral_tsum_polyTerm_lt_top`,
`New.Space.orbitalIntegral_unfold` and `New.Space.hasSum_classIntegral` in
`src/Lib/Adelic/TraceFormula/OrbitalUnfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open MeasureTheory Matrix NumberField Subgroup
open scoped ENNReal Polynomial

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

section Definition

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The image in `G(s)` of the rational centraliser of `γ` centralises the image of `γ`. -/
theorem map_centralizer_le_centralizer_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (centralizer {γ}).map V.rationalEmbedding ≤ centralizer {V.rationalEmbedding γ} := by
  simpa only [Set.image_singleton] using
    map_centralizer_le_centralizer_image {γ} V.rationalEmbedding

variable [MeasurableSpace (adelicUnitaryGroup E s)]

/-- The **orbital integral** of `k ⊗ φ` at a rational point `γ`: the integral of `k ⊗ φ` against the
orbital measure of `γ` for the counting measure on the centraliser `Z_γ` of `γ` in `U(J)(E⁺)`. For
measurable `k` and `φ` it is the integral of `(k ⊗ φ)(x⁻¹ γ x)` over `Z_γ \ G(s)`. -/
def orbitalIntegral (μ : Measure (adelicUnitaryGroup E s))
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (γ : unitaryGroupOf V.gram) : ℂ :=
  ∫ z, k (infinitePart E s z) * φ (finitePart E s z)
    ∂μ.orbitalMeasure (Measure.count : Measure ((centralizer {γ}).map V.rationalEmbedding))
      (V.map_centralizer_le_centralizer_rationalEmbedding γ)

/-- The orbital integral of `k ⊗ φ` is its integral against the orbital measure. -/
theorem orbitalIntegral_def (μ : Measure (adelicUnitaryGroup E s))
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (γ : unitaryGroupOf V.gram) :
    V.orbitalIntegral μ k φ γ = ∫ z, k (infinitePart E s z) * φ (finitePart E s z)
      ∂μ.orbitalMeasure (Measure.count : Measure ((centralizer {γ}).map V.rationalEmbedding))
        (V.map_centralizer_le_centralizer_rationalEmbedding γ) :=
  (rfl)

variable [BorelSpace (adelicUnitaryGroup E s)] (μ : Measure (adelicUnitaryGroup E s))

/-- The counting measure on the image in `G(s)` of any subgroup of `U(J)(E⁺)` has an orbit cutoff
on `G(s)`: this image is discrete, hence closed. -/
instance hasOrbitCutoff_count_map_rationalEmbedding (Z : Subgroup (unitaryGroupOf V.gram)) :
    HasOrbitCutoff (Measure.count : Measure (Z.map V.rationalEmbedding))
      (adelicUnitaryGroup E s) :=
  have := (Z.map V.rationalEmbedding).isClosed_of_discreteTopology
  Subgroup.hasOrbitCutoff_of_isClosed _

/-- For measurable `k` and `φ`, the orbital integral of `k ⊗ φ` at `γ` is the integral of
`(k ⊗ φ)(x⁻¹ γ x)` against the cutoff measure of the rational centraliser of `γ`. -/
theorem orbitalIntegral_eq_integral_kernelTerm [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : Measurable k) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ)
    (γ : unitaryGroupOf V.gram) :
    V.orbitalIntegral μ k φ γ = ∫ x, V.kernelTerm k φ 1 x γ x
      ∂((centralizer {γ}).map V.rationalEmbedding).cutoffMeasure μ := by
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  have h_meas : Measurable fun z : adelicUnitaryGroup E s ↦
      k (infinitePart E s z) * φ (finitePart E s z) := by
    fun_prop
  rw [orbitalIntegral_def, Measure.integral_orbitalMeasure _ _ _ h_meas.aestronglyMeasurable]
  simp only [kernelTerm_def, Pi.one_apply, one_mul]

variable [μ.IsHaarMeasure]

/-- **Orbital integrals are invariant under rational conjugation.** For a Haar measure on `G(s)`,
the orbital integrals of `k ⊗ φ` at `δ γ δ⁻¹` and at `γ` are equal. -/
@[simp]
theorem orbitalIntegral_conj (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) (δ γ : unitaryGroupOf V.gram) :
    V.orbitalIntegral μ k φ (δ * γ * δ⁻¹) = V.orbitalIntegral μ k φ γ := by
  have : MeasurableMul₂ (adelicUnitaryGroup E s) := ContinuousMul.measurableMul₂
  let H := (centralizer {γ}).map V.rationalEmbedding
  let y := V.rationalEmbedding δ
  -- the centraliser of the conjugate is the conjugate of the centraliser
  have h_cent : centralizer {δ * γ * δ⁻¹} =
      (centralizer {γ}).map (MulAut.conj δ).toMonoidHom := by
    rw [MulEquiv.toMonoidHom_eq_coe, (MulAut.conj δ).map_centralizer, Set.image_singleton,
      MulAut.conj_apply]
  have h_map : (centralizer {δ * γ * δ⁻¹}).map V.rationalEmbedding =
      H.map (MulAut.conj y).toMonoidHom := by
    rw [h_cent, Subgroup.map_map, Subgroup.map_map]
    exact congrArg (Subgroup.map · _) (MonoidHom.ext fun a ↦ by simp [y])
  have h_count : (Measure.count : Measure H).map ((MulAut.conj y).subgroupMap H) = Measure.count :=
    ((MulAut.conj y).subgroupMap H).toEquiv.measurePreserving_count.map_eq
  have h_eq {H' : Subgroup (adelicUnitaryGroup E s)} {z : adelicUnitaryGroup E s}
      (hH' : H' ≤ centralizer {z}) (h : H' = H.map (MulAut.conj y).toMonoidHom)
      (hz : z = y * V.rationalEmbedding γ * y⁻¹) :
      μ.orbitalMeasure (Measure.count : Measure H') hH' = μ.orbitalMeasure (Measure.count :
        Measure H) (V.map_centralizer_le_centralizer_rationalEmbedding γ) := by
    subst h hz
    have h := μ.orbitalMeasure_conj (Measure.count : Measure H)
      (V.map_centralizer_le_centralizer_rationalEmbedding γ) y
    rwa [h_count] at h
  rw [orbitalIntegral_def, orbitalIntegral_def, h_eq _ h_map (by simp [y])]

/-- For a Haar measure on `G(s)`, conjugate rational points have the same orbital integrals. -/
theorem orbitalIntegral_eq_of_isConj (k : infiniteAdelicUnitaryGroup E s → ℂ)
    (φ : finiteAdelicUnitaryGroup E ι → ℂ) {γ γ' : unitaryGroupOf V.gram} (h : IsConj γ γ') :
    V.orbitalIntegral μ k φ γ = V.orbitalIntegral μ k φ γ' := by
  obtain ⟨δ, rfl⟩ := isConj_iff.1 h
  exact (V.orbitalIntegral_conj μ k φ δ γ).symm

end Definition

section Irreducible

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s)) [μ.IsHaarMeasure]

/-- **The irreducible terms are absolutely integrable.** Let `|k(z)| ‖z‖ ^ B` be bounded, with
`B > 4 n³ + 4 n²` unless `n = 0`, let `φ` be bounded with compact support, and let every point of
`Z` have irreducible characteristic polynomial. The sum of `|(k ⊗ φ)(x⁻¹ δ x)|` over `δ ∈ Z` has a
finite integral over `Γ_V \ G(s)`. -/
theorem lintegral_tsum_enorm_kernelTerm_lt_top {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {Z : Set (unitaryGroupOf V.gram)}
    (hZ : ∀ δ ∈ Z, Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly) :
    ∫⁻ x, ∑' δ : Z, ‖V.kernelTerm k φ 1 x δ x‖ₑ ∂V.rationalPoints.cutoffMeasure μ < ∞ := by
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_irreducible_le hB hk hφc hφb
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal C) fun x ↦ ?_).trans_lt
    (lintegral_const_lt_top ENNReal.ofReal_ne_top)
  obtain ⟨h_summable, h_le⟩ := hC x
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h_le)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h_summable]
  refine le_trans (tsum_le_tsum fun δ ↦ ?_)
    (tsum_comp_le_tsum_of_injective Subtype.val_injective _)
  have hδ : (δ : unitaryGroupOf V.gram) ∈ {γ : unitaryGroupOf V.gram |
      Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly} := hZ δ δ.property
  rw [ofReal_norm, kernelTerm_def, kernelTerm_def, Set.indicator_of_mem hδ]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
  [BorelSpace (finiteAdelicUnitaryGroup E ι)]

/-- **Unfolding of orbital integrals.** Let `k` and `φ` be measurable, `|k(z)| ‖z‖ ^ B` bounded with
`B > 4 n³ + 4 n²` unless `n = 0`, and `φ` bounded with compact support. If `γ` has irreducible
characteristic polynomial, then `x ↦ (k ⊗ φ)(x⁻¹ γ x)` is integrable over `Z_γ \ G(s)`, the sum of
`(k ⊗ φ)(x⁻¹ δ x)` over the rational conjugates `δ` of `γ` is integrable over `Γ_V \ G(s)`, and the
integral of this sum is the orbital integral of `k ⊗ φ` at `γ`. -/
theorem integral_partialKernel_conjugatesOf_eq_orbitalIntegral {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk_meas : Measurable k)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {γ : unitaryGroupOf V.gram}
    (hγ : Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly) :
    Integrable (fun x ↦ V.kernelTerm k φ 1 x γ x)
        (((centralizer {γ}).map V.rationalEmbedding).cutoffMeasure μ) ∧
      Integrable (fun x ↦ V.partialKernel k φ (conjugatesOf γ) x x)
        (V.rationalPoints.cutoffMeasure μ) ∧
      ∫ x, V.partialKernel k φ (conjugatesOf γ) x x ∂V.rationalPoints.cutoffMeasure μ =
        V.orbitalIntegral μ k φ γ := by
  let i : ConjAct (unitaryGroupOf V.gram) →* adelicUnitaryGroup E s :=
    V.rationalEmbedding.comp ConjAct.ofConjAct.toMonoidHom
  have hi : Function.Injective i :=
    V.rationalEmbedding_injective.comp ConjAct.ofConjAct.injective
  have h_range : i.range = V.rationalPoints := by
    rw [rationalPoints_def]
    exact MonoidHom.range_comp_of_surjective _ _ ConjAct.ofConjAct.surjective
  have : DiscreteTopology i.range := by
    rw [h_range]
    infer_instance
  -- the orbit of `γ` under conjugation is its conjugacy class, and its stabiliser the centraliser
  have h_orbit : MulAction.orbit (ConjAct (unitaryGroupOf V.gram)) γ = conjugatesOf γ := by
    rw [ConjAct.orbit_eq_carrier_conjClasses]
    -- the carrier of a class is defined as the set of conjugates of any representative
    rfl
  have h_stab : (MulAction.stabilizer (ConjAct (unitaryGroupOf V.gram)) γ).map i =
      (centralizer {γ}).map V.rationalEmbedding := by
    -- `ConjAct.toConjAct.symm` is `ConjAct.ofConjAct` by definition (`ConjAct.to_mul_symm_eq`)
    have h_cent : centralizer {γ} = (MulAction.stabilizer (ConjAct (unitaryGroupOf V.gram)) γ).map
        ConjAct.ofConjAct.toMonoidHom :=
      (centralizer_eq_comap_stabilizer γ).trans (comap_equiv_eq_map_symm' ConjAct.toConjAct _)
    rw [← Subgroup.map_map]
    exact congrArg (Subgroup.map V.rationalEmbedding) h_cent.symm
  -- conjugate matrices have the same characteristic polynomial
  have h_irr (δ) (hδ : δ ∈ conjugatesOf γ) :
      Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly := by
    rw [conjugatesOf, Set.mem_ofPred_eq, isConj_iff] at hδ
    obtain ⟨ν, rfl⟩ := hδ
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, coe_units_inv,
      charpoly_units_conj] using hγ
  have h_meas : Measurable fun x ↦ V.kernelTerm k φ 1 x γ x := by
    simp only [kernelTerm_def]
    fun_prop
  have h_inv (ν : ConjAct (unitaryGroupOf V.gram)) (x : adelicUnitaryGroup E s) :
      V.kernelTerm k φ 1 (i ν * x) (ν • γ) (i ν * x) = V.kernelTerm k φ 1 x γ x := by
    have hi_apply : i ν = V.rationalEmbedding (ConjAct.ofConjAct ν) := by
      simp only [i, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    rw [hi_apply, ConjAct.smul_def, kernelTerm_rationalEmbedding_mul_mul]
    simp only [kernelTerm_def, Pi.one_apply]
  have h := i.integral_tsum_orbit_eq_integral_map_stabilizer hi (μ := μ) (y := γ)
    (k := fun δ x ↦ V.kernelTerm k φ 1 x δ x) h_meas h_inv
  rw [h_orbit, h_stab, h_range] at h
  obtain ⟨-, h_sum, h_int, h_eq⟩ := h (.inl
    (V.lintegral_tsum_enorm_kernelTerm_lt_top μ hB hk hφc hφb h_irr))
  simp only [← partialKernel_eq_tsum_subtype] at h_sum h_eq
  rw [← V.orbitalIntegral_eq_integral_kernelTerm μ hk_meas hφ_meas] at h_eq
  exact ⟨h_int, h_sum, h_eq⟩

/-- **The irreducible terms as a sum of orbital integrals.** Let `k` and `φ` be measurable,
`|k(z)| ‖z‖ ^ B` bounded with `B > 4 n³ + 4 n²` unless `n = 0`, and `φ` bounded with compact
support. Let `C` be a set of rational conjugacy classes whose points have irreducible characteristic
polynomials. The integral over `Γ_V \ G(s)` of the sum of `(k ⊗ φ)(x⁻¹ δ x)` over the points `δ` of
the classes in `C` is the absolutely convergent sum over `c ∈ C` of the orbital integrals of `k ⊗ φ`
at a point of `c`. -/
theorem hasSum_orbitalIntegral {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk_meas : Measurable k)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {C : Set (ConjClasses (unitaryGroupOf V.gram))}
    (hC : ∀ δ, ConjClasses.mk δ ∈ C → Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly) :
    HasSum (fun c : C ↦ V.orbitalIntegral μ k φ (Quotient.out c.val))
      (∫ x, V.partialKernel k φ (ConjClasses.mk ⁻¹' C) x x ∂V.rationalPoints.cutoffMeasure μ) := by
  have h_meas (δ) : Measurable fun x ↦ V.kernelTerm k φ 1 x δ x := by
    simp only [kernelTerm_def]
    fun_prop
  -- the sum over the points of any set of classes in `C` can be integrated term by term
  have h_sum {Z : Set (unitaryGroupOf V.gram)} (hZ : Z ⊆ ConjClasses.mk ⁻¹' C) :
      HasSum (fun δ : Z ↦ ∫ x, V.kernelTerm k φ 1 x δ x ∂V.rationalPoints.cutoffMeasure μ)
        (∫ x, V.partialKernel k φ Z x x ∂V.rationalPoints.cutoffMeasure μ) := by
    simp only [partialKernel_eq_tsum_subtype]
    exact hasSum_integral_of_lintegral_tsum_enorm_ne_top
      (fun δ ↦ (h_meas δ).aestronglyMeasurable)
      (V.lintegral_tsum_enorm_kernelTerm_lt_top μ hB hk hφc hφb fun δ hδ ↦ hC δ (hZ hδ)).ne
  have h_class (c : ConjClasses (unitaryGroupOf V.gram)) :
      ConjClasses.mk ⁻¹' {c} = conjugatesOf (Quotient.out c) := by
    rw [← ConjClasses.carrier_eq_preimage_mk]
    -- the carrier of a class is defined as the set of conjugates of any representative
    exact (congrArg ConjClasses.carrier (ConjClasses.mk_out c)).symm
  -- split the points of the classes in `C` into the fibres of `ConjClasses.mk`
  let e : (Σ c : C, {δ // ConjClasses.mk δ = c.val}) ≃ {δ // ConjClasses.mk δ ∈ C} :=
    Equiv.sigmaSubtypeFiberEquivSubtype ConjClasses.mk fun _ ↦ Iff.rfl
  -- by the definition of this equivalence, `e ⟨c, δ⟩` is the point `δ`
  have he (c : C) (δ : {δ // ConjClasses.mk δ = c.val}) : (e ⟨c, δ⟩).val = δ.val := rfl
  refine (e.hasSum_iff.2 (h_sum subset_rfl)).sigma fun c ↦ ?_
  simp only [Function.comp_apply, he]
  have h_irr := hC (Quotient.out c.val) ((ConjClasses.mk_out c.val).symm ▸ c.property)
  rw [← (V.integral_partialKernel_conjugatesOf_eq_orbitalIntegral μ hB hk_meas hk hφ_meas
    hφc hφb h_irr).2.2, ← h_class]
  exact h_sum (Set.preimage_mono (Set.singleton_subset_iff.2 c.property))

/-- **The terms with one irreducible characteristic polynomial.** Let `k`, `φ` and `B` be as in
`TauCeti.FramedHermitianSpace.hasSum_orbitalIntegral`, and let `P` be irreducible. The integral over
`Γ_V \ G(s)` of the sum of `(k ⊗ φ)(x⁻¹ δ x)` over the rational points `δ` with characteristic
polynomial `P` is the absolutely convergent sum over the conjugacy classes `c` of these points of
the orbital integrals of `k ⊗ φ` at a point of `c`. -/
theorem hasSum_orbitalIntegral_charpolyPreimage {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk_meas : Measurable k)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {P : E[X]} (hP : Irreducible P) :
    HasSum (fun c : ConjClasses.mk '' V.charpolyPreimage {P} ↦
        V.orbitalIntegral μ k φ (Quotient.out c.val))
      (∫ x, V.partialKernel k φ (V.charpolyPreimage {P}) x x
        ∂V.rationalPoints.cutoffMeasure μ) := by
  have h := V.hasSum_orbitalIntegral μ hB hk_meas hk hφ_meas hφc hφb
    (C := ConjClasses.mk '' V.charpolyPreimage {P}) fun δ hδ ↦ by
      rw [← Set.mem_preimage, V.preimage_image_conjClassesMk_charpolyPreimage,
        mem_charpolyPreimage_iff, Set.mem_singleton_iff] at hδ
      rwa [hδ]
  rwa [V.preimage_image_conjClassesMk_charpolyPreimage] at h

end Irreducible

end TauCeti.FramedHermitianSpace
