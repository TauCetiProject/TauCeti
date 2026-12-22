/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound.Irreducible
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
import Mathlib.GroupTheory.GroupAction.ConjAct
import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup

/-!
# Orbital integrals on adelic unitary groups

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`, let `k` be a
function on `G_∞(s)` and `φ` a function on the finite adelic unitary group `G_f`. The **orbital
integral** of `k ⊗ φ` at a rational point `γ` is the integral of `x ↦ (k ⊗ φ)(x⁻¹ γ x)` over
`Z_γ \ G(s)`, where `Z_γ` is the centraliser of `γ` in the rational points
(`TauCeti.FramedHermitianSpace.orbitalIntegral`).

Let `γ` have irreducible characteristic polynomial, let `φ` be bounded with compact support, and let
`|k(z)| ‖z‖ ^ B` be bounded with `B > 4 n³ + 4 n²`. Then the orbital integral converges absolutely,
and it is the integral over `Γ_V \ G(s)` of the sum of `(k ⊗ φ)(x⁻¹ δ x)` over the rational
conjugates `δ` of `γ` (`TauCeti.FramedHermitianSpace.integral_partialKernel_conjugatesOf`). The sum
is bounded in `x`, and `Γ_V \ G(s)` has finite volume, so the sum over the conjugates unfolds. For
a union `Z` of conjugacy classes of such points, the integral of the sum over `δ ∈ Z` is the sum of
the orbital integrals at representatives of the classes
(`TauCeti.FramedHermitianSpace.hasSum_orbitalIntegral`).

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
open scoped ENNReal

namespace TauCeti.FramedHermitianSpace

open infiniteAdelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable [MeasurableSpace (adelicUnitaryGroup E s)]

/-- The **orbital integral** of `k ⊗ φ` at a rational point `γ`: the integral of
`(k ⊗ φ)(x⁻¹ γ x)` over `Z_γ \ G(s)`, where `Z_γ` is the centraliser of `γ` in `U(J)(E⁺)`. -/
def orbitalIntegral (μ : Measure (adelicUnitaryGroup E s))
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (γ : unitaryGroupOf V.gram) : ℂ :=
  ∫ x, V.kernelTerm k φ 1 x γ x ∂((centralizer {γ}).map V.rationalEmbedding).cutoffMeasure μ

/-- Unfolding lemma for `TauCeti.FramedHermitianSpace.orbitalIntegral`. -/
theorem orbitalIntegral_def (μ : Measure (adelicUnitaryGroup E s))
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    (γ : unitaryGroupOf V.gram) :
    V.orbitalIntegral μ k φ γ = ∫ x, V.kernelTerm k φ 1 x γ x
      ∂((centralizer {γ}).map V.rationalEmbedding).cutoffMeasure μ :=
  (rfl)

variable [BorelSpace (adelicUnitaryGroup E s)] (μ : Measure (adelicUnitaryGroup E s))
  [μ.IsHaarMeasure]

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
`B > 4 n³ + 4 n²`, and `φ` bounded with compact support. If `γ` has irreducible characteristic
polynomial, then `x ↦ (k ⊗ φ)(x⁻¹ γ x)` is integrable over `Z_γ \ G(s)`, the sum of
`(k ⊗ φ)(x⁻¹ δ x)` over the rational conjugates `δ` of `γ` is integrable over `Γ_V \ G(s)`, and the
integral of this sum is the orbital integral of `k ⊗ φ` at `γ`. -/
theorem integral_partialKernel_conjugatesOf {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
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
    ext δ
    rw [ConjAct.mem_orbit_conjAct, conjugatesOf, Set.mem_ofPred_eq, isConj_comm]
  have h_stab : (MulAction.stabilizer (ConjAct (unitaryGroupOf V.gram)) γ).map i =
      (centralizer {γ}).map V.rationalEmbedding := by
    rw [centralizer_eq_comap_stabilizer, ← Subgroup.map_map]
    exact congrArg _ (comap_equiv_eq_map_symm ConjAct.toConjAct _).symm
  -- conjugate matrices have the same characteristic polynomial
  have h_irr (δ) (hδ : δ ∈ conjugatesOf γ) :
      Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly := by
    rw [conjugatesOf, Set.mem_ofPred_eq, isConj_iff] at hδ
    obtain ⟨ν, rfl⟩ := hδ
    simpa [Matrix.charpoly_mul_comm _ (_ * _⁻¹)] using hγ
  have h_meas : Measurable fun x ↦ V.kernelTerm k φ 1 x γ x := by
    simp only [kernelTerm_def]
    fun_prop
  have h := i.integral_tsum_orbit_eq_integral_map_stabilizer hi (μ := μ) (y := γ)
    (k := fun δ x ↦ V.kernelTerm k φ 1 x δ x) h_meas
    (fun ν x ↦ V.kernelTerm_rationalEmbedding_mul_mul k φ 1 (ConjAct.ofConjAct ν) γ x x)
  rw [h_orbit, h_stab, h_range] at h
  obtain ⟨-, h_sum, h_int, h_eq⟩ := h (.inl
    (V.lintegral_tsum_enorm_kernelTerm_lt_top μ (fun _ ↦ hB) hk hφc hφb h_irr))
  simp only [← partialKernel_eq_tsum_subtype] at h_sum h_eq
  exact ⟨h_int, h_sum, h_eq⟩

/-- **The irreducible terms as a sum of orbital integrals.** Let `k` and `φ` be measurable,
`|k(z)| ‖z‖ ^ B` bounded with `B > 4 n³ + 4 n²`, and `φ` bounded with compact support. Let `Z` be a
set of rational points with irreducible characteristic polynomials that is a union of conjugacy
classes. The integral over `Γ_V \ G(s)` of the sum of `(k ⊗ φ)(x⁻¹ δ x)` over `δ ∈ Z` is the
absolutely convergent sum of the orbital integrals of `k ⊗ φ` at representatives of the classes in
`Z`. -/
theorem hasSum_orbitalIntegral {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk_meas : Measurable k)
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ_meas : Measurable φ) (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {Z : Set (unitaryGroupOf V.gram)}
    (hZ : ∀ δ ∈ Z, Irreducible ((δ : GL ι E) : Matrix ι ι E).charpoly)
    (hZ_conj : ∀ δ ∈ Z, conjugatesOf δ ⊆ Z) :
    HasSum (fun c : ConjClasses.mk '' Z ↦ V.orbitalIntegral μ k φ (Quotient.out c.val))
      (∫ x, V.partialKernel k φ Z x x ∂V.rationalPoints.cutoffMeasure μ) := by
  have : Countable (unitaryGroupOf V.gram) :=
    Function.Injective.countable (β := V.rationalPoints)
      (V.rationalEmbedding_injective.codRestrict V.rationalEmbedding_mem_rationalPoints)
  let ν := V.rationalPoints.cutoffMeasure μ
  let F (δ : unitaryGroupOf V.gram) (x : adelicUnitaryGroup E s) : ℂ := V.kernelTerm k φ 1 x δ x
  have hF_meas (δ) : Measurable (F δ) := by
    simp only [F, kernelTerm_def]
    fun_prop
  have h_mk (c : ConjClasses.mk '' Z) : ConjClasses.mk (Quotient.out c.val) = c.val :=
    Quotient.out_eq c.val
  have h_sub (c : ConjClasses.mk '' Z) : conjugatesOf (Quotient.out c.val) ⊆ Z := by
    obtain ⟨δ, hδ, hc⟩ := c.property
    have h : IsConj δ (Quotient.out c.val) :=
      ConjClasses.mk_eq_mk_iff_isConj.1 (hc.trans (h_mk c).symm)
    rw [← h.conjugatesOf_eq]
    exact hZ_conj δ hδ
  -- `Z` is the disjoint union of its conjugacy classes
  let g (p : Σ c : ConjClasses.mk '' Z, conjugatesOf (Quotient.out c.val)) : Z :=
    ⟨p.2, h_sub p.1 p.2.property⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, fun δ ↦ ⟨⟨⟨ConjClasses.mk δ.val, δ, δ.property, rfl⟩, δ,
      ConjClasses.mk_eq_mk_iff_isConj.1 (h_mk ⟨ConjClasses.mk δ.val, δ, δ.property, rfl⟩)⟩, rfl⟩⟩
    rintro ⟨c, δ, hδ⟩ ⟨c', δ', hδ'⟩ h
    obtain rfl : δ = δ' := congrArg Subtype.val h
    obtain rfl : c = c' := Subtype.ext <| by
      rw [← h_mk c, ← h_mk c', ConjClasses.mk_eq_mk_iff_isConj.2 hδ,
        ConjClasses.mk_eq_mk_iff_isConj.2 hδ']
    rfl
  have h_fin : ∑' δ : Z, ∫⁻ x, ‖F δ x‖ₑ ∂ν < ∞ := by
    rw [← lintegral_tsum fun δ : Z ↦ (hF_meas δ).eNorm.aemeasurable]
    exact V.lintegral_tsum_enorm_kernelTerm_lt_top μ (fun _ ↦ hB) hk hφc hφb hZ
  have h_int (δ : Z) : Integrable (F δ) ν :=
    ⟨(hF_meas δ).aestronglyMeasurable, (le_tsum (fun δ : Z ↦ ∫⁻ x, ‖F δ x‖ₑ ∂ν) δ).trans_lt h_fin⟩
  have h_summable : Summable fun δ : Z ↦ ∫ x, ‖F δ x‖ ∂ν := by
    simp only [integral_norm_eq_lintegral_eNorm (h_int _).1]
    exact ENNReal.summable_toReal h_fin.ne
  have h_sum : HasSum (fun δ : Z ↦ ∫ x, F δ x ∂ν) (∫ x, V.partialKernel k φ Z x x ∂ν) := by
    simp only [partialKernel_eq_tsum_subtype]
    exact hasSum_integral_of_summable_integral_norm h_int h_summable
  refine HasSum.sigma (((Equiv.ofBijective g hg).hasSum_iff
    (f := fun δ : Z ↦ ∫ x, F δ x ∂ν)).2 h_sum) fun c ↦ ?_
  have h_irr : Irreducible (((Quotient.out c.val : unitaryGroupOf V.gram) : GL ι E) :
      Matrix ι ι E).charpoly := hZ _ (h_sub c mem_conjugatesOf_self)
  rw [← (V.integral_partialKernel_conjugatesOf μ hB hk_meas hk hφ_meas hφc hφb h_irr).2.2]
  simp only [partialKernel_eq_tsum_subtype]
  exact hasSum_integral_of_summable_integral_norm (fun δ ↦ h_int ⟨δ, h_sub c δ.property⟩)
    (h_summable.comp_injective (i := fun δ : conjugatesOf (Quotient.out c.val) ↦
      (⟨δ, h_sub c δ.property⟩ : Z)) fun a b h ↦ Subtype.ext (congrArg (fun z : Z ↦ z.val) h))

end TauCeti.FramedHermitianSpace
