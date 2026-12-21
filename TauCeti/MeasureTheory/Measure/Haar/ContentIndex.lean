/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.MeasureTheory.Integral.Lebesgue.SubmoduleZeta
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Matrix
import TauCeti.MeasureTheory.Measure.Haar.ResidueClass
import TauCeti.RingTheory.Subring.Basic

/-!
# Content indices and their integrals by the ideal zeta sum

Let `R` be a subring of a commutative ring `A` with a measure `μ`. For a vector `p : κ → A` and
an index `i`, the *content index* `R.contentIndex μ i p` is the measure of the set of the
`c : A` for which `c * p` has all its entries in `R`, when the entry `p i` is a unit, and `∞`
otherwise. When `R` is a valuation pair in `A` (`Subring.IsValuationPair`), the `R`-span of the
entries of `p` is `R ∙ t` for a unit `t` (`Subring.IsValuationPair.exists_unit_forall_mul_mem_iff`),
the *content* of `p`, and for a Haar measure the content index is `Δ(t)⁻¹ μ(R)`, where
`Δ = distribHaarChar A` is the modulus.

The main result bounds the integral of a power of the content index of a block of coordinates
by the ideal zeta sum `ζ_R(m) = ∑_I [R : I]^(-m)` of `R` (`Module.submoduleZeta`). Let `A` be a
locally compact second countable Hausdorff ring, `R` a compact subring that is a valuation pair
in `A`, `μ` a Haar measure with `μ R = 1` for which almost every element of `A` is a unit, and let
`ι` be split into two parts `n` and `κ` by `σ : n ⊕ κ ≃ ι`, with `#κ = s + k` and `m ≤ k`. For
`V ∈ GL_ι(R)`, a unit `β` and `i ∈ κ`, the integral of `c_i((V w)|_κ)^s` over the vectors `w`
with `β w` integral is at most `ζ_R(m) Δ(β)^-(#n + k)`
(`Subring.setLIntegral_contentIndex_pow_le`). The integrand is sorted by the ideal `t β R` of `R`,
`t` the content of `(V w)|_κ`: the vectors `w` of one ideal lie in a box whose volume cancels
the content index, and the index `[R : t β R] = Δ(t β)⁻¹` is counted by the ideal zeta sum.

Bounds of this kind enter the estimates, uniform in the norm, for the masses of the classes of
vectors with a prescribed hermitian norm at a product of finitely many completions of a number
field.

## Main definitions and results

* `Subring.contentIndex`: the content index of a vector at an index.
* `Subring.contentIndex_eq_inv_distribHaarChar_mul`: for a content `t`, the content index is
  `Δ(t)⁻¹ μ(R)`.
* `Subring.setLIntegral_contentIndex_pow_le`: the ideal zeta bound for the integral of a power of
  the content index of a block of coordinates.

## References

The content index, the content of a vector and the ideal zeta bound follow
`New.Floors.IntegralPlace.contentIndex`, `New.Floors.IntegralPlace.exists_content` and
`New.Floors.IntegralPlace.lintegral_contentIndex_pow_le` in
`grh/src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC). There the
content comes from the Hermite form of the vector; here it comes from the principality of the
finitely generated `R`-submodules of `A` (`Subring.IsValuationPair.isPrincipal_of_fg`), and the
change of variables `w ↦ V w` is the statement that `V` has Haar character one.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal Pointwise

namespace Subring

variable {A : Type*} [CommRing A] [MeasurableSpace A] (R : Subring A) (μ : Measure A)

section ContentIndex

variable {κ : Type*}

/-- The content index at `i` of a vector `p : κ → A`: the measure of the set of the `c : A` such
that `c * p j ∈ R` for every `j`, when `p i` is a unit, and `∞` otherwise. -/
noncomputable def contentIndex (i : κ) (p : κ → A) : ℝ≥0∞ :=
  ⨅ _ : IsUnit (p i), μ {c | ∀ j, c * p j ∈ R}

variable {R μ} {i : κ} {p : κ → A}

@[simp]
theorem contentIndex_of_isUnit (h : IsUnit (p i)) :
    R.contentIndex μ i p = μ {c | ∀ j, c * p j ∈ R} :=
  iInf_pos h

@[simp]
theorem contentIndex_of_not_isUnit (h : ¬IsUnit (p i)) : R.contentIndex μ i p = ∞ :=
  iInf_neg h

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [BorelSpace A]
  [μ.IsAddHaarMeasure] [μ.Regular]

/-- **The content index of a vector with a given content.** If `p i` is a unit and `t` is a
content of `p`, that is `c * p j ∈ R` for every `j` exactly when `t * c ∈ R`, then the content
index of `p` at `i` is `Δ(t)⁻¹ μ(R)`, where `Δ = distribHaarChar A`. -/
theorem contentIndex_eq_inv_distribHaarChar_mul (h : IsUnit (p i)) {t : Aˣ}
    (ht : ∀ c, (∀ j, c * p j ∈ R) ↔ (t : A) * c ∈ R) :
    R.contentIndex μ i p = (distribHaarChar A t : ℝ≥0∞)⁻¹ * μ R := by
  rw [contentIndex_of_isUnit h, ← measure_setOf_units_mul_mem]
  simp only [ht, SetLike.mem_coe]

end ContentIndex

section ZetaBound

variable {R μ} [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A]
  [SecondCountableTopology A] [BorelSpace A] [μ.IsAddHaarMeasure]

/-- The arithmetic of the ideal zeta bound: with `a = Δ(t)`, `b = Δ(β)` and `a b ≤ 1`, the index
`(a b)⁻¹` of the ideal `t β R`, raised to the power `m ≤ k`, times the `s`-th power of the content
index `a⁻¹`, times the volume `b⁻¹^#n a^(s + k)` of the box, is at most `b⁻¹^(#n + k)`. -/
private theorem inv_mul_pow_mul_le {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≤ 1)
    {m k s d : ℕ} (hm : m ≤ k) :
    (a * b)⁻¹ ^ m * a⁻¹ ^ s * (b⁻¹ ^ d * a ^ (s + k)) ≤ b⁻¹ ^ (d + k) := by
  calc (a * b)⁻¹ ^ m * a⁻¹ ^ s * (b⁻¹ ^ d * a ^ (s + k))
    _ ≤ (a * b)⁻¹ ^ k * a⁻¹ ^ s * (b⁻¹ ^ d * a ^ (s + k)) := by
      gcongr
      · exact one_le_inv₀ (mul_pos (pos_iff_ne_zero.2 ha) (pos_iff_ne_zero.2 hb)) |>.2 hab
    _ = b⁻¹ ^ (d + k) * (a * a⁻¹) ^ (s + k) := by
      rw [mul_inv]
      ring
    _ = b⁻¹ ^ (d + k) := by rw [mul_inv_cancel₀ ha, one_pow, mul_one]

variable (R) in
/-- The box of the vectors `y` with `β y_j ∈ R` for `j` in the first part `n` and `β y_j ∈ I`
for `j` in the second part `κ`, for an ideal `I` of `R`. -/
private abbrev box {ι n κ : Type*} (σ : n ⊕ κ ≃ ι) (β : Aˣ) (I : Ideal R) : Set (ι → A) :=
  Set.univ.pi fun j ↦ Sum.elim (fun _ ↦ {x : A | (β : A) * x ∈ R})
    (fun _ ↦ {x : A | (β : A) * x ∈ Subtype.val '' (I : Set R)}) (σ.symm j)

/-- The bound for the vectors whose content `t` gives the ideal `I = t β R`: the index of `I` to
the power `m`, times the content index `Δ(t)⁻¹` to the power `s`, times the volume of the box of
`I`, is at most `Δ(β)^-(#n + k)`. -/
private theorem cardQuot_pow_mul_mul_measure_box_le (hR : IsCompact (R : Set A))
    (hRo : IsOpen (R : Set A)) (hμ : μ R = 1) {ι n κ : Type*} [Fintype ι] [Fintype n]
    [Fintype κ] (σ : n ⊕ κ ≃ ι) {t β : Aˣ} (htβ : ((t * β : Aˣ) : A) ∈ R) {s k m : ℕ}
    (hκ : Fintype.card κ = s + k) (hm : m ≤ k) :
    ((Ideal.span {⟨_, htβ⟩} : Ideal R).cardQuot : ℝ≥0∞) ^ m *
        ((distribHaarChar A t)⁻¹ : ℝ≥0) ^ s *
        Measure.pi (fun _ ↦ μ) (box R σ β (Ideal.span {⟨_, htβ⟩})) ≤
      (distribHaarChar A β : ℝ≥0∞)⁻¹ ^ (Fintype.card n + k) := by
  set Δβ : ℝ≥0 := distribHaarChar A β
  set Δt : ℝ≥0 := distribHaarChar A t
  have hΔβ : Δβ ≠ 0 := distribHaarChar_pos.ne'
  have hΔt : Δt ≠ 0 := distribHaarChar_pos.ne'
  have hX : μ {x | (β : A) * x ∈ R} = (Δβ : ℝ≥0∞)⁻¹ := by
    simpa only [SetLike.mem_coe, hμ, mul_one] using
      measure_setOf_units_mul_mem μ β (R : Set A)
  -- the ideal `t β R` is `(t β) R`, and `β y ∈ (t β) R` exactly when `y ∈ t R`
  have hY : μ {x | (β : A) * x ∈ Subtype.val '' ((Ideal.span {⟨_, htβ⟩} : Ideal R) : Set R)} =
      Δt := by
    calc _ = μ {x | (β : A) * x ∈ (t * β : Aˣ) • (R : Set A)} := by
          rw [R.image_span_singleton_eq_smul ⟨_, htβ⟩, ← Units.smul_def]
      _ = (Δβ : ℝ≥0∞)⁻¹ * (Δt * Δβ) := by
          rw [measure_setOf_units_mul_mem, ← distribHaarChar_mul, hμ, mul_one, map_mul,
            ENNReal.coe_mul]
      _ = Δt := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hΔβ) ENNReal.coe_ne_top,
            mul_one]
  have hbox : Measure.pi (fun _ ↦ μ) (box R σ β (Ideal.span {⟨_, htβ⟩})) =
      (Δβ : ℝ≥0∞)⁻¹ ^ Fintype.card n * Δt ^ (s + k) := by
    rw [Measure.pi_pi, σ.symm.prod_comp (fun a ↦ μ (Sum.elim _ _ a)), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, hX, hY, hκ]
  -- `t β ∈ R`, so `Δ(t) Δ(β) ≤ 1`
  have hab : Δt * Δβ ≤ 1 := by
    have h := (distribHaarChar_mul μ (t * β) (R : Set A)).trans_le
      (measure_mono (by rintro _ ⟨r, hr, rfl⟩; exact R.mul_mem htβ hr))
    rw [hμ, mul_one, map_mul] at h
    exact_mod_cast h
  rw [R.cardQuot_span_singleton_eq_inv_distribHaarChar hR hRo htβ, hbox, map_mul,
    ← ENNReal.coe_inv (mul_ne_zero hΔt hΔβ), ← ENNReal.coe_inv hΔβ]
  simp only [← ENNReal.coe_pow, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 (inv_mul_pow_mul_le hΔt hΔβ hab hm)

/-- **The ideal zeta bound for the integral of a content index.** Let `R` be a compact subring of
a locally compact second countable Hausdorff commutative ring `A`, a valuation pair in `A`, and let
`μ` be a Haar measure with `μ R = 1` for which almost every element of `A` is a unit. Split `ι`
into two parts by `σ : n ⊕ κ ≃ ι`, and let `#κ = s + k` with `m ≤ k`. For `V ∈ GL_ι(R)`, a unit
`β` and `i ∈ κ`, the integral over the vectors `w` with `β w` integral of the `s`-th power of the
content index at `i` of the coordinates of `V w` indexed by `κ` is at most
`ζ_R(m) Δ(β)^-(#n + k)`, where `ζ_R(m) = Module.submoduleZeta R R m` is the ideal zeta sum of `R`
and `Δ = distribHaarChar A`. -/
theorem setLIntegral_contentIndex_pow_le (hRv : R.IsValuationPair) (hR : IsCompact (R : Set A))
    (hμ : μ R = 1) (hunit : ∀ᵐ a ∂μ, IsUnit a) {ι n κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [Fintype κ] (σ : n ⊕ κ ≃ ι) (i : κ) (V : GL ι R) (β : Aˣ) {s k m : ℕ}
    (hκ : Fintype.card κ = s + k) (hm : m ≤ k) :
    ∫⁻ w in {w : ι → A | ∀ j, (β : A) * w j ∈ R},
        R.contentIndex μ i (fun j ↦ (GeneralLinearGroup.map R.subtype V *ᵥ w) (σ (.inr j))) ^ s
        ∂(Measure.pi fun _ ↦ μ) ≤
      Module.submoduleZeta R R m * (distribHaarChar A β : ℝ≥0∞)⁻¹ ^ (Fintype.card n + k) := by
  set g : GL ι A := GeneralLinearGroup.map R.subtype V
  by_cases hζ : Module.submoduleZeta R R m = ⊤
  · rw [hζ, ENNReal.top_mul (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top))]
    exact le_top
  have := Module.countable_of_submoduleZeta_ne_top hζ
  have hRo : IsOpen (R : Set A) := R.toAddSubgroup.isOpen_of_addHaar_pos_ne_top μ
    hR.isClosed.measurableSet (by simp [hμ]) (by simp [hμ])
  -- `MeasurableEquiv.smul g` is `(g : Matrix ι ι A) *ᵥ ·` by definition, since `Units.smul_def`
  -- and `smul_eq_mulVec` are both `rfl`, so the matrix statement applies as it stands
  have hpres : MeasurePreserving (MeasurableEquiv.smul g) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ) :=
    measurePreserving_map_subtype_mulVec hR hRo _ V
  have hgw (w : ι → A) : MeasurableEquiv.smul g w = (g : Matrix ι ι A) *ᵥ w := by
    simp [Units.smul_def, smul_eq_mulVec]
  -- sort the vectors `w` by the ideal `t β R`, `t` the content of the coordinates of `g w` in `κ`
  refine Module.setLIntegral_le_submoduleZeta_mul
    (S := fun I ↦ MeasurableEquiv.smul g ⁻¹' box R σ β I) ?_
  filter_upwards [hpres.quasiMeasurePreserving.ae
    ((Measure.tendsto_eval_ae_ae (i := σ (.inr i))).eventually hunit)] with w hw hwS
  rw [hgw] at hw
  set y : ι → A := (g : Matrix ι ι A) *ᵥ w
  -- `g` maps the vectors with `β w` integral to themselves
  have hy (j : ι) : (β : A) * y j ∈ R := by
    have h := (GeneralLinearGroup.forall_map_subtype_mulVec_mem_iff V (v := (β : A) • w)).2 hwS
    simpa [y, g, mulVec_smul] using h j
  obtain ⟨t, ht⟩ := hRv.exists_unit_forall_mul_mem_iff (p := fun j : κ ↦ y (σ (.inr j))) hw
  have htβ : ((t * β : Aˣ) : A) ∈ R := by
    rw [Units.val_mul]
    exact (ht β).1 fun j ↦ hy _
  refine ⟨Ideal.span {⟨_, htβ⟩}, ?_, ?_, ?_⟩
  · rw [← Nat.cast_ne_zero (R := ℝ≥0∞), R.cardQuot_span_singleton_eq_inv_distribHaarChar hR hRo]
    exact ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
  · rw [Set.mem_preimage, hgw, Set.mem_univ_pi]
    intro j
    obtain ⟨a | b, rfl⟩ := σ.surjective j
    · simpa using hy (σ (.inl a))
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr, Set.mem_ofPred_eq,
        R.image_span_singleton_eq_smul ⟨_, htβ⟩, ← Units.smul_def]
      -- `(t β)⁻¹ (β y) = t⁻¹ y`, and `t⁻¹ y ∈ R` as `t` is a content of `y`
      have h : (t * β)⁻¹ • ((β : A) * y (σ (.inr b))) = (t⁻¹ : Aˣ) * y (σ (.inr b)) := by
        simp [Units.smul_def, mul_left_comm, mul_assoc]
      rw [Set.mem_smul_set_iff_inv_smul_mem, h]
      exact (ht (t⁻¹ : Aˣ)).2 (by simp) b
  · rw [hpres.measure_preimage_equiv, contentIndex_eq_inv_distribHaarChar_mul
      (p := fun j : κ ↦ y (σ (.inr j))) hw ht, hμ, mul_one,
      ← ENNReal.coe_inv distribHaarChar_pos.ne']
    exact cardQuot_pow_mul_mul_measure_box_le hR hRo hμ σ htβ hκ hm

end ZetaBound

end Subring
