/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.SubmoduleZeta
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator

/-!
# Adelic Gauss sums over integral finite adeles and ideal-zeta bounds

For a CM field `E`, a self-adjoint finite adele `b ∈ 𝔸_f⁺`, a shift `Γ ∈ 𝔸_f`, a finite index type
`ι`, and an additive Haar measure `μ` on `𝔸_f`, this file studies the adelic Gauss sum
```text
G(b) = ∫_{w ∈ Ô^ι} ψ_f(b (w*w − Γ) / 2) dμ^ι(w)
```
and its conductor ideal `I(b) = {v ∈ Ô : ∀ r ∈ Ô, ψ_f(b v r) = 1}` in `Ô`.

By Weyl differencing in one variable (using star-invariance of `ψ_f` to cancel the factor `1/2`
in the cross term) and product factorization over `ι`, the square of the Gauss sum satisfies
`[Ô : I(b)]^|ι| · ‖G(b)‖² ≤ μ(Ô)^{2|ι|}`. Grouping frequencies `b ∈ 𝔸_f⁺` by their conductor ideal
`I` — for which the set `{b ∈ 𝔸_f⁺ : I ⊆ I(b)}` has `selfAdjointFiniteAdeleHaar`-measure at most
`[Ô : I]` by Pontryagin duality on `Ô / I` — and applying `Module.setLIntegral_le_submoduleZeta_mul`
yields the ideal-zeta bound `∫⁻ b, ‖G(b)‖ₑ db ≤ ζ_Ô(k) · μ(Ô)^|ι|` whenever `2 (k + 1) ≤ |ι|`.

## Main definitions and results

* `TauCeti.finiteAdeleConductor`: the largest ideal `I(b)` of `Ô` on which `v ↦ ψ_f(b v)` is
  trivial, with `mem_finiteAdeleConductor_iff`, `star_mem_finiteAdeleConductor_iff`,
  `isOpen_finiteAdeleConductor`, and `cardQuot_finiteAdeleConductor_ne_zero`.
* `TauCeti.adelicGaussSum`: the adelic Gauss sum `G(b)` over `Ô^ι` with respect to a measure `μ`.
* `MeasureTheory.Measure.norm_adelicGaussSum_eq_pow`: product factorization `‖G(b)‖ = ‖G₁(b)‖^|ι|`.
* `MeasureTheory.Measure.cardQuot_pow_mul_norm_adelicGaussSum_sq_le`: Weyl differencing bound
  `[Ô : I(b)]^|ι| · ‖G(b)‖² ≤ μ(Ô)^{2|ι|}`.
* `MeasureTheory.Measure.lintegral_enorm_adelicGaussSum_le_submoduleZeta`: ideal-zeta bound
  `∫⁻ b, ‖G(b)‖ₑ db ≤ ζ_Ô(k) · μ(Ô)^|ι|` for `2 (k + 1) ≤ |ι|`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/SiegelWeil/Mass.lean` (`New.gauss_sum_sq_le`,
`New.lintegral_gauss_sum_le_idealZeta`), generalized here to arbitrary `[Fintype ι]`, arbitrary
translation-invariant sigma-finite measures `μ` finite on compacts, and without requiring
`ζ_Ô(k) ≤ 2`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate ENNReal

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-! ### Conductor ideal of a self-adjoint finite adele -/

/-- The largest ideal of `Ô = integralAdeles (𝓞 E) E` on which `v ↦ ψ_f(b v)` is trivial:
`v ∈ finiteAdeleConductor E b ↔ ∀ r ∈ Ô, ψ_f(b (v r)) = 1`. -/
def finiteAdeleConductor (b : selfAdjoint 𝔸ᶠ[E]) : Ideal (integralAdeles (𝓞 E) E) where
  carrier := {v | ∀ r : integralAdeles (𝓞 E) E,
    finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((v : 𝔸ᶠ[E]) * (r : 𝔸ᶠ[E]))) = 1}
  add_mem' {u v} hu hv r := by
    rw [Subalgebra.coe_add, add_mul, mul_add, AddChar.map_add_eq_mul, hu r, hv r, mul_one]
  zero_mem' r := by simp
  smul_mem' c {v} hv r := by
    simpa [smul_eq_mul, mul_assoc, mul_left_comm] using hv (c * r)

variable {E}

/-- Membership in `finiteAdeleConductor E b`. -/
theorem mem_finiteAdeleConductor_iff {b : selfAdjoint 𝔸ᶠ[E]} {v : integralAdeles (𝓞 E) E} :
    v ∈ finiteAdeleConductor E b ↔
      ∀ r : integralAdeles (𝓞 E) E,
        finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((v : 𝔸ᶠ[E]) * (r : 𝔸ᶠ[E]))) = 1 :=
  Iff.rfl

/-- Since `b` is self-adjoint and `ψ_f` is star-invariant, `finiteAdeleConductor E b` is stable
under `star`. -/
@[simp]
theorem star_mem_finiteAdeleConductor_iff {b : selfAdjoint 𝔸ᶠ[E]} {v : integralAdeles (𝓞 E) E} :
    star v ∈ finiteAdeleConductor E b ↔ v ∈ finiteAdeleConductor E b := by
  constructor <;> intro h r <;>
  · have hr := h (star r)
    rw [← finiteAdeleAddChar_star] at hr
    simpa [coe_star_integralAdeles, star_mul, b.property.star_eq, mul_assoc, mul_left_comm,
      mul_comm] using hr

/-- The conductor ideal `finiteAdeleConductor E b` is open in `Ô`. -/
theorem isOpen_finiteAdeleConductor (b : selfAdjoint 𝔸ᶠ[E]) :
    IsOpen (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E)) := by
  let A : AddSubgroup 𝔸ᶠ[E] :=
    (integralAdeles (𝓞 E) E).toSubring.toAddSubgroup.characterAnnihilator
      (finiteAdeleAddChar E) (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E])
  have hA : IsOpen (A : Set 𝔸ᶠ[E]) :=
    AddSubgroup.isOpen_characterAnnihilator isCompact_integralAdeles
      ((continuous_finiteAdeleAddChar.comp continuous_mul).congr fun _ ↦ by simp)
  have hpre : (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E)) =
      (fun v : integralAdeles (𝓞 E) E ↦ (b : 𝔸ᶠ[E]) * (v : 𝔸ᶠ[E])) ⁻¹' (A : Set 𝔸ᶠ[E]) := by
    ext v
    simp only [SetLike.mem_coe, mem_finiteAdeleConductor_iff, Set.mem_preimage, A,
      AddSubgroup.mem_characterAnnihilator, LinearMap.mul_apply', Subring.mem_toAddSubgroup,
      Subalgebra.mem_toSubring]
    constructor
    · intro h r hr
      simpa [mul_assoc, mul_left_comm, mul_comm] using h ⟨r, hr⟩
    · intro h r
      simpa [mul_assoc, mul_left_comm, mul_comm] using h r.val r.property
  rw [hpre]
  exact hA.preimage (continuous_const.mul continuous_subtypeVal)

/-- The conductor ideal `finiteAdeleConductor E b` has finite (nonzero) index in `Ô`. -/
theorem cardQuot_finiteAdeleConductor_ne_zero (b : selfAdjoint 𝔸ᶠ[E]) :
    (finiteAdeleConductor E b).cardQuot ≠ 0 := by
  have : CompactSpace (integralAdeles (𝓞 E) E) :=
    isCompact_iff_compactSpace.mp isCompact_integralAdeles
  let H : AddSubgroup (integralAdeles (𝓞 E) E) := (finiteAdeleConductor E b).toAddSubgroup
  have hopen : IsOpen (H : Set (integralAdeles (𝓞 E) E)) := isOpen_finiteAdeleConductor b
  have hdisc : DiscreteTopology (integralAdeles (𝓞 E) E ⧸ H) := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have h0 : ({0} : Set (integralAdeles (𝓞 E) E ⧸ H)) =
        QuotientAddGroup.mk '' (H : Set (integralAdeles (𝓞 E) E)) := by
      ext q
      refine QuotientAddGroup.induction_on q fun x ↦ ?_
      simp only [Set.mem_singleton_iff, Set.mem_image, QuotientAddGroup.eq_zero_iff]
      refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
      have h0' : (QuotientAddGroup.mk x : integralAdeles (𝓞 E) E ⧸ H) = 0 := by
        rw [← hyx]; exact (QuotientAddGroup.eq_zero_iff y).mpr hy
      exact (QuotientAddGroup.eq_zero_iff x).mp h0'
    rw [h0]
    exact QuotientAddGroup.isOpenMap_coe (H : Set (integralAdeles (𝓞 E) E)) hopen
  have : Finite (integralAdeles (𝓞 E) E ⧸ H) :=
    Set.finite_univ_iff.mp (isCompact_univ.finite_of_discrete)
  have hpos : 0 < Nat.card (integralAdeles (𝓞 E) E ⧸ H) := Nat.card_pos
  -- `Submodule.cardQuot I` is `Nat.card (Ô ⧸ I.toAddSubgroup)`.
  exact hpos.ne'

/-! ### Adelic Gauss sums and Weyl differencing -/

variable (E)

/-- The adelic Gauss sum over `Ô^ι` at frequency `b ∈ 𝔸_f⁺` and shift `Γ ∈ 𝔸_f`, with respect to
a measure `μ` on `𝔸_f`:
`G(b) = ∫_{w ∈ Ô^ι} ψ_f((2 : E)⁻¹ • (b * (w*w − Γ))) dμ^ι(w)`. -/
def adelicGaussSum {ι : Type*} [Fintype ι] (μ : Measure 𝔸ᶠ[E]) (b : selfAdjoint 𝔸ᶠ[E])
    (Γ : 𝔸ᶠ[E]) : ℂ :=
  ∫ w in Set.univ.pi (fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])),
    (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)
    ∂Measure.pi (fun _ ↦ μ)

/-- Unfolding lemma for `adelicGaussSum`. -/
theorem adelicGaussSum_def {ι : Type*} [Fintype ι] (μ : Measure 𝔸ᶠ[E]) (b : selfAdjoint 𝔸ᶠ[E])
    (Γ : 𝔸ᶠ[E]) :
    adelicGaussSum E (ι := ι) μ b Γ =
      ∫ w in Set.univ.pi (fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)
        ∂Measure.pi (fun _ ↦ μ) := by
  rw [adelicGaussSum]

variable {E}

/-- Product factorization of the norm of `adelicGaussSum`: the shift `Γ` contributes a phase of
norm `1`, and the integral over `Ô^ι` splits into `|ι|` copies of the 1D integral over `Ô`. -/
theorem _root_.MeasureTheory.Measure.norm_adelicGaussSum_eq_pow {ι : Type*} [Fintype ι]
    (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] (b : selfAdjoint 𝔸ᶠ[E]) (Γ : 𝔸ᶠ[E]) :
    ‖adelicGaussSum E (ι := ι) μ b Γ‖ =
      ‖∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^
        Fintype.card ι := by
  rw [adelicGaussSum_def]
  have hsplit : (fun w : ι → 𝔸ᶠ[E] ↦
      (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)) =
      fun w : ι → 𝔸ᶠ[E] ↦
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (-Γ))) : ℂ) *
          ∏ i : ι, (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star (w i) * w i))) : ℂ) := by
    ext w
    rw [sub_eq_add_neg, mul_add, smul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm,
      dotProduct, Finset.mul_sum, Finset.smul_sum, AddChar.map_sum_eq_prod]
    congr 1
    exact map_prod Circle.coeHom (fun i : ι ↦
      finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star (w i) * w i)))) Finset.univ
  rw [hsplit, integral_const_mul, norm_mul, Circle.norm_coe, one_mul]
  have hpi : (Measure.pi (fun _ : ι ↦ μ)).restrict
      (Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) =
      Measure.pi (fun _ : ι ↦ μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :=
    Measure.restrict_pi_pi _ _
  rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : ι) (x : 𝔸ᶠ[E]) ↦
      (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ))]
  simp

private theorem integral_addChar_mul_eq_zero_of_notMem (μ : Measure 𝔸ᶠ[E])
    [μ.IsAddLeftInvariant] {b : selfAdjoint 𝔸ᶠ[E]} {d : integralAdeles (𝓞 E) E}
    (hd : d ∉ finiteAdeleConductor E b) :
    ∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
      (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * x)) : ℂ) ∂μ = 0 := by
  rw [mem_finiteAdeleConductor_iff] at hd
  push Not at hd
  obtain ⟨r, hr⟩ := hd
  set I : ℂ := ∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
    (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * x)) : ℂ) ∂μ
  have hshift : (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * (r : 𝔸ᶠ[E]))) : ℂ) * I = I := by
    rw [← integral_const_mul]
    have hfun : (fun x : 𝔸ᶠ[E] ↦
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * (r : 𝔸ᶠ[E]))) : ℂ) *
          (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * x)) : ℂ)) =
        fun x : 𝔸ᶠ[E] ↦
          (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * ((r : 𝔸ᶠ[E]) + x))) : ℂ) := by
      ext x; rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_add, mul_add]
    rw [hfun]
    have hpre : ((r : 𝔸ᶠ[E]) + ·) ⁻¹' (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) =
        (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun hx ↦ by simpa using sub_mem hx r.property, fun hx ↦ add_mem r.property hx⟩
    have htr := (measurePreserving_add_left μ (r : 𝔸ᶠ[E])).setIntegral_preimage_emb
      (measurableEmbedding_addLeft (r : 𝔸ᶠ[E]))
      (fun y : 𝔸ᶠ[E] ↦ (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * y)) : ℂ))
      (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
    rw [hpre] at htr
    exact htr
  have hne : (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * ((d : 𝔸ᶠ[E]) * (r : 𝔸ᶠ[E]))) : ℂ) ≠ 1 :=
    fun h1 ↦ hr (Subtype.ext h1)
  by_contra hI
  exact hne ((mul_eq_right₀ hI).mp hshift)

private theorem cardQuot_mul_measure_finiteAdeleConductor (μ : Measure 𝔸ᶠ[E])
    [μ.IsAddLeftInvariant] (b : selfAdjoint 𝔸ᶠ[E]) :
    ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) *
        μ (Subtype.val '' (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E))) =
      μ (integralAdeles (𝓞 E) E) := by
  have hmeas_O : MeasurableSet (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) :=
    isCompact_integralAdeles.isClosed.measurableSet
  let j : integralAdeles (𝓞 E) E →+ 𝔸ᶠ[E] :=
    (integralAdeles (𝓞 E) E).toSubring.toAddSubgroup.subtype
  have h_emb : MeasurableEmbedding j := .subtypeVal hmeas_O
  have : (finiteAdeleConductor E b).toAddSubgroup.FiniteIndex :=
    ⟨cardQuot_finiteAdeleConductor_ne_zero b⟩
  have : (μ.comap j).IsAddLeftInvariant := .comap _ h_emb
  have hidx := (finiteAdeleConductor E b).toAddSubgroup.index_mul_measure
    (isOpen_finiteAdeleConductor b).measurableSet (μ.comap j)
  rw [h_emb.comap_apply, h_emb.comap_apply, Set.image_univ] at hidx
  have hrange : Set.range j = (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := Subtype.range_coe
  rw [hrange] at hidx
  -- `(finiteAdeleConductor E b).cardQuot` is definitionally `toAddSubgroup.index`.
  exact hidx

private theorem weyl_phase_identity (b : selfAdjoint 𝔸ᶠ[E]) (d x : 𝔸ᶠ[E]) :
    conj (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) *
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star (d + x) * (d + x)))) : ℂ) =
      (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) := by
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have hcross : finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * d))) =
      finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * x))) := by
    rw [← finiteAdeleAddChar_star]
    simp [star_mul, b.property.star_eq, map_ofNat, mul_assoc, mul_left_comm, mul_comm]
  have h1 : -((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) +
      (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star (d + x) * (d + x))) =
      (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d)) +
      ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * x)) +
       (2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * d))) := by
    simp only [star_add, mul_add, add_mul, smul_add]
    abel
  rw [h1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hcross, ← AddChar.map_add_eq_mul,
    ← add_smul]
  have htwo : (2 : E)⁻¹ + (2 : E)⁻¹ = 1 := by ring
  rw [htwo, one_smul, AddChar.map_add_eq_mul]

private theorem integrable_weyl_phase (μ : Measure 𝔸ᶠ[E]) [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) :
    Integrable (Function.uncurry fun x d : 𝔸ᶠ[E] ↦
      (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ))
      ((μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).prod
        (μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]))) := by
  have : IsFiniteMeasure (μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :=
    ⟨by simp [isCompact_integralAdeles.measure_lt_top]⟩
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p ↦ by
    rw [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one])
  have h1 : Continuous (fun p : 𝔸ᶠ[E] × 𝔸ᶠ[E] ↦
      finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star p.2 * p.2)))) :=
    continuous_finiteAdeleAddChar.comp
      ((continuous_const.mul
        ((continuous_star.comp continuous_snd).mul continuous_snd)).const_smul (2 : E)⁻¹)
  have h2 : Continuous (fun p : 𝔸ᶠ[E] × 𝔸ᶠ[E] ↦
      finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star p.2 * p.1))) :=
    continuous_finiteAdeleAddChar.comp (continuous_const.mul
      ((continuous_star.comp continuous_snd).mul continuous_fst))
  exact ((continuous_subtypeVal.comp h1).mul (continuous_subtypeVal.comp h2)).aestronglyMeasurable

private theorem norm_adelicGaussSum_one_sq_eq (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (b : selfAdjoint 𝔸ᶠ[E]) :
    (‖∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^ 2 : ℂ) =
      ∫ d in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
          (∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
            (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ) ∂μ := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  have hstep : ∀ x ∈ O,
      conj (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) *
        (∫ y in O, (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star y * y))) : ℂ) ∂μ) =
      ∫ d in O,
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
          (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ := by
    intro x hx
    have hpre : (· + x) ⁻¹' O = O := by
      ext d
      simp only [Set.mem_preimage, O, SetLike.mem_coe]
      exact ⟨fun h ↦ by simpa using sub_mem h hx, fun h ↦ add_mem h hx⟩
    have htr := (measurePreserving_add_right μ x).setIntegral_preimage_emb
      (measurableEmbedding_addRight x)
      (fun y : 𝔸ᶠ[E] ↦ (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star y * y))) : ℂ)) O
    rw [hpre] at htr
    rw [← htr, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun d ↦ weyl_phase_identity b d x)
  rw [← Complex.mul_conj', mul_comm, ← integral_conj, ← integral_mul_const,
    setIntegral_congr_fun isCompact_integralAdeles.isClosed.measurableSet hstep,
    MeasureTheory.integral_integral_swap (integrable_weyl_phase μ b)]
  simp only [O, integral_const_mul]

private theorem norm_adelicGaussSum_one_sq_le_mul (μ : Measure 𝔸ᶠ[E])
    [SigmaFinite μ] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) :
    ‖∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^ 2 ≤
      (μ (Subtype.val '' (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E)))).toReal *
        (μ (integralAdeles (𝓞 E) E)).toReal := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  set S : Set 𝔸ᶠ[E] := Subtype.val '' (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E))
  have hμO : μ O ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hmeas_O : MeasurableSet O := isCompact_integralAdeles.isClosed.measurableSet
  have hS_sub : S ⊆ O := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property
  have hS_meas : MeasurableSet S :=
    (MeasurableEmbedding.subtypeVal hmeas_O).measurableSet_image.mpr
      (isOpen_finiteAdeleConductor b).measurableSet
  have hvanish : ∀ d ∈ O,
      ‖(finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
        (∫ x in O, (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ)‖ ≤
      S.indicator (fun _ ↦ (μ O).toReal) d := by
    intro d hd
    rw [norm_mul, Circle.norm_coe, one_mul]
    by_cases hmem : d ∈ S
    · rw [Set.indicator_of_mem hmem]
      calc ‖∫ x in O, (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ‖
          ≤ ∫ x in O, ‖(finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = (μ O).toReal := by simp [Circle.norm_coe, Measure.real_def]
    · rw [Set.indicator_of_notMem hmem]
      have hnot : star (⟨d, hd⟩ : integralAdeles (𝓞 E) E) ∉ finiteAdeleConductor E b := fun hcond ↦
        hmem ⟨⟨d, hd⟩, star_mem_finiteAdeleConductor_iff.mp hcond, rfl⟩
      simpa [coe_star_integralAdeles] using
        congrArg norm (integral_addChar_mul_eq_zero_of_notMem μ hnot) |>.le
  calc ‖∫ x in O, (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^ 2
      = ‖(‖∫ x in O, (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^
          2 : ℂ)‖ := by simp
    _ ≤ ∫ d in O, ‖(finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star d * d))) : ℂ) *
          (∫ x in O, (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ)‖ ∂μ := by
        rw [norm_adelicGaussSum_one_sq_eq]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ d in O, S.indicator (fun _ ↦ (μ O).toReal) d ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrableOn_const (hs := hμO)).indicator hS_meas)
          ((ae_restrict_iff' hmeas_O).mpr (Filter.Eventually.of_forall hvanish))
    _ = (μ S).toReal * (μ O).toReal := by
        rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
          Set.inter_eq_left.mpr hS_sub, setIntegral_const, smul_eq_mul, Measure.real_def]

private theorem cardQuot_mul_norm_adelicGaussSum_one_sq_le (μ : Measure 𝔸ᶠ[E])
    [SigmaFinite μ] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) :
    ((finiteAdeleConductor E b).cardQuot : ℝ) *
        ‖∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
          (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ 2 := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  set S : Set 𝔸ᶠ[E] := Subtype.val '' (finiteAdeleConductor E b : Set (integralAdeles (𝓞 E) E))
  have hμO : μ O ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hS_sub : S ⊆ O := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property
  have hS_ne : μ S ≠ ⊤ := ((measure_mono hS_sub).trans_lt hμO.lt_top).ne
  have hidx_real : ((finiteAdeleConductor E b).cardQuot : ℝ) * (μ S).toReal = (μ O).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, hS_ne, hμO] using
      congrArg ENNReal.toReal (cardQuot_mul_measure_finiteAdeleConductor μ b)
  calc ((finiteAdeleConductor E b).cardQuot : ℝ) *
        ‖∫ x in O, (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^ 2
      ≤ ((finiteAdeleConductor E b).cardQuot : ℝ) * ((μ S).toReal * (μ O).toReal) := by
        gcongr; exact norm_adelicGaussSum_one_sq_le_mul μ b
    _ = (((finiteAdeleConductor E b).cardQuot : ℝ) * (μ S).toReal) * (μ O).toReal := by ring
    _ = (μ O).toReal ^ 2 := by rw [hidx_real, sq]

/-- **Weyl differencing bound for adelic Gauss sums**:
`[Ô : I(b)]^|ι| · ‖G(b)‖² ≤ μ(Ô)^{2|ι|}` for every self-adjoint finite adele `b`, shift `Γ`,
and translation-invariant sigma-finite measure `μ` finite on compacts. -/
theorem _root_.MeasureTheory.Measure.cardQuot_pow_mul_norm_adelicGaussSum_sq_le {ι : Type*}
    [Fintype ι] (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (b : selfAdjoint 𝔸ᶠ[E]) (Γ : 𝔸ᶠ[E]) :
    ((finiteAdeleConductor E b).cardQuot : ℝ) ^ Fintype.card ι *
        ‖adelicGaussSum E (ι := ι) μ b Γ‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) := by
  rw [μ.norm_adelicGaussSum_eq_pow, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, ← mul_pow,
    pow_mul]
  exact pow_le_pow_left₀ (by positivity) (cardQuot_mul_norm_adelicGaussSum_one_sq_le μ b) _

/-! ### Ideal-zeta bound for the integral of `‖G(b)‖` over `𝔸_f⁺` -/

private def freqSubgroup (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (I : Ideal (integralAdeles (𝓞 E) E)) : AddSubgroup (selfAdjoint 𝔸ᶠ[E]) where
  carrier := {b | I ≤ finiteAdeleConductor E b}
  add_mem' {b₁ b₂} hb₁ hb₂ v hv r := by
    rw [AddSubgroup.coe_add, add_mul, AddChar.map_add_eq_mul, hb₁ hv r, hb₂ hv r, mul_one]
  zero_mem' v _ r := by simp
  neg_mem' {b} hb v hv r := by
    rw [AddSubgroup.coe_neg, neg_mul, AddChar.map_neg_eq_inv, hb hv r, inv_one]

private def freqSubgroupHom (I : Ideal (integralAdeles (𝓞 E) E)) :
    freqSubgroup E I →+ Additive (AddChar (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) ℂ) where
  toFun b := Additive.ofMul <|
    let liftb : integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup →+ Additive Circle :=
      QuotientAddGroup.lift I.toAddSubgroup
        ({ toFun := fun v : integralAdeles (𝓞 E) E ↦
              Additive.ofMul (finiteAdeleAddChar E ((b.val : 𝔸ᶠ[E]) * (v : 𝔸ᶠ[E])))
           map_zero' := by simp
           map_add' := fun x y ↦ by
             rw [Subalgebra.coe_add, mul_add, AddChar.map_add_eq_mul, ofMul_mul] } :
          integralAdeles (𝓞 E) E →+ Additive Circle)
        (fun v hv ↦ by
          have h1 := b.property hv 1
          simpa [mul_one] using congrArg Additive.ofMul h1)
    { toFun := fun q ↦ ((Additive.toMul (α := Circle) (liftb q)) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun q₁ q₂ ↦ by
        rw [map_add, toMul_add, Circle.coe_mul] }
  map_zero' := by
    apply Additive.toMul.injective
    ext q; refine QuotientAddGroup.induction_on q fun x ↦ by simp
  map_add' b₁ b₂ := by
    apply Additive.toMul.injective
    ext q; refine QuotientAddGroup.induction_on q fun x ↦ by
      simp [add_mul, AddChar.map_add_eq_mul]

private theorem freqSubgroupHom_ker (I : Ideal (integralAdeles (𝓞 E) E)) :
    (freqSubgroupHom (E := E) I).ker =
      (selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I) := by
  ext ⟨b, hb⟩
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf,
    mem_selfAdjointFiniteAdeleDual_iff]
  constructor
  · intro h u hu
    have h1 := congrArg (fun f : Additive (AddChar (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) ℂ) ↦
      (Additive.toMul f) (QuotientAddGroup.mk ⟨u, hu⟩)) h
    exact Subtype.ext (by simpa [freqSubgroupHom] using h1)
  · intro h
    apply Additive.toMul.injective
    ext q
    refine QuotientAddGroup.induction_on q fun x ↦ by
      simp [freqSubgroupHom, h x.val x.property]

private theorem selfAdjointFiniteAdeleHaar_freqSubgroup_le
    {I : Ideal (integralAdeles (𝓞 E) E)} (hI : I.cardQuot ≠ 0) :
    selfAdjointFiniteAdeleHaar E (freqSubgroup E I : Set (selfAdjoint 𝔸ᶠ[E])) ≤
      (I.cardQuot : ℝ≥0∞) := by
  have hdual_le : selfAdjointFiniteAdeleDual E ≤ freqSubgroup E I := fun b hb v _ r ↦
    (mem_selfAdjointFiniteAdeleDual_iff.mp hb) _ (mul_mem v.property r.property)
  have hfin_quot : Finite (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) := by
    rw [Submodule.cardQuot_apply] at hI
    exact Nat.finite_of_card_ne_zero hI
  let _ : Fintype (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) := Fintype.ofFinite _
  let φ := freqSubgroupHom (E := E) I
  have hker : φ.ker = (selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I) :=
    freqSubgroupHom_ker I
  have hfin_q : Finite ((freqSubgroup E I) ⧸ φ.ker) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective φ)
  have hcard_le : ((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I)).index ≤
      I.cardQuot := by
    rw [AddSubgroup.index, ← hker]
    have hle := Nat.card_le_card_of_injective _ (QuotientAddGroup.kerLift_injective φ)
    have hcard_cod : Nat.card (Additive (AddChar (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) ℂ)) =
        I.cardQuot := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective Additive.toMul.bijective,
        AddChar.card_eq, ← Nat.card_eq_fintype_card]
      -- `I.cardQuot` is definitionally `Nat.card (Ô ⧸ I.toAddSubgroup)`.
      rfl
    exact hle.trans_eq hcard_cod
  have : ((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I)).FiniteIndex := ⟨by
    rw [AddSubgroup.index, ← hker]
    exact Nat.card_pos.ne'⟩
  have hopen_F : IsOpen (freqSubgroup E I : Set (selfAdjoint 𝔸ᶠ[E])) :=
    AddSubgroup.isOpen_mono hdual_le (isOpen_selfAdjointFiniteAdeleDual E)
  let j : freqSubgroup E I →+ selfAdjoint 𝔸ᶠ[E] := (freqSubgroup E I).subtype
  have h_emb : MeasurableEmbedding j := .subtypeVal hopen_F.measurableSet
  have : ((selfAdjointFiniteAdeleHaar E).comap j).IsAddLeftInvariant := .comap _ h_emb
  have hidx := ((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I)).index_mul_measure
    (h_emb.measurable (isOpen_selfAdjointFiniteAdeleDual E).measurableSet)
    ((selfAdjointFiniteAdeleHaar E).comap j)
  have himg : j '' (((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I) :
        AddSubgroup (freqSubgroup E I)) : Set (freqSubgroup E I)) =
      (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, AddSubgroup.mem_addSubgroupOf, j,
      AddSubgroup.coe_subtype]
    exact ⟨fun ⟨⟨_, _⟩, hx, hEq⟩ ↦ hEq ▸ hx, fun hx ↦ ⟨⟨x, hdual_le hx⟩, hx, rfl⟩⟩
  rw [h_emb.comap_apply, h_emb.comap_apply, himg, Set.image_univ, AddSubgroup.coe_subtype,
    Subtype.range_coe, selfAdjointFiniteAdeleHaar_selfAdjointFiniteAdeleDual, mul_one] at hidx
  rw [← hidx]
  exact_mod_cast hcard_le

private theorem cardQuot_pow_mul_enorm_adelicGaussSum_le {ι : Type*} [Fintype ι]
    (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) (Γ : 𝔸ᶠ[E]) {k : ℕ} (hk : 2 * (k + 1) ≤ Fintype.card ι) :
    ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) ^ (k + 1) *
        ‖adelicGaussSum E (ι := ι) μ b Γ‖ₑ ≤
      μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  set q : ℕ := (finiteAdeleConductor E b).cardQuot
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (cardQuot_finiteAdeleConductor_ne_zero b)
  have hμO : μ (integralAdeles (𝓞 E) E) ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hpow_le : (q : ℝ) ^ (2 * (k + 1)) * ‖adelicGaussSum E (ι := ι) μ b Γ‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) :=
    calc (q : ℝ) ^ (2 * (k + 1)) * ‖adelicGaussSum E (ι := ι) μ b Γ‖ ^ 2
        ≤ (q : ℝ) ^ Fintype.card ι * ‖adelicGaussSum E (ι := ι) μ b Γ‖ ^ 2 := by gcongr
      _ ≤ (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) :=
          μ.cardQuot_pow_mul_norm_adelicGaussSum_sq_le (ι := ι) b Γ
  have hlin : (q : ℝ) ^ (k + 1) * ‖adelicGaussSum E (ι := ι) μ b Γ‖ ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ Fintype.card ι := by
    have hnonneg2 : 0 ≤ (μ (integralAdeles (𝓞 E) E)).toReal ^ Fintype.card ι := by positivity
    nlinarith [hnonneg2, show ((q : ℝ) ^ (k + 1) * ‖adelicGaussSum E (ι := ι) μ b Γ‖) ^ 2 =
          (q : ℝ) ^ (2 * (k + 1)) * ‖adelicGaussSum E (ι := ι) μ b Γ‖ ^ 2 by ring,
      show ((μ (integralAdeles (𝓞 E) E)).toReal ^ Fintype.card ι) ^ 2 =
          (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) by ring]
  rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hμO), ENNReal.toReal_pow, ← ofReal_norm,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlin

/-- **Ideal-zeta bound for adelic Gauss sums**: whenever `2 * (k + 1) ≤ Fintype.card ι`,
`∫⁻ b : selfAdjoint 𝔸ᶠ[E], ‖G(b)‖ₑ ∂(selfAdjointFiniteAdeleHaar E) ≤ ζ_Ô(k) · μ(Ô)^|ι|`. -/
theorem _root_.MeasureTheory.Measure.lintegral_enorm_adelicGaussSum_le_submoduleZeta {ι : Type*}
    [Fintype ι] (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (Γ : 𝔸ᶠ[E]) {k : ℕ} (hk : 2 * (k + 1) ≤ Fintype.card ι) :
    ∫⁻ b : selfAdjoint 𝔸ᶠ[E], ‖adelicGaussSum E (ι := ι) μ b Γ‖ₑ ∂(selfAdjointFiniteAdeleHaar E) ≤
      Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k *
        μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  by_cases hzeta : Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k = ⊤
  · by_cases hμ0 : μ (integralAdeles (𝓞 E) E) = 0
    · have hzero : ∀ b : selfAdjoint 𝔸ᶠ[E], adelicGaussSum E (ι := ι) μ b Γ = 0 := by
        intro b
        have h := μ.norm_adelicGaussSum_eq_pow (ι := ι) b Γ
        have h1 : (∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
            (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ) = 0 := by
          rw [Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
        rw [h1, norm_zero, zero_pow (by omega : Fintype.card ι ≠ 0)] at h
        exact norm_eq_zero.mp h
      simp [hzero]
    · rw [hzeta, ENNReal.top_mul (pow_ne_zero _ hμ0)]
      exact le_top
  · have : Countable {M : Submodule (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) //
        M.cardQuot ≠ 0} := Module.countable_of_submoduleZeta_ne_top hzeta
    rw [← setLIntegral_univ]
    refine Module.setLIntegral_le_submoduleZeta_mul
      (S := fun I ↦ (freqSubgroup E I : Set (selfAdjoint 𝔸ᶠ[E])))
      (Filter.Eventually.of_forall fun b _ ↦ ?_)
    refine ⟨finiteAdeleConductor E b, cardQuot_finiteAdeleConductor_ne_zero b,
      show finiteAdeleConductor E b ≤ finiteAdeleConductor E b from le_rfl, ?_⟩
    calc ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) ^ k * ‖adelicGaussSum E (ι := ι) μ b Γ‖ₑ *
            selfAdjointFiniteAdeleHaar E (freqSubgroup E (finiteAdeleConductor E b) :
              Set (selfAdjoint 𝔸ᶠ[E]))
        ≤ ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) ^ k * ‖adelicGaussSum E (ι := ι) μ b Γ‖ₑ *
            ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) := by
          gcongr
          exact selfAdjointFiniteAdeleHaar_freqSubgroup_le (cardQuot_finiteAdeleConductor_ne_zero b)
      _ = ((finiteAdeleConductor E b).cardQuot : ℝ≥0∞) ^ (k + 1) *
            ‖adelicGaussSum E (ι := ι) μ b Γ‖ₑ := by rw [pow_succ]; ring
      _ ≤ μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι :=
          cardQuot_pow_mul_enorm_adelicGaussSum_le μ b Γ hk

end TauCeti
