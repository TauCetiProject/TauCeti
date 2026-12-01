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
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.SubmoduleZeta
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator

/-!
# Adelic Gauss sums over integral finite adeles and ideal-zeta bounds

For any number field `K` and finite adele `b ∈ 𝔸_f`, the conductor ideal
`I(b) = {v ∈ Ô : ∀ r ∈ Ô, ψ_f(b v r) = 1}` is an open finite-index ideal of `Ô`
(`TauCeti.finiteAdeleConductor`). For a CM field `E`, a self-adjoint finite adele `b ∈ 𝔸_f⁺`, a
shift `Γ ∈ 𝔸_f`, a finite index type `ι`, and an additive Haar measure `μ` on `𝔸_f`, this file
studies the adelic Gauss sum
```text
G(b) = ∫_{w ∈ Ô^ι} ψ_f(b (w*w − Γ) / 2) dμ^ι(w)
```
By Weyl differencing in one variable (using star-invariance of `ψ_f` to cancel the factor `1/2`
in the cross term) and product factorization over `ι`, the square of the Gauss sum satisfies
`[Ô : I(b)]^|ι| · ‖G(b)‖² ≤ μ(Ô)^{2|ι|}`. Grouping frequencies `b ∈ 𝔸_f⁺` by their conductor ideal
`I` — for which the set `{b ∈ 𝔸_f⁺ : I ⊆ I(b)}` has `selfAdjointFiniteAdeleHaar`-measure at most
`[Ô : I]` by Pontryagin duality on `Ô / I` — and applying `Module.setLIntegral_le_submoduleZeta_mul`
yields the ideal-zeta bound `∫⁻ b, ‖G(b)‖ₑ db ≤ ζ_Ô(k) · μ(Ô)^|ι|` whenever `2 (k + 1) ≤ |ι|`.

## Main definitions and results

* `TauCeti.finiteAdeleConductor`: for any number field `K` and `b : 𝔸ᶠ[K]`, the largest ideal
  `I(b)` of `Ô` on which `v ↦ ψ_f(b v)` is trivial, with `mem_finiteAdeleConductor_iff`,
  `isOpen_finiteAdeleConductor`, `cardQuot_finiteAdeleConductor_ne_zero`, and (for a CM field and
  self-adjoint `b`) `finiteAdeleConductor_eq_top_iff` and `star_mem_finiteAdeleConductor_iff`.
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
translation-invariant sigma-finite measures `μ` finite on compacts, conductor ideals for arbitrary
number fields and arbitrary finite adeles `b`, and without requiring `ζ_Ô(k) ≤ 2`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate ENNReal

namespace TauCeti

/-! ### Conductor ideal of a finite adele -/

section Conductor

variable (K : Type*) [Field K] [NumberField K]

/-- The largest ideal of `Ô = integralAdeles (𝓞 K) K` on which `v ↦ ψ_f(b v)` is trivial:
`v ∈ finiteAdeleConductor K b ↔ ∀ r ∈ Ô, ψ_f(b (v r)) = 1`. -/
def finiteAdeleConductor (b : 𝔸ᶠ[K]) : Ideal (integralAdeles (𝓞 K) K) :=
  ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
    (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])).comap
    ((LinearMap.mulLeft (integralAdeles (𝓞 K) K) b).comp
      (Algebra.linearMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]))

variable {K}

/-- Membership in `finiteAdeleConductor K b`. -/
theorem mem_finiteAdeleConductor_iff {b : 𝔸ᶠ[K]} {v : integralAdeles (𝓞 K) K} :
    v ∈ finiteAdeleConductor K b ↔
      ∀ r : integralAdeles (𝓞 K) K,
        finiteAdeleAddChar K (b * ((v : 𝔸ᶠ[K]) * (r : 𝔸ᶠ[K]))) = 1 := by
  simp only [finiteAdeleConductor, Submodule.mem_comap, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Algebra.linearMap_apply, Submodule.mem_characterAnnihilator,
    Submodule.mem_one, LinearMap.mul_apply']
  constructor
  · intro h r
    simpa [mul_assoc, mul_left_comm, mul_comm] using h (r : 𝔸ᶠ[K]) ⟨r, rfl⟩
  · rintro h _ ⟨r, rfl⟩
    simpa [mul_assoc, mul_left_comm, mul_comm] using h r

/-- The conductor ideal `finiteAdeleConductor K b` is open in `Ô`. -/
theorem isOpen_finiteAdeleConductor (b : 𝔸ᶠ[K]) :
    IsOpen (finiteAdeleConductor K b : Set (integralAdeles (𝓞 K) K)) := by
  have h1 : ((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup : Set 𝔸ᶠ[K]) =
      (integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K]) := by
    ext x
    simp [Submodule.mem_one]
  have hA : IsOpen (((1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).characterAnnihilator
      (finiteAdeleAddChar K) (LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K]) : Set 𝔸ᶠ[K])) := by
    rw [Submodule.coe_characterAnnihilator]
    have hA' := AddSubgroup.isOpen_characterAnnihilator
      (U := (1 : Submodule (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]).toAddSubgroup)
      (ψ := finiteAdeleAddChar K) (L := LinearMap.mul 𝔸ᶠ[K] 𝔸ᶠ[K])
      (h1.symm ▸ isCompact_integralAdeles)
      ((continuous_finiteAdeleAddChar.comp continuous_mul).congr fun _ ↦ by simp)
    rwa [AddSubgroup.coe_characterAnnihilator] at hA'
  exact hA.preimage (continuous_const.mul continuous_subtypeVal)

/-- The conductor ideal `finiteAdeleConductor K b` has finite (nonzero) index in `Ô`. -/
theorem cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[K]) :
    (finiteAdeleConductor K b).cardQuot ≠ 0 := by
  have : CompactSpace (integralAdeles (𝓞 K) K) :=
    isCompact_iff_compactSpace.mp isCompact_integralAdeles
  have : Finite (integralAdeles (𝓞 K) K ⧸ finiteAdeleConductor K b) :=
    AddSubgroup.quotient_finite_of_isOpen (finiteAdeleConductor K b).toAddSubgroup
      (isOpen_finiteAdeleConductor b)
  rw [Submodule.cardQuot_apply]
  exact Nat.card_pos.ne'

end Conductor

/-! ### Adelic Gauss sums and Weyl differencing -/

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

variable {E} in
/-- The conductor ideal `finiteAdeleConductor E (b : 𝔸ᶠ[E])` equals `⊤` if and only if `b` lies in
the dual lattice `selfAdjointFiniteAdeleDual E`. -/
theorem finiteAdeleConductor_eq_top_iff {b : selfAdjoint 𝔸ᶠ[E]} :
    finiteAdeleConductor E (b : 𝔸ᶠ[E]) = ⊤ ↔ b ∈ selfAdjointFiniteAdeleDual E := by
  rw [Submodule.eq_top_iff', mem_selfAdjointFiniteAdeleDual_iff]
  constructor
  · intro h u hu
    simpa [mul_one] using (mem_finiteAdeleConductor_iff.mp (h ⟨u, hu⟩)) 1
  · intro h v
    exact mem_finiteAdeleConductor_iff.mpr fun r ↦ h _ (mul_mem v.property r.property)

variable {E} in
/-- Since `b` is self-adjoint and `ψ_f` is star-invariant, `finiteAdeleConductor E (b : 𝔸ᶠ[E])` is
stable under `star`. -/
@[simp]
theorem star_mem_finiteAdeleConductor_iff {b : selfAdjoint 𝔸ᶠ[E]} {v : integralAdeles (𝓞 E) E} :
    star v ∈ finiteAdeleConductor E (b : 𝔸ᶠ[E]) ↔ v ∈ finiteAdeleConductor E (b : 𝔸ᶠ[E]) := by
  simp only [mem_finiteAdeleConductor_iff]
  constructor <;> intro h r <;>
  · have hr := h (star r)
    rw [← finiteAdeleAddChar_star] at hr
    simpa [coe_star_integralAdeles, star_mul, b.property.star_eq, mul_assoc, mul_left_comm,
      mul_comm] using hr

/-- The adelic Gauss sum over `Ô^ι` at frequency `b ∈ 𝔸_f⁺` and shift `Γ ∈ 𝔸_f`, with respect to
a measure `μ` on `𝔸_f`:
`G(b) = ∫_{w ∈ Ô^ι} ψ_f((2 : E)⁻¹ • (b * (w*w − Γ))) dμ^ι(w)`. -/
def adelicGaussSum (ι : Type*) [Fintype ι] (μ : Measure 𝔸ᶠ[E]) (b : selfAdjoint 𝔸ᶠ[E])
    (Γ : 𝔸ᶠ[E]) : ℂ :=
  ∫ w in Set.univ.pi (fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])),
    (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)
    ∂Measure.pi (fun _ ↦ μ)

/-- Unfolding lemma for `adelicGaussSum`. -/
theorem adelicGaussSum_def (ι : Type*) [Fintype ι] (μ : Measure 𝔸ᶠ[E]) (b : selfAdjoint 𝔸ᶠ[E])
    (Γ : 𝔸ᶠ[E]) :
    adelicGaussSum E ι μ b Γ =
      ∫ w in Set.univ.pi (fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)
        ∂Measure.pi (fun _ ↦ μ) := by
  rw [adelicGaussSum]

variable {E}

private def adelicGaussPhase (b : selfAdjoint 𝔸ᶠ[E]) (x : 𝔸ᶠ[E]) : ℂ :=
  (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ)

private def adelicGaussSumOne (μ : Measure 𝔸ᶠ[E]) (b : selfAdjoint 𝔸ᶠ[E]) : ℂ :=
  ∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]), adelicGaussPhase b x ∂μ

/-- Product factorization of the norm of `adelicGaussSum`: the shift `Γ` contributes a phase of
norm `1`, and the integral over `Ô^ι` splits into `|ι|` copies of the 1D integral over `Ô`. -/
theorem _root_.MeasureTheory.Measure.norm_adelicGaussSum_eq_pow {ι : Type*} [Fintype ι]
    (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] (b : selfAdjoint 𝔸ᶠ[E]) (Γ : 𝔸ᶠ[E]) :
    ‖adelicGaussSum E ι μ b Γ‖ =
      ‖∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ‖ ^
        Fintype.card ι := by
  rw [adelicGaussSum_def]
  have hsplit : (fun w : ι → 𝔸ᶠ[E] ↦
      (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star w ⬝ᵥ w - Γ))) : ℂ)) =
      fun w : ι → 𝔸ᶠ[E] ↦
        (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (-Γ))) : ℂ) *
          ∏ i : ι, adelicGaussPhase b (w i) := by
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
    (f := fun (_ : ι) (x : 𝔸ᶠ[E]) ↦ adelicGaussPhase b x)]
  simp [adelicGaussPhase]

private theorem weyl_phase_identity (b : selfAdjoint 𝔸ᶠ[E]) (d x : 𝔸ᶠ[E]) :
    conj (adelicGaussPhase b x) * adelicGaussPhase b (d + x) =
      adelicGaussPhase b d *
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) := by
  simp only [adelicGaussPhase]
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

private theorem integrable_weyl_phase (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ]
    [IsFiniteMeasureOnCompacts μ] (b : selfAdjoint 𝔸ᶠ[E]) :
    Integrable (Function.uncurry fun x d : 𝔸ᶠ[E] ↦
      adelicGaussPhase b d *
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ))
      ((μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).prod
        (μ.restrict (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]))) := by
  rw [Measure.prod_restrict]
  have h1 : Continuous (fun p : 𝔸ᶠ[E] × 𝔸ᶠ[E] ↦ adelicGaussPhase b p.2) :=
    continuous_subtypeVal.comp <| continuous_finiteAdeleAddChar.comp
      ((continuous_const.mul
        ((continuous_star.comp continuous_snd).mul continuous_snd)).const_smul (2 : E)⁻¹)
  have h2 : Continuous (fun p : 𝔸ᶠ[E] × 𝔸ᶠ[E] ↦
      (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star p.2 * p.1)) : ℂ)) :=
    continuous_subtypeVal.comp <| continuous_finiteAdeleAddChar.comp
      (continuous_const.mul ((continuous_star.comp continuous_snd).mul continuous_fst))
  exact (h1.mul h2).continuousOn.integrableOn_compact
    (isCompact_integralAdeles.prod isCompact_integralAdeles)

private theorem norm_adelicGaussSumOne_sq_eq (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (b : selfAdjoint 𝔸ᶠ[E]) :
    (‖adelicGaussSumOne μ b‖ ^ 2 : ℂ) =
      ∫ d in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        adelicGaussPhase b d *
          (∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
            (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ) ∂μ := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  have hstep : ∀ x ∈ O, conj (adelicGaussPhase b x) * adelicGaussSumOne μ b =
      ∫ d in O, adelicGaussPhase b d *
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ := by
    intro x hx
    have htr := setIntegral_add_left_eq_self_of_mem (μ := μ) (H := integralAdeles (𝓞 E) E)
      (adelicGaussPhase b) hx
    rw [adelicGaussSumOne, ← htr, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun d ↦ by
      dsimp only
      rw [add_comm x d]
      exact weyl_phase_identity b d x)
  rw [← Complex.mul_conj', mul_comm]
  conv_lhs => arg 1; rw [adelicGaussSumOne]
  rw [← integral_conj, ← integral_mul_const,
    setIntegral_congr_fun isCompact_integralAdeles.isClosed.measurableSet hstep,
    MeasureTheory.integral_integral_swap (integrable_weyl_phase μ b)]
  simp only [O, integral_const_mul]

private theorem setIntegral_addChar_mul_eq_indicator (μ : Measure 𝔸ᶠ[E])
    [μ.IsAddLeftInvariant] (b : selfAdjoint 𝔸ᶠ[E]) {d : 𝔸ᶠ[E]}
    (hd : d ∈ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :
    ∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ =
      (Subtype.val '' (finiteAdeleConductor E (b : 𝔸ᶠ[E]) : Set (integralAdeles (𝓞 E) E))).indicator
        (fun _ ↦ ((μ (integralAdeles (𝓞 E) E)).toReal : ℂ)) d := by
  let U : AddSubgroup 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E).toSubring.toAddSubgroup
  have hU : (U : Set 𝔸ᶠ[E]) = (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := rfl
  have hF := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup (finiteAdeleAddChar E) μ
    (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E]) (U := U) (isOpen_integralAdeles (𝓞 E) E).measurableSet (1 : ℂ))
    (-((b : 𝔸ᶠ[E]) * star d))
  have hlhs : VectorFourier.fourierIntegral (finiteAdeleAddChar E) μ (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E])
      ((U : Set 𝔸ᶠ[E]).indicator fun _ ↦ (1 : ℂ)) (-((b : 𝔸ᶠ[E]) * star d)) =
      ∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
        (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ := by
    rw [VectorFourier.fourierIntegral, ← hU,
      ← integral_indicator (hU ▸ (isOpen_integralAdeles (𝓞 E) E).measurableSet)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (U : Set 𝔸ᶠ[E])
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, mul_one, LinearMap.mul_apply', mul_neg,
        neg_neg, Circle.smul_def]
      congr 2; ring
    · simp [Set.indicator_of_notMem hx]
  have hmem : -((b : 𝔸ᶠ[E]) * star d) ∈
      (U.characterAnnihilator (finiteAdeleAddChar E) (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E]) : Set 𝔸ᶠ[E]) ↔
      d ∈ Subtype.val '' (finiteAdeleConductor E (b : 𝔸ᶠ[E]) : Set (integralAdeles (𝓞 E) E)) := by
    rw [SetLike.mem_coe, neg_mem_iff, AddSubgroup.mem_characterAnnihilator]
    constructor
    · intro h
      refine ⟨⟨d, hd⟩, star_mem_finiteAdeleConductor_iff.mp
        (mem_finiteAdeleConductor_iff.mpr fun r ↦ ?_), rfl⟩
      simpa [coe_star_integralAdeles, mul_assoc, mul_left_comm, mul_comm] using h r.val r.property
    · rintro ⟨v, hv, rfl⟩ r hr
      have hv' := mem_finiteAdeleConductor_iff.mp (star_mem_finiteAdeleConductor_iff.mpr hv) ⟨r, hr⟩
      simpa [coe_star_integralAdeles, mul_assoc, mul_left_comm, mul_comm] using hv'
  rw [← hlhs, hF]
  by_cases h : d ∈ Subtype.val ''
      (finiteAdeleConductor E (b : 𝔸ᶠ[E]) : Set (integralAdeles (𝓞 E) E))
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), Measure.real_def, hU]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

private theorem norm_adelicGaussSumOne_sq_le_mul (μ : Measure 𝔸ᶠ[E])
    [SigmaFinite μ] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) :
    ‖adelicGaussSumOne μ b‖ ^ 2 ≤
      (μ (Subtype.val '' (finiteAdeleConductor E (b : 𝔸ᶠ[E]) :
        Set (integralAdeles (𝓞 E) E)))).toReal *
        (μ (integralAdeles (𝓞 E) E)).toReal := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  set S : Set 𝔸ᶠ[E] :=
    Subtype.val '' (finiteAdeleConductor E (b : 𝔸ᶠ[E]) : Set (integralAdeles (𝓞 E) E))
  have hμO : μ O ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hmeas_O : MeasurableSet O := isCompact_integralAdeles.isClosed.measurableSet
  have hS_sub : S ⊆ O := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property
  have hS_meas : MeasurableSet S :=
    (MeasurableEmbedding.subtypeVal hmeas_O).measurableSet_image.mpr
      (isOpen_finiteAdeleConductor (b : 𝔸ᶠ[E])).measurableSet
  have hbound : ∀ d ∈ O,
      ‖adelicGaussPhase b d *
        (∫ x in O, (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ)‖ ≤
      S.indicator (fun _ ↦ (μ O).toReal) d := by
    intro d hd
    rw [norm_mul, adelicGaussPhase, Circle.norm_coe, one_mul,
      setIntegral_addChar_mul_eq_indicator μ b hd]
    by_cases hmem : d ∈ S
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero]
  calc ‖adelicGaussSumOne μ b‖ ^ 2
      = ‖(‖adelicGaussSumOne μ b‖ ^ 2 : ℂ)‖ := by simp
    _ ≤ ∫ d in O, ‖adelicGaussPhase b d *
          (∫ x in O, (finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (star d * x)) : ℂ) ∂μ)‖ ∂μ := by
        rw [norm_adelicGaussSumOne_sq_eq]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ d in O, S.indicator (fun _ ↦ (μ O).toReal) d ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrableOn_const (hs := hμO)).indicator hS_meas)
          ((ae_restrict_iff' hmeas_O).mpr (Filter.Eventually.of_forall hbound))
    _ = (μ S).toReal * (μ O).toReal := by
        rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
          Set.inter_eq_left.mpr hS_sub, setIntegral_const, smul_eq_mul, Measure.real_def]

private theorem cardQuot_mul_norm_adelicGaussSumOne_sq_le (μ : Measure 𝔸ᶠ[E])
    [SigmaFinite μ] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (b : selfAdjoint 𝔸ᶠ[E]) :
    ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) * ‖adelicGaussSumOne μ b‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ 2 := by
  set O : Set 𝔸ᶠ[E] := (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])
  set S : Set 𝔸ᶠ[E] :=
    Subtype.val '' (finiteAdeleConductor E (b : 𝔸ᶠ[E]) : Set (integralAdeles (𝓞 E) E))
  have hμO : μ O ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hS_ne : μ S ≠ ⊤ :=
    ((measure_mono (fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property : S ⊆ O)).trans_lt hμO.lt_top).ne
  have hidx_real : ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) * (μ S).toReal =
      (μ O).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, hS_ne, hμO] using
      congrArg ENNReal.toReal (cardQuot_mul_measure_image_ideal μ
        (isOpen_finiteAdeleConductor (b : 𝔸ᶠ[E]))
        (cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[E])))
  calc ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) * ‖adelicGaussSumOne μ b‖ ^ 2
      ≤ ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) * ((μ S).toReal * (μ O).toReal) := by
        gcongr; exact norm_adelicGaussSumOne_sq_le_mul μ b
    _ = (((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) * (μ S).toReal) * (μ O).toReal := by
        ring
    _ = (μ O).toReal ^ 2 := by rw [hidx_real, sq]

/-- **Weyl differencing bound for adelic Gauss sums**:
`[Ô : I(b)]^|ι| · ‖G(b)‖² ≤ μ(Ô)^{2|ι|}` for every self-adjoint finite adele `b`, shift `Γ`,
and translation-invariant sigma-finite measure `μ` finite on compacts. -/
theorem _root_.MeasureTheory.Measure.cardQuot_pow_mul_norm_adelicGaussSum_sq_le {ι : Type*}
    [Fintype ι] (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (b : selfAdjoint 𝔸ᶠ[E]) (Γ : 𝔸ᶠ[E]) :
    ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ) ^ Fintype.card ι *
        ‖adelicGaussSum E ι μ b Γ‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) := by
  rw [μ.norm_adelicGaussSum_eq_pow, ← pow_mul, mul_comm (Fintype.card ι) 2, pow_mul, ← mul_pow,
    pow_mul]
  exact pow_le_pow_left₀ (by positivity) (cardQuot_mul_norm_adelicGaussSumOne_sq_le μ b) _

/-! ### Ideal-zeta bound for the integral of `‖G(b)‖` over `𝔸_f⁺` -/

private def freqSubgroup (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (I : Ideal (integralAdeles (𝓞 E) E)) : AddSubgroup (selfAdjoint 𝔸ᶠ[E]) :=
  ((I.toAddSubgroup.map
    (integralAdeles (𝓞 E) E).toSubring.toAddSubgroup.subtype).characterAnnihilator
    (finiteAdeleAddChar E) (LinearMap.mul 𝔸ᶠ[E] 𝔸ᶠ[E])).comap (selfAdjoint 𝔸ᶠ[E]).subtype

private theorem mem_freqSubgroup_iff {I : Ideal (integralAdeles (𝓞 E) E)}
    {b : selfAdjoint 𝔸ᶠ[E]} :
    b ∈ freqSubgroup E I ↔ I ≤ finiteAdeleConductor E (b : 𝔸ᶠ[E]) := by
  simp only [freqSubgroup, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
    AddSubgroup.mem_characterAnnihilator, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
    LinearMap.mul_apply', IsConcreteLE.le_iff, mem_finiteAdeleConductor_iff]
  constructor
  · intro h v hv r
    have hvr := h ((v * r : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) ⟨v * r, I.mul_mem_right r hv, rfl⟩
    simpa [mul_comm] using hvr
  · rintro h _ ⟨v, hv, rfl⟩
    simpa [mul_comm, mul_one] using h hv 1

private def freqChar (b : selfAdjoint 𝔸ᶠ[E]) : AddChar (integralAdeles (𝓞 E) E) ℂ :=
  Circle.coeHom.compAddChar
    (((finiteAdeleAddChar E).mulShift (b : 𝔸ᶠ[E])).compAddMonoidHom
      (integralAdeles (𝓞 E) E).toSubring.toAddSubgroup.subtype)

private theorem freqChar_zero : freqChar (0 : selfAdjoint 𝔸ᶠ[E]) = 0 := by
  ext v; simp [freqChar]

private theorem freqChar_add (b₁ b₂ : selfAdjoint 𝔸ᶠ[E]) :
    freqChar (b₁ + b₂) = freqChar b₁ + freqChar b₂ := by
  ext v
  simp [freqChar, add_mul, AddChar.map_add_eq_mul]

private theorem freqChar_apply_eq_one {I : Ideal (integralAdeles (𝓞 E) E)}
    (b : freqSubgroup E I) {v : integralAdeles (𝓞 E) E} (hv : v ∈ I.toAddSubgroup) :
    freqChar b.val v = 1 := by
  have h1 := (mem_finiteAdeleConductor_iff.mp ((mem_freqSubgroup_iff.mp b.property) hv)) 1
  change ((finiteAdeleAddChar E ((b.val : 𝔸ᶠ[E]) * (v : 𝔸ᶠ[E]))) : ℂ) = 1
  simpa [mul_one] using congrArg ((↑) : Circle → ℂ) h1

private def freqSubgroupHom (I : Ideal (integralAdeles (𝓞 E) E)) :
    freqSubgroup E I →+ AddChar (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) ℂ where
  toFun b := (freqChar b.val).quotientLift I.toAddSubgroup fun _ hv ↦ freqChar_apply_eq_one b hv
  map_zero' := by
    have h := AddChar.quotientLift_zero (M := ℂ) I.toAddSubgroup
    convert h using 2
    exact freqChar_zero
  map_add' b₁ b₂ := by
    rw [← AddChar.quotientLift_add]
    congr 1
    exact freqChar_add b₁.val b₂.val

private theorem freqSubgroupHom_ker (I : Ideal (integralAdeles (𝓞 E) E)) :
    (freqSubgroupHom (E := E) I).ker =
      (selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I) := by
  ext ⟨b, hb⟩
  simp only [AddMonoidHom.mem_ker, freqSubgroupHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [AddChar.quotientLift_eq_zero_iff, AddChar.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    mem_selfAdjointFiniteAdeleDual_iff]
  constructor
  · intro h u hu
    exact Subtype.ext (h ⟨u, hu⟩)
  · intro h v
    change ((finiteAdeleAddChar E ((b : 𝔸ᶠ[E]) * (v : 𝔸ᶠ[E]))) : ℂ) = 1
    exact congrArg ((↑) : Circle → ℂ) (h v.val v.property)

private theorem selfAdjointFiniteAdeleHaar_freqSubgroup_le
    {I : Ideal (integralAdeles (𝓞 E) E)} (hI : I.cardQuot ≠ 0) :
    selfAdjointFiniteAdeleHaar E (freqSubgroup E I : Set (selfAdjoint 𝔸ᶠ[E])) ≤
      (I.cardQuot : ℝ≥0∞) := by
  have hdual_le : selfAdjointFiniteAdeleDual E ≤ freqSubgroup E I := fun b hb ↦
    mem_freqSubgroup_iff.mpr ((finiteAdeleConductor_eq_top_iff.mpr hb).symm ▸ le_top)
  -- `Submodule.cardQuot` is defined as `I.toAddSubgroup.index`.
  have hindex : I.toAddSubgroup.index = I.cardQuot := by
    unfold Submodule.cardQuot
    rfl
  have hfin_quot : Finite (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [← AddSubgroup.index, hindex]; exact hI)
  let _ : Fintype (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) := Fintype.ofFinite _
  let φ := freqSubgroupHom (E := E) I
  have hker : φ.ker = (selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I) :=
    freqSubgroupHom_ker I
  have : φ.ker.FiniteIndex := AddSubgroup.finiteIndex_ker φ
  have hcard_le : ((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I)).index ≤
      I.cardQuot := by
    rw [← hker, AddSubgroup.index_ker]
    have hle := Nat.card_le_card_of_injective _ (AddSubgroup.subtype_injective φ.range)
    have hcard_cod : Nat.card (AddChar (integralAdeles (𝓞 E) E ⧸ I.toAddSubgroup) ℂ) =
        I.cardQuot := by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card,
        ← AddSubgroup.index, hindex]
    exact hle.trans_eq hcard_cod
  have : ((selfAdjointFiniteAdeleDual E).addSubgroupOf (freqSubgroup E I)).FiniteIndex :=
    hker ▸ ‹φ.ker.FiniteIndex›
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
    ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ≥0∞) ^ (k + 1) *
        ‖adelicGaussSum E ι μ b Γ‖ₑ ≤
      μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  set q : ℕ := (finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[E]))
  have hμO : μ (integralAdeles (𝓞 E) E) ≠ ⊤ := isCompact_integralAdeles.measure_lt_top.ne
  have hpow_le : (q : ℝ) ^ (2 * (k + 1)) * ‖adelicGaussSum E ι μ b Γ‖ ^ 2 ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) :=
    calc (q : ℝ) ^ (2 * (k + 1)) * ‖adelicGaussSum E ι μ b Γ‖ ^ 2
        ≤ (q : ℝ) ^ Fintype.card ι * ‖adelicGaussSum E ι μ b Γ‖ ^ 2 := by gcongr
      _ ≤ (μ (integralAdeles (𝓞 E) E)).toReal ^ (2 * Fintype.card ι) :=
          μ.cardQuot_pow_mul_norm_adelicGaussSum_sq_le (ι := ι) b Γ
  have hlin : (q : ℝ) ^ (k + 1) * ‖adelicGaussSum E ι μ b Γ‖ ≤
      (μ (integralAdeles (𝓞 E) E)).toReal ^ Fintype.card ι := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero (α := ℕ)),
      mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) 2, mul_comm (Fintype.card ι) 2]
    exact hpow_le
  rw [← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hμO), ENNReal.toReal_pow, ← ofReal_norm,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlin

/-- **Ideal-zeta bound for adelic Gauss sums**: whenever `2 * (k + 1) ≤ Fintype.card ι`,
`∫⁻ b : selfAdjoint 𝔸ᶠ[E], ‖G(b)‖ₑ ∂(selfAdjointFiniteAdeleHaar E) ≤ ζ_Ô(k) · μ(Ô)^|ι|`. -/
theorem _root_.MeasureTheory.Measure.lintegral_enorm_adelicGaussSum_le_submoduleZeta {ι : Type*}
    [Fintype ι] (μ : Measure 𝔸ᶠ[E]) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (Γ : 𝔸ᶠ[E]) {k : ℕ} (hk : 2 * (k + 1) ≤ Fintype.card ι) :
    ∫⁻ b : selfAdjoint 𝔸ᶠ[E], ‖adelicGaussSum E ι μ b Γ‖ₑ ∂(selfAdjointFiniteAdeleHaar E) ≤
      Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k *
        μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  by_cases hzeta : Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k = ⊤
  · by_cases hμ0 : μ (integralAdeles (𝓞 E) E) = 0
    · have hzero : ∀ b : selfAdjoint 𝔸ᶠ[E], adelicGaussSum E ι μ b Γ = 0 := by
        intro b
        have h := μ.norm_adelicGaussSum_eq_pow (ι := ι) b Γ
        have h1 : adelicGaussSumOne μ b = 0 := by
          rw [adelicGaussSumOne, Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
        rw [show (∫ x in (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]),
            (finiteAdeleAddChar E ((2 : E)⁻¹ • ((b : 𝔸ᶠ[E]) * (star x * x))) : ℂ) ∂μ) = 0 from h1,
          norm_zero, zero_pow (by omega : Fintype.card ι ≠ 0)] at h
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
    refine ⟨finiteAdeleConductor E (b : 𝔸ᶠ[E]),
      cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[E]), mem_freqSubgroup_iff.mpr le_rfl, ?_⟩
    calc ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ≥0∞) ^ k * ‖adelicGaussSum E ι μ b Γ‖ₑ *
            selfAdjointFiniteAdeleHaar E (freqSubgroup E (finiteAdeleConductor E (b : 𝔸ᶠ[E])) :
              Set (selfAdjoint 𝔸ᶠ[E]))
        ≤ ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ≥0∞) ^ k * ‖adelicGaussSum E ι μ b Γ‖ₑ *
            ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ≥0∞) := by
          gcongr
          exact selfAdjointFiniteAdeleHaar_freqSubgroup_le
            (cardQuot_finiteAdeleConductor_ne_zero (b : 𝔸ᶠ[E]))
      _ = ((finiteAdeleConductor E (b : 𝔸ᶠ[E])).cardQuot : ℝ≥0∞) ^ (k + 1) *
            ‖adelicGaussSum E ι μ b Γ‖ₑ := by rw [pow_succ]; ring
      _ ≤ μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι :=
          cardQuot_pow_mul_enorm_adelicGaussSum_le μ b Γ hk

end TauCeti
