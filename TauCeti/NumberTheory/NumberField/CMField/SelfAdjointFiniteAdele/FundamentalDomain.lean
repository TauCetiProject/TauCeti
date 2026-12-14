/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.Basic
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.Embedding
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalDomain
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Discriminant.Different
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# A fundamental domain for the maximal real subfield in the self-adjoint adeles

Let `E` be a CM field with maximal real subfield `E⁺`. The self-adjoint adeles of `E` play the
part of the adeles of `E⁺`; here they are written in coordinates as `ℝ^f × 𝔸_f⁺`, with one real
coordinate at each of the `f` infinite places of `E` and `𝔸_f⁺ = selfAdjoint 𝔸ᶠ[E]`. The field `E⁺`
acts on them by translation through `a ↦ ((Re Φ_v(a))_v, a)`
(`TauCeti.selfAdjointAdeleEmbedding`, from
`TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.Embedding`).

Always `E⁺ + 𝔡 = 𝔸_f⁺`, for the dual lattice `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}`; if `E` has an
algebraic integer `c` with `c + conj c = 1`, then `E⁺` meets `𝔡` in the inverse different of `E⁺`.
So there is then a bounded measurable `Ω ⊆ ℝ^f` such that `Ω × 𝔡` is a fundamental domain for
`E⁺`, with `√|D_{E⁺}| · vol(Ω) = 1`. If `E / E⁺` has trivial relative different, such a `c`
exists and `|D_E| = D_{E⁺}²`, so this reads `|D_E|^{1/4} · vol(Ω) = 1`. The measure is Lebesgue
measure on `ℝ^f` times the Haar measure `TauCeti.selfAdjointFiniteAdeleHaar` with `vol(𝔡) = 1`.

For `β ∈ E⁺` the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles, with `ψ` the standard
character of the adeles of `E`, is `TauCeti.selfAdjointAdeleAddChar` (from
`TauCeti.NumberTheory.NumberField.CMField.AddChar`); it is trivial on `E⁺`, so its integral over a
fundamental domain of `E⁺` is the measure of the domain when `β = 0` and `0` otherwise.

The fundamental domain is the general one of
`NumberField.mixedEmbedding.exists_existsUnique_add_mem_prod` for `E⁺` acting on `ℝ^f × 𝔸_f⁺`,
with `ℝ^f` the Minkowski space of `E⁺`
(`NumberField.IsCMField.exists_measurePreserving_mixedSpace_maximalRealSubfield`).

## Main declarations

* `TauCeti.selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual_iff`,
  `TauCeti.exists_sub_selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual`: `E⁺ ∩ 𝔡` is the
  inverse different of `E⁺`, and `E⁺ + 𝔡 = 𝔸_f⁺`.
* `TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele`,
  `TauCeti.exists_isAddFundamentalDomain_selfAdjointAdele_of_differentIdeal_eq_top`: the
  fundamental domain `Ω × 𝔡` and its volume.
* `TauCeti.setIntegral_selfAdjointAdeleAddChar`: the integral of the character `z ↦ ψ(zβ/2)`
  over a fundamental domain of `E⁺`.

## Provenance

Ported from `New.exists_fundamentalDomain_real` and
`New.exists_isAddFundamentalDomain_realAdele` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean`
of https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), restated on Tau Ceti's self-adjoint finite adeles, their
dual lattice and Haar measure, and the standard characters of the adeles. The community assumes a
primitive `5040`-th root of unity; here the hypothesis is an integer `c` with `c + conj c = 1`
(for instance `TauCeti.WeilData.traceOne`), and the form with `|D_E|` assumes a trivial relative
different, which supplies such a `c`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors Real

/-! ### The maximal real subfield in the self-adjoint adeles -/

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- **`E⁺` meets the dual lattice in its inverse different.** If `E` has an algebraic integer `c`
with `c + conj c = 1`, an element `a` of `E⁺` lies in `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}` exactly when
it lies in the inverse different `𝔇_{E⁺}⁻¹` of `E⁺`. -/
theorem selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual_iff {c : E}
    (hc_int : IsIntegral ℤ c) (hc : c + star c = 1) (a : E⁺) :
    (selfAdjointAdeleEmbedding E a).2 ∈ selfAdjointFiniteAdeleDual E ↔
      a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E⁺)⁰ E⁺) := by
  rw [mem_selfAdjointFiniteAdeleDual_iff_mem_finiteAdelicIdeal, coe_selfAdjointAdeleEmbedding_snd,
    algebraMap_mem_finiteAdelicIdeal_iff, Units.val_mk0,
    FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_dual one_ne_zero]
  simp only [FractionalIdeal.mem_one_iff, forall_exists_index, forall_apply_eq_imp_iff,
    Algebra.traceForm_apply]
  -- the tower formula `Tr_{E/ℚ}(a y) = Tr_{E⁺/ℚ}(a Tr_{E/E⁺}(y))`, as `a y = a • y` for `a ∈ E⁺`
  have htr (y : E) :
      Algebra.trace ℚ E (a * y) = Algebra.trace ℚ E⁺ (a * Algebra.trace E⁺ E y) := by
    rw [← Algebra.trace_trace (S := E⁺), ← smul_eq_mul (a : E), ← Subfield.smul_def,
      LinearMap.map_smul, smul_eq_mul]
  constructor
  · -- for `y ∈ 𝓞 E⁺`, `Tr_{E⁺/ℚ}(a y) = Tr_{E/ℚ}(a y c)`, as `c` has relative trace `1`
    intro h y
    have hc' : Algebra.trace E⁺ E c = 1 := Subtype.ext <| by
      rw [coe_trace_maximalRealSubfield_eq_add_complexConj, ← star_eq_complexConj, hc,
        OneMemClass.coe_one]
    have hint : IsIntegral ℤ (algebraMap E⁺ E (y : E⁺) * c) :=
      (y.isIntegral_coe.algebraMap).mul hc_int
    have := h ⟨_, hint⟩
    -- `Tr_{E/E⁺}(y c) = y Tr_{E/E⁺}(c) = y`, as `y c = y • c` for `y ∈ E⁺`
    rwa [RingOfIntegers.map_mk _ hint, htr, ← Algebra.smul_def, LinearMap.map_smul, hc',
      smul_eq_mul, mul_one] at this
  · -- for `y ∈ 𝓞 E`, `Tr_{E/ℚ}(a y) = Tr_{E⁺/ℚ}(a Tr_{E/E⁺}(y))` with `Tr_{E/E⁺}(y) ∈ 𝓞 E⁺`
    intro h y
    rw [htr]
    exact h ⟨_, Algebra.isIntegral_trace (L := E⁺) y.isIntegral_coe⟩

/-- **`E⁺ + 𝔡 = 𝔸_f⁺`.** Every self-adjoint finite adele `z` of a CM field lies in the dual
lattice `𝔡` up to an element of `E⁺`. -/
theorem exists_sub_selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual
    (z : selfAdjoint 𝔸ᶠ[E]) :
    ∃ a : E⁺, z - (selfAdjointAdeleEmbedding E a).2 ∈ selfAdjointFiniteAdeleDual E := by
  -- with `x ∈ E` and `x - z/2 ∈ Ô`, take `a = x + conj x`, so `a - z = (x - z/2) + conj (x - z/2)`
  obtain ⟨x, -, hx⟩ := exists_algebraMap_mem_and_sub_mem_integralAdeles
    (algebraMap E 𝔸ᶠ[E] 2⁻¹ * (z : 𝔸ᶠ[E])) Filter.univ_mem
  refine ⟨Algebra.trace E⁺ E x, mem_selfAdjointFiniteAdeleDual_iff.mpr fun u hu ↦
    finiteAdeleAddChar_apply_of_mem_integralAdeles (mul_mem ?_ hu)⟩
  have hz : star (z : 𝔸ᶠ[E]) = z := z.property
  have h_half : algebraMap E 𝔸ᶠ[E] 2⁻¹ + star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = 1 := by
    have h : (2⁻¹ : E) + complexConj E 2⁻¹ = 1 := by rw [map_inv₀, map_ofNat]; norm_num
    rw [← algebraMap_complexConj, ← map_add, h, map_one]
  have h_eq : (z - (selfAdjointAdeleEmbedding E (Algebra.trace E⁺ E x)).2 : 𝔸ᶠ[E]) =
      -((algebraMap E 𝔸ᶠ[E] x - algebraMap E 𝔸ᶠ[E] 2⁻¹ * z) +
        star (algebraMap E 𝔸ᶠ[E] x - algebraMap E 𝔸ᶠ[E] 2⁻¹ * z)) := by
    rw [coe_selfAdjointAdeleEmbedding_snd, coe_trace_maximalRealSubfield_eq_add_complexConj,
      map_add, algebraMap_complexConj, star_sub, star_mul, hz]
    linear_combination (-(z : 𝔸ᶠ[E])) * h_half
  rw [AddSubgroupClass.coe_sub, h_eq]
  exact neg_mem (add_mem hx (star_mem_integralAdeles_iff.mpr hx))

/-! ### The fundamental domain -/

variable (E) in
/-- **A fundamental domain for `E⁺` in its self-adjoint adeles.** If the CM field `E` has an
algebraic integer `c` with `c + conj c = 1`, there is a bounded measurable `Ω ⊆ ℝ^f` with
`√|D_{E⁺}| · vol(Ω) = 1` such that `Ω × 𝔡` is a fundamental domain for the translations by `E⁺` of
`ℝ^f × 𝔸_f⁺`, for Lebesgue measure times the Haar measure of `𝔸_f⁺` with `vol(𝔡) = 1`. -/
theorem exists_isAddFundamentalDomain_selfAdjointAdele {c : E} (hc_int : IsIntegral ℤ c)
    (hc : c + star c = 1) :
    ∃ Ω : Set (InfinitePlace E → ℝ), MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      √|(discr E⁺ : ℝ)| * volume.real Ω = 1 ∧
      IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range
        (Ω ×ˢ (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])))
        (volume.prod (selfAdjointFiniteAdeleHaar E)) := by
  classical
  let J : (FractionalIdeal (𝓞 E⁺)⁰ E⁺)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  obtain ⟨e, he, h_emb⟩ := exists_measurePreserving_mixedSpace_maximalRealSubfield (E := E)
  obtain ⟨Ω, hΩ, h_bdd, h_vol, h_unique⟩ := mixedEmbedding.exists_existsUnique_add_mem_prod
    (selfAdjointAdeleEmbedding E) (selfAdjointFiniteAdeleDual E) J
    (selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual_iff hc_int hc)
    exists_sub_selfAdjointAdeleEmbedding_snd_mem_selfAdjointFiniteAdeleDual e he
    (fun a ↦ (h_emb a).trans (funext fun v ↦ (selfAdjointAdeleEmbedding_fst a v).symm))
  let s : E⁺ ≃+ (selfAdjointAdeleEmbedding E).range :=
    (selfAdjointAdeleEmbedding E).ofInjective selfAdjointAdeleEmbedding_injective
  refine ⟨Ω, hΩ, h_bdd, ?_, .mk' (hΩ.prod (isOpen_selfAdjointFiniteAdeleDual E).measurableSet
    |>.nullMeasurableSet) fun x ↦ s.existsUnique_congr_right.1 (h_unique x)⟩
  -- `vol(Ω) = N(𝔇_{E⁺}⁻¹) √|D_{E⁺}| = |D_{E⁺}|^{-1/2}`, as `N(𝔇_{E⁺}) = |D_{E⁺}|`
  have hD : (|discr E⁺| : ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr (discr_ne_zero E⁺)
  have h_one : √|(discr E⁺ : ℝ)| * (|(discr E⁺ : ℝ)|⁻¹ * √|(discr E⁺ : ℝ)|) = 1 := by
    rw [mul_left_comm, Real.mul_self_sqrt (abs_nonneg _), inv_mul_cancel₀ hD]
  rw [measureReal_def, h_vol, Units.val_mk0, absNorm_dual_one,
    IsTotallyReal.nrComplexPlaces_eq_zero]
  simpa [ENNReal.toReal_ofReal, Real.coe_sqrt, Int.norm_eq_abs] using h_one

variable (E) in
/-- **A fundamental domain for `E⁺` in its self-adjoint adeles, unramified case.** If the relative
different of `E / E⁺` is trivial, then `E` has an algebraic integer `c` with `c + conj c = 1` and
`|D_E| = D_{E⁺}²`, so the bounded measurable `Ω ⊆ ℝ^f` of
`exists_isAddFundamentalDomain_selfAdjointAdele` has `|D_E|^{1/4} · vol(Ω) = 1`. -/
theorem exists_isAddFundamentalDomain_selfAdjointAdele_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤) :
    ∃ Ω : Set (InfinitePlace E → ℝ), MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      √√|(discr E : ℝ)| * volume.real Ω = 1 ∧
      IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range
        (Ω ×ˢ (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E])))
        (volume.prod (selfAdjointFiniteAdeleHaar E)) := by
  have h : √|(discr E : ℝ)| = |(discr E⁺ : ℝ)| := by
    rw [← Int.cast_abs, abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top hd,
      Int.cast_pow, Real.sqrt_sq_eq_abs]
  -- the trivial relative different supplies an integer `c` with `c + conj c = 1`
  obtain ⟨c, hc⟩ := exists_add_ringOfIntegersComplexConj_eq_one_of_differentIdeal_eq_top hd
  rw [add_ringOfIntegersComplexConj_eq_one_iff, ← star_eq_complexConj] at hc
  rw [h]
  exact exists_isAddFundamentalDomain_selfAdjointAdele E c.isIntegral_coe hc

/-! ### Orthogonality of the character `z ↦ ψ(zβ/2)` -/

open scoped Classical in
/-- **Orthogonality on a fundamental domain of `E⁺`.** For `β ∈ E⁺` and a fundamental domain `D`
of the translations by `E⁺` of `ℝ^f × 𝔸_f⁺`, the integral of `z ↦ ψ(zβ/2)` over `D` is the measure
of `D` if `β = 0`, and `0` otherwise. -/
theorem setIntegral_selfAdjointAdeleAddChar (β : E⁺)
    {D : Set ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])}
    (hD : IsAddFundamentalDomain (selfAdjointAdeleEmbedding E).range D
      (volume.prod (selfAdjointFiniteAdeleHaar E))) :
    ∫ z in D, (selfAdjointAdeleAddChar E β z : ℂ) ∂volume.prod (selfAdjointFiniteAdeleHaar E) =
      if β = 0 then ((volume.prod (selfAdjointFiniteAdeleHaar E)).real D : ℂ) else 0 := by
  set μ : Measure ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :=
    volume.prod (selfAdjointFiniteAdeleHaar E)
  set χ := selfAdjointAdeleAddChar E β
  -- instances for translating integrals over fundamental domains
  have : μ.IsAddLeftInvariant := inferInstance
  split_ifs with hβ
  · subst hβ
    simp [χ]
  -- `χ` is invariant under `E⁺`, and the translate by `w = ((2 Re Φ_{v₀}(β))⁻¹ at v₀, 0)`
  -- multiplies it by `χ(w) = exp(-πi) = -1`, so its integral over `D` is its own negative
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace E))
  set b := (v₀.embedding (β : E)).re
  have hb : b ≠ 0 := fun h ↦ hβ <| Subtype.ext <| (map_eq_zero _).mp <|
    Complex.ext (by simpa using h) (by simp)
  let w : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] := (Pi.single v₀ (2 * b)⁻¹, 0)
  have hw : (χ w : ℂ) = -1 := by
    -- `χ w = 𝐞(-1/2) = exp(-πi)`
    have h_arg : 2 * (π : ℂ) * ((b : ℂ)⁻¹ * 2⁻¹ * b) = π := by
      field_simp [Complex.ofReal_ne_zero.mpr hb]
    simp [χ, w, b, selfAdjointAdeleAddChar_apply, Pi.single_apply, Real.fourierChar_apply,
      h_arg, Complex.exp_neg]
  have h_periodic (g : (selfAdjointAdeleEmbedding E).range) (z) : χ (g +ᵥ z) = χ z := by
    obtain ⟨_, a, rfl⟩ := g
    simp [χ, AddSubgroup.vadd_def, vadd_eq_add, AddChar.map_add_eq_mul]
  have h_shift : ∫ z in D, (χ z : ℂ) ∂μ = -∫ z in D, (χ z : ℂ) ∂μ := by
    open scoped Pointwise in
    calc ∫ z in D, (χ z : ℂ) ∂μ = ∫ z in w +ᵥ D, (χ z : ℂ) ∂μ :=
          hD.setIntegral_eq (hD.vadd_of_comm w) fun g z ↦ by rw [h_periodic]
      _ = ∫ z in D, (χ (w + z) : ℂ) ∂μ :=
          (measurePreserving_vadd w μ).setIntegral_image_emb (measurableEmbedding_const_vadd w) _ _
      _ = -∫ z in D, (χ z : ℂ) ∂μ := by
          simp_rw [AddChar.map_add_eq_mul, Circle.coe_mul, hw, neg_one_mul, integral_neg]
  linear_combination h_shift / 2

end TauCeti
