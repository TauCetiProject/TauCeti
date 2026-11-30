/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Unfolding
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# The total Hecke Mellin kernel

Summing the per-class Hecke Mellin kernels weighted by the inverse unitary ideal character
`χ_u(rep c)⁻¹` over a system of representatives `rep` of `ClassGroup (𝓞 K)` prime to the
finite conductor `𝔣₀` produces the total kernel `Grossencharacter.heckeMellinTotal`
(Neukirch VII §8). Because changing `rep c` by a principal ideal `(a)` prime to `𝔣₀` scales
the kernel by `χ_u((a))` (`heckeMellinKernel_toPrincipalIdeal_mul`), the weighted sum is
independent of the choice of class representatives, of the unit fundamental domain `D`, and
of the presentation modulus `𝔪`.

The constant term `Grossencharacter.heckeMellinConstant` is `h_K a₀` when `χ` is a real norm
power (`χ.heckeEpsilon = 1` and `χ.toHeckeCharacter.unitaryIdealWeight = 1`), and `0` otherwise.
When `χ.heckeEpsilon = 1` with a nontrivial unramified class-group character, the per-class
constant terms still sum to zero by character orthogonality on `ClassGroup (𝓞 K)`. After
subtraction of this constant term, the total kernel is continuous on `(0, ∞)` with
stretched-exponential decay at `∞`, and on `Re s > 1` its Mellin transform at
`s / 2 + Tr(p) / (2 [K : ℚ])` equals the completed Dirichlet series
`Λ(χ_u, s) = (|d_K| N(𝔣₀))^(s/2) Γ_ℝ(s + P_w) Γ_ℂ(s + P_w/2) L(χ_u, s)`.

## Main definitions

* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal`: the total Hecke Mellin kernel, obtained
  by summing the `χ_u`-weighted partial kernels over `ClassGroup (𝓞 K)`.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinConstant`: the constant term `h_K a₀` (for a
  real norm-power character) or `0` (otherwise).

## Main results

* `TauCeti.LFunctions.Grossencharacter.exists_classRep_idealsPrimeTo`: existence of a system of
  ideal-class representatives prime to any modulus.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_eq_sum`: independence of the choice of
  class representatives.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_eq_of_isUnitFundamentalDomain` and
  `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_congr`: independence of the fundamental
  domain and the presentation modulus.
* `TauCeti.LFunctions.Grossencharacter.continuousOn_heckeMellinTotal` and
  `TauCeti.LFunctions.Grossencharacter.exists_isBigO_heckeMellinTotal_sub_exp`: regularity on
  `(0, ∞)` and stretched-exponential decay at `∞`.
* `TauCeti.LFunctions.Grossencharacter.sum_unitaryPartialCompletion_eq_mul_LSeries`,
  `TauCeti.LFunctions.Grossencharacter.hasMellin_heckeMellinTotal_sub`, and
  `TauCeti.LFunctions.Grossencharacter.mellin_heckeMellinTotal_sub_eq_mul_LSeries`: Mellin
  unfolding of the total kernel to the completed L-series on `Re s > 1`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §8.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti.GlobalNumberFields
open scoped NumberField Topology nonZeroDivisors

namespace TauCeti.LFunctions.Grossencharacter

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### Class representatives prime to a modulus -/

/-- Every ideal class in `ClassGroup (𝓞 K)` admits a fractional ideal representative prime to any
given modulus `𝔪`. -/
theorem exists_classRep_idealsPrimeTo (𝔪 : Modulus K) :
    ∃ rep : ClassGroup (𝓞 K) → idealsPrimeTo 𝔪,
      ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c := by
  classical
  choose r hr using rayClassToClassGroup_surjective 𝔪
  choose I hI using fun c ↦ rayClassMk_surjective 𝔪 (r c)
  refine ⟨I, fun c ↦ ?_⟩
  rw [← rayClassToClassGroup_rayClassMk 𝔪 (I c), hI c, hr c]

private abbrev unitaryModulus (φ : HeckeCharacter K) : Modulus K :=
  ⟨φ.unitaryPart.finiteConductor, φ.unitaryPart.finiteConductor_ne_bot, ∅⟩

private theorem unitaryModulus_support (χ : Grossencharacter K 𝔪) :
    (unitaryModulus χ.toHeckeCharacter).support = χ.conductor.support := by
  ext v
  simp only [unitaryModulus, Modulus.mem_support_iff, HeckeCharacter.finiteConductor_unitaryPart,
    χ.finitePart_conductor]

private theorem idealCharacter_eq_of_mk_eq_of_heckeEpsilon_eq_one
    (χ : Grossencharacter K 𝔪) (hε : χ.heckeEpsilon = 1)
    {I J : idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)}
    (hIJ : ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      ClassGroup.mk K (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) :
    χ.toHeckeCharacter.unitaryPart.idealCharacter I =
      χ.toHeckeCharacter.unitaryPart.idealCharacter J := by
  obtain ⟨hf, hdeg⟩ := χ.heckeEpsilon_eq_one_iff.mp hε
  have hq :
      ClassGroup.mk K ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
        (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹) = 1 := by
    rw [map_mul, map_inv, hIJ, mul_inv_cancel]
  obtain ⟨a, ha⟩ := ClassGroup.mk_eq_one_iff_exists.mp hq
  have ha_mem_fr : toPrincipalIdeal (𝓞 K) K a ∈
      idealsPrimeTo (unitaryModulus χ.toHeckeCharacter) := by
    rw [ha]
    exact (idealsPrimeTo _).mul_mem I.property ((idealsPrimeTo _).inv_mem J.property)
  have ha_mem : a ∈ primeToSubgroup χ.conductor := by
    change a ∈ (χ.conductor.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.unit K
    rw [← unitaryModulus_support χ]
    exact NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp ha_mem_fr
  let a' : primeToSubgroup χ.conductor := ⟨a, ha_mem⟩
  have h1 := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm
    a' ha_mem_fr
  rw [χ.primitive.finiteCharacterK_eq_one_of_finitePart_eq_top (by rwa [finitePart_conductor]),
    χ.harmonicFactor_eq_one_of_harmonicDegree_eq_zero hdeg, Units.val_one, one_mul, norm_one,
    Complex.ofReal_one, mul_one] at h1
  have ha_unit : (χ.toHeckeCharacter.unitaryPart.idealCharacter
      ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ) = 1 := h1.symm
  have hideal : I = ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ * J := by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul]
    change (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toPrincipalIdeal (𝓞 K) K a * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    rw [ha, mul_assoc, inv_mul_cancel, mul_one]
  rw [hideal, map_mul]
  exact Units.ext (by rw [Units.val_mul, ha_unit, one_mul])

private theorem coe_unitaryPart_idealCharacter_mk0 (χ : Grossencharacter K 𝔪)
    {𝔟 : (Ideal (𝓞 K))⁰}
    (h𝔟_int : (𝔟 : Ideal (𝓞 K)) ∈
      NumberFieldArithmetic.integralIdealsAway (unitaryModulus χ.toHeckeCharacter).support)
    (h𝔟_frac :
      FractionalIdeal.mk0 K 𝔟 ∈ idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)) :
    (χ.toHeckeCharacter.unitaryPart.idealCharacter
        ⟨FractionalIdeal.mk0 K 𝔟, h𝔟_frac⟩ : ℂ) =
      χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟 := by
  let 𝔣₀ := unitaryModulus χ.toHeckeCharacter
  let f : NumberFieldArithmetic.integralIdealsAway 𝔣₀.support →* ℂ :=
    (Units.coeHom ℂ).comp
      (χ.toHeckeCharacter.unitaryPart.idealCharacter.comp
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔣₀.support))
  let g : NumberFieldArithmetic.integralIdealsAway 𝔣₀.support →* ℂ :=
    { toFun I := χ.toHeckeCharacter.unitaryIdealWeight.val I
      map_one' := by simp
      map_mul' I₁ I₂ := by simp [map_mul] }
  have hhom : f = g := NumberFieldArithmetic.integralIdealsAway_hom_ext fun v hv ↦ by
    have hvndvd : ¬ v.asIdeal ∣ χ.toHeckeCharacter.finiteConductor := by
      have hvnot : v ∉ 𝔣₀.support := fun h ↦
        (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp hv).2 v h dvd_rfl
      simpa [𝔣₀, Modulus.mem_support_iff,
        HeckeCharacter.finiteConductor_unitaryPart] using hvnot
    obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    simp only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [χ.toHeckeCharacter.unitaryPart.idealCharacter_apply_prime _ v
        (NumberFieldArithmetic.coe_integralIdealsAwayHom _ _) u hu,
      χ.toHeckeCharacter.unitaryIdealWeight_apply_prime v hvndvd u hu]
  have hval := DFunLike.congr_fun hhom ⟨𝔟, h𝔟_int⟩
  have hideal :
      NumberFieldArithmetic.integralIdealsAwayHom K 𝔣₀.support ⟨𝔟, h𝔟_int⟩ =
        ⟨FractionalIdeal.mk0 K 𝔟, h𝔟_frac⟩ :=
    Subtype.ext (Units.ext (by simp [NumberFieldArithmetic.coe_integralIdealsAwayHom]))
  simpa only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    hideal] using hval

/-! ### The total Hecke Mellin kernel and its constant term -/

open scoped Classical in
/-- **The total Hecke Mellin kernel** of a Grossencharacter `χ` over a domain `D` (Neukirch
VII §8): the sum over the ideal classes `c ∈ ClassGroup (𝓞 K)` of `χ_u(I_c)⁻¹` times the
per-class kernel `χ.heckeMellinKernel D I_c u`, for any system of representatives `I_c` prime to
the finite conductor. The value is independent of the chosen representatives at every positive
radius (`heckeMellinTotal_eq_sum`). -/
def heckeMellinTotal (χ : Grossencharacter K 𝔪) (D : Set (realSpace K)) (u : ℝ) : ℂ :=
  let rep := (exists_classRep_idealsPrimeTo (K := K)
    ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
      χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩).choose
  ∑ c : ClassGroup (𝓞 K),
    (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
      χ.heckeMellinKernel D (rep c) u

open scoped Classical in
/-- The defining formula of `Grossencharacter.heckeMellinTotal`. -/
theorem heckeMellinTotal_def (χ : Grossencharacter K 𝔪) (D : Set (realSpace K)) (u : ℝ) :
    χ.heckeMellinTotal D u =
      let rep :=
        (exists_classRep_idealsPrimeTo (K := K)
          ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
            χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩).choose
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          χ.heckeMellinKernel D (rep c) u := (rfl)

private theorem summand_eq_of_mk_eq (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D)
    {I J : idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)}
    (hIJ : ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      ClassGroup.mk K (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    {u : ℝ} (hu : 0 < u) :
    (χ.toHeckeCharacter.unitaryPart.idealCharacter I : ℂ)⁻¹ *
        χ.heckeMellinKernel D (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter J : ℂ)⁻¹ *
        χ.heckeMellinKernel D (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u := by
  have hq :
      ClassGroup.mk K ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) *
        (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)⁻¹) = 1 := by
    rw [map_mul, map_inv, hIJ, mul_inv_cancel]
  obtain ⟨a, ha⟩ := ClassGroup.mk_eq_one_iff_exists.mp hq
  have ha_mem_fr : toPrincipalIdeal (𝓞 K) K a ∈
      idealsPrimeTo (unitaryModulus χ.toHeckeCharacter) := by
    rw [ha]
    exact (idealsPrimeTo _).mul_mem I.property ((idealsPrimeTo _).inv_mem J.property)
  have ha_mem : a ∈ primeToSubgroup χ.conductor := by
    change a ∈ (χ.conductor.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.unit K
    rw [← unitaryModulus_support χ]
    exact NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mp ha_mem_fr
  let a' : primeToSubgroup χ.conductor := ⟨a, ha_mem⟩
  have ha_ideal : I = ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ * J := by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul]
    change (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toPrincipalIdeal (𝓞 K) K a * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    rw [ha, mul_assoc, inv_mul_cancel, mul_one]
  have hkern := χ.heckeMellinKernel_toPrincipalIdeal_mul
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) a' hD hu
  have hIval : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toPrincipalIdeal (𝓞 K) K (a' : Kˣ) * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
    congrArg Subtype.val ha_ideal
  have ha'_eq : χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart a' = ha_mem_fr := rfl
  rw [hIval, hkern, ha_ideal, map_mul, Units.val_mul, mul_inv, ha'_eq]
  have hnz : (χ.toHeckeCharacter.unitaryPart.idealCharacter
      ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ) ≠ 0 := Units.ne_zero _
  calc
    ((χ.toHeckeCharacter.unitaryPart.idealCharacter
          ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ)⁻¹ *
        (χ.toHeckeCharacter.unitaryPart.idealCharacter J : ℂ)⁻¹) *
      ((χ.toHeckeCharacter.unitaryPart.idealCharacter
          ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ) *
        χ.heckeMellinKernel D (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u)
      = ((χ.toHeckeCharacter.unitaryPart.idealCharacter
            ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ)⁻¹ *
          (χ.toHeckeCharacter.unitaryPart.idealCharacter
            ⟨toPrincipalIdeal (𝓞 K) K a, ha_mem_fr⟩ : ℂ)) *
        ((χ.toHeckeCharacter.unitaryPart.idealCharacter J : ℂ)⁻¹ *
          χ.heckeMellinKernel D (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hnz, one_mul]

open scoped Classical in
/-- **Independence of class representatives**: at every positive radius, `χ.heckeMellinTotal D u`
equals the `χ_u`-weighted sum over any system of class representatives prime to the finite
conductor. -/
theorem heckeMellinTotal_eq_sum (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo
      ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
        χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinTotal D u = ∑ c : ClassGroup (𝓞 K),
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
        χ.heckeMellinKernel D (rep c) u := by
  rw [heckeMellinTotal_def]
  refine Finset.sum_congr rfl fun c _ ↦ summand_eq_of_mk_eq χ hD ?_ hu
  rw [hrep c]
  exact (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus χ.toHeckeCharacter)).choose_spec c

/-- The total Hecke Mellin kernel is independent of the choice of unit fundamental domain at
each positive radius. -/
theorem heckeMellinTotal_eq_of_isUnitFundamentalDomain (χ : Grossencharacter K 𝔪)
    {D D' : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (hD' : IsUnitFundamentalDomain K D') {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinTotal D u = χ.heckeMellinTotal D' u := by
  classical
  rw [heckeMellinTotal_def, heckeMellinTotal_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [χ.heckeMellinKernel_eq_of_isUnitFundamentalDomain _ hD hD' hu]

private theorem heckeMellinTotal_congr_aux {φ₁ φ₂ : HeckeCharacter K} (hφ : φ₁ = φ₂)
    {K₁ K₂ : Set (realSpace K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ → ℝ → ℂ}
    (hK : K₁ = K₂) (D : Set (realSpace K)) (u : ℝ) :
    (let rep := (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus φ₁)).choose
    ∑ c : ClassGroup (𝓞 K),
      (φ₁.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ * K₁ D (rep c) u) =
    (let rep := (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus φ₂)).choose
    ∑ c : ClassGroup (𝓞 K),
      (φ₂.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ * K₂ D (rep c) u) := by
  subst hφ hK
  rfl

/-- The total Hecke Mellin kernel is determined by the underlying Hecke character. -/
theorem heckeMellinTotal_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.heckeMellinTotal = ψ.heckeMellinTotal := by
  ext D u
  rw [heckeMellinTotal_def, heckeMellinTotal_def]
  exact heckeMellinTotal_congr_aux h (heckeMellinKernel_congr h) D u

/-- The primitive presentation has the same total Hecke Mellin kernel. -/
@[simp]
theorem heckeMellinTotal_primitive (χ : Grossencharacter K 𝔪) :
    χ.primitive.heckeMellinTotal = χ.heckeMellinTotal :=
  heckeMellinTotal_congr χ.toHeckeCharacter_primitive

open scoped Classical in
/-- **The constant term of the total Hecke Mellin kernel** (Neukirch VII §8):
`h_K a₀ = classNumber K * mellinConstant K` when `χ` is a real norm-power character (that is,
`χ.heckeEpsilon = 1` and `χ.toHeckeCharacter.unitaryIdealWeight = 1`), and `0` otherwise. -/
def heckeMellinConstant (χ : Grossencharacter K 𝔪) : ℝ :=
  if χ.heckeEpsilon = 1 ∧ χ.toHeckeCharacter.unitaryIdealWeight = 1 then
    classNumber K * mellinConstant K
  else 0

open scoped Classical in
/-- The defining formula of `heckeMellinConstant`. -/
theorem heckeMellinConstant_def (χ : Grossencharacter K 𝔪) :
    χ.heckeMellinConstant =
      if χ.heckeEpsilon = 1 ∧ χ.toHeckeCharacter.unitaryIdealWeight = 1 then
        classNumber K * mellinConstant K
      else 0 := (rfl)

/-- The constant term depends only on the underlying Hecke character. -/
theorem heckeMellinConstant_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.heckeMellinConstant = ψ.heckeMellinConstant := by
  rw [heckeMellinConstant_def, heckeMellinConstant_def, heckeEpsilon_congr h, h]

/-- The primitive presentation has the same constant term. -/
@[simp]
theorem heckeMellinConstant_primitive (χ : Grossencharacter K 𝔪) :
    χ.primitive.heckeMellinConstant = χ.heckeMellinConstant :=
  heckeMellinConstant_congr χ.toHeckeCharacter_primitive

private theorem inv_idealCharacter_sum_eq_heckeMellinConstant (χ : Grossencharacter K 𝔪)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo (unitaryModulus χ.toHeckeCharacter))
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c) :
    (∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹) *
        (χ.heckeEpsilon * mellinConstant K) =
      χ.heckeMellinConstant := by
  classical
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with hε | hε
  · simp [heckeMellinConstant_def, hε]
  have hcond : χ.toHeckeCharacter.finiteConductor = ⊤ := (χ.heckeEpsilon_eq_one_iff.mp hε).1
  let φ : ClassGroup (𝓞 K) →* ℂˣ :=
    { toFun c := (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c))⁻¹
      map_one' := by
        have h1 : ClassGroup.mk K (rep 1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
            ClassGroup.mk K ((1 : idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)) :
              (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
          rw [hrep 1]
          simp
        rw [idealCharacter_eq_of_mk_eq_of_heckeEpsilon_eq_one χ hε h1, map_one, inv_one]
      map_mul' c₁ c₂ := by
        have hm : ClassGroup.mk K (rep (c₁ * c₂) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
            ClassGroup.mk K ((rep c₁ * rep c₂ :
              idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)) :
              (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
          rw [hrep (c₁ * c₂)]
          simp only [Subgroup.coe_mul, map_mul, hrep]
        rw [idealCharacter_eq_of_mk_eq_of_heckeEpsilon_eq_one χ hε hm, map_mul, mul_inv] }
  have hφ_eq : φ = 1 ↔ χ.toHeckeCharacter.unitaryIdealWeight = 1 := by
    constructor
    · intro hφ
      refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
      have hv_int : v.asIdeal ∈
          NumberFieldArithmetic.integralIdealsAway (unitaryModulus χ.toHeckeCharacter).support :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr ⟨v.ne_bot, fun w hw _ ↦ by
          simp only [Modulus.mem_support_iff,
            HeckeCharacter.finiteConductor_unitaryPart, hcond] at hw
          exact w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hw))⟩
      have hv_frac :
          FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈
            idealsPrimeTo (unitaryModulus χ.toHeckeCharacter) :=
        NumberFieldArithmetic.mem_idealsAway_iff.mpr fun w hw ↦ by
          simp only [Modulus.mem_support_iff,
            HeckeCharacter.finiteConductor_unitaryPart, hcond] at hw
          exact False.elim (w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hw)))
      let Iv : idealsPrimeTo (unitaryModulus χ.toHeckeCharacter) := ⟨_, hv_frac⟩
      set c := ClassGroup.mk K (Iv : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
      have hc : ClassGroup.mk K (Iv : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
          ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
        rw [hrep c]
      have hid := idealCharacter_eq_of_mk_eq_of_heckeEpsilon_eq_one χ hε hc
      have hφc : χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) = 1 := by
        have := DFunLike.congr_fun hφ c
        simpa only [φ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply, inv_eq_one]
          using this
      rw [hφc] at hid
      have hval := coe_unitaryPart_idealCharacter_mk0 χ hv_int hv_frac
      rw [hid, Units.val_one] at hval
      have h1 : (1 : MultiplicativeIdealWeight K) v.asIdeal = 1 := by
        simp [MultiplicativeIdealWeight.one_apply, v.ne_bot]
      change _ = (1 : MultiplicativeIdealWeight K) v.asIdeal
      rw [h1, ← hval]
    · intro hw
      refine MonoidHom.ext fun c ↦ ?_
      obtain ⟨𝔟, h𝔟⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) c
      have h𝔟_int : (𝔟 : Ideal (𝓞 K)) ∈
          NumberFieldArithmetic.integralIdealsAway (unitaryModulus χ.toHeckeCharacter).support :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
          ⟨nonZeroDivisors.coe_ne_zero 𝔟, fun w hw' _ ↦ by
            simp only [Modulus.mem_support_iff,
              HeckeCharacter.finiteConductor_unitaryPart, hcond] at hw'
            exact w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hw'))⟩
      have h𝔟_frac : FractionalIdeal.mk0 K 𝔟 ∈
          idealsPrimeTo (unitaryModulus χ.toHeckeCharacter) :=
        NumberFieldArithmetic.mem_idealsAway_iff.mpr fun w hw' ↦ by
          simp only [Modulus.mem_support_iff,
            HeckeCharacter.finiteConductor_unitaryPart, hcond] at hw'
          exact False.elim (w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hw')))
      have hmk : ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
          ClassGroup.mk K ((⟨FractionalIdeal.mk0 K 𝔟, h𝔟_frac⟩ :
            idealsPrimeTo (unitaryModulus χ.toHeckeCharacter)) :
            (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
        rw [hrep c, ClassGroup.mk_mk0, h𝔟]
      have hid := idealCharacter_eq_of_mk_eq_of_heckeEpsilon_eq_one χ hε hmk
      have hval := coe_unitaryPart_idealCharacter_mk0 χ h𝔟_int h𝔟_frac
      rw [hw] at hval
      have h1 : (1 : UnitaryIdealWeight K).val 𝔟 = 1 := by
        change (1 : MultiplicativeIdealWeight K) 𝔟 = 1
        simp only [MultiplicativeIdealWeight.one_apply, ite_eq_right_iff, zero_ne_one, imp_false]
        exact mem_nonZeroDivisors_iff_ne_zero.mp 𝔟.property
      rw [h1] at hval
      have hchar1 : χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) = 1 := by
        apply Units.ext
        rw [hid, Units.val_one]
        exact hval
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, hchar1, inv_one, MonoidHom.one_apply]
  have hsum_eq : (∑ c : ClassGroup (𝓞 K),
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹) =
      ∑ c : ClassGroup (𝓞 K), ((φ c : ℂˣ) : ℂ) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [φ]
  rw [hsum_eq, hε, one_mul]
  by_cases hw : χ.toHeckeCharacter.unitaryIdealWeight = 1
  · have hφ : φ = 1 := hφ_eq.mpr hw
    simp [heckeMellinConstant_def, hε, hw, hφ, classNumber]
  · have hφ : φ ≠ 1 := fun h ↦ hw (hφ_eq.mp h)
    have hzero : ∑ c : ClassGroup (𝓞 K), ((φ c : ℂˣ) : ℂ) = 0 :=
      sum_hom_units_eq_zero ((Units.coeHom ℂ).comp φ) fun h ↦ hφ <|
        MonoidHom.ext fun c ↦ Units.ext (DFunLike.congr_fun h c)
    simp [heckeMellinConstant_def, hzero, hw]

open scoped Classical in
/-- Expanding the centered total Hecke Mellin kernel into the sum of the centered per-class
kernels over the chosen class representatives. -/
theorem heckeMellinTotal_sub_heckeMellinConstant_eq (χ : Grossencharacter K 𝔪)
    (D : Set (realSpace K)) (u : ℝ) :
    let rep := (exists_classRep_idealsPrimeTo (K := K)
      ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
        χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩).choose
    χ.heckeMellinTotal D u - χ.heckeMellinConstant =
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep c) u - χ.heckeEpsilon * mellinConstant K) := by
  intro rep
  have hconst := inv_idealCharacter_sum_eq_heckeMellinConstant χ rep
    (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus χ.toHeckeCharacter)).choose_spec
  rw [heckeMellinTotal_def, ← hconst, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

open scoped Classical in
/-- Expanding the centered total Hecke Mellin kernel at a positive radius into the sum of the
centered per-class kernels over any system of class representatives prime to the finite
conductor. -/
theorem heckeMellinTotal_sub_heckeMellinConstant_eq_sum (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo
      ⟨χ.toHeckeCharacter.unitaryPart.finiteConductor,
        χ.toHeckeCharacter.unitaryPart.finiteConductor_ne_bot, ∅⟩)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinTotal D u - χ.heckeMellinConstant =
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep c) u - χ.heckeEpsilon * mellinConstant K) := by
  have hconst := inv_idealCharacter_sum_eq_heckeMellinConstant χ rep hrep
  rw [χ.heckeMellinTotal_eq_sum hD rep hrep hu, ← hconst, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-! ### Regularity and decay -/

/-- The total Hecke Mellin kernel is continuous at positive radii for any bounded measurable
domain of surface parameters. -/
theorem continuousOn_heckeMellinTotal (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hDm : MeasurableSet D) (hD : Bornology.IsBounded D) :
    ContinuousOn (χ.heckeMellinTotal D) (Ioi 0) := by
  classical
  have heq : χ.heckeMellinTotal D = fun u ↦
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter
          ((exists_classRep_idealsPrimeTo (K := K)
            (unitaryModulus χ.toHeckeCharacter)).choose c) : ℂ)⁻¹ *
          χ.heckeMellinKernel D
            ((exists_classRep_idealsPrimeTo (K := K)
              (unitaryModulus χ.toHeckeCharacter)).choose c) u :=
    funext (χ.heckeMellinTotal_def D)
  rw [heq]
  exact continuousOn_finsetSum _ fun c _ ↦
    continuousOn_const.mul (χ.continuousOn_heckeMellinKernel _ hDm hD)

/-- After subtraction of its constant term, the total Hecke Mellin kernel over a unit
fundamental domain has stretched-exponential decay as the radius tends to infinity. -/
theorem exists_isBigO_heckeMellinTotal_sub_exp (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) :
    ∃ c > 0, (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) =O[atTop]
      (fun u ↦ Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
  classical
  let rep := (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus χ.toHeckeCharacter)).choose
  have hexp : ∀ g : ClassGroup (𝓞 K), ∃ k > 0,
      (fun u ↦ χ.heckeMellinKernel D (rep g) u - χ.heckeEpsilon * mellinConstant K) =O[atTop]
        (fun u ↦ Real.exp (-k * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
    fun g ↦ χ.exists_isBigO_heckeMellinKernel_sub_exp (rep g) hD
  choose k hk_pos hk_bigO using hexp
  let k₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty k
  have hk₀_pos : 0 < k₀ := (Finset.lt_inf'_iff _).mpr fun g _ ↦ hk_pos g
  have hk₀_le (g : ClassGroup (𝓞 K)) : k₀ ≤ k g := Finset.inf'_le _ (Finset.mem_univ g)
  refine ⟨k₀, hk₀_pos, ?_⟩
  have heq : (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) =
      fun u ↦ ∑ g : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep g) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep g) u - χ.heckeEpsilon * mellinConstant K) :=
    funext fun u ↦ χ.heckeMellinTotal_sub_heckeMellinConstant_eq D u
  rw [heq]
  refine Asymptotics.IsBigO.fun_sum fun g _ ↦ ?_
  have hscale : (fun u ↦ Real.exp (-k g * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) =O[atTop]
      (fun u ↦ Real.exp (-k₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
    have hpow : 0 ≤ u ^ (Module.finrank ℚ K : ℝ)⁻¹ := Real.rpow_nonneg hu _
    nlinarith [hk₀_le g]
  exact ((hk_bigO g).const_mul_left _).trans hscale

/-- The centered total Hecke Mellin kernel decays faster than every real power. -/
theorem isBigO_heckeMellinTotal_sub_rpow (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) (r : ℝ) :
    (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) =O[atTop] (fun u ↦ u ^ r) := by
  obtain ⟨c, hc, h⟩ := χ.exists_isBigO_heckeMellinTotal_sub_exp hD
  exact isBigO_rpow_of_isBigO_exp_neg hc (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)) h r

/-! ### Summation of partial completions and Mellin unfolding -/

open scoped Classical in
/-- **Summing the unitary partial completions over the ideal classes** recovers the completed
L-series of `χ.toHeckeCharacter.unitaryIdealWeight` on `Re s > 1`. -/
theorem sum_unitaryPartialCompletion_eq_mul_LSeries (χ : Grossencharacter K 𝔪)
    (rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hrep : ∀ c, ClassGroup.mk K (rep c) = c) {s : ℂ} (hs : 1 < s.re) :
    ∑ c : ClassGroup (𝓞 K), χ.unitaryPartialCompletion (rep c) s =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
        LSeries
          (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s := by
  have hsum : Summable
      (idealTerm K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction s) :=
    summable_idealTerm_of_unitary_of_one_lt_re _ hs
  have hfiber := (hsum.hasSum.tsum_fiberwise (fun 𝔟 : (Ideal (𝓞 K))⁰ ↦
    (ClassGroup.mk0 𝔟)⁻¹)).tsum_eq
  rw [tsum_fintype] at hfiber
  have hterm (𝔟 : (Ideal (𝓞 K))⁰) :
      idealTerm K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction s 𝔟 =
        χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
    rw [idealTerm_def, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      Complex.cpow_neg, div_eq_mul_inv]
  have hsum_classes :
      (∑ c : ClassGroup (𝓞 K),
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ //
            ClassGroup.mk0 𝔟 = (ClassGroup.mk K (rep c))⁻¹},
          χ.toHeckeCharacter.unitaryIdealWeight.val 𝔟.val *
            (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
        LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
          s := by
    rw [LSeries_normCoeff K hsum, ← hfiber]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let e : {𝔟 : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 𝔟 = (ClassGroup.mk K (rep c))⁻¹} ≃
        ((fun 𝔟 : (Ideal (𝓞 K))⁰ ↦ (ClassGroup.mk0 𝔟)⁻¹) ⁻¹' {c}) :=
      Equiv.subtypeEquivRight fun 𝔟 ↦ by
        rw [hrep c, Set.mem_preimage, Set.mem_singleton_iff, inv_eq_iff_eq_inv]
    rw [← e.tsum_eq]
    exact tsum_congr fun 𝔟 ↦ (hterm 𝔟.val).symm
  simp_rw [unitaryPartialCompletion_def, ← Finset.mul_sum, hsum_classes]

open scoped Classical in
/-- **Mellin-transform representation of the centered total kernel (`HasMellin` form)**:
for `Re s > 1`, `χ.heckeMellinTotal D u - χ.heckeMellinConstant` has Mellin transform at
`s / 2 + Tr(p) / (2 [K : ℚ])` equal to the completed L-series `Λ(χ_u, s)`. -/
theorem hasMellin_heckeMellinTotal_sub (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
        LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
          s) := by
  let rep := (exists_classRep_idealsPrimeTo (K := K) (unitaryModulus χ.toHeckeCharacter)).choose
  have hrep := (exists_classRep_idealsPrimeTo (K := K)
    (unitaryModulus χ.toHeckeCharacter)).choose_spec
  have hsum := HasMellin.finsetSum (t := (Finset.univ : Finset (ClassGroup (𝓞 K)))) fun c _ ↦
    χ.hasMellin_unitaryPartialCompletion hD (rep c).property hs
  simp_rw [Subtype.coe_eta] at hsum
  have heq :
      (fun u ↦ ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep c) u - χ.heckeEpsilon * mellinConstant K)) =
        fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant :=
    funext fun u ↦ (χ.heckeMellinTotal_sub_heckeMellinConstant_eq D u).symm
  rw [heq, χ.sum_unitaryPartialCompletion_eq_mul_LSeries (fun c ↦ rep c) hrep hs] at hsum
  exact hsum

open scoped Classical in
/-- **Mellin-transform representation of the centered total kernel (`mellin` form)**,
Neukirch VII §8. -/
theorem mellin_heckeMellinTotal_sub_eq_mul_LSeries (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant)
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
        LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s :=
  (χ.hasMellin_heckeMellinTotal_sub hD hs).2

end TauCeti.LFunctions.Grossencharacter
