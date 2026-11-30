/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Unfolding
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# The total Hecke Mellin kernel

Evaluating the per-class Hecke Mellin kernels at a canonical choice of representatives `rep c`
of `ClassGroup (𝓞 K)` prime to `χ.toHeckeCharacter.unitaryModulus` and summing with the inverse
unitary ideal character weights `χ_u(rep c)⁻¹` defines the total kernel
`Grossencharacter.heckeMellinTotal` (Neukirch VII §8). Because changing `I_c` by a principal ideal
`(a)` prime to `χ.toHeckeCharacter.unitaryModulus` scales the kernel at a positive radius `u > 0`
over a unit fundamental domain `D` (`IsUnitFundamentalDomain K D`) by `χ_u((a))`
(`heckeMellinKernel_toPrincipalIdeal_mul`), the inverse-weighted sum is independent of the choice
of class representatives whenever `D` is a unit fundamental domain and `0 < u`
(`heckeMellinTotal_eq_sum`), as well as independent of `D`
(`heckeMellinTotal_eq_of_isUnitFundamentalDomain`) and of the presentation modulus `𝔪`
(`heckeMellinTotal_congr`).

The constant term `Grossencharacter.heckeMellinConstant` is `h_K a₀` when `χ` is a real norm
power (`χ.heckeEpsilon = 1` and `χ.toHeckeCharacter.unitaryIdealWeight = 1`), and `0` otherwise.
When `χ.heckeEpsilon = 1` with a nontrivial unramified class-group character, the inverse-weighted
per-class constant terms `χ_u(I_c)⁻¹ * a₀` still sum to zero by character orthogonality on
`ClassGroup (𝓞 K)` (`heckeMellinConstant_eq_sum_inv_idealCharacter_mul`). For any bounded
measurable domain `D`, `χ.heckeMellinTotal D` is continuous on `(0, ∞)`
(`continuousOn_heckeMellinTotal`). When `D` is a unit fundamental domain, after subtracting
`χ.heckeMellinConstant`, the total kernel has stretched-exponential decay at `∞`, and on
`Re s > 1` its Mellin transform at `s / 2 + Tr(p) / (2 [K : ℚ])` equals the `Re s > 1` unitary
completed L-series `Grossencharacter.unitaryCompletedSeries`:

`(|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w)) (∏_{w complex} Γ_ℂ(s + P_w / 2)) L(χ_u, s).`

## Main definitions

* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal`: the total Hecke Mellin kernel, defined
  by summing the `χ_u(rep c)⁻¹`-weighted partial kernels over a chosen system of class
  representatives `rep` prime to `χ.toHeckeCharacter.unitaryModulus`.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinConstant`: the constant term `h_K a₀` (for a
  real norm-power character) or `0` (otherwise).
* `TauCeti.LFunctions.Grossencharacter.unitaryCompletedSeries`: the `Re s > 1` unitary completed
  L-series `(|d_K| N(𝔣₀)) ^ (s / 2) Γ_∞(χ, s) L(χ_u, s)`.

## Main results

* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_eq_sum`: independence of the choice of
  class representatives at `0 < u` for a unit fundamental domain `D`.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_eq_of_isUnitFundamentalDomain` and
  `TauCeti.LFunctions.Grossencharacter.heckeMellinTotal_congr`: independence of the unit
  fundamental domain at `0 < u` and of the presentation modulus.
* `TauCeti.LFunctions.Grossencharacter.heckeMellinConstant_of_unitaryIdealWeight_eq_one`,
  `TauCeti.LFunctions.Grossencharacter.heckeMellinConstant_eq_zero_iff`, and
  `TauCeti.LFunctions.Grossencharacter.heckeMellinConstant_eq_sum_inv_idealCharacter_mul`:
  nonzero branch, vanishing criterion, and weighted class-sum formula for the constant term.
* `TauCeti.LFunctions.Grossencharacter.continuousOn_heckeMellinTotal` and
  `TauCeti.LFunctions.Grossencharacter.exists_isBigO_heckeMellinTotal_sub_exp`: regularity on
  `(0, ∞)` (for bounded measurable `D`) and stretched-exponential decay at `∞` (for a unit
  fundamental domain `D`).
* `TauCeti.LFunctions.Grossencharacter.unitaryCompletedSeries_eq_sum`,
  `TauCeti.LFunctions.Grossencharacter.hasMellin_heckeMellinTotal_sub`, and
  `TauCeti.LFunctions.Grossencharacter.unitaryCompletedSeries_eq_mellin`: class-sum decomposition
  and Mellin unfolding of the centered total kernel to `χ.unitaryCompletedSeries s` for a unit
  fundamental domain `D` and `Re s > 1`.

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

/-! ### The total Hecke Mellin kernel and its constant term -/

open scoped Classical in
/-- **The total Hecke Mellin kernel** of a Grossencharacter `χ` over a domain `D` (Neukirch
VII §8): the sum over the ideal classes `c ∈ ClassGroup (𝓞 K)` of `χ_u(I_c)⁻¹` times the
per-class kernel `χ.heckeMellinKernel D I_c u`, evaluated at a canonically chosen system of class
representatives `I_c` prime to `χ.toHeckeCharacter.unitaryModulus`. When `D` is a unit fundamental
domain and `0 < u`, this equals the `χ_u(rep c)⁻¹`-weighted sum over any system of class
representatives prime to `χ.toHeckeCharacter.unitaryModulus` (`heckeMellinTotal_eq_sum`). -/
def heckeMellinTotal (χ : Grossencharacter K 𝔪) (D : Set (realSpace K)) (u : ℝ) : ℂ :=
  let rep := (exists_classRep_idealsPrimeTo (K := K) χ.toHeckeCharacter.unitaryModulus).choose
  ∑ c : ClassGroup (𝓞 K),
    (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
      χ.heckeMellinKernel D (rep c) u

open scoped Classical in
/-- The defining formula of `Grossencharacter.heckeMellinTotal`. -/
theorem heckeMellinTotal_def (χ : Grossencharacter K 𝔪) (D : Set (realSpace K)) (u : ℝ) :
    χ.heckeMellinTotal D u =
      let rep :=
        (exists_classRep_idealsPrimeTo (K := K) χ.toHeckeCharacter.unitaryModulus).choose
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          χ.heckeMellinKernel D (rep c) u := (rfl)

private theorem unitaryPart_idealCharacter_mul (χ : Grossencharacter K 𝔪)
    (A B : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus) :
    χ.toHeckeCharacter.unitaryPart.idealCharacter (A * B) =
      χ.toHeckeCharacter.unitaryPart.idealCharacter A *
        χ.toHeckeCharacter.unitaryPart.idealCharacter B :=
  map_mul χ.toHeckeCharacter.unitaryPart.idealCharacter A B

private theorem summand_eq_of_mk_eq (χ : Grossencharacter K 𝔪) {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D)
    {I J : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus}
    (hIJ : ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      ClassGroup.mk K (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    {u : ℝ} (hu : 0 < u) :
    (χ.toHeckeCharacter.unitaryPart.idealCharacter I : ℂ)⁻¹ *
        χ.heckeMellinKernel D (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter J : ℂ)⁻¹ *
        χ.heckeMellinKernel D (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) u := by
  obtain ⟨a, ha⟩ := (NumberFieldArithmetic.exists_principalIdealAway_mul_eq_iff _ I J).mp hIJ
  let a' : primeToSubgroup χ.conductor :=
    ⟨(a : Kˣ), by simpa [χ.support_unitaryPart_eq_conductor] using a.property⟩
  have hIval : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
      toPrincipalIdeal (𝓞 K) K (a' : Kˣ) * (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    simpa [NumberFieldArithmetic.coe_principalIdealAway, a'] using congrArg Subtype.val ha
  have ha' : toPrincipalIdeal (𝓞 K) K (a' : Kˣ) ∈
      idealsPrimeTo χ.toHeckeCharacter.unitaryModulus :=
    (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a').mpr a'.property
  have ha_eq : NumberFieldArithmetic.principalIdealAway K _ a =
      ⟨toPrincipalIdeal (𝓞 K) K (a' : Kˣ), ha'⟩ :=
    Subtype.ext (NumberFieldArithmetic.coe_principalIdealAway _ a)
  rw [hIval, χ.heckeMellinKernel_toPrincipalIdeal_mul (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) a' hD hu,
    ha, ha_eq, unitaryPart_idealCharacter_mul, Units.val_mul, mul_inv]
  have hnz : (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨_, ha'⟩ : ℂ) ≠ 0 := Units.ne_zero _
  rw [mul_comm (_⁻¹) (_⁻¹), mul_assoc, mul_left_comm _ _ (χ.heckeMellinKernel D _ u)]
  exact congrArg ((χ.toHeckeCharacter.unitaryPart.idealCharacter J : ℂ)⁻¹ * ·)
    (mul_inv_cancel_left₀ hnz _)

open scoped Classical in
/-- **Independence of class representatives**: for any unit fundamental domain `D` and positive
radius `0 < u`, `χ.heckeMellinTotal D u` equals the sum over `c : ClassGroup (𝓞 K)` of
`χ_u(I_c)⁻¹ * χ.heckeMellinKernel D I_c u` for any system of class representatives `I_c = rep c`
prime to `χ.toHeckeCharacter.unitaryModulus`. -/
theorem heckeMellinTotal_eq_sum (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinTotal D u = ∑ c : ClassGroup (𝓞 K),
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
        χ.heckeMellinKernel D (rep c) u := by
  rw [heckeMellinTotal_def]
  refine Finset.sum_congr rfl fun c _ ↦ summand_eq_of_mk_eq χ hD ?_ hu
  rw [hrep c]
  exact (exists_classRep_idealsPrimeTo (K := K) χ.toHeckeCharacter.unitaryModulus).choose_spec c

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
    (let rep := (exists_classRep_idealsPrimeTo (K := K) φ₁.unitaryModulus).choose
    ∑ c : ClassGroup (𝓞 K),
      (φ₁.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ * K₁ D (rep c) u) =
    (let rep := (exists_classRep_idealsPrimeTo (K := K) φ₂.unitaryModulus).choose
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

/-- When `χ.toHeckeCharacter.unitaryIdealWeight = 1` and `χ.harmonicDegree = 0`,
`χ.heckeMellinConstant` equals `classNumber K * mellinConstant K`. -/
theorem heckeMellinConstant_of_unitaryIdealWeight_eq_one (χ : Grossencharacter K 𝔪)
    (hw : χ.toHeckeCharacter.unitaryIdealWeight = 1) (hdeg : χ.harmonicDegree = 0) :
    χ.heckeMellinConstant = classNumber K * mellinConstant K := by
  classical
  have hε : χ.heckeEpsilon = 1 := χ.heckeEpsilon_eq_one_iff.mpr
    ⟨χ.toHeckeCharacter.finiteConductor_eq_top_of_unitaryIdealWeight_eq_one hw, hdeg⟩
  simp [heckeMellinConstant_def, hε, hw]

/-- `χ.heckeMellinConstant` vanishes if and only if either `χ.harmonicDegree ≠ 0` or
`χ.toHeckeCharacter.unitaryIdealWeight ≠ 1`. -/
@[simp]
theorem heckeMellinConstant_eq_zero_iff (χ : Grossencharacter K 𝔪) :
    χ.heckeMellinConstant = 0 ↔
      χ.harmonicDegree ≠ 0 ∨ χ.toHeckeCharacter.unitaryIdealWeight ≠ 1 := by
  classical
  have hne : (classNumber K : ℝ) * mellinConstant K ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (classNumber_ne_zero K)) (mellinConstant_ne_zero K)
  constructor
  · intro h
    by_contra! h'
    exact hne ((χ.heckeMellinConstant_of_unitaryIdealWeight_eq_one h'.2 h'.1).symm.trans h)
  · intro h
    rw [heckeMellinConstant_def, ite_eq_right_iff]
    intro ⟨hε, hw⟩
    obtain ⟨_, hdeg⟩ := χ.heckeEpsilon_eq_one_iff.mp hε
    exact False.elim (h.elim (· hdeg) (· hw))

/-- If `χ.heckeEpsilon = 0`, then `χ.heckeMellinConstant = 0`. -/
theorem heckeMellinConstant_eq_zero_of_heckeEpsilon_eq_zero (χ : Grossencharacter K 𝔪)
    (hε : χ.heckeEpsilon = 0) : χ.heckeMellinConstant = 0 := by
  classical
  simp [heckeMellinConstant_def, hε]

private def invIdealCharacter (χ : Grossencharacter K 𝔪) :
    idealsPrimeTo χ.toHeckeCharacter.unitaryModulus →* ℂˣ where
  toFun I := (χ.toHeckeCharacter.unitaryPart.idealCharacter I)⁻¹
  map_one' := by
    have h1 : χ.toHeckeCharacter.unitaryPart.idealCharacter
        (1 : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus) = 1 :=
      map_one χ.toHeckeCharacter.unitaryPart.idealCharacter
    simp [h1]
  map_mul' I J := by
    rw [unitaryPart_idealCharacter_mul, mul_inv]

private def invIdealCharacterHom (χ : Grossencharacter K 𝔪) (hε : χ.heckeEpsilon = 1)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c) :
    ClassGroup (𝓞 K) →* ℂˣ :=
  (idealsPrimeToClassGroup χ.toHeckeCharacter.unitaryModulus).liftOfRightInverse rep
    (fun c ↦ by simp [hrep c])
    ⟨χ.invIdealCharacter, by
      intro I hI
      have hI' : I ∈ (NumberFieldArithmetic.principalIdealAway K
          χ.toHeckeCharacter.unitaryModulus.support).range := by
        rw [NumberFieldArithmetic.range_principalIdealAway, MonoidHom.mem_ker,
          MonoidHom.comp_apply, Subgroup.subtype_apply, ← idealsPrimeToClassGroup_apply]
        exact hI
      obtain ⟨a, ha⟩ := hI'
      obtain ⟨hf, hdeg⟩ := χ.heckeEpsilon_eq_one_iff.mp hε
      let a' : primeToSubgroup χ.conductor :=
        ⟨(a : Kˣ), by simpa [χ.support_unitaryPart_eq_conductor] using a.property⟩
      have ha' := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm
        a' ((χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a').mpr a'.property)
      rw [χ.primitive.finiteCharacterK_eq_one_of_finitePart_eq_top (by rwa [finitePart_conductor]),
        χ.harmonicFactor_eq_one_of_harmonicDegree_eq_zero hdeg, Units.val_one, one_mul, norm_one,
        Complex.ofReal_one, mul_one] at ha'
      have hI_eq : I = ⟨toPrincipalIdeal (𝓞 K) K (a' : Kˣ),
          (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a').mpr a'.property⟩ :=
        ha.symm.trans (Subtype.ext (NumberFieldArithmetic.coe_principalIdealAway _ a))
      have hI_one : χ.toHeckeCharacter.unitaryPart.idealCharacter I = 1 :=
        Units.ext ((congrArg (fun X : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus ↦
          (χ.toHeckeCharacter.unitaryPart.idealCharacter X : ℂ)) hI_eq).trans ha'.symm)
      simp [invIdealCharacter, hI_one]⟩

@[simp]
private theorem invIdealCharacterHom_apply (χ : Grossencharacter K 𝔪) (hε : χ.heckeEpsilon = 1)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    (c : ClassGroup (𝓞 K)) :
    invIdealCharacterHom χ hε rep hrep c =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c))⁻¹ := (rfl)

private theorem invIdealCharacterHom_mk (χ : Grossencharacter K 𝔪) (hε : χ.heckeEpsilon = 1)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    (I : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus) :
    invIdealCharacterHom χ hε rep hrep (ClassGroup.mk K (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter I)⁻¹ := by
  rw [← idealsPrimeToClassGroup_apply]
  exact (idealsPrimeToClassGroup _).liftOfRightInverse_comp_apply rep _ _ I

private theorem mk0_mem_idealsPrimeTo_of_finiteConductor_eq_top (χ : Grossencharacter K 𝔪)
    (hcond : χ.toHeckeCharacter.finiteConductor = ⊤) (𝔟 : (Ideal (𝓞 K))⁰) :
    FractionalIdeal.mk0 K 𝔟 ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryModulus :=
  NumberFieldArithmetic.mk0_mem_idealsAway_iff_isPrimeTo.mpr
    (Ideal.isPrimeTo_iff.mpr ⟨nonZeroDivisors.coe_ne_zero 𝔟, fun w hw _ ↦
      w.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp (by simpa [hcond] using hw)))⟩)

private theorem invIdealCharacterHom_eq_one_iff (χ : Grossencharacter K 𝔪)
    (hε : χ.heckeEpsilon = 1)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c) :
    invIdealCharacterHom χ hε rep hrep = 1 ↔ χ.toHeckeCharacter.unitaryIdealWeight = 1 := by
  have hcond : χ.toHeckeCharacter.finiteConductor = ⊤ := (χ.heckeEpsilon_eq_one_iff.mp hε).1
  constructor
  · intro hφ
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    have hv_frac : FractionalIdeal.mk0 K
        ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ∈
        idealsPrimeTo χ.toHeckeCharacter.unitaryModulus :=
      mk0_mem_idealsPrimeTo_of_finiteConductor_eq_top χ hcond
        ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
    let Iv : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus := ⟨_, hv_frac⟩
    have hφv := DFunLike.congr_fun hφ (ClassGroup.mk K (Iv : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    rw [invIdealCharacterHom_mk, MonoidHom.one_apply, inv_eq_one] at hφv
    have hval := χ.toHeckeCharacter.unitaryIdealWeight_apply_of_mem_idealsPrimeTo hv_frac
    have hIv : (χ.toHeckeCharacter.unitaryPart.idealCharacter
        ⟨FractionalIdeal.mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩,
          hv_frac⟩ : ℂ) = 1 :=
      congrArg Units.val hφv
    rw [hIv] at hval
    simpa [v.ne_bot] using hval
  · intro hw
    refine MonoidHom.ext fun c ↦ ?_
    obtain ⟨𝔟, h𝔟⟩ := ClassGroup.mk0_surjective (R := 𝓞 K) c
    have h𝔟_frac : FractionalIdeal.mk0 K 𝔟 ∈
        idealsPrimeTo χ.toHeckeCharacter.unitaryModulus :=
      mk0_mem_idealsPrimeTo_of_finiteConductor_eq_top χ hcond 𝔟
    let I𝔟 : idealsPrimeTo χ.toHeckeCharacter.unitaryModulus := ⟨_, h𝔟_frac⟩
    have hval := χ.toHeckeCharacter.unitaryIdealWeight_apply_of_mem_idealsPrimeTo h𝔟_frac
    have hne : (𝔟 : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero 𝔟
    simp only [hw, UnitaryIdealWeight.val_one, MultiplicativeIdealWeight.one_apply, hne,
      ↓reduceIte] at hval
    have hI𝔟 : χ.toHeckeCharacter.unitaryPart.idealCharacter I𝔟 = 1 := Units.ext hval.symm
    rw [← h𝔟, ← ClassGroup.mk_mk0 K]
    exact (invIdealCharacterHom_mk χ hε rep hrep I𝔟).trans (inv_eq_one.mpr hI𝔟)

open scoped Classical in
/-- **Weighted class-sum formula for the constant term**: for any system of class representatives
`rep` prime to `χ.toHeckeCharacter.unitaryModulus`, `χ.heckeMellinConstant` equals
`(∑ c, χ_u(rep c)⁻¹) * (χ.heckeEpsilon * mellinConstant K)`. -/
theorem heckeMellinConstant_eq_sum_inv_idealCharacter_mul (χ : Grossencharacter K 𝔪)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c) :
    (χ.heckeMellinConstant : ℂ) =
      (∑ c : ClassGroup (𝓞 K),
          (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹) *
        (χ.heckeEpsilon * mellinConstant K) := by
  classical
  symm
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with hε | hε
  · rw [hε, zero_mul, mul_zero, χ.heckeMellinConstant_eq_zero_of_heckeEpsilon_eq_zero hε,
      Complex.ofReal_zero]
  let φ := invIdealCharacterHom χ hε rep hrep
  have hφ_eq := invIdealCharacterHom_eq_one_iff χ hε rep hrep
  have hsum_eq : (∑ c : ClassGroup (𝓞 K),
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹) =
      ∑ c : ClassGroup (𝓞 K), ((φ c : ℂˣ) : ℂ) :=
    Finset.sum_congr rfl fun c _ ↦ by simp [φ]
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
/-- Expanding the centered total Hecke Mellin kernel at a positive radius `0 < u` over a unit
fundamental domain `D` into the sum over `c : ClassGroup (𝓞 K)` of `χ_u(I_c)⁻¹` times the
centered per-class kernel `χ.heckeMellinKernel D I_c u - χ.heckeEpsilon * mellinConstant K`, for
any system of class representatives `I_c = rep c` prime to
`χ.toHeckeCharacter.unitaryModulus`. -/
theorem heckeMellinTotal_sub_heckeMellinConstant_eq_sum (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (rep : ClassGroup (𝓞 K) → idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    (hrep : ∀ c, ClassGroup.mk K (rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = c)
    {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinTotal D u - χ.heckeMellinConstant =
      ∑ c : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep c) u - χ.heckeEpsilon * mellinConstant K) := by
  have hconst := χ.heckeMellinConstant_eq_sum_inv_idealCharacter_mul rep hrep
  rw [χ.heckeMellinTotal_eq_sum hD rep hrep hu, hconst, Finset.sum_mul,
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
            χ.toHeckeCharacter.unitaryModulus).choose c) : ℂ)⁻¹ *
          χ.heckeMellinKernel D
            ((exists_classRep_idealsPrimeTo (K := K)
              χ.toHeckeCharacter.unitaryModulus).choose c) u :=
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
  obtain ⟨rep, hrep⟩ :=
    exists_classRep_idealsPrimeTo (K := K) χ.toHeckeCharacter.unitaryModulus
  have hexp : ∀ g : ClassGroup (𝓞 K), ∃ k > 0,
      (fun u ↦ χ.heckeMellinKernel D (rep g) u - χ.heckeEpsilon * mellinConstant K) =O[atTop]
        (fun u ↦ Real.exp (-k * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) :=
    fun g ↦ χ.exists_isBigO_heckeMellinKernel_sub_exp (rep g) hD
  choose k hk_pos hk_bigO using hexp
  let k₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty k
  have hk₀_pos : 0 < k₀ := (Finset.lt_inf'_iff _).mpr fun g _ ↦ hk_pos g
  have hk₀_le (g : ClassGroup (𝓞 K)) : k₀ ≤ k g := Finset.inf'_le _ (Finset.mem_univ g)
  refine ⟨k₀, hk₀_pos, ?_⟩
  have heq : (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) =ᶠ[atTop]
      fun u ↦ ∑ g : ClassGroup (𝓞 K),
        (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep g) : ℂ)⁻¹ *
          (χ.heckeMellinKernel D (rep g) u - χ.heckeEpsilon * mellinConstant K) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact χ.heckeMellinTotal_sub_heckeMellinConstant_eq_sum hD rep hrep hu
  refine (Asymptotics.IsBigO.fun_sum fun g _ ↦ ?_).congr' heq.symm EventuallyEq.rfl
  exact ((hk_bigO g).const_mul_left _).trans
    ((HurwitzKernelBounds.isBigO_exp_neg_mul_of_le (hk₀_le g)).comp_tendsto
      (tendsto_rpow_atTop (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))))

/-- Over a unit fundamental domain `D`, the centered total Hecke Mellin kernel decays faster than
every real power at `∞`. -/
theorem isBigO_heckeMellinTotal_sub_rpow (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) (r : ℝ) :
    (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) =O[atTop] (fun u ↦ u ^ r) := by
  obtain ⟨c, hc, h⟩ := χ.exists_isBigO_heckeMellinTotal_sub_exp hD
  exact isBigO_rpow_of_isBigO_exp_neg hc (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)) h r

/-! ### The `Re s > 1` unitary completed L-series and Mellin unfolding -/

open scoped Classical in
/-- **The `Re s > 1` unitary completed L-series** of a Grossencharacter `χ` at `s`
(Neukirch VII §8):
`(|d_K| N(𝔣₀)) ^ (s / 2) (∏_{w real} Γ_ℝ(s + P_w)) (∏_{w complex} Γ_ℂ(s + P_w / 2)) L(χ_u, s)`,
where `𝔣₀` and `χ_u` are the finite conductor and primitive unitary ideal weight of
`χ.toHeckeCharacter`, and `P_w = χ.harmonicExponent w`. -/
def unitaryCompletedSeries (χ : Grossencharacter K 𝔪) (s : ℂ) : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
    (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
    (∏ w : {w : InfinitePlace K // w.IsReal},
      Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
    (∏ w : {w : InfinitePlace K // w.IsComplex},
      Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
    LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s

open scoped Classical in
/-- Defining formula of `Grossencharacter.unitaryCompletedSeries`. -/
theorem unitaryCompletedSeries_def (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.unitaryCompletedSeries s =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm χ.toHeckeCharacter.finiteConductor : ℂ) ^ (s / 2) *
        (∏ w : {w : InfinitePlace K // w.IsReal},
          Gammaℝ (s + (χ.harmonicExponent w.val : ℂ))) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          Gammaℂ (s + (χ.harmonicExponent w.val : ℂ) / 2)) *
        LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
          s := (rfl)

/-- The `Re s > 1` unitary completed L-series depends only on the underlying Hecke character. -/
theorem unitaryCompletedSeries_congr {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ.unitaryCompletedSeries = ψ.unitaryCompletedSeries := by
  classical
  ext s
  simp only [unitaryCompletedSeries_def, h, harmonicExponent_congr h]

/-- The primitive presentation has the same `Re s > 1` unitary completed L-series. -/
@[simp]
theorem unitaryCompletedSeries_primitive (χ : Grossencharacter K 𝔪) :
    χ.primitive.unitaryCompletedSeries = χ.unitaryCompletedSeries :=
  unitaryCompletedSeries_congr χ.toHeckeCharacter_primitive

open scoped Classical in
/-- **Class-sum decomposition of the `Re s > 1` unitary completed L-series**: on `Re s > 1`,
`χ.unitaryCompletedSeries s` equals the sum over `c : ClassGroup (𝓞 K)` of the partial completions
`χ.unitaryPartialCompletion (rep c) s` for any system of ideal class representatives `rep`. -/
theorem unitaryCompletedSeries_eq_sum (χ : Grossencharacter K 𝔪)
    (rep : ClassGroup (𝓞 K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hrep : ∀ c, ClassGroup.mk K (rep c) = c) {s : ℂ} (hs : 1 < s.re) :
    χ.unitaryCompletedSeries s = ∑ c : ClassGroup (𝓞 K), χ.unitaryPartialCompletion (rep c) s := by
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
  simp_rw [unitaryCompletedSeries_def, unitaryPartialCompletion_def, ← Finset.mul_sum,
    hsum_classes]

open scoped Classical in
/-- **Mellin-transform representation of the centered total kernel (`HasMellin` form)**:
for any unit fundamental domain `D` and `Re s > 1`, `χ.heckeMellinTotal D u -
χ.heckeMellinConstant` has Mellin transform at `s / 2 + Tr(p) / (2 [K : ℚ])` equal to
`χ.unitaryCompletedSeries s`. -/
theorem hasMellin_heckeMellinTotal_sub (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant)
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))
      (χ.unitaryCompletedSeries s) := by
  obtain ⟨rep, hrep⟩ :=
    exists_classRep_idealsPrimeTo (K := K) χ.toHeckeCharacter.unitaryModulus
  have hsum := HasMellin.finsetSum (t := (Finset.univ : Finset (ClassGroup (𝓞 K)))) fun c _ ↦
    χ.hasMellin_inv_mul_heckeMellinKernel_sub hD (rep c).property hs
  have hterm_eq (c : ClassGroup (𝓞 K)) :
      (χ.toHeckeCharacter.unitaryPart.idealCharacter
        ⟨(rep c : (FractionalIdeal (𝓞 K)⁰ K)ˣ), (rep c).property⟩ : ℂ) =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ) := rfl
  simp_rw [hterm_eq] at hsum
  have heq : EqOn (fun u ↦ ∑ c : ClassGroup (𝓞 K),
      (χ.toHeckeCharacter.unitaryPart.idealCharacter (rep c) : ℂ)⁻¹ *
        (χ.heckeMellinKernel D (rep c) u - χ.heckeEpsilon * mellinConstant K))
      (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant) (Ioi 0) :=
    fun u hu ↦ (χ.heckeMellinTotal_sub_heckeMellinConstant_eq_sum hD rep hrep hu).symm
  rw [← χ.unitaryCompletedSeries_eq_sum (fun c ↦ rep c) hrep hs] at hsum
  exact (TauCeti.hasMellin_congr heq).mp hsum

open scoped Classical in
/-- **Mellin-transform representation of the centered total kernel (`mellin` form)**,
Neukirch VII §8: for any unit fundamental domain `D` and `Re s > 1`,
`χ.unitaryCompletedSeries s` equals the Mellin transform of
`χ.heckeMellinTotal D u - χ.heckeMellinConstant` at `s / 2 + Tr(p) / (2 [K : ℚ])`. -/
theorem unitaryCompletedSeries_eq_mellin (χ : Grossencharacter K 𝔪)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {s : ℂ} (hs : 1 < s.re) :
    χ.unitaryCompletedSeries s =
      mellin (fun u ↦ χ.heckeMellinTotal D u - χ.heckeMellinConstant)
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) :=
  (χ.hasMellin_heckeMellinTotal_sub hD hs).2.symm

end TauCeti.LFunctions.Grossencharacter
