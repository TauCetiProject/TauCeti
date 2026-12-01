/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Grossencharacter.MellinKernel.Basic
public import TauCeti.NumberTheory.LFunctions.Grossencharacter.Theta.Scaling
import TauCeti.Algebra.Group.Units.Countable
import TauCeti.NumberTheory.LFunctions.Theta.Surface.FundamentalDomain
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Changing the ideal in a Hecke Mellin kernel

Multiplying the ideal by `(a)` translates the domain of surface parameters by the norm-one
part of `(|a|_w²)_w`. The change in lattice covolume absorbs the radial part, so the radius
itself is unchanged. The centered integral picks up the unitary ideal character at `(a)`,
which cancels against the inverse ideal-character weight in a sum over classes.

The normalization is that of J. Neukirch, *Algebraic Number Theory*, Chapter VII, (8.2)–(8.3).
-/

public section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.Units Set
open scoped NumberField TauCeti.LFunctions nonZeroDivisors

namespace TauCeti.LFunctions.Grossencharacter

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-- Multiplying an ideal by `(a)` scales the radial coordinate of its Mellin kernel by the
square of the absolute field norm of `a`. -/
theorem heckeScale_toPrincipalIdeal_mul (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : Kˣ) :
    χ.heckeScale (toPrincipalIdeal (𝓞 K) K a * J) =
      (mixedEmbedding.norm (mixedEmbedding K (a : K))) ^ 2 * χ.heckeScale J := by
  classical
  simp only [heckeScale_def, covolume_idealLattice, Units.val_mul, map_mul, coe_toPrincipalIdeal,
    FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_abs, norm_eq_norm]
  ring

private theorem surfaceScale_principal_mul (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : Kˣ) (x : realSpace K) {u : ℝ} (hu : 0 < u) :
    let z : realSpace K := fun w ↦ normAtPlace w (mixedEmbedding K (a : K)) ^ 2
    z * surfaceScale x (u / χ.heckeScale (toPrincipalIdeal (𝓞 K) K a * J)) =
      surfaceScale (surfacePart z * x) (u / χ.heckeScale J) := by
  intro z
  have hz (w : InfinitePlace K) : 0 < z w := by
    dsimp only [z]
    rw [normAtPlace_apply]
    exact pow_pos (InfinitePlace.pos_iff.mpr a.ne_zero) _
  have hNz : archNorm z = (mixedEmbedding.norm (mixedEmbedding K (a : K))) ^ 2 := by
    rw [← archNorm_normAtAllPlaces, ← map_pow]
    rfl
  have hN := archNorm_pos hz
  have hrad : u / (archNorm z * χ.heckeScale J) = (archNorm z)⁻¹ * (u / χ.heckeScale J) := by
    rw [div_mul_eq_div_div, div_eq_inv_mul u (archNorm z), mul_div_assoc]
  rw [heckeScale_toPrincipalIdeal_mul, ← hNz, hrad]
  ext w
  simp only [Pi.mul_apply, surfaceScale_apply, surfacePart_apply _ hN.le]
  rw [Real.mul_rpow (inv_nonneg.mpr hN.le) (div_nonneg hu.le (χ.heckeScale_pos J).le),
    Real.inv_rpow hN.le]
  ring

/-- The Hecke Mellin kernel is independent of the choice of unit fundamental domain at each
positive radius. -/
theorem heckeMellinKernel_eq_of_isUnitFundamentalDomain (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {D D' : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) (hD' : IsUnitFundamentalDomain K D') {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinKernel D J u = χ.heckeMellinKernel D' J u := by
  apply sub_left_injective (b := χ.heckeEpsilon * mellinConstant K)
  dsimp only
  rw [χ.heckeMellinKernel_sub_eq_integral_scaled J hD hu,
    χ.heckeMellinKernel_sub_eq_integral_scaled J hD' hu]
  congr 1
  refine hD.isFundamentalDomain_surface.setIntegral_eq hD'.isFundamentalDomain_surface ?_
  intro g x
  induction g using QuotientGroup.induction_on with
  | H v =>
    simp only [coe_mk_smul_normOneSurface, surfaceScale_unitScale, mul_sub,
      archWeight_mul_heckeTheta_unitScale, archWeight_mul_heckeEpsilon]

-- The centered change of variables first translates the surface domain.
private theorem heckeMellinKernel_toPrincipalIdeal_mul_translate (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : primeToSubgroup χ.conductor)
    (ha : toPrincipalIdeal (𝓞 K) K (a : Kˣ) ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryModulus)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {u : ℝ} (hu : 0 < u) :
    let z : realSpace K := fun w ↦ normAtPlace w (mixedEmbedding K (a : Kˣ)) ^ 2
    χ.heckeMellinKernel D (toPrincipalIdeal (𝓞 K) K (a : Kˣ) * J) u -
        χ.heckeEpsilon * mellinConstant K =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨_, ha⟩ : ℂ) *
        (χ.heckeMellinKernel ((surfacePart z * ·) '' D) J u -
          χ.heckeEpsilon * mellinConstant K) := by
  intro z
  have hz (w : InfinitePlace K) : 0 < z w := by
    dsimp only [z]
    rw [normAtPlace_apply]
    exact pow_pos (InfinitePlace.pos_iff.mpr (a : Kˣ).ne_zero) _
  let c : normOneSurface K := ⟨surfacePart z, surfacePart_mem_normOneSurface hz⟩
  have hpre : surfaceMul c ⁻¹' (Subtype.val ⁻¹' ((surfacePart z * ·) '' D)) =
      Subtype.val ⁻¹' D := by
    ext x
    simp only [mem_preimage, surfaceMul_apply]
    refine (Function.Injective.mem_set_image fun a₁ a₂ ha₁₂ ↦ funext fun w ↦ ?_)
    exact mul_left_cancel₀ ((mem_normOneSurface.mp c.property).1 w).ne' (congrFun ha₁₂ w)
  rw [χ.heckeMellinKernel_sub_eq_integral_scaled _ hD hu,
    χ.heckeMellinKernel_sub_eq_integral_scaled J (hD.mul c.property) hu]
  let I := toPrincipalIdeal (𝓞 K) K (a : Kˣ) * J
  let m : ℂ := χ.toHeckeCharacter.unitaryPart.idealCharacter ⟨_, ha⟩
  let g (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : normOneSurface K) : ℂ :=
    let y := surfaceScale (x : realSpace K) (u / χ.heckeScale J)
    (χ.archWeight y : ℂ) * (χ.heckeTheta J y - χ.heckeEpsilon)
  have hintegrand (x : normOneSurface K) : g I x = m * g J (surfaceMul c x) := by
    simpa only [g, I, m, surfaceMul_apply, c, z, ← Pi.mul_def,
      surfaceScale_principal_mul χ J (a : Kˣ) _ hu] using
      χ.archWeight_mul_heckeTheta_toPrincipalIdeal_mul_sub_heckeEpsilon J a ha
        (surfaceScale (x : realSpace K) (u / χ.heckeScale I))
  rw [integral_congr_ae (Filter.Eventually.of_forall hintegrand), integral_const_mul, ← hpre,
    (measurePreserving_surfaceMul c).setIntegral_preimage_emb (surfaceMul c).measurableEmbedding
      (g J)]
  ring

/-- The unitary modulus of `χ.toHeckeCharacter` has the same prime support as `χ.conductor`. -/
theorem support_unitaryPart_eq_conductor (χ : Grossencharacter K 𝔪) :
    χ.toHeckeCharacter.unitaryModulus.support = χ.conductor.support := by
  ext v
  rw [HeckeCharacter.mem_support_unitaryModulus_iff, Modulus.mem_support_iff,
    χ.finitePart_conductor]

/-- The group of fractional ideals prime to `χ.toHeckeCharacter.unitaryModulus` equals
`idealsPrimeTo χ.conductor`. -/
theorem idealsPrimeTo_unitaryPart_eq_conductor (χ : Grossencharacter K 𝔪) :
    idealsPrimeTo χ.toHeckeCharacter.unitaryModulus = idealsPrimeTo χ.conductor := by
  simp only [idealsPrimeTo, χ.support_unitaryPart_eq_conductor]

/-- A principal ideal `(a)` is prime to `χ.toHeckeCharacter.unitaryModulus` exactly when `a` is a
unit at all primes dividing `χ.conductor`. -/
theorem toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff (χ : Grossencharacter K 𝔪) (a : Kˣ) :
    toPrincipalIdeal (𝓞 K) K a ∈ idealsPrimeTo χ.toHeckeCharacter.unitaryModulus ↔
      a ∈ primeToSubgroup χ.conductor := by
  rw [χ.idealsPrimeTo_unitaryPart_eq_conductor, idealsPrimeTo]
  exact NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff

/-- For a unit `a` away from `χ.toHeckeCharacter.unitaryModulus.support`, its principal ideal away
from that support equals `toPrincipalIdeal (𝓞 K) K a` in
`idealsPrimeTo χ.toHeckeCharacter.unitaryModulus`. -/
theorem principalIdealAway_eq_toPrincipalIdeal_unitaryPart (χ : Grossencharacter K 𝔪)
    (a : primeToSubgroup χ.toHeckeCharacter.unitaryModulus) :
    NumberFieldArithmetic.principalIdealAway (R := 𝓞 K) K
        χ.toHeckeCharacter.unitaryModulus.support a =
      ⟨toPrincipalIdeal (𝓞 K) K (a : Kˣ),
        (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a).mpr
          (by simpa [χ.support_unitaryPart_eq_conductor] using a.property)⟩ :=
  Subtype.ext (NumberFieldArithmetic.coe_principalIdealAway _ a)

/-- The Hecke Mellin kernel at `(a)J` is the kernel at `J` multiplied by the unitary
character value at `(a)`. This factor cancels against the inverse character weight in a class
sum. -/
theorem heckeMellinKernel_toPrincipalIdeal_mul (χ : Grossencharacter K 𝔪)
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : primeToSubgroup χ.conductor)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D) {u : ℝ} (hu : 0 < u) :
    χ.heckeMellinKernel D (toPrincipalIdeal (𝓞 K) K (a : Kˣ) * J) u =
      (χ.toHeckeCharacter.unitaryPart.idealCharacter
        ⟨_, (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a).mpr a.property⟩ : ℂ) *
        χ.heckeMellinKernel D J u := by
  have ha := (χ.toPrincipalIdeal_mem_idealsPrimeTo_unitaryPart_iff a).mpr a.property
  let z : realSpace K := fun w ↦ normAtPlace w (mixedEmbedding K (a : Kˣ)) ^ 2
  have hz (w : InfinitePlace K) : 0 < z w := by
    dsimp only [z]
    rw [normAtPlace_apply]
    exact pow_pos (InfinitePlace.pos_iff.mpr (a : Kˣ).ne_zero) _
  have h := χ.heckeMellinKernel_toPrincipalIdeal_mul_translate J a ha hD hu
  dsimp only at h
  rw [χ.heckeMellinKernel_eq_of_isUnitFundamentalDomain J
    (hD.mul (surfacePart_mem_normOneSurface hz)) hD hu] at h
  rcases χ.heckeEpsilon_eq_zero_or_eq_one with he | he
  · simpa only [he, zero_mul, sub_zero] using h
  · obtain ⟨hf, hd⟩ := χ.heckeEpsilon_eq_one_iff.mp he
    have hχ := χ.finiteCharacterK_mul_harmonicFactor_eq_unitaryPart_idealCharacter_mul_norm a ha
    rw [χ.primitive.finiteCharacterK_eq_one_of_finitePart_eq_top
      (by rwa [finitePart_conductor]), χ.harmonicFactor_eq_one_of_harmonicDegree_eq_zero hd,
      Units.val_one, one_mul, norm_one, Complex.ofReal_one, mul_one] at hχ
    rw [← hχ, one_mul] at h ⊢
    exact sub_left_injective h

end TauCeti.LFunctions.Grossencharacter
