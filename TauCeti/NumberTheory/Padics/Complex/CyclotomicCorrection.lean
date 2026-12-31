/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.PrincipalPartPow
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# The Teichmüller and principal parts of the cyclotomic character

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)` and let
`χ : G_K → ℤ_pˣ` be the cyclotomic character. Put `q = p` for odd `p` and `q = 4` for `p = 2`.
Every `p`-adic unit is uniquely `x = ω(x) ⟨x⟩` with `ω(x)` a root of unity of order dividing
`φ(q)` and `⟨x⟩ ∈ 1 + qℤ_p`, so `χ = ω χ⁽¹⁾` splits as the product of

* its *Teichmüller part* `ω = ω ∘ χ : G_K → μ_{φ(q)}`, which is locally constant, and
* its *principal part* `χ⁽¹⁾ = ⟨χ⟩ : G_K → 1 + qℤ_p`.

The kernel of `χ⁽¹⁾` is the subgroup `G_{K_∞}` fixing the cyclotomic `ℤ_p`-extension `K_∞` of `K`.

As `ω` is locally constant with values in `ℚ_p ⊆ K`, Hilbert 90 for the infinite Galois extension
`PadicAlgCl p / K` writes it as a coboundary: there is a nonzero `π ∈ PadicAlgCl p` with
`σ(π) = ω(σ) π` for every `σ ∈ G_K`, and `π` is unique up to `Kˣ`. This is Fontaine's `π_t`, which
untwists the period `t` of `B_dR⁺` to `t′ = t / π_t`, on which `G_K` acts through `χ⁽¹⁾`
(`TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_mul_inv`). If `K` contains the `q`-th roots of
unity then `ω` is trivial and `π = 1` will do.

## Main definitions

* `TauCeti.padicAlgClCyclotomicTeichmullerCharacter p K`: the Teichmüller part `ω` of `χ`.
* `TauCeti.padicAlgClCyclotomicPrincipalCharacter p K`: the principal part `χ⁽¹⁾ = ⟨χ⟩` of `χ`.
* `TauCeti.IsCyclotomicCorrection K π`: `π ≠ 0` and `σ(π) = ω(σ) π` for every `σ ∈ G_K`.

## Main results

* `TauCeti.padicAlgClCyclotomicTeichmullerCharacter_mul_padicAlgClCyclotomicPrincipalCharacter`:
  `ω χ⁽¹⁾ = χ`.
* `TauCeti.isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter`: `ω` is locally constant.
* `TauCeti.padicAlgClCyclotomicPrincipalCharacter_mem_unitsPrincipal`: `χ⁽¹⁾` takes values in
  `1 + qℤ_p`.
* `TauCeti.exists_isCyclotomicCorrection`: `π_t` exists, by Hilbert 90.
* `TauCeti.IsCyclotomicCorrection.exists_eq_algebraMap_mul`: `π_t` is unique up to `Kˣ`.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), §2.1, p. 296 and §2.3, p. 306.
-/

public section

namespace TauCeti

section Characters

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra K (PadicAlgCl p)]

/-- **The Teichmüller part `ω` of the cyclotomic character** on `G_K = Gal(PadicAlgCl p / K)`: the
root of unity `ω(χ(σ))` lifting `χ(σ) mod q`, where `q = p` for odd `p` and `q = 4` for `p = 2`. -/
noncomputable def padicAlgClCyclotomicTeichmullerCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* ℤ_[p]ˣ :=
  ⟨(padicUnitsSection p).comp ((PadicInt.unitsToZModPow (padicUnitsDepth p)).toMonoidHom.comp
    (padicAlgClContinuousCyclotomicCharacter p K).toMonoidHom),
    (continuous_of_discreteTopology (f := padicUnitsSection p)).comp <|
      (PadicInt.unitsToZModPow (padicUnitsDepth p)).continuous.comp
        (padicAlgClContinuousCyclotomicCharacter p K).continuous⟩

/-- **The principal part `χ⁽¹⁾ = ⟨χ⟩` of the cyclotomic character** on
`G_K = Gal(PadicAlgCl p / K)`, with values in `1 + qℤ_p`, where `q = p` for odd `p` and `q = 4`
for `p = 2`. -/
noncomputable def padicAlgClCyclotomicPrincipalCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* ℤ_[p]ˣ :=
  ⟨(padicUnitsPrincipalPartPow p 1).comp (padicAlgClContinuousCyclotomicCharacter p K).toMonoidHom,
    (continuous_padicUnitsPrincipalPartPow 1).comp
      (padicAlgClContinuousCyclotomicCharacter p K).continuous⟩

variable {p K}

/-- `ω(σ)` is the root of unity lifting `χ(σ) mod q`. -/
theorem padicAlgClCyclotomicTeichmullerCharacter_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ = padicUnitsSection p
      (PadicInt.unitsToZModPow (padicUnitsDepth p)
        (padicAlgClContinuousCyclotomicCharacter p K σ)) :=
  (rfl)

/-- `χ⁽¹⁾(σ)` is the principal part `⟨χ(σ)⟩` of `χ(σ)`. -/
theorem padicAlgClCyclotomicPrincipalCharacter_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ =
      padicUnitsPrincipalPartPow p 1 (padicAlgClContinuousCyclotomicCharacter p K σ) :=
  (rfl)

/-- **`χ = ω χ⁽¹⁾`**: the cyclotomic character is the product of its Teichmüller and principal
parts. -/
@[simp]
theorem padicAlgClCyclotomicTeichmullerCharacter_mul_padicAlgClCyclotomicPrincipalCharacter
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ * padicAlgClCyclotomicPrincipalCharacter p K σ =
      padicAlgClContinuousCyclotomicCharacter p K σ :=
  padicUnitsSection_mul_padicUnitsPrincipalPartPow_one _

/-- The principal part `χ⁽¹⁾` of the cyclotomic character takes values in `1 + qℤ_p`. -/
theorem padicAlgClCyclotomicPrincipalCharacter_mem_unitsPrincipal
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ ∈ unitsPrincipal p (padicUnitsDepth p) :=
  padicUnitsPrincipalPartPow_mem_unitsPrincipal 1 _

/-- The Teichmüller part `ω` of the cyclotomic character takes values in the roots of unity of
order dividing `φ(q)`. -/
theorem padicAlgClCyclotomicTeichmullerCharacter_pow_totient
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ ^ (p ^ padicUnitsDepth p).totient = 1 :=
  padicUnitsSection_pow_totient _

/-- The Teichmüller part `ω` of the cyclotomic character is locally constant. -/
theorem isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter :
    IsLocallyConstant (padicAlgClCyclotomicTeichmullerCharacter p K) :=
  (IsLocallyConstant.of_discrete (padicUnitsSection p)).comp_continuous <|
    (PadicInt.unitsToZModPow (padicUnitsDepth p)).continuous.comp
      (padicAlgClContinuousCyclotomicCharacter p K).continuous

end Characters

section Correction

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Fontaine's `π_t`.** A *cyclotomic correction* over `K` is a nonzero `π ∈ PadicAlgCl p` on
which `G_K = Gal(PadicAlgCl p / K)` acts through the Teichmüller part `ω` of the cyclotomic
character: `σ(π) = ω(σ) π`. It exists (`TauCeti.exists_isCyclotomicCorrection`) and is unique up
to `Kˣ` (`TauCeti.IsCyclotomicCorrection.exists_eq_algebraMap_mul`). -/
structure IsCyclotomicCorrection (π : PadicAlgCl p) : Prop where
  /-- A cyclotomic correction is nonzero. -/
  ne_zero : π ≠ 0
  /-- `σ(π) = ω(σ) π` for every `σ ∈ G_K`. -/
  apply_eq (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : σ π = algebraMap ℚ_[p] (PadicAlgCl p)
    ((padicAlgClCyclotomicTeichmullerCharacter p K σ : ℤ_[p]) : ℚ_[p]) * π

/-- **Existence of `π_t`**, by Hilbert 90: the locally constant character `ω` has values in
`ℚ_p ⊆ K`, so it is realized on a line of `PadicAlgCl p`. -/
theorem exists_isCyclotomicCorrection : ∃ π : PadicAlgCl p, IsCyclotomicCorrection K π := by
  have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
  let ι := Units.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toMonoidHom
  obtain ⟨π, hπ, h⟩ := exists_ne_zero_forall_apply_eq_algebraMap_mul_of_isLocallyConstant
    (ι.comp (padicAlgClCyclotomicTeichmullerCharacter p K).toMonoidHom)
    (isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter.comp ι)
  exact ⟨π, hπ, fun σ ↦ (h σ).trans (by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p)]; rfl)⟩

variable {K}

/-- **Uniqueness of `π_t`**: two cyclotomic corrections over `K` differ by a nonzero element
of `K`. -/
theorem IsCyclotomicCorrection.exists_eq_algebraMap_mul {π π' : PadicAlgCl p}
    (hπ : IsCyclotomicCorrection K π) (hπ' : IsCyclotomicCorrection K π') :
    ∃ a : K, a ≠ 0 ∧ π' = algebraMap K (PadicAlgCl p) a * π := by
  have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (π' / π)).2 fun σ ↦ by
    rw [map_div₀, hπ.apply_eq σ, hπ'.apply_eq σ, mul_div_mul_left _ _ (by simp)]
  refine ⟨a, fun h ↦ hπ'.ne_zero ?_, ?_⟩
  · simpa [h, hπ.ne_zero] using ha.symm
  · rw [ha, div_mul_cancel₀ _ hπ.ne_zero]

omit [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- A nonzero multiple of a cyclotomic correction by an element of `K` is a cyclotomic
correction. -/
theorem IsCyclotomicCorrection.algebraMap_mul {π : PadicAlgCl p} (hπ : IsCyclotomicCorrection K π)
    {a : K} (ha : a ≠ 0) : IsCyclotomicCorrection K (algebraMap K (PadicAlgCl p) a * π) :=
  ⟨mul_ne_zero ((map_ne_zero _).2 ha) hπ.ne_zero, fun σ ↦ by
    rw [map_mul, AlgEquiv.commutes, hπ.apply_eq σ, mul_left_comm]⟩

end Correction

end TauCeti
