/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.ZpExtension
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.PrincipalPartPow
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# The Teichmüller and principal parts of the cyclotomic character

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`, let `G_K = Gal(PadicAlgCl p / K)` and let
`χ : G_K → ℤ_pˣ` be the cyclotomic character. Put `q = p` for odd `p` and `q = 4` for `p = 2`.
Every `p`-adic unit is uniquely `x = ω(x) ⟨x⟩` with `ω(x)` a root of unity of order dividing
`φ(q)` (`TauCeti.padicUnitsTeichmullerPart`) and `⟨x⟩ ∈ 1 + qℤ_p`
(`TauCeti.padicUnitsPrincipalPartPow p 1`), so `χ = ω χ⁽¹⁾` splits as the product of

* its *Teichmüller part* `ω = ω ∘ χ : G_K → μ_{φ(q)}`, which is locally constant, and
* its *principal part* `χ⁽¹⁾ = ⟨χ⟩ : G_K → 1 + qℤ_p`.

These are the characters `TauCeti.cyclotomicTeichmullerCharacter` and
`TauCeti.cyclotomicPrincipalCharacter` of `Gal(K(μ_{p^∞}) / K)`, composed with the restriction
`G_K → Gal(K(μ_{p^∞}) / K)` (`AlgEquiv.cyclotomicTeichmullerCharacter_restrictNormalHom` and
`AlgEquiv.cyclotomicPrincipalCharacter_restrictNormalHom`).
`χ⁽¹⁾(σ) = 1` exactly when `χ(σ)` has finite order, so the kernel of `χ⁽¹⁾` is the subgroup of
`G_K` fixing the field `TauCeti.cyclotomicZpExtension p K (PadicAlgCl p)`
(`TauCeti.ker_padicAlgClCyclotomicPrincipalCharacter`). When `χ⁽¹⁾` is nontrivial, for instance
for `K/ℚ_p` finite, this field is the cyclotomic `ℤ_p`-extension `K_∞` of `K`
(`TauCeti.nonempty_zpExtension_cyclotomicZpExtension_iff`), and the kernel is `G_{K_∞}`.

As `ω` is locally constant with values in `ℚ_p ⊆ K`, Hilbert 90 for the infinite Galois extension
`PadicAlgCl p / K` writes it as a coboundary: there is a nonzero `π ∈ PadicAlgCl p` with
`σ(π) = ω(σ) π` for every `σ ∈ G_K`, and `π` is unique up to `Kˣ`. This is Fontaine's `π_t`, which
untwists the period `t` of `B_dR⁺` to `t′ = t / π_t`, on which `G_K` acts through `χ⁽¹⁾`
(`TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_mul_toBDeRhamPlus_inv`). The choice `π = 1` is a
cyclotomic correction exactly when `ω` is trivial on `G_K`
(`TauCeti.isCyclotomicCorrection_one_iff`), that is, when every `χ(σ)` lies in `1 + qℤ_p`
(`AlgEquiv.padicAlgClCyclotomicTeichmullerCharacter_eq_one_iff`).

## Main definitions

* `TauCeti.padicAlgClCyclotomicTeichmullerCharacter p K`: the Teichmüller part `ω` of `χ`.
* `TauCeti.padicAlgClCyclotomicPrincipalCharacter p K`: the principal part `χ⁽¹⁾ = ⟨χ⟩` of `χ`.
* `TauCeti.IsCyclotomicCorrection K π`: `π ≠ 0` and `σ(π) = ω(σ) π` for every `σ ∈ G_K`.

## Main results

* `AlgEquiv.padicAlgClCyclotomicTeichmullerCharacter_mul_padicAlgClCyclotomicPrincipalCharacter`:
  `ω χ⁽¹⁾ = χ`.
* `AlgEquiv.unitsToZModPow_padicAlgClCyclotomicTeichmullerCharacter`: `ω(σ) ≡ χ(σ) mod q`, and
  `AlgEquiv.padicAlgClCyclotomicTeichmullerCharacter_eq_one_iff`: `ω(σ) = 1` exactly when
  `χ(σ) ∈ 1 + qℤ_p`.
* `TauCeti.isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter`: `ω` is locally constant.
* `AlgEquiv.padicAlgClCyclotomicPrincipalCharacter_mem_unitsPrincipal`: `χ⁽¹⁾` takes values in
  `1 + qℤ_p`; it agrees with `χ` at `σ` exactly when `χ(σ) ∈ 1 + qℤ_p`, by
  `AlgEquiv.padicAlgClCyclotomicPrincipalCharacter_eq_padicAlgClContinuousCyclotomicCharacter_iff`.
* `AlgEquiv.padicAlgClCyclotomicPrincipalCharacter_eq_one_iff` and
  `TauCeti.ker_padicAlgClCyclotomicPrincipalCharacter`: the kernel of `χ⁽¹⁾`.
* `AlgEquiv.cyclotomicTeichmullerCharacter_restrictNormalHom` and
  `AlgEquiv.cyclotomicPrincipalCharacter_restrictNormalHom`: `ω` and `χ⁽¹⁾` factor through the
  characters of `Gal(K(μ_{p^∞}) / K)`.
* `TauCeti.exists_isCyclotomicCorrection`: `π_t` exists, by Hilbert 90.
* `TauCeti.IsCyclotomicCorrection.exists_eq_algebraMap_mul`: `π_t` is unique up to `Kˣ`.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §2.1, p. 296 and §2.3, p. 306.
-/

public section

namespace TauCeti

section Characters

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra K (PadicAlgCl p)]

/-- **The Teichmüller part `ω` of the cyclotomic character** on `G_K = Gal(PadicAlgCl p / K)`: the
root of unity `ω(χ(σ))` lifting `χ(σ) mod q`, where `q = p` for odd `p` and `q = 4` for `p = 2`. -/
noncomputable def padicAlgClCyclotomicTeichmullerCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* ℤ_[p]ˣ :=
  ⟨(padicUnitsTeichmullerPart p).comp (padicAlgClContinuousCyclotomicCharacter p K).toMonoidHom,
    (continuous_padicUnitsTeichmullerPart p).comp
      (padicAlgClContinuousCyclotomicCharacter p K).continuous⟩

/-- **The principal part `χ⁽¹⁾ = ⟨χ⟩` of the cyclotomic character** on
`G_K = Gal(PadicAlgCl p / K)`, with values in `1 + qℤ_p`, where `q = p` for odd `p` and `q = 4`
for `p = 2`. -/
noncomputable def padicAlgClCyclotomicPrincipalCharacter :
    (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →ₜ* ℤ_[p]ˣ :=
  ⟨(padicUnitsPrincipalPartPow p 1).comp (padicAlgClContinuousCyclotomicCharacter p K).toMonoidHom,
    (continuous_padicUnitsPrincipalPartPow 1).comp
      (padicAlgClContinuousCyclotomicCharacter p K).continuous⟩

end Characters

end TauCeti

namespace AlgEquiv

open TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra K (PadicAlgCl p)]

/-- `ω(σ)` is the Teichmüller part of `χ(σ)`. -/
theorem padicAlgClCyclotomicTeichmullerCharacter_apply
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ =
      padicUnitsTeichmullerPart p (padicAlgClContinuousCyclotomicCharacter p K σ) :=
  (rfl)

/-- `χ⁽¹⁾(σ)` is the principal part `⟨χ(σ)⟩` of `χ(σ)`. -/
theorem padicAlgClCyclotomicPrincipalCharacter_apply
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ =
      padicUnitsPrincipalPartPow p 1 (padicAlgClContinuousCyclotomicCharacter p K σ) :=
  (rfl)

/-- **`ω(σ) ≡ χ(σ) mod q`**: the Teichmüller part lifts the reduction of `χ(σ)` modulo `q`. -/
@[simp]
theorem unitsToZModPow_padicAlgClCyclotomicTeichmullerCharacter
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    PadicInt.unitsToZModPow (padicUnitsDepth p) (padicAlgClCyclotomicTeichmullerCharacter p K σ) =
      PadicInt.unitsToZModPow (padicUnitsDepth p)
        (padicAlgClContinuousCyclotomicCharacter p K σ) := by
  rw [σ.padicAlgClCyclotomicTeichmullerCharacter_apply, unitsToZModPow_padicUnitsTeichmullerPart]

/-- **`χ = ω χ⁽¹⁾`**: the cyclotomic character is the product of its Teichmüller and principal
parts. -/
@[simp]
theorem padicAlgClCyclotomicTeichmullerCharacter_mul_padicAlgClCyclotomicPrincipalCharacter
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ * padicAlgClCyclotomicPrincipalCharacter p K σ =
      padicAlgClContinuousCyclotomicCharacter p K σ := by
  rw [σ.padicAlgClCyclotomicTeichmullerCharacter_apply,
    σ.padicAlgClCyclotomicPrincipalCharacter_apply,
    padicUnitsTeichmullerPart_mul_padicUnitsPrincipalPartPow_one]

/-- The Teichmüller part `ω(σ)` is trivial exactly when `χ(σ)` is a principal unit, in
`1 + qℤ_p`. -/
theorem padicAlgClCyclotomicTeichmullerCharacter_eq_one_iff
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ = 1 ↔
      padicAlgClContinuousCyclotomicCharacter p K σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [σ.padicAlgClCyclotomicTeichmullerCharacter_apply, padicUnitsTeichmullerPart_eq_one_iff]

/-- The Teichmüller part `ω` of the cyclotomic character takes values in the roots of unity of
order dividing `φ(q)`. -/
theorem padicAlgClCyclotomicTeichmullerCharacter_pow_totient
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicTeichmullerCharacter p K σ ^ (p ^ padicUnitsDepth p).totient = 1 := by
  rw [σ.padicAlgClCyclotomicTeichmullerCharacter_apply, padicUnitsTeichmullerPart_pow_totient]

/-- The principal part `χ⁽¹⁾` of the cyclotomic character takes values in `1 + qℤ_p`. -/
theorem padicAlgClCyclotomicPrincipalCharacter_mem_unitsPrincipal
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [σ.padicAlgClCyclotomicPrincipalCharacter_apply]
  exact padicUnitsPrincipalPartPow_mem_unitsPrincipal 1 _

/-- The principal part `χ⁽¹⁾(σ)` is `χ(σ)` exactly when `χ(σ)` is already a principal unit, in
`1 + qℤ_p`. -/
theorem padicAlgClCyclotomicPrincipalCharacter_eq_padicAlgClContinuousCyclotomicCharacter_iff
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ = padicAlgClContinuousCyclotomicCharacter p K σ ↔
      padicAlgClContinuousCyclotomicCharacter p K σ ∈ unitsPrincipal p (padicUnitsDepth p) := by
  rw [σ.padicAlgClCyclotomicPrincipalCharacter_apply, padicUnitsPrincipalPartPow_one_eq_self_iff]

/-- The principal part `χ⁽¹⁾(σ)` is trivial exactly when `χ(σ)` has finite order. -/
theorem padicAlgClCyclotomicPrincipalCharacter_eq_one_iff
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    padicAlgClCyclotomicPrincipalCharacter p K σ = 1 ↔
      IsOfFinOrder (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) := by
  rw [σ.padicAlgClCyclotomicPrincipalCharacter_apply,
    padicUnitsPrincipalPartPow_eq_one_iff one_ne_zero,
    padicAlgClContinuousCyclotomicCharacter_apply]

/-- `ω` is the Teichmüller character of `Gal(K(μ_{p^∞}) / K)` composed with restriction. -/
@[simp]
theorem cyclotomicTeichmullerCharacter_restrictNormalHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    cyclotomicTeichmullerCharacter p K (PadicAlgCl p)
        (restrictNormalHom (cyclotomicTower p K (PadicAlgCl p)) σ) =
      padicAlgClCyclotomicTeichmullerCharacter p K σ := by
  rw [cyclotomicTeichmullerCharacter_apply, cyclotomicTowerCharacter_restrictNormalHom,
    σ.padicAlgClCyclotomicTeichmullerCharacter_apply, padicUnitsTeichmullerPart_apply,
    padicAlgClContinuousCyclotomicCharacter_apply]

/-- `χ⁽¹⁾` is the principal character of `Gal(K(μ_{p^∞}) / K)` composed with restriction. -/
@[simp]
theorem cyclotomicPrincipalCharacter_restrictNormalHom (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    cyclotomicPrincipalCharacter p K (PadicAlgCl p)
        (restrictNormalHom (cyclotomicTower p K (PadicAlgCl p)) σ) =
      padicAlgClCyclotomicPrincipalCharacter p K σ := by
  rw [cyclotomicPrincipalCharacter_eq_padicUnitsPrincipalPartPow,
    cyclotomicTowerCharacter_restrictNormalHom, σ.padicAlgClCyclotomicPrincipalCharacter_apply,
    padicAlgClContinuousCyclotomicCharacter_apply]

end AlgEquiv

namespace TauCeti

section Characters

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra K (PadicAlgCl p)]

/-- The Teichmüller part `ω` of the cyclotomic character is locally constant. -/
theorem isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter :
    IsLocallyConstant (padicAlgClCyclotomicTeichmullerCharacter p K) := by
  rw [funext AlgEquiv.padicAlgClCyclotomicTeichmullerCharacter_apply]
  exact (isLocallyConstant_padicUnitsTeichmullerPart p).comp_continuous
    (padicAlgClContinuousCyclotomicCharacter p K).continuous

/-- **The kernel of `χ⁽¹⁾`** is the subgroup of `G_K` fixing
`TauCeti.cyclotomicZpExtension p K (PadicAlgCl p)`, the field cut out in `K(μ_{p^∞})` by the
automorphisms whose cyclotomic character has finite order. -/
theorem ker_padicAlgClCyclotomicPrincipalCharacter :
    (padicAlgClCyclotomicPrincipalCharacter p K).toMonoidHom.ker =
      (IntermediateField.lift (cyclotomicZpExtension p K (PadicAlgCl p))).fixingSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    σ.padicAlgClCyclotomicPrincipalCharacter_eq_one_iff,
    mem_fixingSubgroup_lift_cyclotomicZpExtension_iff]

end Characters

section Correction

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- **Fontaine's `π_t`.** A *cyclotomic correction* over `K` is a nonzero `π ∈ PadicAlgCl p` on
which `G_K = Gal(PadicAlgCl p / K)` acts through the Teichmüller part `ω` of the cyclotomic
character: `σ(π) = ω(σ) π`. When `ℚ_p ⊆ K`, it exists (`TauCeti.exists_isCyclotomicCorrection`)
and is unique up to `Kˣ` (`TauCeti.IsCyclotomicCorrection.exists_eq_algebraMap_mul`). -/
structure IsCyclotomicCorrection (π : PadicAlgCl p) : Prop where
  /-- A cyclotomic correction is nonzero. -/
  ne_zero : π ≠ 0
  /-- `σ(π) = ω(σ) π` for every `σ ∈ G_K`. -/
  apply_eq (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : σ π = algebraMap ℚ_[p] (PadicAlgCl p)
    ((padicAlgClCyclotomicTeichmullerCharacter p K σ : ℤ_[p]) : ℚ_[p]) * π

/-- **Existence of `π_t`**: for `ℚ_p ⊆ K ⊆ PadicAlgCl p` there is a nonzero `π ∈ PadicAlgCl p`
with `σ(π) = ω(σ) π` for every `σ ∈ Gal(PadicAlgCl p / K)`. -/
theorem exists_isCyclotomicCorrection : ∃ π : PadicAlgCl p, IsCyclotomicCorrection K π := by
  have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
  let ι := Units.map ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toMonoidHom
  obtain ⟨π, hπ, h⟩ := exists_ne_zero_forall_apply_eq_algebraMap_mul_of_isLocallyConstant
    (ι.comp (padicAlgClCyclotomicTeichmullerCharacter p K).toMonoidHom)
    ((isLocallyConstant_padicAlgClCyclotomicTeichmullerCharacter p K).comp ι)
  -- `ι` is the inclusion `ℤ_pˣ → Kˣ` through `ℚ_p`.
  have hι (u : ℤ_[p]ˣ) : ((ι u : Kˣ) : K) = algebraMap ℚ_[p] K ((u : ℤ_[p]) : ℚ_[p]) := by
    simp [ι]
  refine ⟨π, hπ, fun σ ↦ ?_⟩
  rw [h σ, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass, hι,
    ← IsScalarTower.algebraMap_apply]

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

omit [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] in
/-- `1` is a cyclotomic correction over `K` exactly when the Teichmüller part `ω` of the
cyclotomic character is trivial on `Gal(PadicAlgCl p / K)`. -/
theorem isCyclotomicCorrection_one_iff :
    IsCyclotomicCorrection K (1 : PadicAlgCl p) ↔
      ∀ σ, padicAlgClCyclotomicTeichmullerCharacter p K σ = 1 := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ ⟨one_ne_zero, fun σ ↦ by simp [h σ]⟩⟩
  have h₁ := h.apply_eq σ
  rwa [map_one, mul_one, eq_comm, map_eq_one_iff _ (algebraMap ℚ_[p] _).injective,
    ← PadicInt.coe_one, PadicInt.coe_inj, Units.val_eq_one] at h₁

end Correction

end TauCeti
