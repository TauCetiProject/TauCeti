/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.TameProductFormula
public import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# The product formula on valuations

Let `L` be a number field, `Ω` an algebraic closure of `L` and `χ` a locally constant character
of `Gal(Ω/L)`. Let `w i` be distinct places of `L`, with places `A i` of `Ω` above them at which
`χ` is unramified, and arithmetic Frobenius elements `φ i` at `A i`. Let `y ∈ Lˣ`. Suppose that
`χ` is trivial at every element acting as complex conjugation for an embedding `σ : Ω → ℂ` with
`σ y < 0`, and that at every other finite place `χ` is trivial on the decomposition group, or on
the inertia group with `y` a unit there. Then `∑ i, ord_{w i}(y) • χ (φ i) = 0`.

The proof reads `χ` on the global Artin symbol of `y`, which is trivial, as a product of local
factors (`TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one`). At a place where `χ` is
unramified the local factor depends only on the valuation: a uniformizer goes to an inverse
Frobenius element (`TauCeti.PadicAlgCl.exists_residue_smul_eq_pow_and_geometricArtinMapAt_eq_inv`),
and two homomorphisms out of `K_vˣ` that agree at the uniformizers agree
(`TauCeti.monoidHom_ext_of_isUniformizer`), so `χ (Art_v(x)) = χ(φ) ^ (-ord_v(x))`.

## Main results

* `TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_zpow`: the local factor at an unramified place.
* `TauCeti.ClassFieldTheory.lift_finiteIdeleArtinMap_eq_zpow_of_liesOver`: the same at a place
  `B` of `Ω` above `v`, for an element of `K`.
* `TauCeti.GaloisRep.unramifiedProductFormula`: the product formula on valuations.

## References

* The statement of `TauCeti.GaloisRep.unramifiedProductFormula` is the case of the product formula
  on valuations `∑_v ord_v(y) • χ(φ_v) = 0` in which `y` is a unit away from the `w i` at every
  place where `χ` is ramified. Its counterpart in https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright
  2026 Anthropic, PBC) is `New.sum_ord_smul_frob_eq_zero` in
  `src/Lib/ClassField/Global/ExistenceTheorem.lean`. No code was adapted: the proof here goes
  through the local Artin maps and the global Artin map on finite ideles.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel ComplexConjugate

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **The unramified local factor.** Let `A` be the place of `Ω` given by `e`, over the place `v`
of `K`, let `χ` be a continuous character of `Gal(Ω/K)` trivial on the inertia group of `A`, and
let `φ` be an arithmetic Frobenius at `A`. Then the global Artin symbol of the idele concentrated at
`v` with component `x`, read by `χ`, is `χ φ ^ (-ord_v(x))`. -/
theorem lift_finiteIdeleArtinMap_eq_zpow {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)
    (hI : ∀ g ∈ ((integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1)
    {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ)
    (x : (Kᵥ)ˣ) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (ClassFieldTheory.finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _ x)) =
      χ φ ^ (-(normalizedValuation Kᵥ x).toAdd) := by
  set A := (integerValuationSubring p).comap e
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    ← HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm (K := K)] at hφ
  -- both sides are homomorphisms of `x`, so it suffices to compare them at uniformizers
  let f : (Kᵥ)ˣ →* G := (TopologicalAbelianization.lift
      (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
        Field.absoluteGaloisGroup K →ₜ* G)).toMonoidHom.comp
    ((ClassFieldTheory.finiteIdeleArtinMap K).comp (FiniteAdeleRing.unitsOfAdicCompletion K _))
  let g : (Kᵥ)ˣ →* G := (zpowersHom G (χ φ)⁻¹).comp (normalizedValuation Kᵥ)
  have hfg : f = g := by
    refine monoidHom_ext_of_isUniformizer fun π hπ ↦ ?_
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (ClassFieldTheory.geometricArtinMap Kᵥ π)
    have hfπ : f π = χ (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) :=
      lift_finiteIdeleArtinMap_eq_of_geometricArtinMap_eq K e χ ψ π hτ
    -- the image of `τ⁻¹` is a Frobenius element at `A`, so `χ` takes the value `χ φ` there
    have hFrob : A.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card 𝓀[Kᵥ])
        (absoluteGaloisGroupEquivDecompositionSubgroup K e τ⁻¹ : Ω ≃ₐ[K] Ω) :=
      (ValuationSubring.isFrob_algEquiv_iff A).mpr ⟨(absoluteGaloisGroupEquivDecompositionSubgroup
        K e τ⁻¹).prop, residue_absoluteGaloisGroupEquivDecompositionSubgroup_smul_eq_pow K e
          (ClassFieldTheory.isArithFrobeniusLift_inv_of_mk_eq_geometricArtinMap_uniformizer Kᵥ
            hπ τ hτ)⟩
    have hχ := hI _ (hFrob.inv_mul_mem_inertiaGroup _ A hφ)
    rw [map_mul, map_inv, inv_mul_eq_one, map_inv, Subgroup.coe_inv, map_inv] at hχ
    rw [hfπ, MonoidHom.comp_apply, (isUniformizer_def π).mp hπ, zpowersHom_apply, toAdd_ofAdd,
      zpow_one, ← hχ, inv_inv]
  have h := DFunLike.congr_fun hfg x
  simp only [f, g, MonoidHom.comp_apply, zpowersHom_apply] at h
  rw [zpow_neg, ← inv_zpow]
  exact h

end TauCeti.PadicAlgCl

namespace TauCeti.ClassFieldTheory

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] {G : Type*} [CommGroup G] [TopologicalSpace G] [T1Space G]
  (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)

/-- **The unramified local factor at a place `B` of `Ω` over `v`.** If `χ` is trivial on the
inertia group of `B` and `φ` is an arithmetic Frobenius at `B`, the global Artin symbol of the idele
concentrated at `v` with component `y ∈ Kˣ`, read by `χ`, is `χ φ ^ (-ord_v(y))`. See
`TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_zpow`. -/
theorem lift_finiteIdeleArtinMap_eq_zpow_of_liesOver {v : HeightOneSpectrum (𝓞 K)}
    {B : ValuationSubring Ω} (hB : B.LiesOver v)
    (hI : ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1) {φ : Ω ≃ₐ[K] Ω}
    (hφ : B.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ v.asIdeal)) φ) (y : Kˣ) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) y))) =
      χ φ ^ (-(v.valuation K).ord (y : K)) := by
  obtain ⟨p, _, e, -, rfl, rfl⟩ := hB.exists_padicEmbedding
  rw [PadicAlgCl.lift_finiteIdeleArtinMap_eq_zpow K e χ ψ hI hφ,
    HeightOneSpectrum.toAdd_normalizedValuation_unitsMap_algebraMap]

end TauCeti.ClassFieldTheory

namespace TauCeti.GaloisRep

open ClassFieldTheory

/-- **The product formula on valuations.** Let `L` be a number field, `Ω` an algebraic closure of
`L` and `χ` a locally constant character of `Gal(Ω/L)` with values in an abelian group. Let `w i`
be distinct places of `L`, with places `A i` of `Ω` above them, at which `χ` is unramified, and
arithmetic Frobenius elements `φ i` at `A i`. Let `y ∈ L`, nonzero. Suppose that `χ` is trivial at
every element acting as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0` (automatic
for `L` totally complex, `AlgEquiv.not_forall_apply_eq_conj_of_isTotallyComplex`, or `y` totally
positive), and that at every other finite place `χ` is trivial on the decomposition group, or on
the inertia group with `y` a unit there. Then `∑ i, ord_{w i}(y) • χ (φ i) = 0`. -/
theorem unramifiedProductFormula {L : Type} {Ω : Type*} [Field L] [NumberField L] [Field Ω]
    [Algebra L Ω] [Normal L Ω] [IsAlgClosed Ω] {ι : Type*} [Fintype ι]
    (w : ι → HeightOneSpectrum (𝓞 L)) (A : ι → ValuationSubring Ω) (φ : ι → Ω ≃ₐ[L] Ω)
    {M : Type*} [AddCommGroup M] (χ : (Ω ≃ₐ[L] Ω) →* Multiplicative M) {y : L} (hy : y ≠ 0)
    (hχ : IsLocallyConstant χ)
    (hreal : ∀ g : Ω ≃ₐ[L] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) →
      (σ (algebraMap L Ω y)).re < 0 → χ g = 1)
    (hw : Function.Injective w) (hA : ∀ i, (A i).LiesOver (w i))
    (hI : ∀ i, ∀ g ∈ (A i).inertiaGroup (Ω ≃ₐ[L] Ω), χ g = 1)
    (hφ : ∀ i, (A i).IsFrob (Ω ≃ₐ[L] Ω) (Nat.card (𝓞 L ⧸ (w i).asIdeal)) (φ i))
    (hoff : ∀ v : HeightOneSpectrum (𝓞 L), v ∉ Set.range w → ∀ B : ValuationSubring Ω,
      B.LiesOver v → (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∧ v.valuation L y = 1)) :
    ∑ i, ((w i).valuation L).ord y • (χ (φ i)).toAdd = 0 := by
  classical
  let _ : TopologicalSpace (Multiplicative M) := ⊥
  have : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  let χc : (Ω ≃ₐ[L] Ω) →ₜ* Multiplicative M := ⟨χ, hχ.continuous⟩
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L Ω (AlgebraicClosure L)
  have h := prod_lift_finiteIdeleArtinMap_eq_one χc ψ (Units.mk0 y hy) hreal (Finset.univ.image w)
    fun v hv B hB ↦ hoff v (by simpa using hv) B hB
  rw [Finset.prod_image fun i _ j _ hij ↦ hw hij] at h
  have hfac (i : ι) : TopologicalAbelianization.lift
      (χc.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
        Field.absoluteGaloisGroup L →ₜ* Multiplicative M)
      (finiteIdeleArtinMap L (FiniteAdeleRing.unitsOfAdicCompletion L (w i)
        (Units.map (algebraMap L ((w i).adicCompletion L) : L →* (w i).adicCompletion L)
          (Units.mk0 y hy)))) =
      χ (φ i) ^ (-((w i).valuation L).ord y) :=
    lift_finiteIdeleArtinMap_eq_zpow_of_liesOver χc ψ (hA i) (hI i) (hφ i) (Units.mk0 y hy)
  simp_rw [hfac] at h
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_one] at h'
  simp only [toAdd_zpow, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] at h'
  exact h'

end TauCeti.GaloisRep
