/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap

/-!
# The product formula for a character of the Galois group of a number field

Let `K` be a number field, `Ω` an algebraic closure of `K`, `χ` a continuous character of
`Gal(Ω/K)` with values in a `T1` abelian group and `y ∈ Kˣ`. Suppose that `χ` is trivial at every
element acting as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0` (there are none if
`K` is totally complex or `y` is totally positive), and that at every finite place outside a finite
set `χ` is trivial on the decomposition group, or on the inertia group with `y` a unit there. Then
the product over that finite set of the local factors, the global Artin symbols of the ideles
concentrated at one place with component `y`, read by `χ`, is trivial.

The global Artin symbol of `y` is trivial, and it is the product of the local factors. Only the real
places where `y` is negative contribute at infinity, and there the factors are trivial: the Artin
symbol of `-1` is a complex conjugation above the place
(`NumberField.InfinitePlace.IsReal.isComplexConjugation_mapOfAlgebra`).

The tame product formula (`TauCeti.GaloisRep.tameProductFormula`) and the product formula on
valuations (`TauCeti.GaloisRep.unramifiedProductFormula`) follow by evaluating the local factors.

## Main results

* `TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one`: the product of the local
  factors at a finite set of places, outside which they are trivial, is trivial.
* `TauCeti.ClassFieldTheory.prod_eq_one_of_lift_finiteIdeleArtinMap_eq`: the same for a locally
  constant character with no topology on its values, stated through the values of the local factors.
-/

public section

open IsDedekindDomain NumberField
open scoped ComplexConjugate

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω]

/-- **The product of the local factors is trivial.** Let `y ∈ Kˣ` and let `χ` be a
continuous character of `Gal(Ω/K)` with values in a `T1` abelian group, trivial at every element
acting as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0`. If at every place `v`
outside a finite set `S₀` and every place `B` of `Ω` above it, `χ` is trivial on `D_B`, or on
`I_B` with `y` a unit at `v`, then the product over `S₀` of the global Artin symbols of the ideles
concentrated at `v` with component `y`, read by `χ`, is `1`. -/
theorem prod_lift_finiteIdeleArtinMap_eq_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K) (y : Kˣ)
    (hreal : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) →
      (σ (algebraMap K Ω y)).re < 0 → χ g = 1)
    (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
    (hoff : ∀ v ∉ S₀, ∀ B : ValuationSubring Ω, B.LiesOver v →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∧ v.valuation K (y : K) = 1)) :
    ∏ v ∈ S₀, TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) y))) = 1 := by
  -- `θ` reads the global Artin symbol of a finite idele by `χ`
  let χ' : Field.absoluteGaloisGroup K →ₜ* G :=
    χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom
  let θ : (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* G :=
    (TopologicalAbelianization.lift χ').comp
      ⟨finiteIdeleArtinMap K, continuous_finiteIdeleArtinMap K⟩
  have hθ (x) : θ x = TopologicalAbelianization.lift χ' (finiteIdeleArtinMap K x) := by
    simp only [θ, ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coe_mk]
  -- only the real places where `y` is negative contribute to the Artin symbol of `y`
  have hθK : θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K y) = 1 := by
    rw [hθ, finiteIdeleArtinMap_unitEmbedding, map_prod]
    refine Finset.prod_eq_one fun w hw ↦ ?_
    obtain ⟨hwr, hneg⟩ := mem_negativeRealPlaces.mp hw
    refine lift_absoluteGlobalArtinMap_ofCompletion_neg_one_eq_one χ ψ hwr
      fun g σ hσw hσ ↦ hreal g σ hσ ?_
    -- `σ` restricts on `K` to the real embedding of `w`
    subst hσw
    have h := InfinitePlace.embedding_of_isReal_apply hwr (y : K)
    rw [InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.mp hwr)] at h
    rw [← RingHom.comp_apply σ (algebraMap K Ω), ← h, Complex.ofReal_re]
    exact hneg
  have h := FiniteAdeleRing.map_eq_prod_unitsOfAdicCompletion_unitsProj θ
    (FiniteAdeleRing.unitEmbedding (𝓞 K) K y) S₀
  simp only [hθK, hθ, FiniteAdeleRing.unitsProj_unitEmbedding, RingHom.toMonoidHom_eq_coe] at h
  -- the factors outside `S₀` are trivial
  refine (h fun v hvS ↦ ?_).symm
  obtain ⟨B, hB⟩ := HeightOneSpectrum.exists_liesOver Ω v
  exact PadicAlgCl.lift_finiteIdeleArtinMap_unitsOfAdicCompletion_eq_one_of_liesOver K χ ψ _ hB
    ((hoff v hvS B hB).imp_right fun h ↦
      ⟨h.1, (v.valuedAdicCompletion_algebraMap (y : K)).trans h.2⟩)

/-- **The product formula, from the values of the local factors.** Let `χ` be a locally constant
character of `Gal(Ω/K)` with values in an abelian group, `w i` finitely many distinct finite places
of `K` and `y ∈ Kˣ`, subject to the conditions of
`TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one` at the real places and outside the
`w i`. If the global Artin symbol of the idele concentrated at `w i` with component `y` is read by
`χ` as `c i`, then `∏ i, c i = 1`. The reading is through any isomorphism `ψ` of `Ω` with
`AlgebraicClosure K`, with `χ` bundled as the continuous character `χc` for the discrete topology on
the values. -/
theorem prod_eq_one_of_lift_finiteIdeleArtinMap_eq {M : Type*} [CommGroup M] {ι : Type*} [Fintype ι]
    (χ : (Ω ≃ₐ[K] Ω) →* M) (hχ : IsLocallyConstant χ) {w : ι → HeightOneSpectrum (𝓞 K)}
    (hw : Function.Injective w) (y : Kˣ)
    (hreal : ∀ g : Ω ≃ₐ[K] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) →
      (σ (algebraMap K Ω y)).re < 0 → χ g = 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ Set.range w → ∀ B : ValuationSubring Ω,
      B.LiesOver v → (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω), χ g = 1) ∧ v.valuation K (y : K) = 1))
    {c : ι → M}
    (hc : ∀ [TopologicalSpace M] [DiscreteTopology M] (χc : (Ω ≃ₐ[K] Ω) →ₜ* M)
      (ψ : Ω ≃ₐ[K] AlgebraicClosure K), (∀ g, χc g = χ g) → ∀ i,
      TopologicalAbelianization.lift
        (χc.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* M)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K (w i)
          (Units.map (algebraMap K ((w i).adicCompletion K) : K →* (w i).adicCompletion K) y))) =
        c i) :
    ∏ i, c i = 1 := by
  classical
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let χc : (Ω ≃ₐ[K] Ω) →ₜ* M := ⟨χ, hχ.continuous⟩
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let ψ : Ω ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K Ω (AlgebraicClosure K)
  have h := prod_lift_finiteIdeleArtinMap_eq_one χc ψ y hreal (Finset.univ.image w)
    fun v hv B hB ↦ hoff v (by simpa using hv) B hB
  rw [Finset.prod_image fun i _ j _ hij ↦ hw hij] at h
  have hχc (g) : χc g = χ g := by simp only [χc, ContinuousMonoidHom.coe_mk]
  exact (Finset.prod_congr rfl fun i _ ↦ (hc χc ψ hχc i).symm).trans h

end TauCeti.ClassFieldTheory
