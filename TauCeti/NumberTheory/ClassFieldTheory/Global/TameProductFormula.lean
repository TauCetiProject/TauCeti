/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.InfiniteLocal
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalArtinMap
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.InertiaImage
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Symbol

/-!
# The tame product formula

Let `L` be a number field containing a primitive `m`-th root of unity `ζ`, `Ω` an algebraic
closure of `L` and `χ` a locally constant character of `Gal(Ω/L)` killed by `m`. Let `w i` be
distinct places of `L` prime to `m`, with places `A i` of `Ω` above them, arithmetic Frobenius
elements `φ i` and inertia elements `γ i` moving an `m`-th root of a uniformizer by `ζ`. Let
`y ∈ Lˣ` be a unit at every `w i`, whose `m`-th roots are moved by `φ i` by `ζ ^ b i`. Suppose
that `χ` is trivial at every element acting as complex conjugation for an embedding `σ : Ω → ℂ`
with `σ y < 0` (there are none if `L` is totally complex or `y` is totally positive), and that at
every other finite place `χ` is trivial on the decomposition group, or on the inertia group with
`y` a unit there. Then `∑ i, b i • χ (γ i) = 0`.

The proof reads `χ` on the global Artin symbol of `y`, which is trivial, as a product of local
factors. Only the real places where `y` is negative contribute, and there the factors vanish:
the Artin symbol of `-1` is a complex conjugation above the place
(`NumberField.InfinitePlace.IsReal.isComplexConjugation_mapOfAlgebra`).
Outside the `w i` the factors vanish. At `w i` the local Artin symbol `g` of `y` lies in inertia
and moves an `m`-th root of a uniformizer by `ζ ^ b i`
(`TauCeti.PadicAlgCl.apply_eq_mul_of_geometricArtinMap_eq`); since `χ` and the Kummer
character of that root map inertia onto a cyclic group, `χ g = χ (γ i) ^ b i`.

## Main results

* `TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow`: the local factor at a tame place.
* `TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one`: the product of the local
  factors at a finite set of places, outside which they vanish, is trivial.
* `TauCeti.ClassFieldTheory.prod_eq_one_of_lift_finiteIdeleArtinMap_eq`: the same for a locally
  constant character with no topology on its values, stated through the values of the local factors.
* `TauCeti.GaloisRep.tameProductFormula`: the tame product formula.

## References

* The statement of `TauCeti.GaloisRep.tameProductFormula` is the input to
  `New.IsLargeLevel.SplitPlaces.power_residue_reciprocity` in
  `src/Lib/ClassField/GreenbergWiles/SplitPrimeReciprocity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright 2026
  Anthropic, PBC). No code was adapted: the proof here is independent, and goes through the local
  norm residue symbol and its tame formula, the global Artin map on finite ideles and the tame
  quotient of inertia.
-/

public section

open IsDedekindDomain NumberField PadicAlgCl
open scoped Pointwise ValuativeRel ComplexConjugate

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **The tame local factor.** Let `A` be the place of `Ω` given by `e`, over the place `v` of `K`,
with `m` prime to `v` and `ζ ∈ K` a primitive `m`-th root of unity. Let `χ` be a continuous
character of `Gal(Ω/K)` with discrete values killed by `m`, `φ` an arithmetic Frobenius at `A`,
and `γ` an element of the inertia group of `A` moving an `m`-th root `r` of a uniformizer `π ∈ K`
by `ζ`. If `y` is a `v`-unit of `K` with an `m`-th root `s` moved by `φ` by `ζ ^ b`, then the
global Artin symbol of the idele concentrated at `v` with component `y` is read by `χ` as
`χ γ ^ b`. -/
theorem lift_finiteIdeleArtinMap_eq_pow {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K) {m : ℕ}
    (hχm : ∀ g, χ g ^ m = 1)
    (hm : (m : 𝓞 K) ∉ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal) {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {γ : Ω ≃ₐ[K] Ω}
    (hγ : γ ∈ ((integerValuationSubring p).comap e).inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K}
    (hπ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K π = WithZero.exp (-1)) {r : Ω}
    (hr : r ^ m = algebraMap K Ω π) (hγr : γ • r = algebraMap K Ω ζ * r) {φ : Ω ≃ₐ[K] Ω}
    (hφ : ((integerValuationSubring p).comap e).IsFrob (Ω ≃ₐ[K] Ω)
      (Nat.card (𝓞 K ⧸ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal)) φ)
    (y : Kˣ) (hy : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K (y : K) = 1) {s : Ω}
    (hs : s ^ m = algebraMap K Ω y) {b : ℕ} (hφs : φ • s = algebraMap K Ω ζ ^ b * s) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (ClassFieldTheory.finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K _
          (Units.map (algebraMap K Kᵥ : K →* Kᵥ) y))) = χ γ ^ b := by
  have : NeZero m := ⟨by rintro rfl; exact hm (by simp)⟩
  have : HasEnoughRootsOfUnity Kᵥ m :=
    ⟨⟨_, hζ.map_of_injective (algebraMap K Kᵥ).injective⟩, rootsOfUnity.isCyclic _ _⟩
  have hp : ¬ ringChar 𝓀[Kᵥ] ∣ m :=
    (HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff _).not.mpr hm
  lift π to Kˣ using IsUnit.mk0 π fun h ↦ WithZero.exp_ne_zero (by rw [← hπ, h, map_zero])
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective
    (ClassFieldTheory.geometricArtinMap Kᵥ (Units.map (algebraMap K Kᵥ : K →* Kᵥ) y))
  rw [lift_finiteIdeleArtinMap_eq_of_geometricArtinMap_eq K e χ ψ _ hτ]
  have hgI := absoluteGaloisGroupEquivDecompositionSubgroup_mem_inertiaSubgroup K e
    (ClassFieldTheory.mem_inertiaSubgroup_of_mk_eq_geometricArtinMap _ _
      ((mem_unitFiltration_zero _).mp
        ((HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff _ y).mpr hy)) τ hτ)
  exact apply_eq_pow_of_apply_eq_pow_mul K e χ hχm hp hζ hγ (ne_zero_of_pow_eq_algebraMap hr) hr hγr
    hgI (apply_eq_mul_of_geometricArtinMap_eq K e hp hπ hr hφ hy hs hφs hτ)

end TauCeti.PadicAlgCl

namespace TauCeti.ClassFieldTheory

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [Normal K Ω]
  [IsAlgClosed Ω] {G : Type*} [CommGroup G] [TopologicalSpace G]
  (χ : (Ω ≃ₐ[K] Ω) →ₜ* G) (ψ : Ω ≃ₐ[K] AlgebraicClosure K)

/-- **The tame local factor at a place `B` of `Ω` over `v`.** See
`TauCeti.PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow`; here every `m`-th root of `y` is moved by
`φ` by `ζ ^ b`. -/
theorem lift_finiteIdeleArtinMap_eq_pow_of_liesOver [DiscreteTopology G] {m : ℕ}
    (hχm : ∀ g, χ g ^ m = 1) {v : HeightOneSpectrum (𝓞 K)} {B : ValuationSubring Ω}
    (hB : B.LiesOver v) (hm : (m : 𝓞 K) ∉ v.asIdeal) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    {γ : Ω ≃ₐ[K] Ω} (hγ : γ ∈ B.inertiaGroup (Ω ≃ₐ[K] Ω)) {π : K}
    (hπ : v.valuation K π = WithZero.exp (-1)) {r : Ω} (hr : r ^ m = algebraMap K Ω π)
    (hγr : γ • r = algebraMap K Ω ζ * r) {φ : Ω ≃ₐ[K] Ω}
    (hφ : B.IsFrob (Ω ≃ₐ[K] Ω) (Nat.card (𝓞 K ⧸ v.asIdeal)) φ) (y : Kˣ)
    (hy : v.valuation K (y : K) = 1) {b : ℕ}
    (hφs : ∀ s : Ω, s ^ m = algebraMap K Ω y → φ • s = algebraMap K Ω ζ ^ b * s) :
    TopologicalAbelianization.lift
        (χ.comp ψ.symm.autCongrContinuousMulEquiv.toContinuousMonoidHom :
          Field.absoluteGaloisGroup K →ₜ* G)
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v
          (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) y))) =
      χ γ ^ b := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω y) (Nat.pos_of_ne_zero hm0)
  obtain ⟨p, _, e, -, rfl, rfl⟩ := hB.exists_padicEmbedding
  exact PadicAlgCl.lift_finiteIdeleArtinMap_eq_pow K e χ ψ hχm hm hζ hγ hπ hr hγr hφ y hy hs
    (hφs s hs)

/-- **The product of the tame local factors is trivial.** Let `y ∈ Kˣ` and let `χ` be a
continuous character of `Gal(Ω/K)` with values in a `T1` abelian group, trivial at every element
acting as complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0`. If at every place `v`
outside a finite set `S₀` and every place `B` of `Ω` above it, `χ` is trivial on `D_B`, or on
`I_B` with `y` a unit at `v`, then the product over `S₀` of the global Artin symbols of the ideles
concentrated at `v` with component `y`, read by `χ`, is `1`. -/
theorem prod_lift_finiteIdeleArtinMap_eq_one [T1Space G] (y : Kˣ)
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
  have hθ (x) : θ x = TopologicalAbelianization.lift χ' (finiteIdeleArtinMap K x) := rfl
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
character of `Gal(Ω/K)` with values in an abelian group, `w i` distinct places of `K` and `y ∈ Kˣ`,
subject to the conditions of `TauCeti.ClassFieldTheory.prod_lift_finiteIdeleArtinMap_eq_one` at the
real places and outside the `w i`. If the global Artin symbol of the idele concentrated at `w i`
with component `y` is read by `χ` as `c i`, then `∏ i, c i = 1`. The reading is through any
isomorphism `ψ` of `Ω` with `AlgebraicClosure K`, with `χ` bundled as the continuous character `χc`
for the discrete topology on the values. -/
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
  -- `χc` is `χ` with its continuity bundled
  exact (Finset.prod_congr rfl fun i _ ↦ (hc χc ψ (fun _ ↦ rfl) i).symm).trans h

end TauCeti.ClassFieldTheory

namespace TauCeti.GaloisRep

open ClassFieldTheory

/-- **The tame product formula.** Let `L` be a number field containing a primitive `m`-th root of
unity `ζ`, `Ω` an algebraic closure of `L` and `χ` a locally constant character of `Gal(Ω/L)` with
values in an abelian group, killed by `m`. Let `w i` be distinct places of `L` prime to `m`, with
places `A i` of `Ω` above them, arithmetic Frobenius elements `φ i` and inertia elements `γ i`
moving an `m`-th root of a uniformizer by `ζ`. Let `y ∈ L` be a unit at every `w i` whose `m`-th
roots are moved by `φ i` by `ζ ^ b i`. Suppose that `χ` is trivial at every element acting as
complex conjugation for an embedding `σ : Ω → ℂ` with `σ y < 0` (automatic for `L` totally
complex, `AlgEquiv.not_forall_apply_eq_conj_of_isTotallyComplex`, or `y` totally positive), and
that at every other finite place `χ` is trivial on the decomposition group, or on the inertia group
with `y` a unit there. Then `∑ i, b i • χ (γ i) = 0`. -/
theorem tameProductFormula {L : Type} {Ω : Type*} [Field L] [NumberField L] [Field Ω]
    [Algebra L Ω] [Normal L Ω] [IsAlgClosed Ω] {m : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    {ι : Type*} [Fintype ι] (w : ι → HeightOneSpectrum (𝓞 L))
    (A : ι → ValuationSubring Ω) (φ γ : ι → Ω ≃ₐ[L] Ω) {M : Type*} [AddCommGroup M]
    (χ : (Ω ≃ₐ[L] Ω) →* Multiplicative M) (y : L) (b : ι → ZMod m)
    (hχ : IsLocallyConstant χ) (hχm : ∀ g, χ g ^ m = 1)
    (hreal : ∀ g : Ω ≃ₐ[L] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) →
      (σ (algebraMap L Ω y)).re < 0 → χ g = 1)
    (hw : Function.Injective w)
    (hm : ∀ i, (m : 𝓞 L) ∉ (w i).asIdeal) (hA : ∀ i, (A i).LiesOver (w i))
    (hφ : ∀ i, (A i).IsFrob (Ω ≃ₐ[L] Ω) (Nat.card (𝓞 L ⧸ (w i).asIdeal)) (φ i))
    (hγ : ∀ i, γ i ∈ (A i).inertiaGroup (Ω ≃ₐ[L] Ω) ∧ ∃ π : L,
      (w i).valuation L π = WithZero.exp (-1) ∧
      ∃ r : Ω, r ^ m = algebraMap L Ω π ∧ γ i • r = algebraMap L Ω ζ * r)
    (hy : ∀ i, (w i).valuation L y = 1)
    (hφy : ∀ i, ∀ r : Ω, r ^ m = algebraMap L Ω y → φ i • r = algebraMap L Ω ζ ^ (b i).val * r)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 L), v ∉ Set.range w → ∀ B : ValuationSubring Ω,
      B.LiesOver v → (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[L] Ω), χ g = 1) ∧ v.valuation L y = 1)) :
    ∑ i, (b i).val • (χ (γ i)).toAdd = 0 := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  have hy0 : y ≠ 0 := by
    rintro rfl
    simpa using hy i₀
  have h := prod_eq_one_of_lift_finiteIdeleArtinMap_eq χ hχ hw (Units.mk0 y hy0) hreal hoff
    (c := fun i ↦ χ (γ i) ^ (b i).val) fun χc ψ hχc i ↦ by
      obtain ⟨hγi, π, hπ, r, hr, hγr⟩ := hγ i
      rw [← hχc]
      exact lift_finiteIdeleArtinMap_eq_pow_of_liesOver χc ψ (fun g ↦ by rw [hχc, hχm]) (hA i)
        (hm i) hζ hγi hπ hr hγr (hφ i) (Units.mk0 y hy0) (hy i) (hφy i)
  rw [← toAdd_one, ← h, toAdd_prod]
  simp [toAdd_pow]

end TauCeti.GaloisRep
