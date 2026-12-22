/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ContinuousExistence
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.AuxiliaryPrime.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Root
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.ArtinSymbol
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Existence
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Unit
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CharacterExtension
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.DiscreteLog
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.Valuation.Basic

/-!
# Auxiliary primes with a prescribed Frobenius element

Let `E` be a CM field, `G_E = Gal(Eᵃˡᵍ/E)` and `q ≠ 0`. This file constructs auxiliary prime data
(`TauCeti.GaloisRep.IsAuxPrimeData`) at primes `P` produced by Chebotarev's theorem, with a
Frobenius element in a prescribed open set: for finite sets `S`, `R` of finite places and `z` in
the normal closure of the inertia above the places of `R` outside `S ∪ conj S` and prime to `q`,
every neighbourhood `W` of `z` contains a Frobenius element `φ` of auxiliary prime data
`(Q, φ, γ, χ)` at a split prime `P ∉ R ∪ conj R` of prime norm, with `χ(φ) = 1`, relative to every
set of places inside `S ∪ {w ∣ q}` (`TauCeti.GaloisRep.exists_isAuxPrimeData`).

The statement adapts Gras and Munnier's Théorème 1.1 (a prime of degree one with a Frobenius
element near a given element, carrying a cyclic character ramified only there) to the
anticyclotomic setting: the character comes from `U(1)` and is ramified only at `P` and its
conjugate. The construction is the following.

1. Choose a finite `T ⊇ S ∪ conj S ∪ {w ∣ q}`, meeting `R` only there, such that the finite ideles
   that are units off `T` and `Eˣ` generate all finite ideles. The `T`-units are finitely
   generated; fix `q`-th roots of generators and a primitive `q`-th root of unity `ζ`.
2. The inertia groups above the places of `R` off `T` fix every `q`-th root of a `T`-unit, and
   these elements form a normal subgroup, so `z` fixes them
   (`TauCeti.GaloisRep.apply_eq_self_of_mem_normalClosure_inertiaAbove`).
3. Chebotarev gives a split place `P` of prime norm off `T ∪ R ∪ conj R` and a prime `Q` above it
   at which every arithmetic Frobenius element fixes `ζ` and the chosen roots and lies in `W`
   (`TauCeti.GaloisRep.exists_forall_isArithFrobAtIntegralPrime_mem`). Then `N P ≡ 1 (mod q)`
   (`TauCeti.GaloisRep.exists_natCard_eq_one_add_mul_of_apply_eq_self`) and
   a Frobenius element `σ` at `Q` fixes a `q`-th root of every `T`-unit.
4. Let `γ` be a tame generator at `Q` and `u` a unit at `P` with `Art_P(u) = γ`, whose residue
   generates (`TauCeti.GaloisRep.exists_unit_finiteIdeleArtinMap_eq_of_isTameGeneratorAt`). The
   discrete logarithm at `P` sending `u` to `1` kills the `T`-units, since `σ` fixes their roots, so
   it extends to an idele class character `θ`; the existence theorem of class field theory turns
   `x ↦ θ(x / conj x)` into a character `χ` of `G_E` coming from `U(1)`, with `χ(γ) = 1`
   (`TauCeti.GaloisRep.exists_isFromU1_apply_eq_ofAdd_one`).
5. `φ = σ γ^j` is again a Frobenius element at `Q`, with `χ(φ) = 1` for a suitable `j`.

## Main results

* `TauCeti.GaloisRep.exists_isAuxPrimeData`: auxiliary prime data with a Frobenius element in a
  prescribed neighbourhood.
* `TauCeti.GaloisRep.exists_isFromU1_apply_eq_ofAdd_one`: a character from `U(1)` ramified at a
  split prime `P`, with value `1` at a tame generator, when a Frobenius element at `P` fixes a
  `q`-th root of every `T`-unit.
* `TauCeti.GaloisRep.apply_eq_self_of_mem_normalClosure_inertiaAbove`: the normal closure of the
  inertia above places off `T` and prime to `q` fixes the `q`-th roots of the `T`-units.
* `TauCeti.GaloisRep.exists_isOpen_forall_apply_eq_self`: fixing `q`-th roots of the `T`-units
  is an open condition.
* `TauCeti.GaloisRep.exists_pow_eq_apply_eq_self_of_closure_eq_top`: fixing roots of generators
  of the `T`-units suffices.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/AuxiliaryPrimes.lean`:
`New.Selmer.exists_isAuxPrimeDataAt`, `New.Selmer.exists_anticyclotomicChar_of_frob_fixes_roots`,
`New.Selmer.exists_anticyclotomicChar_of_ideleClassChar`,
`New.Selmer.exists_auxPrimeData_of_frob_fixes_roots` and
`New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure`. There the modulus is a power of a fixed
prime `ℓ` and the places of `Eᵃˡᵍ` carry a chosen tame generator; here the modulus is any `q ≠ 0`,
places of `Eᵃˡᵍ` are primes of the integral closure of `𝓞 E`, and the tame generator is any element
satisfying `ValuationSubring.IsTameGeneratorAt`. The subgroup fixing all `q`-th roots of `T`-units
replaces the kernel of the cyclotomic character meet the stabilisers of the chosen roots.

## References

* G. Gras and A. Munnier, *Extensions cycliques `T`-totalement ramifiées*, Publ. Math. Fac. Sci.
  Besançon, Théorie des Nombres (1998), Théorème 1.1.
-/

public section

open IsDedekindDomain NumberField
open scoped WithZero ValuativeRel NumberField.AdeleRing Topology Pointwise

namespace TauCeti.GaloisRep

variable {E : Type} [Field E] [NumberField E]

/-! ### Kummer roots of `T`-units -/

/-- **Roots of `T`-units fixed by inertia.** Let `R'` be a set of places off `T` at which `q` is a
unit. Every element of the normal closure of the inertia above `R'` fixes every `q`-th root of
every `T`-unit: the elements with this property form a normal subgroup, which contains the inertia
groups above `R'` by `ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq`. -/
theorem apply_eq_self_of_mem_normalClosure_inertiaAbove {q : ℕ} (hq : q ≠ 0)
    {T R' : Set (HeightOneSpectrum (𝓞 E))} (hR'T : ∀ w ∈ R', w ∉ T)
    (hR'q : ∀ w ∈ R', (q : 𝓞 E) ∉ w.asIdeal) {z : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hz : z ∈ Subgroup.normalClosure (inertiaAbove E (AlgebraicClosure E) R')) {x : Eˣ}
    (hx : x ∈ T.unit E) {t : AlgebraicClosure E} (ht : t ^ q = algebraMap E _ (x : E)) :
    z t = t := by
  let U : Subgroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) :=
    { carrier := {g | ∀ x ∈ T.unit E, ∀ t : AlgebraicClosure E,
        t ^ q = algebraMap E _ (x : E) → g t = t}
      one_mem' := fun _ _ _ _ ↦ rfl
      mul_mem' := fun ha hb x hx t ht ↦ by
        simp only [AlgEquiv.mul_apply, hb x hx t ht, ha x hx t ht]
      inv_mem' := fun ha x hx t ht ↦ by
        simp only [AlgEquiv.aut_inv]
        exact (AlgEquiv.symm_apply_eq _).2 (ha x hx t ht).symm }
  have hUn : U.Normal := ⟨fun g hg b x hx t ht ↦ by
    have ht' : (b⁻¹ t) ^ q = algebraMap E _ (x : E) := by rw [← map_pow, ht, AlgEquiv.commutes]
    -- `b * g * b⁻¹` acts on `t` as `b (g (b⁻¹ t))`
    change b (g (b⁻¹ t)) = t
    rw [hg x hx _ ht', AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]⟩
  have hIU : inertiaAbove E (AlgebraicClosure E) R' ⊆ U := by
    intro g hg x hx t ht
    obtain ⟨w, hw, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
    have hqA : A.valuation (q : AlgebraicClosure E) = 1 :=
      (hA.valuation_natCast_eq_one_iff q).mpr (hR'q w hw)
    have hxA :=
      (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hA _).mpr (hx w (hR'T w hw))
    have htA : A.valuation t = 1 := (pow_eq_one_iff_left hq).mp (by rw [← map_pow, ht, hxA])
    exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq _ A
      ((ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup A).ge hgA) hqA htA
      (by rw [AlgEquiv.smul_def, ht, AlgEquiv.commutes])
  exact Subgroup.normalClosure_le_normal hIU hz x hx t ht

/-- **Fixed roots of generators.** If the `T`-units are generated by `s` and `σ` fixes a `q`-th
root `y u` of each `u ∈ s`, then `σ` fixes a `q`-th root of every `T`-unit: the units with a fixed
`q`-th root form a subgroup. -/
theorem exists_pow_eq_apply_eq_self_of_closure_eq_top {T : Set (HeightOneSpectrum (𝓞 E))}
    {s : Set (T.unit E)} (hs : Subgroup.closure s = ⊤) {q : ℕ} {y : E → AlgebraicClosure E}
    (hy : ∀ x, y x ^ q = algebraMap E _ x) {σ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hσ : ∀ u ∈ s, σ (y ((u : Eˣ) : E)) = y ((u : Eˣ) : E)) (x : Eˣ) (hx : x ∈ T.unit E) :
    ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧ σ t = t := by
  let H : Subgroup Eˣ :=
    { carrier := {x | ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧ σ t = t}
      one_mem' := ⟨1, by simp, map_one _⟩
      mul_mem' := fun ⟨t₁, h₁, f₁⟩ ⟨t₂, h₂, f₂⟩ ↦
        ⟨t₁ * t₂, by simp [mul_pow, h₁, h₂], by rw [map_mul, f₁, f₂]⟩
      inv_mem' := fun ⟨t, h, f⟩ ↦ ⟨t⁻¹, by simp [inv_pow, h], by rw [map_inv₀, f]⟩ }
  have hcl : Subgroup.closure s ≤ H.comap (T.unit E).subtype :=
    (Subgroup.closure_le _).2 fun u hu ↦ ⟨y ((u : Eˣ) : E), hy _, hσ u hu⟩
  exact hcl (hs ▸ Subgroup.mem_top (⟨x, hx⟩ : T.unit E))

/-- **Fixing Kummer roots is an open condition.** Let `T` be a finite set of finite places and
`q ≠ 0`. If `z ∈ G_E` fixes every `q`-th root of every `T`-unit, there are a primitive `q`-th root
of unity `ζ` and an open neighbourhood `O` of `z` all of whose elements fix `ζ` and some `q`-th
root of every `T`-unit: the `T`-units are finitely generated, and it suffices to fix chosen roots
of finitely many generators. -/
theorem exists_isOpen_forall_apply_eq_self {q : ℕ} (hq : q ≠ 0)
    {T : Set (HeightOneSpectrum (𝓞 E))} (hT : T.Finite) {z : Field.absoluteGaloisGroup E}
    (hz : ∀ x ∈ T.unit E, ∀ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) →
      DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) z t = t) :
    ∃ ζ : AlgebraicClosure E, IsPrimitiveRoot ζ q ∧ ∃ O : Set (Field.absoluteGaloisGroup E),
      IsOpen O ∧ z ∈ O ∧ ∀ σ ∈ O,
        DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ ζ = ζ ∧
        ∀ x ∈ T.unit E, ∃ t : AlgebraicClosure E, t ^ q = algebraMap E _ (x : E) ∧
          DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ t = t := by
  have : Finite T := hT.to_subtype
  have : NeZero q := ⟨hq⟩
  obtain ⟨s, hs, hsfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG (T.unit E))
  choose y hy using fun x : E ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap E (AlgebraicClosure E) x) (Nat.pos_of_ne_zero hq)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) q
  refine ⟨ζ, hζ,
    {g | DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) g ζ = ζ} ∩
      ⋂ x ∈ s, {g | DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) g
        (y ((x : Eˣ) : E)) = y ((x : Eˣ) : E)},
    (stabilizer_isOpen_of_isIntegral (K := E) ζ).inter
      (hsfin.isOpen_biInter fun x _ ↦ stabilizer_isOpen_of_isIntegral (K := E) _),
    ⟨hz 1 (one_mem _) ζ (by simp [hζ.pow_eq_one]),
      Set.mem_iInter₂.2 fun x _ ↦ hz _ (SetLike.coe_mem _) _ (hy _)⟩,
    fun σ ⟨hσζ, hσy⟩ ↦ ⟨hσζ, exists_pow_eq_apply_eq_self_of_closure_eq_top hs hy
      fun u hu ↦ Set.mem_iInter₂.1 hσy u hu⟩⟩

/-! ### The character at an auxiliary prime -/

open FiniteAdeleRing in
/-- **A character from `U(1)` at an auxiliary prime.** Let `E` be a CM field and `T` a set of
finite places such that the finite ideles that are units off `T` and `Eˣ` generate the finite
ideles. Let `P ∉ T` be split, of norm `1 + q * k`, and `Q` a prime of `O` above `P` with an
arithmetic Frobenius element `σ` fixing a `q`-th root of every `T`-unit, and a tame generator `γ`.
Then some character `χ : G_E → ℤ/q` has `χ(γ) = 1` and comes from `U(1)` for `T'` and `{P}`
whenever `T' ∪ conj T' ⊆ T`. -/
theorem exists_isFromU1_apply_eq_ofAdd_one [IsCMField E] {q k : ℕ}
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : sIntegralUnits (𝓞 E) E T ⊔ (unitEmbedding (𝓞 E) E).range = ⊤)
    {P : HeightOneSpectrum (𝓞 E)} (hPT : P ∉ T) (hP : P.conjPlace ≠ P)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = 1 + q * k)
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {σ γ : Field.absoluteGaloisGroup E} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hγ : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hroot : ∀ x ∈ T.unit E, ∃ y : AlgebraicClosure E,
      y ^ q = algebraMap E (AlgebraicClosure E) x ∧
        DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ y = y) :
    ∃ χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q),
      χ γ = Multiplicative.ofAdd 1 ∧
      ∀ T' : Set (HeightOneSpectrum (𝓞 E)), T' ∪ HeightOneSpectrum.conjPlace ⁻¹' T' ⊆ T →
        IsFromU1 T' {P} χ := by
  obtain ⟨u, hu, hgen, hArt⟩ := exists_unit_finiteIdeleArtinMap_eq_of_isTameGeneratorAt hγ
  have hu1 : Valued.v (u : P.adicCompletion E) = 1 := (Valuation.mem_unitGroup_iff _ _ u).1 hu
  have hcard' : Nat.card (IsLocalRing.ResidueField
      (Valued.v : Valuation (P.adicCompletion E) ℤᵐ⁰).valuationSubring) = 1 + q * k := by
    rw [← hcard]
    exact Nat.card_congr (P.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have hϖ : ∃ ϖ : P.adicCompletion E, Valued.v ϖ = WithZero.exp (-1) := by
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer E
    exact ⟨algebraMap E _ π, by rw [HeightOneSpectrum.valuedAdicCompletion_algebraMap, hπ]⟩
  -- the discrete logarithm at `P` kills the `T`-units, so extends to idele classes
  obtain ⟨lg, hlg_cont, hlg_u, hlg_pow⟩ := exists_continuous_discreteLog hcard' hϖ hu hgen
  have hlgT (x : Eˣ) (hx : unitEmbedding (𝓞 E) E x ∈ sIntegralUnits (𝓞 E) E T) :
      lg (unitsProj E P (unitEmbedding (𝓞 E) E x)) = 1 := by
    have hxT : x ∈ T.unit E := fun v hv ↦ by
      simpa [HeightOneSpectrum.valuedAdicCompletion_algebraMap] using
        mem_sIntegralUnits_iff.mp hx v hv
    obtain ⟨y, hy, hfix⟩ := hroot x hxT
    exact hlg_pow _ (pow_mem_principalUnitGroup_of_isArithFrobAtIntegralPrime hσ hcard
      (hxT P hPT) hy hfix)
  obtain ⟨θ, hθc, hθK, hθT⟩ := exists_continuous_ideleClassCharacter_of_local hT hlg_cont hlgT
  -- class field theory turns `x ↦ θ (x / conj x)` into a Galois character
  let θ' : (𝔸ᶠ[E])ˣ →* Multiplicative (ZMod q) :=
    { toFun x := θ (x / star x)
      map_one' := by simp
      map_mul' x y := by simp only [star_mul', mul_div_mul_comm, map_mul] }
  have hθ'K (x : Eˣ) : θ' (unitEmbedding (𝓞 E) E x) = 1 := by
    simp [θ', star_unitEmbedding, ← map_div, hθK]
  obtain ⟨μ, ⟨hμc, hμ⟩, -⟩ := ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    θ' (hθc.comp (continuous_id.div' continuous_star)) hθ'K
  have hμArt (x : (𝔸ᶠ[E])ˣ) : μ (ClassFieldTheory.finiteIdeleArtinMap E x) = θ (x / star x) :=
    DFunLike.congr_fun hμ x
  let χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q) := μ.comp (QuotientGroup.mk' _)
  have hT0 : integralUnits (𝓞 E) E ≤ sIntegralUnits (𝓞 E) E T := by
    rw [← sIntegralUnits_empty]
    exact sIntegralUnits_mono _ _ (Set.empty_subset T)
  have ha : unitsOfAdicCompletion E P u ∈ integralUnits (𝓞 E) E :=
    unitsOfAdicCompletion_mem_integralUnits_iff.mpr hu1
  refine ⟨χ, ?_, fun T' hT' ↦ ⟨?_, θ, hθK, fun a ha haP ↦ ?_, fun x g hg ↦ ?_⟩⟩
  · -- `χ` is `μ` composed with the projection to `G_E^ab`
    change μ (γ : Field.absoluteGaloisGroupAbelianization E) = _
    rw [← hArt, hμArt, map_div, hθT _ (hT0 ha), hθT _ (hT0 (star_mem_integralUnits_iff.mpr ha)),
      unitsProj_unitsOfAdicCompletion, unitsProj_star_eq_one_iff.mpr
        (unitsProj_unitsOfAdicCompletion_of_ne hP u), map_one lg, div_one, hlg_u]
  · exact (IsLocallyConstant.iff_continuous χ).2 (hμc.comp continuous_quot_mk)
  · rw [hθT a (sIntegralUnits_mono _ _ hT' ha)]
    exact hlg_pow _ (pow_mem (haP P ⟨Set.mem_singleton P, fun h ↦ hPT (hT' h)⟩) k)
  · -- `χ` is `μ` composed with the projection to `G_E^ab`
    change μ (g : Field.absoluteGaloisGroupAbelianization E) = θ (x / star x)
    rw [hg, hμArt]

open FiniteAdeleRing in
/-- **Auxiliary prime data at a Frobenius prime.** Let `E` be a CM field, `q ≠ 0` and `T` a set of
finite places such that the finite ideles that are units off `T` and `Eˣ` generate the finite
ideles. Let `P ∉ T` be split, of norm `1 + q * k`, and `Q` a prime of `O` above `P` with an
arithmetic Frobenius element `σ` fixing a `q`-th root of every `T`-unit, such that every
arithmetic Frobenius element at `Q` lies in `W`. Then for a tame generator `γ` at `Q`
(`exists_isTameGeneratorAt`) there are `φ ∈ W` and `χ` with `χ(φ) = 1` forming auxiliary prime
data `(Q, φ, γ, χ)` at `P` for `q`, relative to every `T'` with `T' ∪ conj T' ⊆ T`: `χ` comes
from `exists_isFromU1_apply_eq_ofAdd_one` and `φ = σ γ ^ j` for a suitable `j`. -/
theorem exists_isAuxPrimeData_of_isArithFrobAtIntegralPrime [IsCMField E] {q k : ℕ}
    {T : Set (HeightOneSpectrum (𝓞 E))}
    (hT : sIntegralUnits (𝓞 E) E T ⊔ (unitEmbedding (𝓞 E) E).range = ⊤)
    {P : HeightOneSpectrum (𝓞 E)} (hPT : P ∉ T) (hP : P.conjPlace ≠ P)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = 1 + q * k)
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {σ : Field.absoluteGaloisGroup E} (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hroot : ∀ x ∈ T.unit E, ∃ y : AlgebraicClosure E,
      y ^ q = algebraMap E (AlgebraicClosure E) x ∧
        DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ y = y)
    {W : Set (Field.absoluteGaloisGroup E)}
    (hW : ∀ τ : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime τ Q → τ ∈ W) :
    ∃ (φ γ : Field.absoluteGaloisGroup E)
      (χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)), φ ∈ W ∧ χ φ = 1 ∧
      ∀ T' : Set (HeightOneSpectrum (𝓞 E)), T' ∪ HeightOneSpectrum.conjPlace ⁻¹' T' ⊆ T →
        IsAuxPrimeData T' P q Q φ γ χ := by
  -- `q ≠ 0`, as the residue field at `P` has more than one element
  have : NeZero q := ⟨by
    rintro rfl
    obtain ⟨h, -⟩ := Nat.card_eq_one_iff_unique.1 (by simpa using hcard)
    exact not_subsingleton _ h⟩
  obtain ⟨γ, hγ⟩ := exists_isTameGeneratorAt (v := P) Q
  obtain ⟨χ, hχγ, hχ⟩ := exists_isFromU1_apply_eq_ofAdd_one hT hPT hP hcard hσ hγ hroot
  have hγI : γ ∈ inertiaGroup E Q := (inertiaGroup_eq_map_inertiaSubgroup Q).symm ▸ hγ.mem_inertia
  set φ := σ * γ ^ (Multiplicative.toAdd (χ σ⁻¹)).val with hφ_def
  have hφ : IsArithFrobAtIntegralPrime φ Q := hσ.mul_of_mem_inertia (pow_mem hγI _)
  have hχφ : χ φ = 1 := by
    rw [hφ_def, map_mul, map_pow, hχγ, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val,
      ofAdd_toAdd, ← map_mul, mul_inv_cancel, map_one]
  refine ⟨φ, γ, χ, hW φ hφ, hχφ, fun T' hT' ↦ ?_⟩
  exact
    { toIsFromU1 := hχ T' hT'
      card_modEq := by rw [hcard]; simp [Nat.ModEq]
      liesOver := inferInstance
      isArithFrob := hφ
      isTameGenerator := hγ
      apply_tameGenerator := hχγ
      notMem := fun h ↦ hPT (hT' (Or.inl h))
      conjPlace_ne := hP }

/-! ### Auxiliary primes from Chebotarev's theorem -/

open FiniteAdeleRing in
/-- **Auxiliary primes with a prescribed Frobenius element.** Let `E` be a CM field, `q ≠ 0`, `S`
and `R` finite sets of finite places, and `z ∈ G_E` in the normal closure of the inertia above the
places of `R` outside `S ∪ conj S` and prime to `q`. For every neighbourhood `W` of `z` there are a
split prime `P ∉ R ∪ conj R` of prime norm and auxiliary prime data `(Q, φ, γ, χ)` at `P` for `q`,
relative to every set of places inside `S ∪ {w ∣ q}`, with `φ ∈ W` and `χ(φ) = 1`. -/
theorem exists_isAuxPrimeData [IsCMField E] {q : ℕ} (hq : q ≠ 0)
    {S R : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) (hR : R.Finite)
    {z : Field.absoluteGaloisGroup E} {W : Set (Field.absoluteGaloisGroup E)}
    (hz : z ∈ Subgroup.normalClosure (inertiaAbove E (AlgebraicClosure E)
      (R \ (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S ∪ {w | (q : 𝓞 E) ∈ w.asIdeal}))))
    (hW : W ∈ 𝓝 z) :
    ∃ P : HeightOneSpectrum (𝓞 E), P ∉ R ∧ P.conjPlace ∉ R ∧
      (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime ∧
      ∃ (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (_ : Q.IsPrime)
        (φ γ : Field.absoluteGaloisGroup E)
        (χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q)), φ ∈ W ∧ χ φ = 1 ∧
        ∀ T ⊆ S ∪ {w | (q : 𝓞 E) ∈ w.asIdeal}, IsAuxPrimeData T P q Q φ γ χ := by
  have : NeZero q := ⟨hq⟩
  set Lq : Set (HeightOneSpectrum (𝓞 E)) := {w | (q : 𝓞 E) ∈ w.asIdeal}
  have hLconj : HeightOneSpectrum.conjPlace ⁻¹' Lq ⊆ Lq := fun w hw ↦ by
    -- membership in `Lq` is membership of `q` in the ideal
    change (q : 𝓞 E) ∈ w.asIdeal
    simpa only [map_natCast] using (w.mem_asIdeal_conjPlace_iff (q : 𝓞 E)).1 hw
  have hinj : Function.Injective (HeightOneSpectrum.conjPlace (E := E)) :=
    Function.Involutive.injective fun w ↦ w.conjPlace_conjPlace
  obtain ⟨T, hTfin, hS₀T, hTR, hT⟩ := exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top E
    ((hS.union (hS.preimage hinj.injOn)).union (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hq)))
    hR
  -- `z` fixes the `q`-th roots of the `T`-units, which is an open condition
  obtain ⟨ζ, hζ, O₀, hO₀, hzO₀, hO₀fix⟩ := exists_isOpen_forall_apply_eq_self hq hTfin
    fun x hx t ht ↦ apply_eq_self_of_mem_normalClosure_inertiaAbove hq
      (fun w (hw : w ∈ R \ _) hwT ↦ hw.2 (hTR ⟨hwT, hw.1⟩))
      (fun w (hw : w ∈ R \ _) h ↦ hw.2 (Or.inr h)) hz hx ht
  -- Chebotarev: a split place `w` of prime norm off `T ∪ R ∪ conj R`
  have hPl : NumberField.Set.HasDirichletDensity ((TauCeti.higherDegreePrimes E)ᶜ ∩
      {w | w ∉ T ∧ w ∉ R ∧ w.conjPlace ∉ R ∧
        ¬((Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace = w)}) 1 := by
    refine TauCeti.hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one
      (NumberField.Set.hasDirichletDensity_one_of_finite_compl ?_)
    refine (((hTfin.union hR).union (hR.preimage hinj.injOn)).union
      (TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E)).subset fun w hw ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hw
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  obtain ⟨w, ⟨hwdeg, hwT, hwR, hwcR, hwc⟩, Q, hQ, hQw, hO_frob⟩ :=
    exists_forall_isArithFrobAtIntegralPrime_mem hPl (hO₀.inter isOpen_interior)
      ⟨hzO₀, mem_interior_iff_mem_nhds.2 hW⟩
  have := hQ.isPrime
  have : Q.LiesOver w.asIdeal := ⟨hQw.symm⟩
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  obtain ⟨hσζ, hσroot⟩ := hO₀fix σ (hO_frob σ hσ).1
  have habs : (Ideal.absNorm w.asIdeal).Prime := TauCeti.compl_higherDegreePrimes.subset hwdeg
  obtain ⟨k, hk⟩ := exists_natCard_eq_one_add_mul_of_apply_eq_self hQw hσ
    (fun h ↦ hwT (hS₀T (Or.inr h))) hζ hσζ
  -- the character and the corrected Frobenius element
  obtain ⟨φ, γ, χ, hφW, hχφ, hdata⟩ := exists_isAuxPrimeData_of_isArithFrobAtIntegralPrime hT hwT
    (fun h ↦ hwc ⟨habs, h⟩) hk hσ hσroot (W := W) fun τ hτ ↦ interior_subset (hO_frob τ hτ).2
  refine ⟨w, hwR, hwcR, by rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply], Q,
    inferInstance, φ, γ, χ, hφW, hχφ, fun T' hT' ↦ hdata T' (Set.union_subset
      (fun v hv ↦ hS₀T ?_) (fun v hv ↦ hS₀T ?_))⟩
  · rcases hT' hv with h | h
    exacts [Or.inl (Or.inl h), Or.inr h]
  · rcases hT' hv with h | h
    exacts [Or.inl (Or.inr h), Or.inr (hLconj h)]

end TauCeti.GaloisRep
