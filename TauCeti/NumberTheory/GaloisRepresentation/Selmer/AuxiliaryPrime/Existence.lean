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
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.ArtinSymbol
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Existence
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CharacterExtension
public import TauCeti.RingTheory.Valuation.Discrete.DiscreteLog

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Kummer
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Auxiliary primes with a prescribed Frobenius element

Let `E` be a CM field, `G_E = Gal(Eᵃˡᵍ/E)` and `q ≠ 0`. This file constructs auxiliary prime data
(`TauCeti.GaloisRep.IsAuxPrimeData`) at primes `P` produced by Chebotarev's theorem, with a
Frobenius element in a prescribed open set: for finite sets `S`, `R` of finite places and `z` in
the normal closure of the inertia above the places of `R` outside `S ∪ conj S` and prime to `q`,
every neighbourhood `W` of `z` contains a Frobenius element `φ` of auxiliary prime data
`(Q, φ, γ, χ)` at a split prime `P ∉ R ∪ conj R` of prime norm, with `χ(φ) = 0 ∈ ℤ/q`, relative
to every set of places inside `S ∪ {w ∣ q}` (`TauCeti.GaloisRep.exists_isAuxPrimeData`).

The method follows the governing-field idea of Gras and Munnier's Théorème 1.1, a criterion for
the existence of a cyclic extension of degree `ℓ` totally ramified at a finite set `T` of tame
places and unramified elsewhere, stated through a product relation among the Frobenius elements
of the places of `T` in a governing Kummer field. This file does not prove that criterion: it
instead uses Chebotarev's theorem to find a prime `P` whose Frobenius element fixes the Kummer
roots of the `T`-units, and builds from this a character from `U(1)`, ramified only at `P` and its
conjugate, in the anticyclotomic setting. The construction is the following.

1. Choose a finite `T ⊇ S ∪ conj S ∪ {w ∣ q}`, meeting `R` only there, such that the finite ideles
   that are units off `T` and `Eˣ` generate all finite ideles. The `T`-units are finitely
   generated, so their `q`-th roots generate a finite extension `L` of `E`, the Kummer field
   `TauCeti.kummerField` of the `T`-units.
2. The inertia groups above the places of `R` off `T` fix every `q`-th root of a `T`-unit, and
   these elements form a normal subgroup, so `z` fixes `L`
   (`TauCeti.GaloisRep.apply_eq_self_of_mem_normalClosure_inertiaAbove`).
3. Chebotarev gives a split place `P` of prime norm off `T ∪ R ∪ conj R` and a prime `Q` above it
   at which every arithmetic Frobenius element fixes `L` and lies in `W`
   (`NumberField.Set.HasDirichletDensity.exists_forall_isArithFrobAtIntegralPrime_mem`): fixing
   `L` is an open condition, as `L` is finite over `E`. Then
   `N P ≡ 1 (mod q)` (`TauCeti.GaloisRep.exists_natCard_eq_one_add_mul_of_apply_eq_self`) and a
   Frobenius element `σ` at `Q` fixes every `q`-th root of every `T`-unit.
4. Let `γ` be a tame generator at `Q` and `u` a unit at `P` with `Art_P(u) = γ`, whose residue
   generates (`TauCeti.GaloisRep.exists_unit_finiteIdeleArtinMap_eq_of_isTameGeneratorAt`). The
   discrete logarithm at `P` sending `u` to `1` kills the `T`-units, since `σ` fixes their roots, so
   it extends to an idele class character `θ`; the existence theorem of class field theory turns
   `x ↦ θ(x / conj x)` into a character `χ` of `G_E` coming from `U(1)`, with `χ(γ) = 1 ∈ ℤ/q`
   (`TauCeti.GaloisRep.exists_isFromU1_apply_eq_ofAdd_one`).
5. `φ = σ γ^j` is again a Frobenius element at `Q`, with `χ(φ) = 0 ∈ ℤ/q` for a suitable `j`.

## Main results

* `TauCeti.GaloisRep.exists_isAuxPrimeData`: auxiliary prime data with a Frobenius element in a
  prescribed neighbourhood.
* `TauCeti.GaloisRep.exists_isFromU1_apply_eq_ofAdd_one`: a character from `U(1)` for `{P}`, at a
  split prime `P ∉ T` of norm `N P ≡ 1 (mod q)`, with value `1 ∈ ℤ/q` at a tame generator (so
  ramified at `P` when `q > 1`), when the finite ideles that are units off `T` and `Eˣ` generate
  the finite ideles and a Frobenius element at `P` fixes a `q`-th root of every `T`-unit.
* `TauCeti.GaloisRep.exists_isAuxPrimeData_of_isArithFrobAtIntegralPrime`: auxiliary prime data
  at a given Frobenius prime.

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

/-! ### The character at an auxiliary prime -/

open FiniteAdeleRing in
/-- **A character from `U(1)` at an auxiliary prime.** Let `E` be a CM field and `T` a set of
finite places such that the finite ideles that are units off `T` and `Eˣ` generate the finite
ideles. Let `P ∉ T` be split, of norm `1 + q * k`, and `Q` a prime of `O` above `P` with an
arithmetic Frobenius element `σ` fixing a `q`-th root of every `T`-unit, and a tame generator `γ`.
Then some character `χ : G_E → ℤ/q` has `χ(γ) = 1 ∈ ℤ/q` and comes from `U(1)` for `T'` and `{P}`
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
  have hϖ : ∃ ϖ : P.adicCompletion E, Valued.v ϖ = WithZero.exp (-1) :=
    P.valuedAdicCompletion_surjective E (WithZero.exp (-1))
  -- the discrete logarithm at `P` kills the `T`-units, so extends to idele classes
  obtain ⟨lg, hlg_cont, hlg_u, hlg_pow⟩ := exists_continuous_discreteLog hcard' hϖ hu hgen
  have hlgT (x : Eˣ) (hx : unitEmbedding (𝓞 E) E x ∈ sIntegralUnits (𝓞 E) E T) :
      lg (unitsProj E P (unitEmbedding (𝓞 E) E x)) = 1 := by
    have hxT : x ∈ T.unit E := by
      rwa [← Subgroup.mem_comap, comap_unitEmbedding_sIntegralUnits] at hx
    obtain ⟨y, hy, hfix⟩ := hroot x hxT
    exact hlg_pow _ (pow_mem_principalUnitGroup_of_isArithFrobAtIntegralPrime hσ hcard
      (hxT P hPT) hy hfix)
  obtain ⟨θ, hθc, hθK, hθT⟩ := exists_continuous_ideleClassCharacter_of_local hT hlg_cont hlgT
  -- class field theory turns `x ↦ θ (x / conj x)` into a Galois character
  let θ' : (𝔸ᶠ[E])ˣ →* Multiplicative (ZMod q) :=
    θ.comp (MonoidHom.id _ / (starMulAut : MulAut (𝔸ᶠ[E])ˣ).toMonoidHom)
  have hθ'K (x : Eˣ) : θ' (unitEmbedding (𝓞 E) E x) = 1 := by
    simp [θ', star_unitEmbedding, hθK]
  obtain ⟨μ, ⟨hμc, hμ⟩, -⟩ := ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    θ' (hθc.comp (continuous_id.div' continuous_star)) hθ'K
  have hμArt (x : (𝔸ᶠ[E])ˣ) : μ (ClassFieldTheory.finiteIdeleArtinMap E x) = θ (x / star x) :=
    DFunLike.congr_fun hμ x
  let χ : Field.absoluteGaloisGroup E →* Multiplicative (ZMod q) := μ.comp (QuotientGroup.mk' _)
  have hT0 : integralUnits (𝓞 E) E ≤ sIntegralUnits (𝓞 E) E T := by
    rw [← sIntegralUnits_empty]
    exact sIntegralUnits_mono _ _ (Set.empty_subset T)
  refine ⟨χ, ?_, fun T' hT' ↦ ⟨?_, θ, hθK, fun a ha haP ↦ ?_, fun x g hg ↦ ?_⟩⟩
  · -- `χ` is `μ` composed with the projection to `G_E^ab`
    -- the conjugate of the unit at `P` is `1` at `P`, as `conj P ≠ P`
    have hstar : unitsProj E P (star (unitsOfAdicCompletion E P u)) = 1 :=
      unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne hP u)
    change μ (γ : Field.absoluteGaloisGroupAbelianization E) = _
    rw [← hArt, hμArt, hθT _ (hT0 (unitsOfAdicCompletion_div_star_mem_integralUnits hu1)), map_div]
    simp [unitsProj_unitsOfAdicCompletion, hstar, hlg_u]
  · exact (IsLocallyConstant.iff_continuous χ).2 (hμc.comp continuous_quot_mk)
  · rw [hθT a (sIntegralUnits_mono _ _ hT' ha)]
    exact hlg_pow _ (pow_mem (haP P ⟨Set.mem_singleton P, fun h ↦ hPT (hT' h)⟩) k)
  · -- `χ` is `μ` composed with the projection to `G_E^ab`
    change μ (g : Field.absoluteGaloisGroupAbelianization E) = θ (x / star x)
    rw [hg, hμArt]

open FiniteAdeleRing in
/-- **Auxiliary prime data at a Frobenius prime.** Let `E` be a CM field and `T` a set of finite
places such that the finite ideles that are units off `T` and `Eˣ` generate the finite ideles. Let
`P ∉ T` be split, of norm `1 + q * k` (so `q ≠ 0`), and `Q` a prime of `O` above `P` with an
arithmetic Frobenius element `σ` fixing a `q`-th root of every `T`-unit, such that every
arithmetic Frobenius element at `Q` lies in `W`. Then there are a tame generator `γ` at `Q`,
`φ ∈ W` and `χ` with `χ(φ) = 0 ∈ ℤ/q` forming auxiliary prime data `(Q, φ, γ, χ)` at `P` for `q`,
relative to every `T'` with `T' ∪ conj T' ⊆ T`. -/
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
  obtain ⟨γ, hγ⟩ := Q.exists_isTameGeneratorAt (v := P)
  obtain ⟨χ, hχγ, hχ⟩ := exists_isFromU1_apply_eq_ofAdd_one hT hPT hP hcard hσ hγ hroot
  have hγI : γ ∈ inertiaGroup E Q := (inertiaGroup_eq_map_inertiaSubgroup Q).symm ▸ hγ.mem_inertia
  set φ := σ * γ ^ (Multiplicative.toAdd (χ σ⁻¹)).val with hφ_def
  have hφ : IsArithFrobAtIntegralPrime φ Q := hσ.mul_of_mem_inertia (pow_mem hγI _)
  -- `χ (γ ^ j) = χ σ⁻¹`, as `χ γ` is the generator `ofAdd 1` of `ℤ/q`
  have hγj : χ (γ ^ (Multiplicative.toAdd (χ σ⁻¹)).val) = χ σ⁻¹ := by
    simp [hχγ, ← ofAdd_nsmul]
  have hχφ : χ φ = 1 := by
    rw [hφ_def, map_mul, hγj, ← map_mul, mul_inv_cancel, map_one]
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

/-- In a CM field, the split places of prime norm outside a finite set have Dirichlet density
one. -/
private theorem hasDirichletDensity_prime_absNorm_conjPlace_ne_notMem [IsCMField E]
    {F : Set (HeightOneSpectrum (𝓞 E))} (hF : F.Finite) :
    NumberField.Set.HasDirichletDensity {w : HeightOneSpectrum (𝓞 E) |
      (Ideal.absNorm w.asIdeal).Prime ∧ w.conjPlace ≠ w ∧ w ∉ F} 1 := by
  have hdeg := TauCeti.hasDirichletDensity_compl_higherDegreePrimes (K := E)
  rw [TauCeti.compl_higherDegreePrimes] at hdeg
  refine hdeg.of_finite_symmDiff
    (((TauCeti.NumberField.IsCMField.finite_prime_absNorm_and_conjPlace_eq E).union hF).subset
      fun w hw ↦ ?_)
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
  tauto

open FiniteAdeleRing in
/-- **Auxiliary primes with a prescribed Frobenius element.** Let `E` be a CM field, `q ≠ 0`, `S`
and `R` finite sets of finite places, and `z ∈ G_E` in the normal closure of the inertia above the
places of `R` outside `S ∪ conj S` and prime to `q`. For every neighbourhood `W` of `z` there are a
split prime `P ∉ R ∪ conj R` of prime norm and auxiliary prime data `(Q, φ, γ, χ)` at `P` for `q`,
relative to every set of places inside `S ∪ {w ∣ q}`, with `φ ∈ W` and `χ(φ) = 0 ∈ ℤ/q`. -/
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
  set Lq : Set (HeightOneSpectrum (𝓞 E)) := {w | (q : 𝓞 E) ∈ w.asIdeal}
  have hLconj : HeightOneSpectrum.conjPlace ⁻¹' Lq ⊆ Lq :=
    (HeightOneSpectrum.preimage_conjPlace_setOf_natCast_mem (E := E) q).subset
  obtain ⟨T, hTfin, hS₀T, hTR, hT⟩ := exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top E
    (hS.union_preimage_conjPlace.union (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hq))) hR
  -- the field generated by the `q`-th roots of the `T`-units is finite over `E`, and `z` fixes it
  have : Finite T := hTfin.to_subtype
  have : NeZero q := ⟨hq⟩
  have := Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg (B := T.unit E)
    ((Group.fg_iff_subgroup_fg _).1 inferInstance) hq
  have := Subgroup.isFiniteRelIndex_of_le_left (T.unit E)
    (Subgroup.map_le_range (powMonoidHom q : Eˣ →* Eˣ) (T.unit E))
  let L := kummerField (AlgebraicClosure E) q (T.unit E)
  have hzL : L ≤ FixedBy.intermediateField E (AlgebraicClosure E)
      (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) z :=
    kummerField_le_iff.2 fun x hx t ht ↦
      apply_eq_self_of_mem_normalClosure_inertiaAbove (Ω := AlgebraicClosure E)
        (fun w (hw : w ∈ R \ _) hwT ↦ hw.2 (hTR ⟨hwT, hw.1⟩))
        (fun w (hw : w ∈ R \ _) h ↦ hw.2 (Or.inr h)) hz hx ht
  -- Chebotarev: a split place `w` of prime norm off `T ∪ R ∪ conj R`
  obtain ⟨w, ⟨habs, hwc, hwF⟩, Q, hQ, hQw, hO_frob⟩ :=
    (hasDirichletDensity_prime_absNorm_conjPlace_ne_notMem
      (hTfin.union hR.union_preimage_conjPlace)).exists_forall_isArithFrobAtIntegralPrime_mem
      (L.fixingSubgroup_isOpen.inter isOpen_interior)
      ⟨(L.mem_fixingSubgroup_iff _).2 fun _ ht ↦ hzL ht, mem_interior_iff_mem_nhds.2 hW⟩
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hwF
  obtain ⟨hwT, hwR, hwcR⟩ := hwF
  have := hQ.isPrime
  have : Q.LiesOver w.asIdeal := ⟨hQw.symm⟩
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  -- `σ` fixes every `q`-th root of every `T`-unit
  have hσL {x : Eˣ} (hx : x ∈ T.unit E) {t : AlgebraicClosure E}
      (ht : t ^ q = algebraMap E _ (x : E)) :
      DFunLike.coe (F := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) σ t = t :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hO_frob σ hσ).1 t
      (mem_kummerField_of_pow_eq hx ht)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) q
  obtain ⟨k, hk⟩ := exists_natCard_eq_one_add_mul_of_apply_eq_self hQw hσ
    (fun h ↦ hwT (hS₀T (Or.inr h))) hζ (hσL (one_mem _) (by simp [hζ.pow_eq_one]))
  -- the character and the corrected Frobenius element
  obtain ⟨φ, γ, χ, hφW, hχφ, hdata⟩ := exists_isAuxPrimeData_of_isArithFrobAtIntegralPrime hT hwT
    hwc hk hσ (fun x hx ↦
      (IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos q)).imp fun t ht ↦ ⟨ht, hσL hx ht⟩)
    (W := W) fun τ hτ ↦ interior_subset (hO_frob τ hτ).2
  refine ⟨w, hwR, hwcR, by rwa [← Ideal.absNorm_eq_natCard], Q,
    inferInstance, φ, γ, χ, hφW, hχφ, fun T' hT' ↦ hdata T' (Set.union_subset
      (fun v hv ↦ hS₀T ((hT' hv).imp_left Or.inl))
      (fun v hv ↦ hS₀T ((hT' hv).imp Or.inr (@hLconj v))))⟩

end TauCeti.GaloisRep
