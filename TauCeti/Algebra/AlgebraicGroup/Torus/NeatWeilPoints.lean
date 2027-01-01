/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.NeatPoint
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.PrimeWeilPoint
public import TauCeti.RingTheory.Spectrum.Prime.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Decomposition
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Density
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisNorm
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.LocalGlobal.PrimePowerGenerator
import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Density of neat Weil points

For a rational torus satisfying the lattice form of the Serre condition and split at
a prime, the positive powers of its rational Weil points at that prime are Zariski
dense. The torsion order of a splitting field gives an exponent whose powers
are all neat.

The norm construction follows Mark Kisin, Keerthi Madapusi Pera and Sug Woo Shin,
*Honda-Tate theory for Shimura varieties*, Lemma 2.2.10.
-/

public section

open IsDedekindDomain NumberField TauCeti.MultiplicativeType
open scoped NumberField Pointwise TensorProduct

namespace TauCeti.HopfAlgebra

private theorem characterValue_pow_galoisNorm_pointOfCocharacter_ne_one
    {L H : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [CommRing H] [_root_.HopfAlgebra ℚ H] [Coalgebra.IsCocomm ℚ H]
    (p : ℕ) [Fact p.Prime] (hsplit : SplitsOver ℚ L H) (hlocal : SplitsOver ℚ ℚ_[p] H)
    (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]
    {a : 𝓞 L} {n : ℕ} (hn : 0 < n) (ha : Ideal.span {a} = w.asIdeal ^ n)
    (u : Lˣ) (hu : (u : L) = algebraMap (𝓞 L) L a)
    (ν : CocharacterGroup ℚ L H) (χ : CharacterGroup ℚ L H) (hν : ν (.ofMul χ) ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    χ.characterValue L (AlgHom.pointsBaseChange L
      (galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν)) ^ m)) ≠ 1 := by
  classical
  let v := w.valuation L
  let D := MulAction.stabilizer (Gal(L/ℚ)) w.asIdeal
  let S : Finset (Gal(L/ℚ)) := Finset.univ.filter (· ∈ D)
  let t (σ : Gal(L/ℚ)) : Lˣ := Units.map (σ : L →* L) u
  have ht (σ : Gal(L/ℚ)) : v.ord (t σ : L) = if σ ∈ D then (n : ℤ) else 0 := by
    apply (v.ord_eq_iff_valuation_eq_exp_neg (((Units.isUnit (t σ)).map v).ne_zero)).2
    -- The unit map of a field automorphism restricts its underlying ring map.
    change v (σ (u : L)) = _
    rw [hu, w.valuation_algEquiv_algebraMap_eq_ite_of_span_singleton_eq_pow ha σ]
    by_cases h : σ ∈ D <;> simp [D, h]
  have hterm (σ : Gal(L/ℚ)) :
      v.ord (↑(t σ ^ ν (.ofMul (σ⁻¹ • χ))) : L) =
        if σ ∈ D then (n : ℤ) * ν (.ofMul χ) else 0 := by
    rw [Units.val_zpow_eq_zpow_val, Valuation.ord_zpow, ht]
    by_cases hσ : σ ∈ D
    · have hfix := smul_characterGroup_eq_self_of_splitsOver_padic p w hlocal
        ⟨σ⁻¹, D.inv_mem hσ⟩ χ
      simp only [ite_eq_left hσ]
      rw [show σ⁻¹ • χ = χ from hfix, mul_comm]
    · simp [hσ]
  have hord :
      v.ord (↑(χ.characterValue L (AlgHom.pointsBaseChange L
        (galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν))))) : L) =
        (S.card : ℤ) * ((n : ℤ) * ν (.ofMul χ)) := by
    -- View the unit coercion as a homomorphism so that it commutes with the product.
    change v.ord (Units.coeHom L _) = _
    rw [characterValue_pointsBaseChange_galoisNorm_pointOfCocharacter hsplit, map_prod]
    -- Express each factor through t, as in the termwise order formula.
    change v.ord (∏ σ : Gal(L/ℚ), (↑(t σ ^ ν (.ofMul (σ⁻¹ • χ))) : L)) = _
    rw [Valuation.ord_prod v Finset.univ
      (fun σ _ ↦ ((Units.isUnit (t σ ^ ν (.ofMul (σ⁻¹ • χ)))).map v).ne_zero)]
    simp only [hterm, ← Finset.sum_filter]
    simp [S]
  have hs : S.card ≠ 0 := (Finset.card_pos.mpr ⟨1, by simp [S, D]⟩).ne'
  intro h
  have hz := congrArg (fun z : Lˣ ↦ v.ord (z : L)) h
  rw [map_pow, map_pow, Units.val_pow_eq_pow_val, Valuation.ord_pow, hord] at hz
  have hne : (m : ℤ) * ((S.card : ℤ) * ((n : ℤ) * ν (.ofMul χ))) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hm.ne')
      (mul_ne_zero (by exact_mod_cast hs) (mul_ne_zero (by exact_mod_cast hn.ne') hν))
  exact hne (by simpa using hz)

private theorem exists_primeWeilPoint_characterValue_pow_ne_one
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ}
    (p : ℕ) [Fact p.Prime]
    (hL : splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H))
    (hp : splitTorusCommHopfAlgProperty ℚ_[p]
      (FiniteTypeCommHopfAlgCat.baseChange (K := ℚ_[p]) H))
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup H.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    (m : ℕ) (hm : 0 < m) (χ : CharacterGroup ℚ L H.obj) (hχ : χ ≠ 1) :
    ∃ γ : WithConv (H.obj →ₐ[ℚ] ℚ), IsPrimeWeilPoint p γ ∧
      χ.characterValue L (AlgHom.pointsBaseChange L (γ ^ m)) ≠ 1 := by
  have hsplit : SplitsOver ℚ L H.obj := hL.span_groupLike_eq_top
  have hlocal : SplitsOver ℚ ℚ_[p] H.obj := hp.span_groupLike_eq_top
  have hT := torusCommHopfAlgProperty.of_baseChange ℚ L H hL
  have : Coalgebra.IsCocomm ℚ H.obj := hT.isCocomm ℚ H
  obtain ⟨r, ⟨i⟩⟩ := (splitTorusCommHopfAlgProperty_iff L _).mp hL
  let e : CharacterGroup ℚ L H.obj ≃* Multiplicative (ULift (Fin r) →₀ ℤ) :=
    let e₀ := _root_.CommHopfAlgCat.ofIso ((finiteTypeCommHopfAlgProperty L).ι.mapIso i)
    e₀.mapGroupLike.symm.trans (MonoidAlgebra.groupLikeEquiv L)
  have he : (e χ).toAdd ≠ 0 := by
    intro h
    exact hχ (e.injective (Multiplicative.toAdd.injective (by simpa using h)))
  obtain ⟨j, hj⟩ : ∃ j, (e χ).toAdd j ≠ 0 := by
    by_contra! h
    exact he (Finsupp.ext h)
  let ψ : CharacterGroup ℚ L H.obj →* Multiplicative ℤ :=
    (FunLike.evalAddMonoidHom (ULift (Fin r) →₀ ℤ) j).toMultiplicative.comp e.toMonoidHom
  let ν := (MonoidHom.intDualMulEquiv (X := CharacterGroup ℚ L H.obj) ψ).toAdd
  have hν : ν (.ofMul χ) ≠ 0 := by
    dsimp only [ν]
    rw [MonoidHom.toAdd_intDualMulEquiv_apply_ofMul]
    -- The dual pairing at χ evaluates its coordinate at j.
    change (e χ).toAdd j ≠ 0
    exact hj
  let ι : L →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  let w := ι.toRingHom.padicPrime p
  let n := classNumber L
  have ha' : (w.asIdeal ^ n).IsPrincipal := by
    simpa [n, classNumber, Nat.card_eq_fintype_card] using ClassGroup.isPrincipal_pow_card w.asIdeal
  let a := Submodule.IsPrincipal.generator (w.asIdeal ^ n)
  have ha : Ideal.span {a} = w.asIdeal ^ n := Ideal.span_singleton_generator _
  have hadiv : a ∣ (p : 𝓞 L) ^ n := Ideal.mem_span_singleton.mp <| by
    rw [ha]
    exact Ideal.pow_mem_pow (ι.toRingHom.natCast_p_mem_padicPrime p) n
  have hap : a ≠ 0 := by
    obtain ⟨b, hb⟩ := hadiv
    intro ha0
    have hp0 : (p : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [ha0, zero_mul] at hb
    exact pow_ne_zero n hp0 hb
  have hau : algebraMap (𝓞 L) L a ≠ 0 := by
    simpa using (IsFractionRing.injective (𝓞 L) L).ne hap
  let u := Units.mk0 (algebraMap (𝓞 L) L a) hau
  have hu : (u : L) = algebraMap (𝓞 L) L a := rfl
  refine ⟨galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν)), ?_, ?_⟩
  · exact (isPrimeWeilPoint_iff_isPrimeUnit_of_multiplicativeType
      (hT.multiplicativeType ℚ H) hc hS).2
      (isPrimeUnit_galoisNorm_pointOfCocharacter_of_dvd_natCast_pow hsplit p hadiv u hu ν)
  · exact characterValue_pow_galoisNorm_pointOfCocharacter_ne_one p hsplit hlocal w
      (classNumber_pos L) ha u hu ν χ hν m hm

/-- On a rational torus satisfying the lattice Serre condition and split at p,
a function vanishing on all mth powers of rational p-Weil points is zero for
every positive m. -/
theorem eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (p : ℕ) [Fact p.Prime]
    (hL : splitTorusCommHopfAlgProperty L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H))
    (hp : splitTorusCommHopfAlgProperty ℚ_[p]
      (FiniteTypeCommHopfAlgCat.baseChange (K := ℚ_[p]) H))
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup H.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    (m : ℕ) (hm : 0 < m) {f : H.obj}
    (hf : ∀ γ : WithConv (H.obj →ₐ[ℚ] ℚ), IsPrimeWeilPoint p γ → (γ ^ m).ofConv f = 0) :
    f = 0 := by
  have hT := torusCommHopfAlgProperty.of_baseChange ℚ L H hL
  have : Coalgebra.IsCocomm ℚ H.obj := hT.isCocomm ℚ H
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hgeom := (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
    ((multiplicativeTypeCommHopfAlgProperty_iff ℚ H).mp (hT.multiplicativeType ℚ H))
  let P := primeWeilPointSubgroup p hgeom
  let S := P.map (powMonoidHom m)
  apply eq_zero_of_forall_apply_eq_zero_of_character_separation hL.span_groupLike_eq_top S
  · intro χ hχ
    obtain ⟨γ, hγ, h⟩ := exists_primeWeilPoint_characterValue_pow_ne_one p hL hp hc hS m hm χ hχ
    refine ⟨⟨γ ^ m, ?_⟩, h⟩
    exact ⟨γ, mem_primeWeilPointSubgroup.mpr hγ, rfl⟩
  · rintro ⟨_, γ, hγ, rfl⟩
    exact hf γ (mem_primeWeilPointSubgroup.mp hγ)

/-- The torsion order of a splitting number field is an exponent making each
rational point of a group split by that field neat over the complex numbers. -/
theorem isNeatPoint_mapValue_pow_torsionOrder_of_splitsOver
    {L H : Type*} [Field L] [NumberField L] [CommRing H] [_root_.HopfAlgebra ℚ H]
    (hsplit : SplitsOver ℚ L H) (γ : WithConv (H →ₐ[ℚ] ℚ)) :
    IsNeatPoint (AlgHom.mapValue (Algebra.ofId ℚ ℂ) (γ ^ NumberField.Units.torsionOrder L)) := by
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra L ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ L ℂ := .of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  simpa only [AlgHom.mapValue_mapValue_ofId, map_pow] using
    isNeatPoint_mapValue_pow_torsionOrder (K := ℂ) hsplit
      (AlgHom.mapValue (Algebra.ofId ℚ L) γ)

/-- For a rational torus satisfying the lattice Serre condition and split at p,
the p-Weil points have neat mth powers forming a Zariski-dense subgroup for
some positive m. -/
theorem exists_pow_isNeatPoint_dense
    {H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (hT : torusCommHopfAlgProperty ℚ H)
    (p : ℕ) [Fact p.Prime]
    (hp : splitTorusCommHopfAlgProperty ℚ_[p]
      (FiniteTypeCommHopfAlgCat.baseChange (K := ℚ_[p]) H))
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup H.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ) :
    ∃ m : ℕ, 0 < m ∧
      (∀ γ : WithConv (H.obj →ₐ[ℚ] ℚ), IsPrimeWeilPoint p γ →
        IsNeatPoint (AlgHom.mapValue (Algebra.ofId ℚ ℂ) (γ ^ m))) ∧
      ∀ f : H.obj, (∀ γ : WithConv (H.obj →ₐ[ℚ] ℚ), IsPrimeWeilPoint p γ →
        (γ ^ m).ofConv f = 0) → f = 0 := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  have : NumberField (L : Type) := {}
  exact ⟨NumberField.Units.torsionOrder L, NumberField.Units.torsionOrder_pos L,
    fun γ _ ↦ isNeatPoint_mapValue_pow_torsionOrder_of_splitsOver hL.span_groupLike_eq_top γ,
    fun _ ↦ eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero p hL hp hc hS _
      (NumberField.Units.torsionOrder_pos L)⟩

/-- Positive powers of the rational prime Weil points form a dense family of points of
the rational spectrum. The case `m = 1` gives density of the whole Weil subgroup. -/
theorem denseRange_primeWeilPoint_pow
    {H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (p : ℕ) [Fact p.Prime]
    (hT : torusCommHopfAlgProperty ℚ H)
    (hp : splitTorusCommHopfAlgProperty ℚ_[p]
      (FiniteTypeCommHopfAlgCat.baseChange (K := ℚ_[p]) H))
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup H.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ) {m : ℕ} (hm : 0 < m) :
    DenseRange (fun γ : {g : WithConv (H.obj →ₐ[ℚ] ℚ) // IsPrimeWeilPoint p g} ↦
      PrimeSpectrum.comap (γ.val ^ m).ofConv.toRingHom
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ)) := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  have : NumberField (L : Type) := {}
  refine PrimeSpectrum.denseRange_comap_bot_of_forall_map_eq_zero _ (fun f hf ↦ ?_)
  exact eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero p hL hp hc hS m hm
    (fun γ hγ ↦ hf ⟨γ, hγ⟩)

end TauCeti.HopfAlgebra
