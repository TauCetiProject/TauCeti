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
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.PrimeWeilPoint
public import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Decomposition
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Density
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.GaloisNorm
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.Discrete.Order
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Finite
import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Density of neat Weil points

For a rational torus satisfying the lattice form of the Serre condition and split at
a prime, the positive powers of its rational Weil points at that prime are Zariski
dense. A uniform neat exponent for the torus makes all those powers neat.

For the density statement, see Mark Kisin, Keerthi Madapusi Pera and Sug Woo Shin,
*Honda-Tate theory for Shimura varieties*, Lemma 2.2.10. Here the separating points
are Galois norms of cocharacter points whose parameters generate powers of prime ideals.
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
    simp only [t, Units.coe_map, MonoidHom.coe_ofClass, hu]
    simpa only [D, v, apply_ite, neg_zero, WithZero.exp_zero] using
      w.valuation_algEquiv_algebraMap_eq_ite_of_span_singleton_eq_pow ha σ
  have hterm (σ : Gal(L/ℚ)) :
      v.ord (↑(t σ ^ ν (.ofMul (σ⁻¹ • χ))) : L) =
        if σ ∈ D then (n : ℤ) * ν (.ofMul χ) else 0 := by
    rw [Units.val_zpow_eq_zpow_val, Valuation.ord_zpow, ht]
    by_cases hσ : σ ∈ D
    · have hfix : σ⁻¹ • χ = χ :=
        smul_characterGroup_eq_self_of_splitsOver_padic p w hlocal ⟨σ⁻¹, D.inv_mem hσ⟩ χ
      simp only [ite_eq_left hσ]
      rw [hfix, mul_comm]
    · simp [hσ]
  have hord :
      v.ord (↑(χ.characterValue L (AlgHom.pointsBaseChange L
        (galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν))))) : L) =
        (S.card : ℤ) * ((n : ℤ) * ν (.ofMul χ)) := by
    rw [characterValue_pointsBaseChange_galoisNorm_pointOfCocharacter hsplit, Units.coe_prod]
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
  have : IsMulTorsionFree (CharacterGroup ℚ L H.obj) := hL.isMulTorsionFree_groupLike
  -- Instance search finds the additive monoid through Additive.addCommMonoid, but the ℤ-module
  -- instance AddCommGroup.toIntModule is over the monoid projected from AddCommGroup. The two
  -- monoids are definitionally equal, but unification does not recover the group from the first,
  -- so without this choice Module ℤ is not found when stating the dual separation lemma.
  let _ : AddCommMonoid (Additive (CharacterGroup ℚ L H.obj)) :=
    (inferInstance : AddCommGroup (Additive (CharacterGroup ℚ L H.obj))).toAddCommMonoid
  have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup ℚ L H.obj))
  obtain ⟨ν, hν⟩ := Module.Projective.exists_dual_ne_zero ℤ
    (V := Additive (CharacterGroup ℚ L H.obj)) (x := Additive.ofMul χ) (by simpa using hχ)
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
  have hap : a ≠ 0 := w.ne_zero_of_span_singleton_eq_pow ha
  have hau : algebraMap (𝓞 L) L a ≠ 0 := by
    simpa using (IsFractionRing.injective (𝓞 L) L).ne hap
  let u := Units.mk0 (algebraMap (𝓞 L) L a) hau
  have hu : (u : L) = algebraMap (𝓞 L) L a := Units.val_mk0 hau
  refine ⟨galoisNorm ℚ (pointOfCocharacter hsplit u (.ofAdd ν)), ?_, ?_⟩
  · exact (isPrimeWeilPoint_iff_isPrimeUnit_of_multiplicativeType
      (hT.multiplicativeType ℚ H) hc hS).2
      (isPrimeUnit_galoisNorm_pointOfCocharacter_of_dvd_natCast_pow_of_eq_algebraMap
        hsplit p hadiv u hu ν)
  · exact characterValue_pow_galoisNorm_pointOfCocharacter_ne_one p hsplit hlocal w
      (classNumber_pos L) ha u hu ν χ hν m hm

/-- Let a rational torus split over `ℚ_[p]` for a prime `p` and satisfy the lattice
Serre condition for complex conjugation `c`. For `m > 0`, a regular function that
vanishes on all `m`th powers of rational `p`-Weil points is zero. -/
theorem eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero
    {H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (p : ℕ) [Fact p.Prime]
    (hT : torusCommHopfAlgProperty ℚ H)
    (hp : splitTorusCommHopfAlgProperty ℚ_[p]
      (FiniteTypeCommHopfAlgCat.baseChange (K := ℚ_[p]) H))
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : c ∈ NumberField.complexConjugations (AlgebraicClosure ℚ))
    (hS : ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup H.obj, c • χ = χ →
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), σ • χ = χ)
    (m : ℕ) (hm : 0 < m) {f : H.obj}
    (hf : ∀ γ : WithConv (H.obj →ₐ[ℚ] ℚ), IsPrimeWeilPoint p γ → (γ ^ m).ofConv f = 0) :
    f = 0 := by
  obtain ⟨L, hL⟩ := hT.exists_finiteGalois_split
  have : NumberField (L : Type) := {}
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
    exact Subgroup.mem_map.mpr ⟨γ, mem_primeWeilPointSubgroup.mpr hγ, powMonoidHom_apply _ _⟩
  · intro s
    obtain ⟨γ, hγ, heq⟩ := Subgroup.mem_map.mp s.property
    rw [← heq, powMonoidHom_apply]
    exact hf γ (mem_primeWeilPointSubgroup.mp hγ)

/-- Let a rational torus split over `ℚ_[p]` for a prime `p` and satisfy the lattice
Serre condition for complex conjugation `c`. For some positive exponent, the powers of
the rational `p`-Weil points are neat over `ℂ` and detect zero regular functions. -/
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
  obtain ⟨m, hm, hneat⟩ := (hT.multiplicativeType ℚ H).exists_pos_forall_isNeatPoint_pow ℂ
  exact ⟨m, hm, fun γ _ ↦ by simpa only [map_pow] using hneat γ,
    fun _ ↦ eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero p hT hp hc hS m hm⟩

/-- Let a rational torus split over `ℚ_[p]` for a prime `p` and satisfy the lattice
Serre condition for complex conjugation `c`. For `m > 0`, the `m`th powers of rational
`p`-Weil points form a dense family in `PrimeSpectrum H.obj`. -/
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
  refine PrimeSpectrum.denseRange_comap_bot_of_forall_map_eq_zero _ (fun f hf ↦ ?_)
  exact eq_zero_of_forall_primeWeilPoint_pow_apply_eq_zero p hT hp hc hS m hm
    (fun γ hγ ↦ hf ⟨γ, hγ⟩)

end TauCeti.HopfAlgebra
