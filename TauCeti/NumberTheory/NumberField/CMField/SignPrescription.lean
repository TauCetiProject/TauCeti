/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Data.SignType.Parity
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddValuation
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Sign prescription in a CM field

Let `L` be a CM field with maximal real subfield `L⁺` and complex conjugation `x ↦ conj x`,
extended to the finite adeles `𝔸_f` of `L` as the star structure
(`NumberField.IsCMField.finiteAdeleConj`). Given a sign `ε_w ∈ {±1}` at every infinite place `w`
of `L`, with `∏_w ε_w = 1`, there are `a ∈ Lˣ` such that `φ(a)` is real of sign `ε_w` for every
complex embedding `φ` of `L` at `w`, and a finite idele `z` of `L` with `a · z · conj z = 1`
(`TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`). The same
holds with the signs prescribed along any finite family of complex embeddings inducing distinct
infinite places, with product `1` over the family
(`TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_of_injective`).

This is the input of the change of signs for hermitian forms over `L`. Scaling a hermitian form
`β` by `a` changes its signs at the infinite places by `ε`, and over the finite adeles the scaled
form is the transport of `β` by `z⁻¹`, since `conj (z⁻¹) · z⁻¹ = a`. So the two forms have the
same finite adelic invariants and differ only at the infinite places, by the prescribed signs.

The proof is class field theory for the quadratic extension `L / L⁺`. It follows the proof of
Hilbert sign prescription,
`TauCeti.NumberField.QuadraticForm.exists_hilbertSymbol_eq_ite_of_index_dvd_two`, but keeps the
idele norm in the decomposition `i = a · N(y)` below, which that proof discards.

Write `L = L⁺(√b)` with `b = (x - conj x)²` for some `x ≠ conj x`, so that `b` is negative
at every real place of `L⁺`
(`TauCeti.NumberField.IsCMField.exists_isSquare_algebraMap_and_neg`). The infinite places of
`L` and the real places of `L⁺` correspond, and the idele `i` of `L⁺` that is `ε_w` at the real
place below `w` and `1` at every other place lies in the kernel of the idele Hilbert character
`φ_b(x) = ∏_v (x_v, b)_v`, because `(-1, b)_v = -1` at each real place and the number of signs
`-1` is even. By the norm index theorem for `L / L⁺`
(`TauCeti.ClassFieldTheory.index_range_ideleClassNormMap_eq_two`), that kernel is
`L⁺ˣ · N_{L/L⁺}(𝕀_L)`
(`TauCeti.NumberField.QuadraticForm.sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter`), so
`i = a · N(y)` with `a ∈ L⁺ˣ` and `y` an idele of `L`. At a real place `v` of `L⁺` the symbol
`(N(y)_v, b)_v` is `1`, so `a` has the sign of `i_v`; at the finite places, read in `L`, the norm
`N(y)` is `y · conj y`
(`NumberField.IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap`), so the finite
part `z` of `y` satisfies `a · z · conj z = 1`. The norm index theorem is available for fields in
`Type`; the general statement follows by transport along `Shrink`.

At the level of fractional ideals the condition `∏_w ε_w = 1` can be dropped when a prime of `L⁺`
ramifies in `L` suitably. Suppose that `L` contains an integer `x` with `conj x = -x` whose norm to
`ℤ` is prime, as `ζ - ζ⁻¹` is for a primitive root of unity `ζ` of odd prime-power order. Then
`b = x * x` generates a prime `𝔭` of `L⁺` at which it has valuation one, so some unit `u` of the
completion at `𝔭` has `(u, b)_𝔭 = -1`. Multiplying `i` by `u` at `𝔭` when the number of signs `-1`
is odd puts it in the kernel of `φ_b`, and then `a · z · conj z` is a unit at every finite place.
Hence `(a) X conj X = 𝓞 L` for the fractional ideal `X` of `z`: the form `a x conj y` on `X` is a
perfect hermitian form of any prescribed signature
(`exists_sign_eq_and_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one`). In particular any CM
type of `L` is turned into any other by tensoring with such a hermitian line
(`exists_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one_and_re_pos_iff`).

## Main results

* `TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`: sign
  prescription with a finite idele `z` such that `a · z · conj z = 1`.
* `TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_of_injective`:
  the same, with the signs prescribed along an injective family of infinite places.
* `exists_sign_eq_and_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one`: given an integer
  `x` with `conj x = -x` of prime norm, sign prescription without a condition on the product of
  the signs, with a fractional ideal `X` such that `(a) X conj X = 𝓞 L`.
* `exists_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one_and_re_pos_iff`: under the same
  hypothesis, a hermitian line `(X, t)` positive exactly where two CM types agree.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 65:21 and 71:19a.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1–2.
* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), Lemma 4.8 and the proof of Proposition 4.7.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file `Lib/ClassField/Global/CMSplittingCharacters.lean`
  (`New.Cohomology.exists_sign_principalIdele_mul_norm_eq_one`), for the statement.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
  TauCeti.GlobalNumberFields TauCeti.NumberField.QuadraticForm
open TauCeti (hilbertSymbol hilbertSymbol_completion_eq_unitAtRealPlace
  hilbertSymbol_completion_neg_one_left_eq_neg_one hilbertSymbol_completion_one_left
  hilbertSymbol_unitAtRealPlace_eq_neg_one_iff)
open scoped ComplexConjugate AdeleGaloisAction nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

section General

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

local notation "K" => maximalRealSubfield L

/-- Let `a ∈ L⁺ˣ` and let `y` be an idele of `L`. Then `a · y_f · conj y_f` is the finite part of
the idele `a · N_{L/L⁺}(y)` of `L⁺`, extended to `L`. -/
private theorem algebraMap_mul_mul_star_eq {a : Kˣ} {y : IdeleGroup (𝓞 L) L}
    {x : IdeleGroup (𝓞 K) K}
    (hxy : IdeleGroup.unitEmbedding (𝓞 K) K a * ideleNormMap K L y = x) :
    algebraMap L (FiniteAdeleRing (𝓞 L) L) (algebraMap K L a) *
        (IdeleGroup.toFiniteIdele (𝓞 L) L y : FiniteAdeleRing (𝓞 L) L) *
        star (IdeleGroup.toFiniteIdele (𝓞 L) L y : FiniteAdeleRing (𝓞 L) L) =
      IdeleGroup.toFiniteIdele (𝓞 L) L (ideleExtension K L x) := by
  have h := congrArg (fun t ↦ (IdeleGroup.toFiniteIdele (𝓞 L) L (ideleExtension K L t) :
    FiniteAdeleRing (𝓞 L) L)) hxy
  simp only [map_mul, Units.val_mul] at h
  rw [IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap, ideleExtension_unitEmbedding] at h
  rw [mul_assoc, ← h]
  simp

omit [IsCMField L] in
open scoped Classical in
/-- Let `b ∈ L⁺ˣ` be a square in `L`, negative at every real place. If `a · N_{L/L⁺}(y)` is `-1`
at the places of a set `T` of infinite places and `1` at the other infinite places, then `a` is
negative exactly at the real places in `T`. -/
private theorem embedding_neg_iff {a b : Kˣ} {y : IdeleGroup (𝓞 L) L}
    {T : Finset (InfinitePlace K)} {f : IdeleGroup (𝓞 K) K} (hb : IsSquare (algebraMap K L b))
    (hneg : ∀ v : {v : InfinitePlace K // v.IsReal}, embedding_of_isReal v.property (b : K) < 0)
    (hf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord f = 1)
    (hxy : IdeleGroup.unitEmbedding (𝓞 K) K a * ideleNormMap K L y =
      (∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w
        (Units.map (algebraMap K w.Completion).toMonoidHom (-1))) * f)
    (v : {v : InfinitePlace K // v.IsReal}) :
    embedding_of_isReal v.property (a : K) < 0 ↔ v.val ∈ T := by
  have h := hilbertSymbol_ideleInfiniteCoord_unitEmbedding_mul_ideleNormMap hb a y v.val
  rw [hxy, map_mul, hf, mul_one, ideleInfiniteCoord_prod_ofCompletion v.val T
    fun w ↦ Units.map (algebraMap K w.Completion).toMonoidHom (-1)] at h
  split_ifs at h with hv
  · rw [hilbertSymbol_completion_neg_one_left_eq_neg_one v (hneg v),
      hilbertSymbol_completion_eq_unitAtRealPlace, eq_comm,
      hilbertSymbol_unitAtRealPlace_eq_neg_one_iff] at h
    exact iff_of_true h.1 hv
  · rw [hilbertSymbol_completion_one_left, hilbertSymbol_completion_eq_unitAtRealPlace] at h
    refine iff_of_false (fun ha ↦ ?_) hv
    have := (hilbertSymbol_unitAtRealPlace_eq_neg_one_iff v a b).mpr ⟨ha, hneg v⟩
    rw [← h] at this
    exact absurd this (by decide)

open scoped Classical in
/-- Let `ε` be a nonzero sign at each infinite place of `L`, and let `b ∈ L⁺ˣ` be a square in `L`,
negative at every real place. If `a · N_{L/L⁺}(y)` is `-1` at the real places of `L⁺` below the
places where `ε` is `-1`, times an idele with trivial infinite coordinates, then `a` is real of
sign `ε (mk φ)` under every complex embedding `φ` of `L`. -/
private theorem sign_eq_of_unitEmbedding_mul_ideleNormMap_eq {ε : InfinitePlace L → SignType}
    (hε : ∀ w, ε w ≠ 0) {a b : Kˣ} {y : IdeleGroup (𝓞 L) L} {f : IdeleGroup (𝓞 K) K}
    (hb : IsSquare (algebraMap K L b))
    (hneg : ∀ v : {v : InfinitePlace K // v.IsReal}, embedding_of_isReal v.property (b : K) < 0)
    (hf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord f = 1)
    (hxy : IdeleGroup.unitEmbedding (𝓞 K) K a * ideleNormMap K L y =
      (∏ w ∈ (Finset.univ.filter (ε · = -1)).map (equivInfinitePlace L).toEmbedding,
        IdeleGroup.ofCompletion (𝓞 K) K w
          (Units.map (algebraMap K w.Completion).toMonoidHom (-1))) * f)
    (φ : L →+* ℂ) :
    (φ (algebraMap K L a)).im = 0 ∧ SignType.sign (φ (algebraMap K L a)).re = ε (.mk φ) := by
  -- The real place `v` of `L⁺` below `φ`, at which the real embedding is `φ` on `L⁺`.
  set v := equivInfinitePlace L (.mk φ) with hvdef
  have hv : v.IsReal := IsTotallyReal.isReal v
  have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) :=
    isReal_mk_iff.mp (by rwa [← comap_mk, ← equivInfinitePlace_apply])
  have hφ : (embedding_of_isReal hv (a : K) : ℂ) = φ (algebraMap K L a) := by
    rw [embedding_of_isReal_apply, hvdef, equivInfinitePlace_apply, comap_mk,
      embedding_mk_eq_of_isReal hreal, RingHom.comp_apply]
  have hT : v ∈ (Finset.univ.filter (ε · = -1)).map (equivInfinitePlace L).toEmbedding ↔
      ε (.mk φ) = -1 := by
    simp only [hvdef, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hneg := embedding_neg_iff hb hneg hf hxy ⟨v, hv⟩
  rw [← hφ, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hr0 : embedding_of_isReal hv (a : K) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  rcases h : ε (.mk φ) with _ | _ | _
  · exact absurd h (hε _)
  · exact sign_neg (hneg.mpr (hT.mpr h))
  · exact sign_pos (lt_of_le_of_ne (not_lt.mp fun hn ↦ by simpa [h] using hT.mp (hneg.mp hn))
      hr0.symm)

end General

section TypeZero

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

local notation "K" => maximalRealSubfield L

open scoped Classical in
/-- Sign prescription for a CM field in `Type`, where the norm index theorem applies. -/
private theorem exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_zero
    (ε : InfinitePlace L → SignType) (hε : ∏ w, ε w = 1) :
    ∃ a : Lˣ, (∀ φ : L →+* ℂ, (φ a).im = 0 ∧ SignType.sign (φ a).re = ε (.mk φ)) ∧
      ∃ z : (FiniteAdeleRing (𝓞 L) L)ˣ,
        algebraMap L (FiniteAdeleRing (𝓞 L) L) a * z * star (z : FiniteAdeleRing (𝓞 L) L) = 1 := by
  obtain ⟨b, hbsq, hbneg⟩ : ∃ b : Kˣ, IsSquare (algebraMap K L b) ∧
      ∀ v : {v : InfinitePlace K // v.IsReal}, embedding_of_isReal v.property (b : K) < 0 :=
    exists_isSquare_algebraMap_and_neg
  -- The real places of `L⁺` below the places of `L` with sign `-1`.
  let T := (Finset.univ.filter (ε · = -1)).map (equivInfinitePlace L).toEmbedding
  let u (w : InfinitePlace K) : w.Completionˣ :=
    Units.map (algebraMap K w.Completion).toMonoidHom (-1)
  -- `-1` is a local non-norm at every real place, so `φ_b` is `-1` on each factor.
  have hu (w : InfinitePlace K) :
      ideleHilbertCharacter b (IdeleGroup.ofCompletion (𝓞 K) K w (u w)) = -1 :=
    (ideleHilbertCharacter_ofCompletion b w _).trans
      (hilbertSymbol_completion_neg_one_left_eq_neg_one ⟨w, IsTotallyReal.isReal w⟩ (hbneg _))
  have hx : ∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w (u w) ∈
      IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (ideleNormMap K L).range := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rw [sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter hbsq
      (dvd_of_eq (ClassFieldTheory.index_range_ideleClassNormMap_eq_two K L))
      (.inr ⟨⟨w, IsTotallyReal.isReal w⟩, hbneg _⟩), MonoidHom.mem_ker, map_prod,
      Finset.prod_congr rfl fun w _ ↦ hu w, Finset.prod_const, Finset.card_map]
    exact (SignType.even_card_filter_eq_neg_one_of_prod_eq_one hε).neg_one_pow
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Subgroup.mem_sup.mp hx
  have hε0 (w : InfinitePlace L) : ε w ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by rw [hε]; exact one_ne_zero) w (Finset.mem_univ _)
  refine ⟨Units.map (algebraMap K L).toMonoidHom a, fun φ ↦ ?_, IdeleGroup.toFiniteIdele (𝓞 L) L y,
    ?_⟩
  · simpa using sign_eq_of_unitEmbedding_mul_ideleNormMap_eq hε0 hbsq hbneg
      (f := 1) (by simp) (by rw [mul_one]; exact hxy) φ
  · have h := algebraMap_mul_mul_star_eq hxy
    rw [toFiniteIdele_ideleExtension, show IdeleGroup.toFiniteIdele (𝓞 K) K
      (∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w (u w)) = 1 by simp, map_one, Units.val_one] at h
    simpa using h

end TypeZero

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- **Sign prescription in a CM field.** Let `L` be a CM field and `ε` a sign at each infinite
place of `L`, with product `1`. Then there is `a ∈ Lˣ` such that `φ a` is real, of sign
`ε (mk φ)`, for every complex embedding `φ` of `L`, and a finite idele `z` of `L` with
`a · z · conj z = 1`, where `conj z = star z` is the complex conjugate of `z`. -/
theorem exists_sign_eq_and_algebraMap_mul_mul_star_eq_one (ε : InfinitePlace L → SignType)
    (hε : ∏ w, ε w = 1) :
    ∃ a : Lˣ, (∀ φ : L →+* ℂ, (φ a).im = 0 ∧ SignType.sign (φ a).re = ε (.mk φ)) ∧
      ∃ z : (FiniteAdeleRing (𝓞 L) L)ˣ,
        algebraMap L (FiniteAdeleRing (𝓞 L) L) a * z * star (z : FiniteAdeleRing (𝓞 L) L) = 1 := by
  -- Transport the statement from the copy `Shrink L` of `L` in `Type`.
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let e : Shrink.{0} L ≃+* L := Shrink.ringEquiv L
  have : NumberField (Shrink.{0} L) := .of_ringEquiv L (Shrink.{0} L) e.symm
  have : IsTotallyComplex (Shrink.{0} L) := ⟨fun w ↦ (isComplex_equivOfRingEquiv_iff e w).mp
    (IsTotallyComplex.isComplex _)⟩
  let : Algebra (Shrink.{0} L) L := e.toRingHom.toAlgebra
  have : IsCMField (Shrink.{0} L) := of_algebra _ L
  obtain ⟨a, ha, z, hz⟩ := exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_zero
    (ε ∘ equivOfRingEquiv e) (((equivOfRingEquiv e).prod_comp ε).trans hε)
  let f := finiteAdeleEquiv (Shrink.{0} L) L e
  refine ⟨Units.map e.toMonoidHom a, fun φ ↦ ?_, Units.map f.toMonoidHom z, ?_⟩
  · have h1 : (φ.comp e.toRingHom).comp (e.symm : L →+* Shrink.{0} L) = φ := by
      ext x
      simp
    have h := ha (φ.comp e.toRingHom)
    rw [Function.comp_apply, equivOfRingEquiv_mk, h1, RingHom.comp_apply] at h
    rwa [Units.coe_map]
  · have h := congrArg f hz
    rw [map_mul, map_mul, e.finiteAdeleEquiv_star, finiteAdeleEquiv_algebraMap, map_one] at h
    rwa [Units.coe_map, Units.coe_map]

/-- Prescribe signs along a finite family of embeddings inducing distinct infinite places,
with a finite idele whose norm cancels the resulting principal idele. -/
theorem exists_sign_eq_and_algebraMap_mul_mul_star_eq_one_of_injective
    {ι : Type*} [Fintype ι] (ψ : ι → L →+* ℂ)
    (hinj : Function.Injective fun i ↦ InfinitePlace.mk (ψ i)) {η : ι → SignType}
    (hη : ∏ i, η i = 1) :
    ∃ a : Lˣ, (∀ i, (ψ i a).im = 0 ∧ SignType.sign (ψ i a).re = η i) ∧
      ∃ z : (FiniteAdeleRing (𝓞 L) L)ˣ,
        algebraMap L (FiniteAdeleRing (𝓞 L) L) a * z * star (z : FiniteAdeleRing (𝓞 L) L) = 1 := by
  classical
  let s := Function.extend (fun i ↦ InfinitePlace.mk (ψ i)) η 1
  have hs : ∏ v, s v = 1 := by
    rw [Finset.prod_extend_one_of_injective _ hinj (fun _ ↦ Finset.mem_univ _), hη]
  obtain ⟨a, ha, z, hz⟩ := exists_sign_eq_and_algebraMap_mul_mul_star_eq_one s hs
  refine ⟨a, fun i ↦ ?_, z, hz⟩
  simpa only [s, hinj.extend_apply] using ha (ψ i)

/-! ### Sign prescription at a ramified prime -/

section Ramified

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

local notation "K" => maximalRealSubfield L

/-- A purely imaginary integer `x` of prime norm: `x * x` lies in `L⁺`, and generates a prime of
`𝓞 L⁺` at which it has valuation `exp (-1)`. -/
private theorem exists_valuation_eq_exp_neg_one {x : 𝓞 L} (hx : complexConj L (x : L) = -x)
    (hxp : Prime (Algebra.norm ℤ x)) :
    ∃ (b : Kˣ) (v : HeightOneSpectrum (𝓞 K)), algebraMap K L b = x * x ∧
      v.valuation K (b : K) = WithZero.exp (-1) := by
  have hxK : (x : L) * x ∈ K := by
    rw [← complexConj_eq_self_iff, map_mul, hx, neg_mul_neg]
  have hx0 : (x : L) * x ≠ 0 := mul_self_ne_zero.mpr fun h ↦
    hxp.ne_zero (by simp [RingOfIntegers.coe_eq_zero_iff.mp h])
  let b : K := ⟨x * x, hxK⟩
  have hb : algebraMap K L b = x * x := rfl
  let β : 𝓞 K := ⟨b, (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := L)).mp
    (hb ▸ (x * x).isIntegral_coe)⟩
  have hβ0 : β ≠ 0 := fun h ↦ hx0 (by rw [← hb, show b = 0 from congrArg Subtype.val h, map_zero])
  -- `N_{L/ℚ}(x) = N_{L⁺/ℚ}(x · conj x) = N_{L⁺/ℚ}(-b)`, so `β` has prime norm up to sign.
  have hN : Algebra.norm K (x : L) = -b := by
    apply (algebraMap K L).injective
    rw [algebraMap_norm_eq_mul_complexConj, hx, map_neg, hb, mul_neg]
  have hnorm : ((Algebra.norm ℤ x : ℤ) : ℚ) =
      (-1) ^ Module.finrank ℚ K * ((Algebra.norm ℤ β : ℤ) : ℚ) := by
    have h1 : Algebra.norm ℚ (-1 : K) = (-1) ^ Module.finrank ℚ K := by
      simpa using Algebra.norm_algebraMap (S := K) (-1 : ℚ)
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, ← Algebra.norm_norm (S := K), hN,
      neg_eq_neg_one_mul, map_mul, h1]
    rfl
  have hnat : (Algebra.norm ℤ β).natAbs = (Algebra.norm ℤ x).natAbs := by
    have hnorm' : Algebra.norm ℤ x = (-1) ^ Module.finrank ℚ K * Algebra.norm ℤ β := by
      exact_mod_cast hnorm
    rw [hnorm', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {β}, Ideal.isPrime_of_irreducible_absNorm (by
    rw [Ideal.absNorm_span_singleton, hnat]
    exact Int.prime_iff_natAbs_prime.mp hxp), by
    simpa using hβ0⟩
  refine ⟨Units.mk0 b fun h ↦ hβ0 (RingOfIntegers.ext h), v, hb, ?_⟩
  rw [Units.val_mk0, show b = algebraMap (𝓞 K) K β from rfl,
    HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_singleton hβ0 rfl]

omit [IsCMField L] in
/-- At a finite place of `L⁺` at which `b` has valuation `exp (-1)`, for every `n` some local unit
`c` has Hilbert symbol `(c, b)_v = (-1) ^ n`. -/
private theorem exists_valued_eq_one_and_hilbertSymbol_eq_neg_one_pow {b : Kˣ}
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.valuation K (b : K) = WithZero.exp (-1)) (n : ℕ) :
    ∃ c : (v.adicCompletion K)ˣ, Valued.v (c : v.adicCompletion K) = 1 ∧
      hilbertSymbol c (v.unitAtFinitePlace b) = (-1) ^ n := by
  let : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hodd : Odd (normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace b)).toAdd := by
    have h := v.coe_normalizedValuation_unitsMap_algebraMap b
    rw [hv, ← WithZero.exp_neg, neg_neg] at h
    rw [show v.unitAtFinitePlace b = Units.map (algebraMap K (v.adicCompletion K) : K →* _) b
      from Units.ext (by simp), WithZero.coe_inj.mp h]
    exact odd_one
  obtain ⟨u, hu0, hu⟩ := exists_hilbertSymbol_eq_neg_one_of_odd two_ne_zero hodd
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 := by
    have h :=
      HeightOneSpectrum.normalizedValuationWithZero_adicCompletion v (u : v.adicCompletion K)
    rw [normalizedValuationWithZero_coe, show normalizedValuation (v.adicCompletion K) u = 1 from
      toAdd_eq_zero.mp hu0, WithZero.coe_one, eq_comm, inv_eq_one] at h
    exact h
  -- `1` for even `n`, and the local non-norm unit `u` for odd `n`.
  rcases Nat.even_or_odd n with h | h
  · exact ⟨1, by simp, by rw [hilbertSymbol_one_left, h.neg_one_pow]⟩
  · exact ⟨u, hu1, by rw [hilbertSymbol_comm, hu, h.neg_one_pow]⟩

end Ramified

section RamifiedTypeZero

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

local notation "K" => maximalRealSubfield L

open scoped Classical in
/-- Sign prescription without a parity condition, for a CM field in `Type`, where the norm index
theorem applies. -/
private theorem exists_sign_eq_and_mul_mul_star_mem_integralUnits_zero {x : 𝓞 L}
    (hx : complexConj L (x : L) = -x) (hxp : Prime (Algebra.norm ℤ x))
    (ε : InfinitePlace L → SignType) (hε : ∀ w, ε w ≠ 0) :
    ∃ a : Lˣ, (∀ φ : L →+* ℂ, (φ a).im = 0 ∧ SignType.sign (φ a).re = ε (.mk φ)) ∧
      ∃ z : (FiniteAdeleRing (𝓞 L) L)ˣ, FiniteAdeleRing.unitEmbedding (𝓞 L) L a * z * star z ∈
        FiniteAdeleRing.integralUnits (𝓞 L) L := by
  obtain ⟨b, v, hbx, hv⟩ := exists_valuation_eq_exp_neg_one hx hxp
  have hx0 : (x : L) ≠ 0 := fun h ↦ b.ne_zero ((algebraMap K L).injective (by
    rw [hbx, h, mul_zero, map_zero]))
  have hbsq : IsSquare (algebraMap K L b) := ⟨x, hbx⟩
  have hbneg := embedding_of_isReal_neg_of_complexConj_eq_neg hx hx0 hbx
  -- The real places of `L⁺` below the places of `L` with sign `-1`.
  let T := (Finset.univ.filter (ε · = -1)).map (equivInfinitePlace L).toEmbedding
  let r (w : InfinitePlace K) : w.Completionˣ :=
    Units.map (algebraMap K w.Completion).toMonoidHom (-1)
  -- A local unit at `v` with symbol `(-1) ^ #T` corrects the parity of the signs `-1`.
  obtain ⟨c, hc1, hc⟩ := exists_valued_eq_one_and_hilbertSymbol_eq_neg_one_pow hv T.card
  let f := IdeleGroup.ofAdicCompletion (𝓞 K) K v c
  have hmem : (∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w (r w)) * f ∈
      IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (ideleNormMap K L).range := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rw [sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter hbsq
      (dvd_of_eq (ClassFieldTheory.index_range_ideleClassNormMap_eq_two K L))
      (.inr ⟨⟨w, IsTotallyReal.isReal w⟩, hbneg _⟩), MonoidHom.mem_ker, map_mul, map_prod,
      Finset.prod_congr rfl fun w _ ↦ (ideleHilbertCharacter_ofCompletion b w _).trans
        (hilbertSymbol_completion_neg_one_left_eq_neg_one ⟨w, IsTotallyReal.isReal w⟩ (hbneg _)),
      Finset.prod_const, ideleHilbertCharacter_ofAdicCompletion, hc, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Subgroup.mem_sup.mp hmem
  refine ⟨Units.map (algebraMap K L).toMonoidHom a, fun φ ↦ ?_, IdeleGroup.toFiniteIdele (𝓞 L) L y,
    ?_⟩
  · simpa using sign_eq_of_unitEmbedding_mul_ideleNormMap_eq hε hbsq hbneg
      (fun w ↦ w.ideleInfiniteCoord_ofAdicCompletion v c) hxy φ
  -- `a · y_f · conj y_f` is the extension of the finite part `c` of `a · N(y)`, a local unit.
  have h : FiniteAdeleRing.unitEmbedding (𝓞 L) L (Units.map (algebraMap K L).toMonoidHom a) *
      IdeleGroup.toFiniteIdele (𝓞 L) L y * star (IdeleGroup.toFiniteIdele (𝓞 L) L y) =
      IdeleGroup.toFiniteIdele (𝓞 L) L (ideleExtension K L
        ((∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w (r w)) * f)) :=
    Units.ext (by simpa using algebraMap_mul_mul_star_eq hxy)
  rw [h, ← FiniteAdeleRing.ker_toFractionalIdeal, MonoidHom.mem_ker,
    toFractionalIdeal_ideleExtension,
    map_mul, show IdeleGroup.toFiniteIdele (𝓞 K) K
      (∏ w ∈ T, IdeleGroup.ofCompletion (𝓞 K) K w (r w)) = 1 by simp, one_mul,
    IdeleGroup.toFiniteIdele_ofAdicCompletion,
    FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion, hc1, WithZero.log_one, neg_zero,
    zpow_zero, map_one]

end RamifiedTypeZero

section Ramified

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- Sign prescription without a parity condition, with the finite idele `z` making
`a · z · conj z` a unit at every finite place. -/
private theorem exists_sign_eq_and_mul_mul_star_mem_integralUnits {x : 𝓞 L}
    (hx : complexConj L (x : L) = -x) (hxp : Prime (Algebra.norm ℤ x))
    (ε : InfinitePlace L → SignType) (hε : ∀ w, ε w ≠ 0) :
    ∃ a : Lˣ, (∀ φ : L →+* ℂ, (φ a).im = 0 ∧ SignType.sign (φ a).re = ε (.mk φ)) ∧
      ∃ z : (FiniteAdeleRing (𝓞 L) L)ˣ, FiniteAdeleRing.unitEmbedding (𝓞 L) L a * z * star z ∈
        FiniteAdeleRing.integralUnits (𝓞 L) L := by
  -- Transport the statement from the copy `Shrink L` of `L` in `Type`.
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let e : Shrink.{0} L ≃+* L := Shrink.ringEquiv L
  have : NumberField (Shrink.{0} L) := .of_ringEquiv L (Shrink.{0} L) e.symm
  have : IsTotallyComplex (Shrink.{0} L) := ⟨fun w ↦ (isComplex_equivOfRingEquiv_iff e w).mp
    (IsTotallyComplex.isComplex _)⟩
  let : Algebra (Shrink.{0} L) L := e.toRingHom.toAlgebra
  have : IsCMField (Shrink.{0} L) := of_algebra _ L
  let x₀ : 𝓞 (Shrink.{0} L) := RingOfIntegers.mapRingEquiv e.symm x
  have hx₀ : complexConj (Shrink.{0} L) (x₀ : Shrink.{0} L) = -x₀ := e.injective (by
    have h := complexConj_algebraMap (Shrink.{0} L) L (x₀ : Shrink.{0} L)
    have hx₀e : e (x₀ : Shrink.{0} L) = x := by simp [x₀, RingOfIntegers.mapRingEquiv_apply]
    rw [RingHom.algebraMap_toAlgebra, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      hx₀e] at h
    rw [← h, map_neg, hx₀e, hx])
  have hx₀p : Prime (Algebra.norm ℤ x₀) := by
    rwa [show x₀ = (RingOfIntegers.mapRingEquiv e.symm).toIntAlgEquiv x from rfl,
      Algebra.norm_eq_of_algEquiv]
  obtain ⟨a, ha, z, hz⟩ := exists_sign_eq_and_mul_mul_star_mem_integralUnits_zero hx₀ hx₀p
    (ε ∘ equivOfRingEquiv e) fun w ↦ hε _
  let f := finiteAdeleEquiv (Shrink.{0} L) L e
  refine ⟨Units.map e.toMonoidHom a, fun φ ↦ ?_, Units.map f.toMonoidHom z, ?_⟩
  · have h1 : (φ.comp e.toRingHom).comp (e.symm : L →+* Shrink.{0} L) = φ := by
      ext x
      simp
    have h := ha (φ.comp e.toRingHom)
    rw [Function.comp_apply, equivOfRingEquiv_mk, h1, RingHom.comp_apply] at h
    rwa [Units.coe_map]
  -- Transport of finite adeles preserves the integral units and commutes with conjugation.
  have hmap : FiniteAdeleRing.unitEmbedding (𝓞 L) L (Units.map e.toMonoidHom a) *
      Units.map f.toMonoidHom z * star (Units.map f.toMonoidHom z) =
      Units.map f.toMonoidHom (FiniteAdeleRing.unitEmbedding (𝓞 (Shrink.{0} L)) (Shrink.{0} L) a *
        z * star z) := Units.ext (by
    simp [f, e.finiteAdeleEquiv_star, finiteAdeleEquiv_algebraMap])
  rw [FiniteAdeleRing.mem_integralUnits_iff_val_mem_and_inv_mem] at hz ⊢
  rw [hmap, ← map_inv]
  exact ⟨finiteAdeleEquiv_mem_integralAdeles e hz.1, finiteAdeleEquiv_mem_integralAdeles e hz.2⟩

/-- **Sign prescription at a ramified prime.** Let `L` be a CM field containing an integer `x`
with `conj x = -x` whose norm to `ℤ` is prime, and let `ε` be a nonzero sign at each infinite
place of `L`. Then there are `a ∈ Lˣ`, real of sign `ε (mk φ)` under every complex embedding `φ`
of `L`, and a fractional ideal `X` of `L` with `(a) X conj X = 𝓞 L`.

Unlike `TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`, no
condition is imposed on the product of the signs, because the prime of `L⁺` generated by `x * x`
ramifies in `L`. Thus `(x, y) ↦ a x conj y` is a perfect hermitian form on `X` of every prescribed
signature. -/
theorem exists_sign_eq_and_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one {x : 𝓞 L}
    (hx : complexConj L (x : L) = -x) (hxp : Prime (Algebra.norm ℤ x))
    (ε : InfinitePlace L → SignType) (hε : ∀ w, ε w ≠ 0) :
    ∃ a : Lˣ, (∀ φ : L →+* ℂ, (φ a).im = 0 ∧ SignType.sign (φ a).re = ε (.mk φ)) ∧
      ∃ X : FractionalIdeal (𝓞 L)⁰ L,
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L) * X * conjugateFractionalIdeal L X = 1 := by
  obtain ⟨a, ha, z, hz⟩ := exists_sign_eq_and_mul_mul_star_mem_integralUnits hx hxp ε hε
  refine ⟨a, ha, FiniteAdeleRing.toFractionalIdeal z, ?_⟩
  rw [← FiniteAdeleRing.ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_mul,
    FiniteAdeleRing.toFractionalIdeal_unitEmbedding] at hz
  have h := congrArg Units.val hz
  rwa [Units.val_mul, Units.val_mul, coe_toPrincipalIdeal, Units.val_one,
    FiniteAdeleRing.toFractionalIdeal_star] at h

open scoped Classical in
/-- **Hermitian lines changing one CM type into another.** Let `L` be a CM field containing an
integer `x` with `conj x = -x` whose norm to `ℤ` is prime. For CM types `Φ` and `Ψ` of `L` there
are `t ∈ L` with `conj t = t` and a fractional ideal `X` with `(t) X conj X = 𝓞 L`, such that `t`
is positive exactly at the embeddings at which `Φ` and `Ψ` agree. Tensoring a skew CM line of type
`Φ` with the hermitian line `(X, t)` gives one of type `Ψ`
(`TauCeti.NumberField.IsCMField.IsSkewCMLine.mul`). -/
theorem exists_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one_and_re_pos_iff {x : 𝓞 L}
    (hx : complexConj L (x : L) = -x) (hxp : Prime (Algebra.norm ℤ x)) (Φ Ψ : CMType L) :
    ∃ (t : L) (X : FractionalIdeal (𝓞 L)⁰ L), complexConj L t = t ∧
      FractionalIdeal.spanSingleton (𝓞 L)⁰ t * X * conjugateFractionalIdeal L X = 1 ∧
      ∀ τ : L →+* ℂ, 0 < (τ t).re ↔ (τ ∈ Φ ↔ τ ∈ Ψ) := by
  -- The sign at a place does not depend on the embedding chosen there, as both types are CM.
  let ε (w : InfinitePlace L) : SignType := if (w.embedding ∈ Φ ↔ w.embedding ∈ Ψ) then 1 else -1
  have hε (τ : L →+* ℂ) : ε (.mk τ) = if (τ ∈ Φ ↔ τ ∈ Ψ) then 1 else -1 := by
    rcases embedding_mk_eq τ with h | h <;>
      simp only [ε, h, ComplexEmbedding.conjugate, Φ.star_mem_iff, Ψ.star_mem_iff, not_iff_not]
  obtain ⟨a, ha, X, hX⟩ := exists_sign_eq_and_spanSingleton_mul_mul_conjugateFractionalIdeal_eq_one
    hx hxp ε fun w ↦ by simp only [ε]; split_ifs <;> decide
  refine ⟨a, X, ?_, hX, fun τ ↦ ?_⟩
  · obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
    exact τ.injective (by rw [complexEmbedding_complexConj, Complex.conj_eq_iff_im.mpr (ha τ).1])
  · rw [← sign_eq_one_iff, (ha τ).2, hε]
    split_ifs <;> simp_all

end Ramified

end TauCeti.NumberField.IsCMField
