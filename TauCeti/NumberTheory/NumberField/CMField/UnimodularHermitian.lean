/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Completion.Hermitian
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Profinite
import TauCeti.RingTheory.Hilbert90.Unitary

/-!
# Orthonormal bases of unimodular hermitian matrices over the integral finite adeles

Let `E` be a CM field with complex conjugation `x ↦ conj x`, and `Ô = ∏_w O_w` its integral
finite adeles with the conjugation `a ↦ conj a`, which carries the component at a finite place
`w` to the component at `conj w`. This file proves that every hermitian matrix `b` over `Ô`
whose determinant is a unit of `Ô` is congruent to the identity: `kᴴ * b * k = 1` for some `k`,
necessarily invertible over `Ô`. In other words, a unimodular hermitian form on `Ôⁿ` has an
orthonormal basis, provided every finite place `w` with `conj w = w` lies over an odd prime and is
unramified over the maximal real subfield `E⁺`. This holds when `E` contains a primitive fourth
and a primitive seventh root of unity, for instance a primitive `5040`-th root of unity. For
`n = 1` the statement is that conjugation-fixed units of `Ô` are norms
(`NumberField.IsCMField.exists_star_mul_self_eq_of_forall_conjPlace_eq`).
The fixed-place proof uses the local norm lemma
`IsDedekindDomain.HeightOneSpectrum.exists_adicCompletionCongr_mul_self_eq`; the well-ordered
split-pair assembly follows the proof of
`NumberField.IsCMField.exists_star_mul_self_eq_of_forall_conjPlace_eq`.

The proof is place by place.

* At a place `w` with `conj w = w`, conjugation is an involution of the local ring `O_w` in which
  `2` is a unit and the conjugation-fixed units are norms, and Gram–Schmidt over a local ring
  (`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one`) gives a local orthonormal basis
  (`IsDedekindDomain.HeightOneSpectrum.exists_conjTranspose_mul_mul_eq_one_of_conjPlace_eq`).
* The places `w` with `conj w ≠ w` come in pairs `{w, conj w}`. Taking the components of `k` to
  be those of `b⁻¹` at one place of each pair (chosen by a well-ordering of the places) and those
  of `1` at the other gives `kᴴ * b * k = 1` at both, as `b` is hermitian.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_conjTranspose_mul_mul_eq_one_of_conjPlace_eq`: at a
  place `w` with `conj w = w`, odd and unramified over `E⁺`, a matrix with entries in `O_w`,
  hermitian for conjugation and with unit determinant, has an orthonormal basis over `O_w`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_forall_conjPlace_eq`: a hermitian
  matrix over `Ô` with unit determinant satisfies `kᴴ * b * k = 1` for some `k` over `Ô`, when
  every place fixed by conjugation is odd and unramified over `E⁺`.
* `Matrix.IsHermitian.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one`: when `E`
  contains a primitive fourth and a primitive seventh root of unity, `gᴴ * b * g = 1` for some
  `g = 1 + W * (b - 1)` over `Ô`, an orthonormal basis congruent to `1` modulo `b - 1`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot`: the same without
  the congruence, that is `kᴴ * b * k = 1` for an invertible `k` over `Ô`.
* `Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_one_of_mem_integralAdeles`: the same for a
  hermitian matrix of finite adeles that is integral with an integral right inverse, with
  `κ ∈ GL_n(Ô)`.

The congruent version is not proved place by place: it is the case of the trivial automorphism of
Hilbert's Theorem 90 for unitary groups over the profinite ring `Ô`
(`TauCeti.TameHilbert90.exists_fixed_orthonormal_frame`), which needs some `c ∈ Ô` with
`c - conj c` invertible (`NumberField.IsCMField.exists_isUnit_sub_star_integralAdeles`).

## References

* R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. 84 (1962), 441–465, for
  unimodular hermitian lattices over local rings of integers.
* `grh-lean`, https://github.com/lsernau/grh-lean, file `src/Lib/Adelic/Witt/WittTheorem.lean`
  (declaration `New.exists_orthonormal_Ô`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statement of `exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot`, under the `5040`
  condition, follows that declaration; its proof here is derived from the ported frame lemma
  `exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one` below. The proof of
  `exists_conjTranspose_mul_mul_eq_one_of_forall_conjPlace_eq`, place by place through
  Gram–Schmidt over the local rings `O_w`, is independent of that code.
* `exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one` is ported from
  `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0; it descends from
  `lsernau/grh-lean`), file `src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean`
  (`New.exists_orthonormal_frame_Ô`), recast on Tau Ceti's `integralAdeles` and the `ζ₄`, `ζ₇`
  hypotheses.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing



namespace Matrix.IsHermitian

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*}

/-! ### Matrices over `Ô`, place by place -/

/-- The components at a place `w'` of a congruence `Mᴴ * b * N` of matrices over `Ô`, in terms of
the components of `M` at the conjugate place `w` of `w'`. -/
private theorem map_conjTranspose_mul_mul_integralCompletionProj [Fintype ι]
    {w w' : HeightOneSpectrum (𝓞 E)}
    (hw : ∀ x, w'.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x)
    (M b N : Matrix ι ι (integralAdeles (𝓞 E) E)) :
    (Mᴴ * b * N).map (integralCompletionProj E w') =
      ((M.map (integralCompletionProj E w)).map
        (HeightOneSpectrum.adicCompletionCongr w w' _ hw))ᵀ *
        b.map (integralCompletionProj E w') *
        N.map (integralCompletionProj E w') := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_conjTranspose_integralCompletionProj M hw]

open Classical in
/-- **The congruence on a split pair.** Let `w` be a finite place with `conj w ≠ w` and `b` a
hermitian matrix over `Ô` with unit determinant. If `k` agrees with `b⁻¹` at the first place of
the pair `{w, conj w}` (for a well-ordering of the places) and with `1` at the second, then
`kᴴ * b * k = 1` at `w`. -/
private theorem map_conjTranspose_mul_mul_integralCompletionProj_eq_one [Fintype ι] [DecidableEq ι]
    {b k : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian) (hdet : IsUnit b.det)
    {w : HeightOneSpectrum (𝓞 E)} (h : w.conjPlace ≠ w)
    (h₁ : k.map (integralCompletionProj E w) =
      (if WellOrderingRel w w.conjPlace then b⁻¹ else 1).map
        (integralCompletionProj E w))
    (h₂ : k.map (integralCompletionProj E w.conjPlace) =
      (if WellOrderingRel w.conjPlace w then b⁻¹ else 1).map
        (integralCompletionProj E w.conjPlace)) :
    (kᴴ * b * k).map (integralCompletionProj E w) = 1 := by
  -- `k` agrees with `N₁` at `w` and with `N₂` at `conj w`, where `N₂ᴴ * b * N₁ = 1`
  suffices hN : (if WellOrderingRel w.conjPlace w then b⁻¹ else 1)ᴴ * b *
      (if WellOrderingRel w w.conjPlace then b⁻¹ else 1) = 1 by
    rw [map_conjTranspose_mul_mul_integralCompletionProj
      (HeightOneSpectrum.valuation_complexConj w), h₁, h₂,
      ← map_conjTranspose_mul_mul_integralCompletionProj, hN]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rcases trichotomous_of WellOrderingRel w w.conjPlace with hr | heq | hr
  · -- the first place of the pair
    simp only [hr, asymm hr, ↓reduceIte]
    rw [conjTranspose_one, Matrix.one_mul, mul_nonsing_inv b hdet]
  · exact absurd heq.symm h
  · -- the second place of the pair
    simp only [hr, asymm hr, ↓reduceIte]
    rw [Matrix.mul_one, Matrix.conjTranspose_nonsing_inv, hb.eq, Matrix.nonsing_inv_mul b hdet]

/-- At an odd unramified fixed place, the projected form is congruent to the identity
in the completion, with an entrywise integral change of basis. -/
private theorem exists_local_congruence [Fintype ι] [DecidableEq ι]
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian) (hdet : IsUnit b.det)
    (w : HeightOneSpectrum (𝓞 E)) (h : w.conjPlace = w)
    (h2 : (2 : 𝓞 E) ∉ w.asIdeal)
    (hne : ∃ x, ringOfIntegersComplexConj E x - x ∉ w.asIdeal) :
      ∃ K : Matrix ι ι (w.adicCompletion E),
        (∀ i j, K i j ∈ w.adicCompletionIntegers E) ∧
        (K.map (HeightOneSpectrum.adicCompletionCongr w w _
          (HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq h)))ᵀ *
          b.map (integralCompletionProj E w) * K = 1 := by
  let _ := w.adicCompletionIntegersStarRing h
  let B := b.map (integralProj E w)
  have hB : B.IsHermitian := hb.map _ (integralProj_star w h)
  have hdetB : IsUnit B.det := by
    dsimp only [B]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet.map _
  obtain ⟨KO, -, hKO⟩ := w.exists_conjTranspose_mul_mul_eq_one_of_conjPlace_eq h
    h2 hne hB hdetB
  refine ⟨KO.map (w.adicCompletionIntegers E).subtype, fun i j ↦ (KO i j).property, ?_⟩
  have hKOσ : ((KO.map (w.adicCompletionIntegers E).subtype).map
      (HeightOneSpectrum.adicCompletionCongr w w _
        (HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq h)))ᵀ =
      KOᴴ.map (w.adicCompletionIntegers E).subtype := by
    ext i j
    simp only [map_apply, transpose_apply, conjTranspose_apply,
      ValuationSubring.subtype_apply, w.coe_star_adicCompletionIntegers h]
  rw [hKOσ]
  simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _),
    B, Matrix.map_map, integralCompletionProj_eq, RingHom.coe_comp] using
    congrArg (fun M ↦ M.map (w.adicCompletionIntegers E).subtype) hKO

/-- **Unimodular hermitian matrices over the integral finite adeles have orthonormal bases.** Let
`E` be a CM field in which every finite place `w` with `conj w = w` lies over an odd prime and is
unramified over the maximal real subfield, that is `conj x - x ∉ w` for some integer `x`. Then
every hermitian matrix `b` over the integral finite adeles `Ô` whose determinant is a unit of `Ô`
satisfies `kᴴ * b * k = 1` for some invertible matrix `k` over `Ô`. -/
theorem exists_conjTranspose_mul_mul_eq_one_of_forall_conjPlace_eq [Fintype ι] [DecidableEq ι]
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    (h2 : ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace = w → (2 : 𝓞 E) ∉ w.asIdeal)
    (hne : ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace = w →
      ∃ x, ringOfIntegersComplexConj E x - x ∉ w.asIdeal)
    (hdet : IsUnit b.det) :
    ∃ k : Matrix ι ι (integralAdeles (𝓞 E) E), IsUnit k ∧ kᴴ * b * k = 1 := by
  classical
  have hloc (w : HeightOneSpectrum (𝓞 E)) (h : w.conjPlace = w) :=
    exists_local_congruence hb hdet w h (h2 w h) (hne w h)
  choose K hKmem hK using hloc
  let Kc (w : HeightOneSpectrum (𝓞 E)) : Matrix ι ι (w.adicCompletion E) :=
    if h : w.conjPlace = w then K w h
    else (if WellOrderingRel w w.conjPlace then b⁻¹ else 1).map
      (integralCompletionProj E w)
  have hKc_mem (w : HeightOneSpectrum (𝓞 E)) (i j : ι) :
      Kc w i j ∈ w.adicCompletionIntegers E := by
    simp only [Kc]
    split_ifs with h
    · exact hKmem w h i j
    all_goals
      rw [map_apply, integralCompletionProj_eq, RingHom.comp_apply,
        ValuationSubring.subtype_apply]
      exact (integralProj E w _).property
  let k : Matrix ι ι (integralAdeles (𝓞 E) E) := of fun i j ↦
    (integralAdelesEquivPi E).symm fun w ↦ ⟨Kc w i j, hKc_mem w i j⟩
  have hk (w : HeightOneSpectrum (𝓞 E)) :
      k.map (integralCompletionProj E w) = Kc w := by
    apply Matrix.ext
    intro i j
    rw [map_apply, integralCompletionProj_eq, RingHom.comp_apply,
      ValuationSubring.subtype_apply]
    exact congrArg Subtype.val (integralProj_integralAdelesEquivPi_symm _ w)
  have hplace (w : HeightOneSpectrum (𝓞 E)) : (kᴴ * b * k).map
        (integralCompletionProj E w) =
      (1 : Matrix ι ι (integralAdeles (𝓞 E) E)).map
        (integralCompletionProj E w) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    by_cases h : w.conjPlace = w
    · rw [map_conjTranspose_mul_mul_integralCompletionProj
        (HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq h), hk w]
      simpa only [Kc, h, ↓reduceDIte] using hK w h
    -- a split pair: `k` agrees with `b⁻¹` at its first place and with `1` at its second
    refine map_conjTranspose_mul_mul_integralCompletionProj_eq_one hb hdet h ?_ ?_ <;> rw [hk] <;>
      simp only [Kc, h, Ne.symm h, HeightOneSpectrum.conjPlace_conjPlace, ↓reduceDIte]
  refine ⟨k, ?_⟩
  have hkb : kᴴ * b * k = 1 := by
    apply Matrix.ext
    intro i j
    apply integralAdeles_ext
    intro w
    apply Subtype.ext
    simpa only [map_apply, integralCompletionProj_eq, RingHom.comp_apply,
      ValuationSubring.subtype_apply] using congrFun (congrFun (hplace w) i) j
  exact ⟨IsUnit.of_mul_eq_one_right _ hkb, hkb⟩

/-- **Orthonormal frames congruent to `1` modulo `b - 1`.** If the CM field `E` contains a
primitive fourth and a primitive seventh root of unity, every hermitian matrix `b` over the
integral finite adeles `Ô` whose determinant is a unit of `Ô` satisfies `gᴴ * b * g = 1` for a
matrix `g = 1 + W * (b - 1)` over `Ô`. -/
theorem exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one [Fintype ι] [DecidableEq ι]
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian) {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) (hdet : IsUnit b.det) :
    ∃ g W : Matrix ι ι (integralAdeles (𝓞 E) E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  -- the case `τ = id` of the orthonormal frames of Hilbert's Theorem 90 for unitary groups
  obtain ⟨c, hc⟩ := exists_isUnit_sub_star_integralAdeles h₄ h₇
  obtain ⟨g, ⟨W, hg⟩, -, hframe⟩ := TauCeti.TameHilbert90.exists_fixed_orthonormal_frame
    (τ := RingHom.id _) (p := 1) (pow_one _) (e := 1) (by simp) (fun _ ↦ rfl) rfl hc
    ((isUnit_iff_isUnit_det b).2 hdet) hb (by simp)
  exact ⟨g, W, hg, hframe⟩

/-- **Unimodular hermitian matrices over the integral finite adeles have orthonormal bases, under
the `5040` condition.** If the CM field `E` contains a primitive fourth and a primitive seventh
root of unity (for instance a primitive `5040`-th root of unity), every hermitian matrix `b` over
the integral finite adeles `Ô` whose determinant is a unit of `Ô` satisfies `kᴴ * b * k = 1` for
some invertible matrix `k` over `Ô`. -/
theorem exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot [Fintype ι] [DecidableEq ι]
    {b : Matrix ι ι (integralAdeles (𝓞 E) E)} (hb : b.IsHermitian)
    {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hdet : IsUnit b.det) :
    ∃ k : Matrix ι ι (integralAdeles (𝓞 E) E), IsUnit k ∧ kᴴ * b * k = 1 := by
  obtain ⟨k, -, -, hk⟩ := hb.exists_eq_one_add_mul_sub_one_conjTranspose_mul_mul_eq_one h₄ h₇ hdet
  exact ⟨k, IsUnit.of_mul_eq_one_right _ hk, hk⟩

/-- **Orthonormal bases of unimodular hermitian matrices of finite adeles.** If `E` contains
primitive fourth and seventh roots of unity and `G` is a hermitian matrix of finite adeles which is
integral with an integral right inverse, then `κ* G κ = 1` for some `κ ∈ GL_p(Ô)`. -/
theorem exists_conjTranspose_mul_mul_eq_one_of_mem_integralAdeles [Fintype ι] [DecidableEq ι]
    {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {G G' : Matrix ι ι 𝔸ᶠ[E]}
    (hG : G.IsHermitian) (hGi : ∀ i j, G i j ∈ integralAdeles (𝓞 E) E)
    (hG'i : ∀ i j, G' i j ∈ integralAdeles (𝓞 E) E) (hGG : G * G' = 1) :
    ∃ κ : GL ι 𝔸ᶠ[E], (∀ i j, (κ : Matrix ι ι 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) ∧
      (∀ i j, ((κ⁻¹ : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) ∧
      (κ : Matrix ι ι 𝔸ᶠ[E])ᴴ * G * κ = 1 := by
  set f := (integralAdeles (𝓞 E) E).val.toRingHom
  let b : Matrix ι ι (integralAdeles (𝓞 E) E) := fun i j ↦ ⟨_, hGi i j⟩
  let b' : Matrix ι ι (integralAdeles (𝓞 E) E) := fun i j ↦ ⟨_, hG'i i j⟩
  have hb : f.mapMatrix b = G := rfl
  have hbb : b * b' = 1 := Matrix.map_injective Subtype.val_injective <| by
    change f.mapMatrix (b * b') = f.mapMatrix 1
    rw [map_mul, map_one, hb]
    exact hGG
  have hbh : b.IsHermitian := Matrix.map_injective Subtype.val_injective <| by
    change (bᴴ).map f = f.mapMatrix b
    rw [conjTranspose_map (⇑f) fun a ↦ coe_star_integralAdeles a, ← RingHom.mapMatrix_apply, hb]
    exact hG
  obtain ⟨k, ⟨k, rfl⟩, hk⟩ :=
    hbh.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇
      (Matrix.isUnit_det_of_right_inverse hbb)
  refine ⟨Units.map f.mapMatrix.toMonoidHom k, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · exact ((k : Matrix ι ι (integralAdeles (𝓞 E) E)) i j).property
  · exact (((k⁻¹ : (Matrix ι ι (integralAdeles (𝓞 E) E))ˣ) :
      Matrix ι ι (integralAdeles (𝓞 E) E)) i j).property
  change (f.mapMatrix k)ᴴ * G * f.mapMatrix k = 1
  rw [← hb, ← map_one f.mapMatrix, ← hk, map_mul, map_mul,
    RingHom.mapMatrix_apply f (k : Matrix ι ι _)ᴴ,
    conjTranspose_map (⇑f) fun a ↦ coe_star_integralAdeles a]
  rfl

end Matrix.IsHermitian
