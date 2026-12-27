/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Edge.Localization
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHecke.Level
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Localization
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.OneRow
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# Split Hecke operators as edge Hecke operators for a Frobenius cycle

Let `E` be a CM field with a CM type `Φ`, `j : ℂ → F` an embedding into an ultrametric normed
field over `ℚ_[p]` with valuation ring `𝒪 = {z | ‖j z‖ ≤ 1}`, and `v` a split finite place of `E`
at which `p` is a uniformizer. Given a Frobenius cycle `T` of length `N` from the localization
`𝒪_{E,v}` to `𝒪` whose prime is `p`, suppose that `t : ZMod N ≃ Subtype Q` indexes a set `Q` of
infinite places of `E` at which the weight diagram `μ` is a single row of length `a`, that `T.ι s`
agrees with `Φ_{t s}` on `𝒪_{E,v}` for even `s` and with `conj ∘ Φ_{t s}` for odd `s`, and that
every place outside `Q` with nonempty diagram induces a `p`-adic prime distinct from `v` and
`conj v`.

This file identifies the scaled split Hecke operator `p ^ (a * #{even letters}) • T_{v,r}` on
integral algebraic modular forms of weight `(μ, 0)` at a free open level `J` containing `K_v` with
the edge Hecke operator `C.edgeHeckeOperator T a`
(`TauCeti.FrobeniusCycle.EdgeCoordinates.edgeHeckeOperator`) through
`TauCeti.CMType.formOfIntegralValues` and a splitting of the tableau coordinates into
`Exponent N n a × H`.

## Main definitions

* `TauCeti.DualWeylModule.piOneRowEquivExponent`: equivalence between `ZMod N`-families of one-row
  tableaux of length `a` and `FrobeniusCycle.Exponent N n a`.
* `TauCeti.DualWeylModule.oneRowCoordEquivExponentProd`: the coordinate equivalence splitting
  `∀ τ, BoundedSSYT n (μ τ)` into `FrobeniusCycle.Exponent N n a` on `Q` and the remaining factor
  `H` outside `Q`.

## Main results

* `TauCeti.FrobeniusCycle.smul_transpose_map_eq_letterMatrix`: at each letter `s`, the rational
  part of an edge acts by `T.letterMatrix s h * diag(p^{depth}) * T.letterMatrix s g⁻¹`.
* `TauCeti.FrobeniusCycle.blockLetterRep_eq_letterRep_mul_depth`: the `a`-th symmetric power
  across letters is `T.letterRep a h * diag(p^{depth}) * T.letterRep a g⁻¹`.
* `TauCeti.DualWeylModule.prodSchurMatrix_eq_mul_blockLetterRep`: the multi-place Schur matrix
  factors into the remaining factor and the transpose of `blockLetterRep`.
* `TauCeti.CMType.exists_edgeCoordinates_scaled_splitHeckeOperator_eq`: the scaled split Hecke
  operator on `formOfIntegralValues` intertwines with `C.edgeHeckeOperator T a`.

## Provenance

Adapted from `New/UpperBound/Divisibility/HeckeEdges.lean`
(`New.Columns.smul_transpose_map_eq_letterMatrix`,
`New.Columns.kroneckerPi_symPowMatrix_eq_letterRep`, `New.Columns.exists_weylIndex_equiv`,
`New.Columns.exists_schur_eq_map`, and the intertwining step `h_lift` of
`New.Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle`) in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum HeckeRing.GLn IsLocalRing Matrix
  MvPolynomial NumberField Representation TauCeti.DualWeylModule TauCeti.FrobeniusCycle
  TauCeti.GeneralLinear TauCeti.finiteAdelicUnitaryGroup
open scoped Kronecker

namespace TauCeti

/-! ### Letter matrices and symmetric powers of an edge rational part -/

namespace FrobeniusCycle

section BlockDiag

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N n r : ℕ}

/-- `blockLetterRep` of a diagonal family `diag(c ^ (if IsDeep then 1 else 0))` is the diagonal
matrix `diag(c ^ depth)`. -/
theorem blockLetterRep_diagonal_isDeep [NeZero N] (T : FrobeniusCycle W R N) (a : ℕ) (c : R) :
    blockLetterRep a (fun s : ZMod N ↦
        diagonal (fun i : Fin n ↦ c ^ (if T.IsDeep r (i, s) then 1 else 0))) =
      diagonal (fun β : Exponent N n a ↦ c ^ T.depth r β.val) := by
  classical
  ext α β
  rw [blockLetterRep_apply, diagonal_apply]
  have hdiag : blockDiagonal (fun s : ZMod N ↦
        diagonal (fun i : Fin n ↦ c ^ (if T.IsDeep r (i, s) then 1 else 0))) =
      diagonal (fun x : Fin n × ZMod N ↦ c ^ (if T.IsDeep r x then 1 else 0)) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    by_cases hst : s = t
    · subst hst; simp [blockDiagonal_apply, diagonal_apply]
    · simp [blockDiagonal_apply, hst]
  rw [hdiag, polynomialAction_diagonal, rescale_monomial, coeff_monomial]
  have hprod : (β.val.prod fun x e ↦ (c ^ (if T.IsDeep r x then 1 else 0)) ^ e) =
      c ^ T.depth r β.val := by
    rw [T.depth_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hprod, mul_one]
  by_cases h : α = β
  · subst h; simp
  · simp [h, Subtype.ext_iff.not.mp h]

end BlockDiag

section EdgeAction

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {R : Type*} [CommRing R]
  {v : HeightOneSpectrum (𝓞 E)} {N n r : ℕ}

private lemma smul_transpose_map_eq_letterMatrix_of_not_isEven
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    {s : ZMod N} (hs : T.isEven s = false) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)
  have hπE : algebraMap W E (T.p : W) = πE := by simp [πE]
  let d : Fin n → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  have hd_map : (fun i : Fin n ↦ T.ι s (d i)) =
      fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0) := by
    funext i; dsimp only [d]; rw [map_pow, map_natCast]
  have hdiag : diagonal d = minusculeDiagLift (T.p : W) n r := by
    rw [minusculeDiagLift_def]
    congr 1; funext i
    by_cases hi : (i : ℕ) < r
    · have hd : T.IsDeep r (i, s) := by simp [isDeep_iff, hs, hi]
      dsimp only [d]; rw [ite_eq_left hd, ite_eq_left hi, pow_one]
    · have hd : ¬T.IsDeep r (i, s) := by simp [isDeep_iff, hs, hi]
      dsimp only [d]; rw [ite_eq_right hd, ite_eq_right hi, pow_zero]
  have hγ_gl : γ.val =
      GeneralLinearGroup.map (algebraMap W E) g * minusculeDiag πE n r *
        (GeneralLinearGroup.map (algebraMap W E) h)⁻¹ := by
    dsimp only [W, πE]; rw [hγ]; group
  have hγ_eq : γ.val.val =
      ((g : Matrix (Fin n) (Fin n) W) * diagonal d * (↑h⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    rw [hγ_gl, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply,
      ← map_inv (GeneralLinearGroup.map (algebraMap W E)), GeneralLinearGroup.val_map_apply,
      ← map_minusculeDiagLift hπE, ← hdiag, Matrix.map_mul, Matrix.map_mul]
  rw [← hd_map, T.letterMatrix_mul_diagonal_mul_letterMatrix_of_not_isEven hs d h g⁻¹, inv_inv,
    Matrix.transpose_map, Matrix.map_map, hγ_eq, Matrix.map_map]
  congr 1; ext i k; simpa [hs] using (hι _).symm

private lemma smul_transpose_map_eq_letterMatrix_of_isEven
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    {s : ZMod N} (hs : T.isEven s = true) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (T.p : ℂ) • (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)
  have hπE : algebraMap W E (T.p : W) = πE := by simp [πE]
  let d : Fin n → W := fun i ↦ (T.p : W) ^ (if T.IsDeep r (i, s) then 1 else 0)
  have hd_map : (fun i : Fin n ↦ T.ι s (d i)) =
      fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0) := by
    funext i; dsimp only [d]; rw [map_pow, map_natCast]
  have hdiag : diagonal d = minusculeDiagLiftCompl (T.p : W) n r := by
    rw [minusculeDiagLiftCompl_def]
    congr 1; funext i
    by_cases hi : (i : ℕ) < r
    · have hd : ¬T.IsDeep r (i, s) := by simp [isDeep_iff, hs, not_le.mpr hi]
      dsimp only [d]; rw [ite_eq_right hd, ite_eq_left hi, pow_zero]
    · have hd : T.IsDeep r (i, s) := by simp [isDeep_iff, hs, not_lt.mp hi]
      dsimp only [d]; rw [ite_eq_left hd, ite_eq_right hi, pow_one]
  have hγ_inv : (T.p : E) • γ.val⁻¹.val =
      ((h : Matrix (Fin n) (Fin n) W) * diagonal d * (↑g⁻¹ : Matrix (Fin n) (Fin n) W)).map
        (algebraMap W E) := by
    have hη := minusculeDiag_mul_map_minusculeDiagLiftCompl hπE n r
    rw [hdiag, Matrix.map_mul, Matrix.map_mul, ← GeneralLinearGroup.val_map_apply,
      ← GeneralLinearGroup.val_map_apply, map_inv, hγ, Units.val_mul, Units.val_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (minusculeDiag πE n r).val, hη,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_assoc γ.val⁻¹.val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rfl
  have hunitary : γ.val⁻¹.val = γ.val.valᴴ := by
    have hmem : γ.val.valᴴ * γ.val.val = 1 := by
      simpa only [FramedHermitianSpace.gram_standard, Matrix.one_mul] using
        unitaryGroupOf.conjTranspose_mul_mul_cancel γ
    calc γ.val⁻¹.val = (γ.val.valᴴ * γ.val.val) * γ.val⁻¹.val := by rw [hmem, Matrix.one_mul]
      _ = γ.val.valᴴ := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hconj : (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ = γ.val⁻¹.val.map φ := by
    ext i k
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply, hunitary,
      Matrix.conjTranspose_apply, ComplexEmbedding.conjugate_coe_eq,
      IsCMField.complexEmbedding_star, RCLike.star_def]
  rw [← hd_map, T.letterMatrix_mul_diagonal_mul_letterMatrix_of_isEven hs d h g⁻¹, Matrix.map_map]
  have hsmul : (T.p : ℂ) • γ.val⁻¹.val.map φ = ((T.p : E) • γ.val⁻¹.val).map φ := by
    ext i k; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_natCast]
  rw [hconj, hsmul, hγ_inv, Matrix.map_map]
  ext i k; simpa [hs] using (hι _).symm

/-- **Letter-matrix identity for an edge rational part.** Let `γ` be a rational unitary matrix of
the standard definite space over `E` with `h = γ⁻¹ · g · diag(p 1_r, 1_{n-r})` over `E`, where
`h, g ∈ GL_n(𝒪_{E,v})`. For a Frobenius cycle `T` on `𝒪_{E,v}` whose letter map `T.ι s` agrees via
`toC : R →+* ℂ` with `φ` (if `s` is even) or `conj ∘ φ` (if `s` is odd), scaling `((conj ∘ φ) γ)ᵀ`
by `p` at even letters yields `T.letterMatrix s h * diag(p^{depth_r}) * T.letterMatrix s g⁻¹`. -/
theorem smul_transpose_map_eq_letterMatrix
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ y : Localization.AtPrime v.asIdeal,
      toC (T.ι s y) = (if T.isEven s then φ else ComplexEmbedding.conjugate φ)
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    (if T.isEven s then (T.p : ℂ) else 1) •
        (γ.val.val.map (ComplexEmbedding.conjugate φ))ᵀ =
      (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC := by
  cases hs : T.isEven s
  · simpa [hs] using T.smul_transpose_map_eq_letterMatrix_of_not_isEven toC hs φ hι hγ
  · simpa [hs] using T.smul_transpose_map_eq_letterMatrix_of_isEven toC hs φ hι hγ

/-- **`blockLetterRep` of the edge rational part equals
`letterRep h * diag(p^{depth}) * letterRep g⁻¹`.** -/
theorem blockLetterRep_eq_letterRep_mul_depth [NeZero N]
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) R N) (toC : R →+* ℂ)
    (a : ℕ) (φ : ZMod N → E →+* ℂ)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      toC (T.ι s y) = (if T.isEven s then φ s else ComplexEmbedding.conjugate (φ s))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram}
    {h g : GL (Fin n) (Localization.AtPrime v.asIdeal)}
    (hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) h =
      γ.val⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) g *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r) :
    blockLetterRep a (fun s : ZMod N ↦
        (if T.isEven s then (T.p : ℂ) else 1) •
          (γ.val.val.map (ComplexEmbedding.conjugate (φ s)))ᵀ) =
      (T.letterRep a h * diagonal (fun β : Exponent N n a ↦ (T.p : R) ^ T.depth r β.val) *
        T.letterRep a g⁻¹).map toC := by
  classical
  have hstep : (fun s : ZMod N ↦
      (if T.isEven s then (T.p : ℂ) else 1) •
        (γ.val.val.map (ComplexEmbedding.conjugate (φ s)))ᵀ) =
      fun s ↦ (T.letterMatrix s h *
        diagonal (fun i : Fin n ↦ (T.p : R) ^ (if T.IsDeep r (i, s) then 1 else 0)) *
        T.letterMatrix s g⁻¹).map toC :=
    funext fun s ↦ T.smul_transpose_map_eq_letterMatrix toC s (φ s) (hι s) hγ
  rw [hstep, ← blockLetterRep_map, blockLetterRep_mul, blockLetterRep_mul,
    blockLetterRep_letterMatrix, blockLetterRep_letterMatrix, blockLetterRep_diagonal_isDeep]

end EdgeAction

end FrobeniusCycle

/-! ### Weight-space splitting for one-row places -/

namespace DualWeylModule

section Splitting

variable {Φ : Type*} {N n a : ℕ}

private lemma finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (S : Finset ι) (f : ι → α →₀ M) (x : α) :
    (∑ s ∈ S, f s) x = ∑ s ∈ S, f s x :=
  map_sum (FunLike.evalAddMonoidHom (F := α →₀ M) x) f S

private lemma colLen_rect_one_le_one (a : ℕ) : (YoungDiagram.rect 1 a).colLen 0 ≤ 1 := by
  rw [YoungDiagram.colLen_rect]; split_ifs <;> omega

private lemma sum_mapDomain_weight_eq [NeZero N]
    (A : ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) (s : ZMod N) :
    ∑ b : Fin n, (∑ t : ZMod N, (A t).weight.mapDomain (fun b : Fin n ↦ (b, t))) (b, s) = a := by
  classical
  simp_rw [finsupp_finset_sum_apply]
  rw [Finset.sum_comm]
  have hsingle (t : ZMod N) : ∑ b : Fin n,
      (A t).weight.mapDomain (fun b : Fin n ↦ (b, t)) (b, s) = if t = s then a else 0 := by
    split_ifs with hts
    · subst hts
      simp_rw [Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective t)]
      have hrow := colLen_rect_one_le_one a
      rw [BoundedSSYT.weight_eq_toFinsupp hrow]
      change ∑ x : Fin n, id ((Multiset.toFinsupp (A t).rowMultiset) x) = a
      rw [← Finsupp.sum_fintype _ (fun _ ↦ id) (fun _ ↦ rfl),
        Multiset.toFinsupp_sum_eq, ← BoundedSSYT.rowMultisetEquiv_apply_coe hrow]
      simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨b', hb'⟩; exact hts (Prod.mk.inj hb').2
  simp [hsingle]

private lemma card_toMultiset_onFinset (β : Exponent N n a) (s : ZMod N) :
    (Finsupp.onFinset Finset.univ (fun b : Fin n ↦ β.val (b, s))
      (fun _ _ ↦ Finset.mem_univ _)).toMultiset.card = (YoungDiagram.rect 1 a).card := by
  rw [YoungDiagram.card_rect, one_mul, Finsupp.card_toMultiset,
    Finsupp.sum_fintype _ (fun _ ↦ id) (fun _ ↦ rfl)]
  simpa only [id_eq, Finsupp.onFinset_apply] using β.property s

private def exponentToSym (β : Exponent N n a) (s : ZMod N) :
    Sym (Fin n) (YoungDiagram.rect 1 a).card :=
  ⟨(Finsupp.onFinset Finset.univ (fun b ↦ β.val (b, s))
    (fun _ _ ↦ Finset.mem_univ _)).toMultiset, card_toMultiset_onFinset β s⟩

private lemma coe_exponentToSym (β : Exponent N n a) (s : ZMod N) :
    (exponentToSym β s : Multiset (Fin n)) =
      (Finsupp.onFinset Finset.univ (fun b ↦ β.val (b, s))
        (fun _ _ ↦ Finset.mem_univ _)).toMultiset :=
  rfl

/-- A family of one-row tableaux of length `a` indexed by `ZMod N` is equivalent to a
Frobenius-cycle exponent of degree `a` in each letter. -/
def piOneRowEquivExponent [NeZero N] :
    (ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) ≃ Exponent N n a where
  toFun A := ⟨∑ s : ZMod N, (A s).weight.mapDomain (fun b : Fin n ↦ (b, s)),
    sum_mapDomain_weight_eq A⟩
  invFun β s :=
    (BoundedSSYT.rowMultisetEquiv (colLen_rect_one_le_one a)).symm (exponentToSym β s)
  left_inv A := by
    funext s
    have hrow := colLen_rect_one_le_one a
    apply (BoundedSSYT.rowMultisetEquiv hrow).injective
    apply Sym.ext
    dsimp only
    rw [Equiv.apply_symm_apply, coe_exponentToSym]
    apply Multiset.toFinsupp.injective
    rw [Finsupp.toMultiset_toFinsupp, BoundedSSYT.rowMultisetEquiv_apply_coe hrow,
      ← BoundedSSYT.weight_eq_toFinsupp hrow]
    ext b
    classical
    simp only [Finsupp.onFinset_apply, finsupp_finset_sum_apply]
    rw [Finset.sum_eq_single s]
    · exact Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective s) _ _
    · intro t _ hts
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨b', hb'⟩; exact hts (Prod.mk.inj hb').2
    · intro hs; exact absurd (Finset.mem_univ s) hs
  right_inv β := by
    ext ⟨b, s⟩
    have hrow := colLen_rect_one_le_one a
    classical
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single s]
    · rw [Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective s),
        BoundedSSYT.weight_eq_toFinsupp hrow, ← BoundedSSYT.rowMultisetEquiv_apply_coe hrow]
      dsimp only
      rw [Equiv.apply_symm_apply, coe_exponentToSym, Finsupp.toMultiset_toFinsupp,
        Finsupp.onFinset_apply]
    · intro t _ hts
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨b', hb'⟩; exact hts (Prod.mk.inj hb').2
    · intro hs; exact absurd (Finset.mem_univ s) hs

/-- Coordinate splitting: when `t : ZMod N ≃ Subtype Q` indexes places where `μ` is a single row
of length `a`, the tableau coordinates split into `Exponent N n a` on `Q` and the remaining
coordinates outside `Q`. -/
def oneRowCoordEquivExponentProd [NeZero N] {Q : Φ → Prop} [DecidablePred Q]
    (t : ZMod N ≃ Subtype Q) (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a) :
    (∀ τ : Φ, BoundedSSYT n (μ τ)) ≃
      Exponent N n a × (∀ τ : {τ : Φ // ¬Q τ}, BoundedSSYT n (μ τ)) :=
  let eQ : (∀ τ : Subtype Q, BoundedSSYT n (μ τ)) ≃
      (ZMod N → BoundedSSYT n (YoungDiagram.rect 1 a)) :=
    { toFun f s := Equiv.cast (congrArg (BoundedSSYT n) (hμ s)) (f (t s))
      invFun g τ :=
        Equiv.cast (congrArg (BoundedSSYT n) (by rw [← hμ (t.symm τ), t.apply_symm_apply]))
          (g (t.symm τ))
      left_inv f := funext fun τ ↦ by
        obtain ⟨s, rfl⟩ := t.surjective τ
        dsimp only
        rw [Equiv.cast_apply, Equiv.cast_apply, cast_cast]
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        rw [t.symm_apply_apply]
      right_inv g := funext fun s ↦ by
        dsimp only
        rw [Equiv.cast_apply, Equiv.cast_apply, cast_cast]
        refine eq_of_heq ((cast_heq _ _).trans ?_)
        rw [t.symm_apply_apply] }
  (Equiv.piEquivPiSubtypeProd Q _).trans
    ((eQ.trans piOneRowEquivExponent).prodCongr (Equiv.refl _))

/-- A product of polynomials in disjoint variable blocks `(·, s)` for `s ∈ S` is supported on
exponents whose second coordinates lie in `S`. -/
private lemma second_mem_of_coeff_prod_rename_ne_zero {R : Type*} [CommRing R]
    (S : Finset (ZMod N)) (p : ZMod N → MvPolynomial (Fin n) R) {v : Fin n × ZMod N →₀ ℕ}
    (hv : (∏ s ∈ S, MvPolynomial.rename (fun b : Fin n ↦ (b, s)) (p s)).coeff v ≠ 0)
    {x : Fin n × ZMod N} (hx : x ∈ v.support) : x.2 ∈ S := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, coeff_one] at hv
    have hv0 : v = 0 := by by_contra h; exact hv (ite_eq_right h)
    subst hv0; simp at hx
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, coeff_mul] at hv
    obtain ⟨⟨v₁, v₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have hv12 : v₁ + v₂ = v := Finset.mem_antidiagonal.mp hmem
    have h1 : (MvPolynomial.rename (fun b : Fin n ↦ (b, s)) (p s)).coeff v₁ ≠ 0 :=
      left_ne_zero_of_mul hterm
    have h2 : (∏ t ∈ S, MvPolynomial.rename (fun b : Fin n ↦ (b, t)) (p t)).coeff v₂ ≠ 0 :=
      right_ne_zero_of_mul hterm
    have hsupp : x ∈ v₁.support ∨ x ∈ v₂.support := by
      rw [← hv12] at hx
      exact Finset.mem_union.mp (Finsupp.support_add hx)
    rcases hsupp with hx1 | hx2
    · obtain ⟨w, hmap, _⟩ := coeff_rename_ne_zero _ _ _ h1
      rw [← hmap] at hx1
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx1)
      exact Finset.mem_insert_self s S
    · exact Finset.mem_insert_of_mem (ih h2 hx2)

/-- Extracting the coefficient of a sum of disjoint block-exponents from a product of polynomials
in disjoint variable blocks `(·, s)` factors as the product of the individual coefficients. -/
private lemma coeff_prod_rename_mapDomain {R : Type*} [CommRing R]
    (S : Finset (ZMod N)) (p : ZMod N → MvPolynomial (Fin n) R) (d : ZMod N → (Fin n →₀ ℕ)) :
    (∏ s ∈ S, MvPolynomial.rename (fun b : Fin n ↦ (b, s)) (p s)).coeff
        (∑ s ∈ S, (d s).mapDomain (fun b : Fin n ↦ (b, s))) =
      ∏ s ∈ S, (p s).coeff (d s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, Finset.prod_insert hs, coeff_mul, ← ih]
    set u₁ := (d s).mapDomain (fun b : Fin n ↦ (b, s))
    set u₂ := ∑ t ∈ S, (d t).mapDomain (fun b : Fin n ↦ (b, t))
    rw [Finset.sum_eq_single (u₁, u₂)]
    · rw [coeff_rename_mapDomain _ (Prod.mk_left_injective s)]
    · rintro ⟨v₁, v₂⟩ hmem hne
      by_contra hnz
      have h1 := left_ne_zero_of_mul hnz
      have h2 := right_ne_zero_of_mul hnz
      have hv12 : v₁ + v₂ = u₁ + u₂ := Finset.mem_antidiagonal.mp hmem
      have hv1_eq : v₁ = u₁ := by
        ext ⟨b, t⟩
        by_cases hts : t = s
        · subst hts
          have hv2_zero : v₂ (b, t) = 0 := by
            by_contra h
            exact hs (second_mem_of_coeff_prod_rename_ne_zero S p h2
              (Finsupp.mem_support_iff.mpr h))
          have hu2_zero : u₂ (b, t) = 0 := by
            rw [finsupp_finset_sum_apply]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨_, h'⟩; exact hs ((Prod.mk.inj h').2 ▸ hr)
          have hadd := congrFun (congrArg DFunLike.coe hv12) (b, t)
          simpa [add_apply, hv2_zero, hu2_zero] using hadd
        · have hv1_zero : v₁ (b, t) = 0 := by
            by_contra h
            have hmem1 := second_mem_of_coeff_prod_rename_ne_zero {s} p (by simpa using h1)
              (Finsupp.mem_support_iff.mpr h)
            exact hts (Finset.mem_singleton.mp hmem1)
          have hu1_zero : u₁ (b, t) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨_, h'⟩; exact hts (Prod.mk.inj h').2.symm
          rw [hv1_zero, hu1_zero]
      have hv2_eq : v₂ = u₂ := add_left_cancel (hv1_eq ▸ hv12)
      exact hne (Prod.ext hv1_eq hv2_eq)
    · intro hnot; simp at hnot

private lemma weight_cast_eq {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (A : BoundedSSYT n μ₁) :
    (Equiv.cast (congrArg (BoundedSSYT n) h) A).weight = A.weight := by
  subst h; rfl

private lemma polynomialAction_blockDiagonal_rename_monomial [NeZero N] {R : Type*} [CommRing R]
    (M : ZMod N → Matrix (Fin n) (Fin n) R) (s : ZMod N) (w : Fin n →₀ ℕ) :
    polynomialAction (blockDiagonal M)
        (MvPolynomial.rename (fun b : Fin n ↦ (b, s)) (monomial w (1 : R))) =
      MvPolynomial.rename (fun b : Fin n ↦ (b, s))
        (polynomialAction (M s) (monomial w (1 : R))) := by
  classical
  rw [rename_monomial, polynomialAction_monomial, polynomialAction_monomial]
  simp only [C_1, one_mul, map_prod, Fintype.prod_prod_type_right]
  rw [Finset.prod_eq_single s]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective s), map_pow, map_sum]
    congr 1
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single s]
    · simp [blockDiagonal_apply, rename_X]
    · intro s' _ hs'; simp [blockDiagonal_apply, hs']
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro s' _ hs'
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [Finsupp.mapDomain_of_notMem_range]
    · exact pow_zero _
    · rintro ⟨_, h'⟩; exact hs' (Prod.mk.inj h').2.symm
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma polynomialAction_smul_monomial_weight {R : Type*} [CommRing R]
    {μ : YoungDiagram} (hμ : μ = YoungDiagram.rect 1 a) (c : R) (M : Matrix (Fin n) (Fin n) R)
    (A : BoundedSSYT n μ) :
    polynomialAction (c • M) (monomial A.weight (1 : R)) =
      c ^ a • polynomialAction M (monomial A.weight (1 : R)) := by
  have hrow : μ.colLen 0 ≤ 1 := by rw [hμ]; exact colLen_rect_one_le_one a
  have hdeg : A.weight.sum (fun _ e ↦ e) = a := by
    rw [BoundedSSYT.weight_eq_toFinsupp hrow]
    refine (Multiset.toFinsupp_sum_eq (BoundedSSYT.rowMultiset A)).trans ?_
    rw [← BoundedSSYT.rowMultisetEquiv_apply_coe hrow]
    exact (BoundedSSYT.rowMultisetEquiv hrow A).property.trans
      (by rw [hμ, YoungDiagram.card_rect, one_mul])
  have hhom : (monomial A.weight (1 : R)).IsHomogeneous a :=
    isHomogeneous_monomial (1 : R) (by simpa [Finsupp.degree_apply, Finsupp.sum] using hdeg)
  have hmat : c • M = Matrix.scalar (Fin n) c * M := by
    ext i k; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  rw [hmat, polynomialAction_mul_apply, (hhom.polynomialAction _).polynomialAction_scalar]

/-- **Factorization of `prodSchurMatrix` on one-row places.** With
`J = oneRowCoordEquivExponentProd`, `(∏ s, c s) ^ a * prodSchurMatrix μ z A B` factors into the
remaining Schur matrix outside `Q` times the transpose of
`blockLetterRep a (fun s ↦ c s • (z (t s))ᵀ)`. -/
theorem prodSchurMatrix_eq_mul_blockLetterRep [Fintype Φ] [NeZero N] {R : Type*} [CommRing R]
    {Q : Φ → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (μ : Φ → YoungDiagram) (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (c : ZMod N → R) (z : Φ → Matrix (Fin n) (Fin n) R)
    (A B : ∀ τ : Φ, BoundedSSYT n (μ τ)) :
    let J := oneRowCoordEquivExponentProd (n := n) t μ hμ
    (∏ s : ZMod N, c s) ^ a * prodSchurMatrix μ z A B =
      prodSchurMatrix (fun τ : {τ : Φ // ¬Q τ} ↦ μ τ) (fun τ ↦ z τ) (J A).2 (J B).2 *
        blockLetterRep a (fun s : ZMod N ↦ c s • (z (t s))ᵀ) (J B).1 (J A).1 := by
  classical
  intro J
  have hval (X : ∀ τ : Φ, BoundedSSYT n (μ τ)) :
      (J X).1.val = ∑ s : ZMod N, (X (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s)) := by
    dsimp only [J, oneRowCoordEquivExponentProd, piOneRowEquivExponent, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.piEquivPiSubtypeProd_apply, Prod.map_apply, Equiv.coe_fn_mk]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg (Finsupp.mapDomain _) (weight_cast_eq (hμ s) _)
  have hmono : monomial (∑ s : ZMod N, (A (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s)))
      (1 : R) = ∏ s : ZMod N, MvPolynomial.rename (fun b : Fin n ↦ (b, s))
        (monomial (A (t s)).weight (1 : R)) := by
    have hprod_m : ∀ S : Finset (ZMod N),
        monomial (∑ s ∈ S, (A (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s))) (1 : R) =
          ∏ s ∈ S, monomial ((A (t s)).weight.mapDomain (fun b : Fin n ↦ (b, s))) (1 : R) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert s S hs ih =>
        rw [Finset.sum_insert hs, Finset.prod_insert hs, ← ih, monomial_mul_monomial, one_mul]
    rw [hprod_m Finset.univ]
    exact Finset.prod_congr rfl fun s _ ↦ (rename_monomial _ _ _).symm
  have hblock : blockLetterRep a (fun s : ZMod N ↦ c s • (z (t s))ᵀ) (J B).1 (J A).1 =
      ∏ s : ZMod N, c s ^ a * schurMatrix (μ (t s)) (z (t s)) (A (t s)) (B (t s)) := by
    rw [blockLetterRep_apply, hval A, hval B, hmono, map_prod]
    simp_rw [polynomialAction_blockDiagonal_rename_monomial]
    rw [coeff_prod_rename_mapDomain]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hrow : (μ (t s)).colLen 0 ≤ 1 := by rw [hμ s]; exact colLen_rect_one_le_one a
    rw [schurMatrix_apply_eq_coeff_polynomialAction_of_colLen_le_one hrow,
      polynomialAction_smul_monomial_weight (hμ s), smul_eq_C_mul, coeff_C_mul]
  rw [hblock, prodSchurMatrix_apply, prodSchurMatrix_apply,
    ← Fintype.prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_assoc, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, mul_comm]
  rfl

end Splitting

end DualWeylModule

/-! ### Integral remaining factor and the intertwining theorem -/

namespace CMType

section Intertwining

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n a r N : ℕ} (μ : InfinitePlace E → YoungDiagram)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "𝒪" => RingHom.integralScalarSubring j
local notation "vOf" => fun τ : InfinitePlace E ↦
  RingHom.padicPrime (RingHom.comp j (ComplexEmbedding.conjugate (Φ.embedding τ))) p

omit [IsCMField E] [DecidableEq (InfinitePlace E)] in
private lemma coe_localizationToIntegralScalars_eq (τ : E →+* ℂ)
    (y : Localization.AtPrime (RingHom.padicPrime (j.comp τ) p).asIdeal) :
    (RingHom.localizationToIntegralScalars τ j p y : ℂ) =
      τ (algebraMap (Localization.AtPrime (RingHom.padicPrime (j.comp τ) p).asIdeal) E y) := by
  obtain ⟨⟨num, den⟩, h⟩ :=
    IsLocalization.surj (RingHom.padicPrime (j.comp τ) p).asIdeal.primeCompl y
  have hden : algebraMap (𝓞 E) E den ≠ 0 := by
    intro h0
    have h0' : (den : 𝓞 E) = 0 := FaithfulSMul.algebraMap_injective (𝓞 E) E (by simpa using h0)
    exact den.property (h0' ▸ Ideal.zero_mem _)
  have h1 := congrArg (fun z ↦ (RingHom.localizationToIntegralScalars τ j p z : ℂ)) h
  have h2 := congrArg (fun z ↦ τ (algebraMap _ E z)) h
  simp only [map_mul, Subring.coe_mul, RingHom.coe_localizationToIntegralScalars_algebraMap] at h1
  simp only [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 E)
    (Localization.AtPrime (RingHom.padicPrime (j.comp τ) p).asIdeal) E] at h2
  exact mul_right_cancel₀ (by simpa using hden) (h1.trans h2.symm)

private lemma schurMatrix_bot_eq_schurMatrix_bot {R : Type*} [CommRing R]
    (z₁ z₂ : Matrix (Fin n) (Fin n) R) :
    schurMatrix (⊥ : YoungDiagram) z₁ = schurMatrix (⊥ : YoungDiagram) z₂ := by
  ext A B
  have hA : A = default := Subsingleton.elim _ _
  have hB : B = default := Subsingleton.elim _ _
  subst hA; subst hB
  have hrow : (⊥ : YoungDiagram).colLen 0 ≤ 1 := by simp
  rw [schurMatrix_of_colLen_le_one hrow, schurMatrix_of_colLen_le_one hrow]
  have hw : (default : BoundedSSYT n (⊥ : YoungDiagram)).weight = 0 := by
    rw [BoundedSSYT.weight_eq_toFinsupp hrow]
    have : (BoundedSSYT.rowMultiset (default : BoundedSSYT n (⊥ : YoungDiagram))).card = 0 := by
      rw [← BoundedSSYT.rowMultisetEquiv_apply_coe hrow]
      exact (BoundedSSYT.rowMultisetEquiv hrow default).property
    simp [Multiset.card_eq_zero.mp this]
  simp [hw]

omit [IsCMField E] in
/-- If `γ ∈ GL_n(E)` is integral at `vOf τ` for every `τ ∈ S` whose diagram `μ τ` is nonempty,
then its Schur matrix on `S` is the image of an invertible matrix over `𝒪`. -/
theorem exists_prodSchurMatrix_eq_map_of_integral {S : InfinitePlace E → Prop} [DecidablePred S]
    (γ : GL (Fin n) E)
    (hγ : ∀ τ : Subtype S, μ τ.val = ⊥ ∨
      GeneralLinearGroup.map (algebraMap E ((vOf τ.val).adicCompletion E)) γ ∈
        integralGL ((vOf τ.val).adicCompletionIntegers E) ((vOf τ.val).adicCompletion E) (Fin n)) :
    ∃ M : GL (∀ τ : Subtype S, BoundedSSYT n (μ τ.val)) 𝒪,
      prodSchurMatrix (fun τ : Subtype S ↦ μ τ.val)
          (fun τ ↦ (γ : Matrix (Fin n) (Fin n) E).map
            (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (M : Matrix _ _ 𝒪).map (𝒪).subtype := by
  have hplace (τ : Subtype S) : ∃ m : GL (Fin n) 𝒪,
      schurMatrix (μ τ.val) ((γ : Matrix (Fin n) (Fin n) E).map
        (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
      schurMatrix (μ τ.val) ((m : Matrix (Fin n) (Fin n) 𝒪).map (𝒪).subtype) := by
    rcases hγ τ with hbot | hint
    · refine ⟨1, ?_⟩
      generalize hμτ : μ τ.val = μ₀ at hbot ⊢
      subst hbot
      exact schurMatrix_bot_eq_schurMatrix_bot _ _
    · obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp hint
      obtain ⟨g, hg, -⟩ :=
        FramedHermitianSpace.exists_gl_localization_of_map_eq (vOf τ.val) γ u hu.symm
      let ι : Localization.AtPrime (vOf τ.val).asIdeal →+* 𝒪 :=
        RingHom.localizationToIntegralScalars (ComplexEmbedding.conjugate (Φ.embedding τ.val)) j p
      refine ⟨GeneralLinearGroup.map ι g, ?_⟩
      congr 1
      ext i k
      simp only [GeneralLinearGroup.val_map_apply, Matrix.map_apply, ι]
      rw [Subring.coe_subtype, coe_localizationToIntegralScalars_eq,
        ← Matrix.map_apply (f := algebraMap _ E), ← GeneralLinearGroup.val_map_apply, hg]
  choose m hm using hplace
  refine ⟨prodSchurRep (N := fun _ ↦ n) (fun τ : Subtype S ↦ μ τ.val) 0 m, ?_⟩
  ext A B
  rw [Matrix.map_apply, prodSchurMatrix_apply, coe_prodSchurRep_apply]
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, one_smul,
    prodSchurMatrix_apply, map_prod, hm]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [schurMatrix_map, Matrix.map_apply]

omit [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] in
private lemma coords_finset_sum {ι : Type*} (S : Finset ι)
    (u : ι → WeylCoord (fun _ : InfinitePlace E ↦ n) μ)
    (A : ∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) :
    (∑ i ∈ S, u i).coords A = ∑ i ∈ S, (u i).coords A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [WeylCoord.coords_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, WeylCoord.coords_add, Pi.add_apply, ih]

private lemma exists_extra_matrix_of_edge
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    {Q : InfinitePlace E → Prop} [DecidablePred Q]
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → J ≤ integralOn E (Fin n) {vOf τ})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hc_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → ∀ q, c q ∈ integralOn E (Fin n) {vOf τ})
    (hrem : ∀ τ, ¬Q τ → μ τ = ⊥ ∨ (vOf τ ≠ v ∧ vOf τ ≠ v.conjPlace))
    (πE : Eˣ) (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (e : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
      ParahoricCosets (Localization.AtPrime v.asIdeal) n r) :
    ∃ M : GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)) 𝒪,
      prodSchurMatrix (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ μ τ.val)
          (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv e.1
            (FramedHermitianSpace.locEdgeCosetSystem J c πE r g e.1) e.2 :
              unitaryGroupOf (X).gram).val.val).map
              (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (M : Matrix _ _ 𝒪).map (𝒪).subtype := by
  refine Φ.exists_prodSchurMatrix_eq_map_of_integral μ p j _ fun τ ↦ ?_
  rcases hrem τ.val τ.property with hbot | ⟨hvw, hvw'⟩
  · exact Or.inl hbot
  · by_cases hμτ : μ τ.val = ⊥
    · exact Or.inl hμτ
    · right
      have hrep := (X).rep_mul_ofSplitPlace_eq J c hc hv e.1
        (FramedHermitianSpace.locEdgeCosetSystem J c πE r g e.1) e.2
      have hproj := congrArg (proj E (Fin n) (vOf τ.val)) hrep
      simp only [map_mul, proj_ofSplitPlace_of_ne hv hvw hvw', mul_one] at hproj
      have hγ_proj : proj E (Fin n) (vOf τ.val) ((X).finiteRationalEmbedding
          ((X).splitEdgeRationalPart J c hc hv e.1
            (FramedHermitianSpace.locEdgeCosetSystem J c πE r g e.1) e.2)) =
          proj E (Fin n) (vOf τ.val) (c e.1) *
            (proj E (Fin n) (vOf τ.val) ((X).splitEdgeLevelPart J c hc hv e.1
              (FramedHermitianSpace.locEdgeCosetSystem J c πE r g e.1) e.2).val)⁻¹ *
            (proj E (Fin n) (vOf τ.val) (c ((X).splitEdgeOrigin J c hv e.1
              (FramedHermitianSpace.locEdgeCosetSystem J c πE r g e.1) e.2)))⁻¹ := by
        rw [hproj]; group
      rw [← FramedHermitianSpace.proj_finiteRationalEmbedding_standard (vOf τ.val), hγ_proj]
      exact mul_mem (mul_mem (mem_integralOn_iff.mp (hc_rem τ.val τ.property hμτ e.1) _ rfl)
        (inv_mem (mem_integralOn_iff.mp (hJ_rem τ.val τ.property hμτ
          ((X).splitEdgeLevelPart J c hc hv e.1 _ e.2).property) _ rfl)))
        (inv_mem (mem_integralOn_iff.mp (hc_rem τ.val τ.property hμτ _) _ rfl))

private lemma splitHeckeOperator_apply_rep_eq_sum_locEdge
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    [Finite (ResidueField (Localization.AtPrime v.asIdeal))]
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    {F : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1}
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) :
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let _ := Fintype.ofFinite (ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    ((coind (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r F.val).val (c x) =
      ∑ b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r,
        (X).coefficientRep (Φ.schurWeightRep n μ 0)
          ((X).splitEdgeRationalPart J c hc hv x
            (FramedHermitianSpace.locEdgeCosetSystem J c πE r g x) b)
          (F.val.val (c ((X).splitEdgeOrigin J c hv x
            (FramedHermitianSpace.locEdgeCosetSystem J c πE r g x) b))) := by
  intro πE _
  let W := Localization.AtPrime v.asIdeal
  let ϖc := v.localizationToCompletionIntegers (K := E) (p : W)
  let πc := Units.map (algebraMap E (v.adicCompletion E)).toMonoidHom πE
  have hϖc : Irreducible ϖc := v.irreducible_localizationToCompletionIntegers_iff.mpr hϖ
  have hπc : algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E) ϖc = πc := by
    have h :=
      RingHom.congr_fun (v.algebraMap_comp_localizationToCompletionIntegers (K := E)) (p : W)
    simp only [RingHom.comp_apply] at h
    exact h.trans (by simp [πE, πc])
  let gc : ParahoricCosets (v.adicCompletionIntegers E) n r →
      GL (Fin n) (v.adicCompletionIntegers E) :=
    fun b ↦ GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := E))
      (g ((FramedHermitianSpace.parahoricCosetsEquiv v n r).symm b))
  have hgc : ∀ b, QuotientGroup.mk (gc b) = b := fun b ↦ by
    rw [← (FramedHermitianSpace.parahoricCosetsEquiv v n r).apply_symm_apply b]
    simp [gc, ← FramedHermitianSpace.parahoricCosetsEquiv_mk, hg]
  rw [(X).splitHeckeOperator_apply_rep_eq_finsum_parahoric (Φ.schurWeightRep n μ 0) J c hc hv hϖc
    hπc gc hgc (hcv x) hJ_sph F.property,
    ← finsum_comp_equiv (FramedHermitianSpace.parahoricCosetsEquiv v n r),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hreidx : ((proj E (Fin n) v (c x))⁻¹ *
      (GeneralLinearGroup.map (algebraMap _ _)
        (gc (FramedHermitianSpace.parahoricCosetsEquiv v n r b)) * minusculeDiag πc n r)) =
      FramedHermitianSpace.locEdgeCosetSystem J c πE r g x b := by
    simp [gc, FramedHermitianSpace.locEdgeCosetSystem_def, πc]
  simp only [FramedHermitianSpace.splitEdgeRationalPart_def,
    FramedHermitianSpace.splitEdgeOrigin_def, hreidx]

omit [NormedAlgebra ℚ_[p] F] in
private lemma scaled_prodSchurMatrix_eq_edgeHeckeBlock [NeZero N]
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then Φ.embedding (t s)
        else ComplexEmbedding.conjugate (Φ.embedding (t s)))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J) (hJv : J ≤ integralOn E (Fin n) {v})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) J (X).finiteRationalPoints = ⊥)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (g : ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (Fin n) (Localization.AtPrime v.asIdeal))
    (hg : ∀ b, QuotientGroup.mk (g b) = b)
    (extra : DoubleCoset.Quotient ((X).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ParahoricCosets (Localization.AtPrime v.asIdeal) n r →
      GL (∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)) 𝒪)
    (hextra : ∀ e,
      prodSchurMatrix (fun τ : {τ : InfinitePlace E // ¬Q τ} ↦ μ τ.val)
          (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv e.1
            (FramedHermitianSpace.locEdgeCosetSystem J c
              (Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) r g e.1)
            e.2 : unitaryGroupOf (X).gram).val.val).map
              (ComplexEmbedding.conjugate (Φ.embedding τ.val))) =
        (extra e : Matrix _ _ 𝒪).map (𝒪).subtype)
    (x : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (b : ParahoricCosets (Localization.AtPrime v.asIdeal) n r)
    (A B : ∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) :
    let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let C := FramedHermitianSpace.splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ_sph hfree πE hϖ
      (by simp [πE]) r g hg extra
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) *
      prodSchurMatrix μ (fun τ ↦ (((X).splitEdgeRationalPart J c hc hv x
        (FramedHermitianSpace.locEdgeCosetSystem J c πE r g x) b :
          unitaryGroupOf (X).gram).val.val).map
          (ComplexEmbedding.conjugate (Φ.embedding τ))) A B =
    ((C.edgeHeckeBlock T a (x, b) (oneRowCoordEquivExponentProd (n := n) t μ hμ A)
      (oneRowCoordEquivExponentProd (n := n) t μ hμ B) : 𝒪) : ℂ) := by
  intro πE C
  have hpow_eq : ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) =
      (∏ s : ZMod N, if T.isEven s then (p : ℂ) else 1) ^ a := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul, mul_comm]
    congr 2; exact Fintype.card_subtype _
  rw [hpow_eq, prodSchurMatrix_eq_mul_blockLetterRep t μ hμ, hextra (x, b)]
  have hγ : GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E)
      (C.originChange (x, b)) =
      (((X).splitEdgeRationalPart J c hc hv x
        (FramedHermitianSpace.locEdgeCosetSystem J c πE r g x) b :
          unitaryGroupOf (X).gram).val)⁻¹ *
        GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) E) (g b) *
        minusculeDiag (Units.mk0 (T.p : E) (Nat.cast_ne_zero.mpr T.prime.ne_zero)) n r := by
    simpa [hTp, πE] using FramedHermitianSpace.map_splitEdgeCoordinatesLoc_originChange J c hc
      hv hcv hJv hJ_sph hfree πE hϖ (by simp [πE]) r g hg extra (x, b)
  have hblk := T.blockLetterRep_eq_letterRep_mul_depth (𝒪).subtype a
    (fun s ↦ Φ.embedding (t s)) hι hγ
  rw [← hTp, hblk, C.edgeHeckeBlock_def, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  have htc : C.targetChange b = (g b)⁻¹ :=
    FramedHermitianSpace.splitEdgeCoordinatesLoc_targetChange J c hc hv hcv hJv hJ_sph hfree πE hϖ
      (by simp [πE]) r g hg extra b
  have hex : C.extra = extra :=
    FramedHermitianSpace.splitEdgeCoordinatesLoc_extra J c hc hv hcv hJv hJ_sph hfree πE hϖ
      (by simp [πE]) r g hg extra
  simp only [htc, hex, Matrix.map_apply, Subring.coe_subtype, Subring.coe_mul]
  rw [mul_comm]

/-- **The scaled split Hecke operator as an edge Hecke operator.** Given a Frobenius cycle `T` on
`Localization.AtPrime v.asIdeal` with prime `p` (a uniformizer at `v`) matching the places in `Q`
(where `μ` is a single row of length `a`), and a free open level `J` containing `K_v` and integral
at `v` and at the primes induced by nonempty places outside `Q`, there exist edge coordinates `C`
over `Localization.AtPrime v.asIdeal` such that `p ^ (a * #{even letters}) • T_{v,r}` intertwines
with `C.edgeHeckeOperator T a` through `formOfIntegralValues` and the coordinate splitting
`oneRowCoordEquivExponentProd`. -/
theorem exists_edgeCoordinates_scaled_splitHeckeOperator_eq [NeZero N]
    {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ≠ v)
    (hϖ : Irreducible (p : Localization.AtPrime v.asIdeal))
    (T : FrobeniusCycle (Localization.AtPrime v.asIdeal) 𝒪 N) (hTp : T.p = p)
    {Q : InfinitePlace E → Prop} [DecidablePred Q] (t : ZMod N ≃ Subtype Q)
    (hμ : ∀ s, μ (t s) = YoungDiagram.rect 1 a)
    (hι : ∀ (s : ZMod N) (y : Localization.AtPrime v.asIdeal),
      (T.ι s y : ℂ) = (if T.isEven s then Φ.embedding (t s)
        else ComplexEmbedding.conjugate (Φ.embedding (t s)))
        (algebraMap (Localization.AtPrime v.asIdeal) E y))
    {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hJ_open : IsOpen (J : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (hJ_sph : sphericalSubgroup E (Fin n) v hv ≤ J)
    (hJv : J ≤ integralOn E (Fin n) {v})
    (hJ_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → J ≤ integralOn E (Fin n) {vOf τ})
    {c : DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → finiteAdelicUnitaryGroup E (Fin n)}
    (hc : ∀ q, DoubleCoset.mk (X).finiteRationalPoints J (c q) = q)
    (hfree : ∀ q, mackeySubgroup (c q) J (X).finiteRationalPoints = ⊥)
    (hcv : ∀ q, c q ∈ integralOn E (Fin n) {v})
    (hc_rem : ∀ τ, ¬Q τ → μ τ ≠ ⊥ → ∀ q, c q ∈ integralOn E (Fin n) {vOf τ})
    (hrem : ∀ τ, ¬Q τ → μ τ = ⊥ ∨ (vOf τ ≠ v ∧ vOf τ ≠ v.conjPlace)) :
    let H := ∀ τ : {τ : InfinitePlace E // ¬Q τ}, BoundedSSYT n (μ τ)
    let J_eq := oneRowCoordEquivExponentProd (n := n) t μ hμ
    let f : (DoubleCoset.Quotient ((X).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E (Fin n)))
        (J : Set (finiteAdelicUnitaryGroup E (Fin n))) → Exponent N n a × H → 𝒪) →ₗ[𝒪]
        (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1 :=
      (Φ.formOfIntegralValues μ 0 j hJ_open hc hfree) ∘ₗ
        ((LinearEquiv.funCongrLeft 𝒪 𝒪 J_eq).toLinearMap.compLeft _)
    ∃ C : EdgeCoordinates (Localization.AtPrime v.asIdeal) 𝒪
        (DoubleCoset.Quotient ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
          (J : Set (finiteAdelicUnitaryGroup E (Fin n)))) H n r,
      ∀ F, ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) •
          ((coind (X).finiteRationalEmbedding
            ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r (f F).val) =
        (f (C.edgeHeckeOperator T a F)).val := by
  intro H J_eq f
  let W := Localization.AtPrime v.asIdeal
  let πE : Eˣ := Units.mk0 (p : E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let g : ParahoricCosets W n r → GL (Fin n) W := fun b ↦ b.out
  have hg : ∀ b, QuotientGroup.mk (g b) = b := fun b ↦ QuotientGroup.out_eq' b
  choose extra hextra using Φ.exists_extra_matrix_of_edge μ p j hv hJ_rem hc hc_rem hrem πE g
  let C := FramedHermitianSpace.splitEdgeCoordinatesLoc J c hc hv hcv hJv hJ_sph hfree πE hϖ
    (by simp [πE]) r g hg extra
  refine ⟨C, fun F ↦ ?_⟩
  classical
  have hJv' : J ≤ integralOn E (Fin n) {v, v.conjPlace} := fun u hu ↦
    mem_integralOn_iff.mpr fun v' hv' ↦
      (Set.mem_insert_iff.mp hv').elim (fun h ↦ h ▸ mem_integralOn_iff.mp (hJv hu) v rfl)
        (fun h ↦ Set.mem_singleton_iff.mp h ▸
          (proj_conjPlace_mem_range_iff u v).mpr (mem_integralOn_iff.mp (hJv hu) v rfl))
  have hmem_lhs := Submodule.smul_mem
    ((X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1)
    ((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true}))
    (FramedHermitianSpace.splitHeckeOperator_apply_mem_algebraicModularFormsOfLevel
      hv hJ_sph (fun _ _ ↦ rfl) hJv' (f F).property r)
  have : Finite (ResidueField W) := T.finite_residueField
  let _ := Fintype.ofFinite (ParahoricCosets W n r)
  suffices hsub : (⟨_, hmem_lhs⟩ : (X).algebraicModularFormsOfLevel (Φ.schurWeightRep n μ 0) J 1) =
      f (C.edgeHeckeOperator T a F) from congrArg Subtype.val hsub
  refine (X).algebraicModularFormsOfLevel_ext _ c hc fun x ↦ WeylCoord.ext <| funext fun A ↦ ?_
  change (((((p : ℂ) ^ (a * Fintype.card {s : ZMod N // T.isEven s = true})) •
      ((coind (X).finiteRationalEmbedding
        ((X).coefficientRep (Φ.schurWeightRep n μ 0))).splitHeckeOperator v hv r (f F).val)).val
          (c x)).coords A) = ((f (C.edgeHeckeOperator T a F)).val.val (c x)).coords A
  rw [Submodule.coe_smul, Pi.smul_apply,
    Φ.splitHeckeOperator_apply_rep_eq_sum_locEdge μ p hv hϖ hJ_sph hc hcv g hg x,
    WeylCoord.coords_smul, Pi.smul_apply, smul_eq_mul, coords_finset_sum, Finset.mul_sum,
    show ((f (C.edgeHeckeOperator T a F)).val.val (c x)).coords A =
      ((C.edgeHeckeOperator T a F x (J_eq A) : 𝒪) : ℂ) by simp [f],
    C.edgeHeckeOperator_apply, finsum_eq_sum_of_fintype, Finset.sum_apply,
    ← Subring.coe_subtype, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Φ.coords_coefficientRep_schurWeightRep_standard μ 0, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Matrix.mulVec, dotProduct, map_sum]
  refine Fintype.sum_equiv J_eq _ _ fun B ↦ ?_
  rw [coe_prodSchurRep_apply]
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, one_smul,
    prodSchurMatrix_apply, GeneralLinearGroup.val_map_apply, Subring.coe_subtype]
  rw [← prodSchurMatrix_apply, ← mul_assoc,
    Φ.scaled_prodSchurMatrix_eq_edgeHeckeBlock μ p j hv hϖ T hTp t hμ hι hJ_sph hJv hc hfree hcv g
      hg extra hextra x b A B, Subring.coe_mul]
  have horig : C.origin (x, b) = (X).splitEdgeOrigin J c hv x
      (FramedHermitianSpace.locEdgeCosetSystem J c πE r g x) b :=
    FramedHermitianSpace.splitEdgeCoordinatesLoc_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (x, b)
  congr 1; simp [f, horig, πE]

end Intertwining

end CMType

end TauCeti
