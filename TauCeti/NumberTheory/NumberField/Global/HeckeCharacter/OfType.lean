/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Radial
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealCharacter
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.PrincipalPower
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent

/-!
# Hecke characters of type `n` on the finite ideles

Let `K` be a number field. A character `ψ` of the finite ideles `𝔸_{K,f}ˣ` is a *Hecke character
of type `n`* (`MonoidHom.IsHeckeOfType`), for integers `n_w` indexed by the infinite places `w` of
`K`, if its kernel is open and `ψ(x) ∏_w (Φ_w(x) / |Φ_w(x)|) ^ n_w = 1` for every `x ∈ Kˣ`, where
`Φ_w : K → ℂ` is an embedding inducing `w`: on the principal ideles, `ψ` is inverse to the angular
character `∏_w (Φ_w / |Φ_w|) ^ n_w` at the infinite places.

Such a character is unitary (`MonoidHom.IsHeckeOfType.norm_eq_one`): `|ψ|` is trivial on `Kˣ`, and
as the kernel of `ψ` is open, some power of every finite idele has the value of `ψ` at a principal
one. In particular its Euler coefficients have modulus one
(`MonoidHom.IsHeckeOfType.norm_heckeCoeff`), which is the bound under which the Dirichlet series of
its ideal character converges for `Re s > 1`.

## Main definitions

* `MonoidHom.IsHeckeOfType`: Hecke characters of type `n` on the finite ideles.

## Main results

* `MonoidHom.IsHeckeOfType.norm_eq_one`: a Hecke character of type `n` is unitary.
* `MonoidHom.IsHeckeOfType.norm_heckeCoeff`: its Euler coefficients have modulus one.
* `MonoidHom.IsHeckeOfType.pow`: powers of a Hecke character of type `n` have scaled type.
* `MonoidHom.IsHeckeOfType.toHeckeCharacter`: the corresponding unitary idele-class
  `HeckeCharacter K`, with evaluation (`toHeckeCharacter_apply_mk`,
  `toHeckeCharacter_apply_ofFiniteIdele`), finite part (`finitePart_toHeckeCharacter`,
  `finiteComponent_toHeckeCharacter_apply`, `finiteComponent_toHeckeCharacter`), shift
  (`shift_toHeckeCharacter`), radial triviality
  (`toHeckeCharacter_apply_ideleClassNormSection`), complex infinity type
  (`complexComponent_toHeckeCharacter`, `complexAngularFrequency_toHeckeCharacter`), algebraic
  infinity type on a totally complex field (`infinityType_toHeckeCharacter`), and on a CM field
  for angular type `2 k` (`infinityType_toHeckeCharacter_eq_normOneInfinityType`), power
  compatibility (`toHeckeCharacter_pow`), and nontriviality (`pow_ne_one_of_isComplex`,
  `ne_one_of_isComplex`, `toHeckeCharacter_ne_one`, `exists_toHeckeCharacter_normOne_ne_one`).

## Provenance

The definition `MonoidHom.IsHeckeOfType` corresponds to `New.IsHeckeOfType` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), file
`src/Lib/ClassField/HeckeL/EulerProduct.lean`. The unitarity, powers, and nontriviality of Hecke
characters of type `n` correspond to `New.IsHeckeOfType.norm_eq_one`,
`New.IsHeckeOfType.norm_heckeCoeff_le`, `New.IsHeckeOfType.pow`, and `New.IsHeckeOfType.ne_one` of
grh-lean (at commit `72fead102f`), file `src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace MonoidHom

section HeckeType

variable {K : Type*} [Field K] [NumberField K]

/-- A character `ψ` of the finite ideles of a number field `K` is a **Hecke character of type `n`**,
for integers `n w` indexed by the infinite places `w` of `K`, when its kernel is open and
`ψ(x) ∏_w (Φ_w(x) / |Φ_w(x)|) ^ n_w = 1` for every `x ∈ Kˣ`, where `Φ_w = w.embedding` is the
embedding `K → ℂ` inducing `w` chosen by Mathlib. Replacing `Φ_w` by its complex conjugate replaces
`n_w` by `-n_w`. -/
structure IsHeckeOfType (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) :
    Prop where
  /-- The kernel of `ψ` is open. -/
  isOpen_ker : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  /-- On the principal finite ideles, `ψ` inverts the angular character of type `n`. -/
  map_unitEmbedding_mul_prod_eq_one (x : Kˣ) :
    (ψ (unitEmbedding (𝓞 K) K x) : ℂ) *
      ∏ w, (w.embedding (x : K) / (‖w.embedding (x : K)‖ : ℂ)) ^ n w = 1

variable {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}

/-- **A Hecke character of type `n` is unitary**: `|ψ(x)| = 1` for every finite idele `x`. As the
kernel of `ψ` is open, some power `x ^ N` with `N > 0` has the value of `ψ` at a principal finite
idele `γ` (`MonoidHom.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker`), where `ψ` is a product of
complex numbers of modulus one. -/
theorem IsHeckeOfType.norm_eq_one (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ‖(ψ x : ℂ)‖ = 1 := by
  obtain ⟨N, hN, h⟩ := ψ.exists_pow_eq_apply_unitEmbedding_of_isOpen_ker hψ.isOpen_ker
  obtain ⟨γ, -, he⟩ := h x
  -- every factor `Φ_w(γ) / |Φ_w(γ)|` of the angular character has modulus one
  have hprod : ‖∏ w, (w.embedding (γ : K) / (‖w.embedding (γ : K)‖ : ℂ)) ^ n w‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hne : ‖w.embedding (γ : K)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero _).mpr γ.ne_zero)
    rw [norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self hne, one_zpow]
  have hγ := congrArg norm (hψ.map_unitEmbedding_mul_prod_eq_one γ)
  rw [norm_mul, hprod, mul_one, norm_one, ← he, Units.val_pow_eq_pow_val, norm_pow] at hγ
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp hγ

/-- The Euler coefficients of a Hecke character of type `n` have modulus one. -/
theorem IsHeckeOfType.norm_heckeCoeff (hψ : ψ.IsHeckeOfType n)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    ‖ψ.heckeCoeff ϖ v‖ = 1 := by
  rw [heckeCoeff_def]
  exact hψ.norm_eq_one _

/-- Powers of a Hecke character of type `n` are Hecke characters of the scaled type. -/
theorem IsHeckeOfType.pow (hψ : ψ.IsHeckeOfType n) (k : ℕ) :
    (ψ ^ k).IsHeckeOfType (fun w ↦ (k : ℤ) * n w) where
  isOpen_ker := Subgroup.isOpen_mono (fun x hx ↦ by
    rw [MonoidHom.mem_ker, _root_.pow_apply, MonoidHom.mem_ker.mp hx, one_pow]) hψ.isOpen_ker
  map_unitEmbedding_mul_prod_eq_one x := by
    have h := congrArg (· ^ k) (hψ.map_unitEmbedding_mul_prod_eq_one x)
    rw [mul_pow, one_pow, ← Finset.prod_pow, ← Units.val_pow_eq_pow_val] at h
    simpa only [_root_.pow_apply, ← zpow_natCast, ← zpow_mul, mul_comm (n _)] using h

end HeckeType

namespace IsHeckeOfType

open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal

variable {K : Type*} [Field K] [NumberField K]

/-- The continuous angular character `x ↦ ι_w(x_w) / |ι_w(x_w)|` on `IdeleGroup (𝓞 K) K` at a
single infinite place `w`. -/
private noncomputable def ideleAngularFactor (w : InfinitePlace K) :
    IdeleGroup (𝓞 K) K →ₜ* ℂˣ :=
  TauCeti.complexAngularCharacter.comp
    ⟨(Units.map (InfinitePlace.Completion.extensionEmbedding w).toMonoidHom).comp
        (w.ideleInfiniteCoord (R := 𝓞 K)),
      (Continuous.units_map _
        (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous).comp
        (w.continuous_ideleInfiniteCoord (R := 𝓞 K))⟩

private theorem coe_ideleAngularFactor_apply (w : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    (ideleAngularFactor w x : ℂ) =
      InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
        ‖InfinitePlace.Completion.extensionEmbedding w
          (w.ideleInfiniteCoord x : w.Completion)‖ := by
  simp [ideleAngularFactor, TauCeti.coe_complexAngularCharacter_apply]

/-- The continuous idele-group character `x ↦ (∏_w (ι_w(x_w) / |ι_w(x_w)|) ^ n_w) · ψ(x_f)`. -/
private noncomputable def toHeckeCharacterIdele {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : IdeleGroup (𝓞 K) K →ₜ* ℂˣ :=
  (∏ w : InfinitePlace K, ideleAngularFactor w ^ n w) *
    (⟨ψ, MonoidHom.continuous_of_isOpen_ker ψ hψ.isOpen_ker⟩ :
      (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* ℂˣ).comp
      ⟨IdeleGroup.toFiniteIdele (𝓞 K) K, IdeleGroup.continuous_toFiniteIdele (𝓞 K) K⟩

private theorem toHeckeCharacterIdele_apply {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : IdeleGroup (𝓞 K) K) :
    (toHeckeCharacterIdele hψ x : ℂ) =
      (∏ w : InfinitePlace K,
        (InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
          ‖InfinitePlace.Completion.extensionEmbedding w
            (w.ideleInfiniteCoord x : w.Completion)‖) ^ n w) *
        (ψ (IdeleGroup.toFiniteIdele (𝓞 K) K x) : ℂ) := by
  simp [toHeckeCharacterIdele, coe_ideleAngularFactor_apply]

private theorem toHeckeCharacterIdele_unitEmbedding {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (γ : Kˣ) :
    toHeckeCharacterIdele hψ (IdeleGroup.unitEmbedding (𝓞 K) K γ) = 1 := by
  apply Units.ext
  rw [Units.val_one, toHeckeCharacterIdele_apply, IdeleGroup.toFiniteIdele_unitEmbedding]
  have hinf (w : InfinitePlace K) :
      InfinitePlace.Completion.extensionEmbedding w
          (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K γ) : w.Completion) =
        w.embedding (γ : K) := by
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    exact InfiniteAdeleRing.extensionEmbedding_algebraMap_apply w (γ : K)
  simp_rw [hinf]
  rw [mul_comm]
  exact hψ.map_unitEmbedding_mul_prod_eq_one γ

/-- **The idele-class Hecke character of a finite-idele Hecke character of type `n`.** On an idele
`(x_∞, x_f)`, it evaluates to `ψ(x_f) ∏_w (ι_w(x_w) / |ι_w(x_w)|) ^ n_w`, which is trivial on
principal ideles by `IsHeckeOfType.map_unitEmbedding_mul_prod_eq_one` and continuous because
`ψ.ker` is open. -/
noncomputable def toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : HeckeCharacter K :=
  ContinuousMonoidHom.liftOfIsQuotientMap
    (QuotientTopGroup.mk _ :
      IdeleGroup (𝓞 K) K →ₜ* IdeleClassGroup (𝓞 K) K)
    (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 K) K))
    (toHeckeCharacterIdele hψ) fun x hx ↦ by
      obtain ⟨γ, rfl⟩ :=
        (QuotientGroup.eq_one_iff (N := IdeleGroup.principalSubgroup (𝓞 K) K) x).mp
          (MonoidHom.mem_ker.mp hx)
      exact toHeckeCharacterIdele_unitEmbedding hψ γ

/-- Evaluating `hψ.toHeckeCharacter` on an idele representative multiplies the angular character
at infinity by `ψ` on the finite part. -/
@[simp]
theorem toHeckeCharacter_apply_mk {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : IdeleGroup (𝓞 K) K) :
    (hψ.toHeckeCharacter (QuotientGroup.mk x) : ℂ) =
      (∏ w : InfinitePlace K,
        (InfinitePlace.Completion.extensionEmbedding w (w.ideleInfiniteCoord x : w.Completion) /
          ‖InfinitePlace.Completion.extensionEmbedding w
            (w.ideleInfiniteCoord x : w.Completion)‖) ^ n w) *
        (ψ (IdeleGroup.toFiniteIdele (𝓞 K) K x) : ℂ) := by
  have h : hψ.toHeckeCharacter (QuotientGroup.mk x) = toHeckeCharacterIdele hψ x :=
    ContinuousMonoidHom.liftOfIsQuotientMap_comp_apply
      (QuotientTopGroup.mk _ :
        IdeleGroup (𝓞 K) K →ₜ* IdeleClassGroup (𝓞 K) K)
      (QuotientGroup.isQuotientMap_mk (IdeleGroup.principalSubgroup (𝓞 K) K))
      (toHeckeCharacterIdele hψ) _ x
  rw [h, toHeckeCharacterIdele_apply]

/-- Evaluating `hψ.toHeckeCharacter` on a finite idele gives `ψ`. -/
@[simp]
theorem toHeckeCharacter_apply_ofFiniteIdele {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    hψ.toHeckeCharacter (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K x)) = ψ x := by
  apply Units.ext
  simp [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele]

/-- The finite restriction of `hψ.toHeckeCharacter` is `ψ`. -/
theorem finitePart_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    hψ.toHeckeCharacter.finitePart x = ψ x := by
  simp

/-- The local component of `hψ.toHeckeCharacter` at `v` is `ψ` on the finite ideles concentrated
at `v`. -/
theorem finiteComponent_toHeckeCharacter_apply {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (v : HeightOneSpectrum (𝓞 K))
    (ξ : (v.adicCompletion K)ˣ) :
    hψ.toHeckeCharacter.finiteComponent v ξ = ψ (unitsOfAdicCompletion K v ξ) := by
  rw [← finitePart_unitsOfAdicCompletion, finitePart_toHeckeCharacter]

/-- The Euler coefficients of `hψ.toHeckeCharacter` equal `ψ.heckeCoeff`. -/
theorem finiteComponent_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ) (v : HeightOneSpectrum (𝓞 K)) :
    (hψ.toHeckeCharacter.finiteComponent v (ϖ v) : ℂ) = ψ.heckeCoeff ϖ v := by
  rw [finiteComponent_toHeckeCharacter_apply, MonoidHom.heckeCoeff_def]

/-- `hψ.toHeckeCharacter` is unitary, hence has shift `0`. -/
@[simp]
theorem shift_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) : hψ.toHeckeCharacter.shift = 0 := by
  refine (HeckeCharacter.shift_eq_zero_iff _).mpr fun c ↦ QuotientGroup.induction_on c fun x ↦ ?_
  rw [toHeckeCharacter_apply_mk, norm_mul, hψ.norm_eq_one, mul_one, norm_prod]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hne : (x : NumberField.AdeleRing (𝓞 K) K).1 w ≠ 0 := by
    simpa only [InfinitePlace.coe_ideleInfiniteCoord] using (w.ideleInfiniteCoord x).ne_zero
  simp [hne]

/-- `hψ.toHeckeCharacter` is trivial on every positive radial section. -/
@[simp]
theorem toHeckeCharacter_apply_ideleClassNormSection {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : InfinitePlace K) (t : ℝ≥0ˣ) :
    hψ.toHeckeCharacter (ideleClassNormSection K w t) = 1 := by
  apply Units.ext
  simp only [ideleClassNormSection_eq_ofCompletion, IdeleClassGroup.ofCompletion_apply,
    toHeckeCharacter_apply_mk, IdeleGroup.toFiniteIdele_ofCompletion, map_one, Units.val_one,
    mul_one]
  refine Finset.prod_eq_one fun w' _ ↦ ?_
  rcases eq_or_ne w w' with rfl | hw'
  · have hpos : 0 < ((t : ℝ≥0) : ℝ) ^ (w.mult : ℝ)⁻¹ :=
      Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)) _
    simp [w.ideleInfiniteCoord_ofCompletion_self, InfinitePlace.coe_completionNormSection,
      InfinitePlace.Completion.extensionEmbedding_ofReal, abs_of_pos hpos, hpos.ne']
  · simp [w'.ideleInfiniteCoord_ofCompletion_of_ne (R := 𝓞 K) hw'.symm]

/-- At a complex place `w`, the complex local component of `hψ.toHeckeCharacter` is purely angular
with frequency `n w`. -/
theorem complexComponent_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : {w : InfinitePlace K // w.IsComplex}) :
    hψ.toHeckeCharacter.complexComponent w = complexUnitsCharacter 0 (n w.val) := by
  classical
  ext z
  simp only [complexComponent_apply, infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
    toHeckeCharacter_apply_mk, IdeleGroup.toFiniteIdele_ofCompletion, map_one, Units.val_one,
    mul_one, coe_complexUnitsCharacter_apply, Complex.cpow_zero, one_mul]
  rw [Finset.prod_eq_single w.val]
  · simp [w.val.ideleInfiniteCoord_ofCompletion_self]
  · intro v _ hv
    simp [v.ideleInfiniteCoord_ofCompletion_of_ne (R := 𝓞 K) hv]
  · simp

/-- At a complex place `w`, the complex angular frequency of `hψ.toHeckeCharacter` is `n w`. -/
@[simp]
theorem complexAngularFrequency_toHeckeCharacter {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (w : {w : InfinitePlace K // w.IsComplex}) :
    hψ.toHeckeCharacter.infinityType.complexAngularFrequency w = n w.val := by
  have h := (hψ.toHeckeCharacter.complexComponent_eq w).symm.trans
    (hψ.complexComponent_toHeckeCharacter w)
  exact (complexUnitsCharacter_inj.mp h).2

/-- On a totally complex field, the Hecke character of a finite-idele character of angular type `n`
has the algebraic infinity type `a` when `a` has weight `0` at every place and angular frequency
`n`. -/
theorem infinityType_toHeckeCharacter [IsTotallyComplex K]
    {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ} {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n)
    (a : AlgebraicInfinityType K)
    (ha : ∀ w : InfinitePlace K, a w.embedding + a (ComplexEmbedding.conjugate w.embedding) = 0)
    (hn : ∀ w : InfinitePlace K, a w.embedding - a (ComplexEmbedding.conjugate w.embedding) = n w) :
    hψ.toHeckeCharacter.infinityType = AlgebraicInfinityType.toContinuous a := by
  rw [HeckeCharacter.infinityType_eq_iff]
  refine ⟨fun w ↦ absurd (IsTotallyComplex.isComplex w.val)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.property), fun w ↦ ?_⟩
  rw [hψ.complexComponent_toHeckeCharacter]
  congr 1
  · simp only [AlgebraicInfinityType.toContinuous_complexExponent]
    exact_mod_cast (ha w.val).symm
  · simp only [AlgebraicInfinityType.toContinuous_complexAngularFrequency]
    exact (hn w.val).symm

/-- On a CM field, the Hecke character of a finite-idele character of angular type `2 k` has the
infinity type `normOneInfinityType k`. -/
theorem infinityType_toHeckeCharacter_eq_normOneInfinityType {E : Type} [Field E] [NumberField E]
    [IsCMField E] {ψ : (FiniteAdeleRing (𝓞 E) E)ˣ →* ℂˣ} {k : InfinitePlace E → ℤ}
    (hψ : ψ.IsHeckeOfType fun w ↦ 2 * k w) :
    hψ.toHeckeCharacter.infinityType =
      (TauCeti.GlobalNumberFields.HeckeCharacter.normOneInfinityType k).toContinuous :=
  hψ.infinityType_toHeckeCharacter _
    (fun u ↦ TauCeti.GlobalNumberFields.HeckeCharacter.normOneInfinityType_add_conjugate _ _)
    fun u ↦ by
      rw [TauCeti.GlobalNumberFields.HeckeCharacter.normOneInfinityType_embedding,
        TauCeti.GlobalNumberFields.HeckeCharacter.normOneInfinityType_conjugate]
      ring

/-- `toHeckeCharacter` commutes with natural-number powers. -/
@[simp]
theorem toHeckeCharacter_pow {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (k : ℕ) :
    (hψ.pow k).toHeckeCharacter = hψ.toHeckeCharacter ^ k := by
  apply HeckeCharacter.finitePart_injective
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  simp [map_pow]

/-- If `n w ≠ 0` at some complex place `w`, then every positive power of `ψ` is nontrivial. -/
theorem pow_ne_one_of_isComplex {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) {w : InfinitePlace K} (hw : w.IsComplex)
    (hn : n w ≠ 0) {k : ℕ} (hk : k ≠ 0) : ψ ^ k ≠ 1 := by
  intro h
  have hfin : hψ.toHeckeCharacter.finitePart ^ k = 1 := by
    refine ContinuousMonoidHom.ext fun x ↦ ?_
    have hx : (ψ x) ^ k = 1 := by
      simpa only [_root_.pow_apply, _root_.one_apply] using DFunLike.congr_fun h x
    rw [_root_.pow_apply, hψ.finitePart_toHeckeCharacter, hx, _root_.one_apply]
  exact hψ.toHeckeCharacter.finitePart_pow_ne_one_of_complexAngularFrequency_ne_zero
    (w := ⟨w, hw⟩) (by simpa [hψ.complexAngularFrequency_toHeckeCharacter] using hn) hk hfin

/-- If `n w ≠ 0` at some complex place `w`, then `ψ` is nontrivial. -/
theorem ne_one_of_isComplex {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) {w : InfinitePlace K} (hw : w.IsComplex)
    (hn : n w ≠ 0) : ψ ≠ 1 := by
  intro h
  exact hψ.pow_ne_one_of_isComplex hw hn one_ne_zero
    (by rw [h]; exact MonoidHom.ext fun _ ↦ by simp)

/-- `hψ.toHeckeCharacter` is nontrivial whenever `ψ ≠ 1`. -/
theorem toHeckeCharacter_ne_one {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (hψ₁ : ψ ≠ 1) :
    hψ.toHeckeCharacter ≠ 1 := by
  intro h1
  apply hψ₁
  ext x
  have hx := hψ.finitePart_toHeckeCharacter x
  rw [h1, map_one] at hx
  exact congrArg Units.val hx.symm

/-- `hψ.toHeckeCharacter` is nontrivial on `C_K¹` whenever `ψ ≠ 1`. -/
theorem exists_toHeckeCharacter_normOne_ne_one {ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (hψ₁ : ψ ≠ 1) :
    ∃ c : IdeleClassGroup.normOne K, hψ.toHeckeCharacter c ≠ 1 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (hψ.toHeckeCharacter.exists_apply_normOne_ne_one_iff
    (hψ.toHeckeCharacter_apply_ideleClassNormSection w)).mpr (hψ.toHeckeCharacter_ne_one hψ₁)

end IsHeckeOfType

end MonoidHom
