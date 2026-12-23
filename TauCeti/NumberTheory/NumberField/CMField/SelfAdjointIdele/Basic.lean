/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription

/-!
# Self-adjoint finite ideles of a CM field

Let `L` be a CM field with maximal real subfield `L⁺`, and let complex conjugation act on the
finite adeles `𝔸ᶠ[L]` as `star`. Every finite idele of `L⁺` is a principal idele times a norm from
`L` (`TauCeti.NumberField.IsCMField.exists_eq_algebraMap_mul_finiteAdeleNorm`). By Galois descent
the self-adjoint finite ideles of `L` are the finite ideles of `L⁺`, and the norm of a finite idele
`z` of `L`, read in `L`, is `z · star z`. So a finite idele `t` of `L` is self-adjoint exactly
when `t = a · z · star z` for some `a ∈ Lˣ` with `star a = a` and some finite idele `z` of `L`
(`TauCeti.NumberField.IsCMField.isSelfAdjoint_iff_exists_eq_algebraMap_mul_mul_star`).

This applies to norms of finite ideles that have been made self-adjoint by a principal factor
(`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`): such a norm is then
`a · w · star w`.

The proof is class field theory for the quadratic extension `L / L⁺`, as in
`TauCeti.NumberField.IsCMField.exists_sign_eq_and_algebraMap_mul_mul_star_eq_one`. Extend a finite
idele `b` of `L⁺` by `1` at the infinite places. Write `L = L⁺(√β)` with `β` negative at every real
place of `L⁺`. Changing the sign of this idele at one real place changes the idele Hilbert character
`φ_β` by `-1` and leaves the finite part unchanged, so some such idele `x` lies in the kernel of
`φ_β`. By the norm index theorem that kernel is `L⁺ˣ · N_{L/L⁺}(𝕀_L)`, so `x = a · N(y)`, and the
finite part of `N(y)` is the norm of the finite part of `y`.

## Main results

* `TauCeti.NumberField.IsCMField.exists_eq_algebraMap_mul_finiteAdeleNorm`: every finite idele
  of `L⁺` is `a · N_{L/L⁺}(y)` with `a ∈ L⁺ˣ` and `y` a finite idele of `L`.
* `TauCeti.NumberField.IsCMField.exists_eq_algebraMap_mul_mul_star_of_isSelfAdjoint`: a
  self-adjoint finite idele of `L` is `a · z · star z` with `star a = a`.
* `TauCeti.NumberField.IsCMField.isSelfAdjoint_iff_exists_eq_algebraMap_mul_mul_star`: the
  characterisation of self-adjoint finite ideles.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean`, declarations
`New.Cohomology.exists_eq_principalIdele_mul_adeleNorm`,
`New.Cohomology.exists_eq_principalIdele_mul_mul_star_of_star_eq` and
`New.Cohomology.star_eq_of_star_principalIdele_mul_norm`. The proof there uses the Artin map of
`L / L⁺`; the proof here uses the idele Hilbert character.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
  TauCeti.GlobalNumberFields TauCeti.NumberField.QuadraticForm
open scoped NumberField.AdeleRing

namespace TauCeti.NumberField.IsCMField

section TypeZero

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

local notation "K" => maximalRealSubfield L

/-- **Finite ideles of `L⁺` are principal times norms.** Let `L` be a CM field. Every finite idele
`b` of `L⁺` is `a · N_{L/L⁺}(y)` for some `a ∈ L⁺ˣ` and some finite idele `y` of `L`. It is stated
for `L : Type`, where the norm index theorem is available. -/
theorem exists_eq_algebraMap_mul_finiteAdeleNorm (b : (𝔸ᶠ[K])ˣ) :
    ∃ (a : Kˣ) (y : (𝔸ᶠ[L])ˣ), (b : 𝔸ᶠ[K]) = algebraMap K 𝔸ᶠ[K] a * finiteAdeleNorm K L y := by
  obtain ⟨β, hβsq, hβneg⟩ : ∃ β : Kˣ, IsSquare (algebraMap K L β) ∧
      ∀ v : {v : InfinitePlace K // v.IsReal}, embedding_of_isReal v.property (β : K) < 0 :=
    exists_isSquare_algebraMap_and_neg
  -- `-1` at one real place `w` changes `φ_β` by `-1` and leaves the finite part unchanged.
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let u : IdeleGroup (𝓞 K) K := IdeleGroup.ofCompletion (𝓞 K) K w
    (Units.map (algebraMap K w.Completion).toMonoidHom (-1))
  have hu : ideleHilbertCharacter β u = -1 :=
    (ideleHilbertCharacter_ofCompletion β w _).trans
      (hilbertSymbol_completion_neg_one_left_eq_neg_one ⟨w, IsTotallyReal.isReal w⟩ (hβneg _))
  obtain ⟨x, hxker, hxfin⟩ : ∃ x ∈ (ideleHilbertCharacter β).ker,
      IdeleGroup.toFiniteIdele (𝓞 K) K x = b := by
    rcases Int.units_eq_one_or (ideleHilbertCharacter β (IdeleGroup.ofFiniteIdele (𝓞 K) K b))
      with h | h
    · exact ⟨_, h, IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ b⟩
    · exact ⟨IdeleGroup.ofFiniteIdele (𝓞 K) K b * u, by simp [h, hu], by simp [u]⟩
  rw [← sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter hβsq
    (dvd_of_eq (ClassFieldTheory.index_range_ideleClassNormMap_eq_two K L))
    (.inr ⟨⟨w, IsTotallyReal.isReal w⟩, hβneg _⟩)] at hxker
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Subgroup.mem_sup.mp hxker
  refine ⟨a, IdeleGroup.toFiniteIdele (𝓞 L) L y, ?_⟩
  -- The finite part of `a · N(y)` is `a · N(y_f)`.
  rw [← hxfin, ← hxy]
  simp

/-- `exists_eq_algebraMap_mul_mul_star_of_isSelfAdjoint` without `star a = a`, for a CM field in
`Type`. -/
private theorem exists_eq_algebraMap_mul_mul_star_zero {t : (𝔸ᶠ[L])ˣ}
    (ht : IsSelfAdjoint (t : 𝔸ᶠ[L])) :
    ∃ (a : Lˣ) (z : (𝔸ᶠ[L])ˣ), (t : 𝔸ᶠ[L]) = algebraMap L 𝔸ᶠ[L] a * z * star (z : 𝔸ᶠ[L]) := by
  obtain ⟨b, hb⟩ := exists_finiteAdeleExtension_eq_of_isSelfAdjoint ht
  obtain ⟨a, y, hay⟩ := exists_eq_algebraMap_mul_finiteAdeleNorm b
  refine ⟨Units.map (algebraMap K L).toMonoidHom a, y, ?_⟩
  rw [← hb, hay, map_mul, finiteAdeleExtension_finiteAdeleNorm_eq_mul_star, mul_assoc,
    Units.coe_map, finiteAdeleExtension_algebraMap]
  -- The two sides differ by the coercion of `algebraMap K L` to a monoid hom.
  simp

end TypeZero

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- If `a · z · star z` is self-adjoint for a finite idele `z`, then `star a = a`. -/
private theorem star_eq_of_isSelfAdjoint {a : L} {z : (𝔸ᶠ[L])ˣ}
    (h : IsSelfAdjoint (algebraMap L 𝔸ᶠ[L] a * z * star (z : 𝔸ᶠ[L]))) : star a = a := by
  -- `z · star z` is a self-adjoint unit, so it cancels.
  rw [mul_assoc, mul_comm, ← smul_eq_mul, IsSelfAdjoint.smul_iff (.mul_star_self _)
    (z.isUnit.mul z.isUnit.star), isSelfAdjoint_algebraMap_iff (algebraMap L 𝔸ᶠ[L]).injective] at h
  exact h

/-- **Self-adjoint finite ideles of a CM field.** Let `L` be a CM field and `t` a finite idele of
`L` with `star t = t`, where `star` is complex conjugation. Then `t = a · z · star z` for some
`a ∈ Lˣ` with `star a = a` and some finite idele `z` of `L`. -/
theorem exists_eq_algebraMap_mul_mul_star_of_isSelfAdjoint {t : (𝔸ᶠ[L])ˣ}
    (ht : IsSelfAdjoint (t : 𝔸ᶠ[L])) :
    ∃ (a : Lˣ) (z : (𝔸ᶠ[L])ˣ), star (a : L) = a ∧
      (t : 𝔸ᶠ[L]) = algebraMap L 𝔸ᶠ[L] a * z * star (z : 𝔸ᶠ[L]) := by
  obtain ⟨a, z, hz⟩ : ∃ (a : Lˣ) (z : (𝔸ᶠ[L])ˣ),
      (t : 𝔸ᶠ[L]) = algebraMap L 𝔸ᶠ[L] a * z * star (z : 𝔸ᶠ[L]) := by
    -- Transport the statement from a copy of `L` in `Type`.
    refine induction_on_type L fun L' _ _ _ e ↦ ?_
    let t' : (𝔸ᶠ[L'])ˣ := Units.map (finiteAdeleEquiv L' L e).symm.toMonoidHom t
    have ht'v : (t' : 𝔸ᶠ[L']) = (finiteAdeleEquiv L' L e).symm t := Units.coe_map _ _
    have ht' : IsSelfAdjoint (t' : 𝔸ᶠ[L']) := (finiteAdeleEquiv L' L e).injective (by
      rw [e.finiteAdeleEquiv_star, ht'v, RingEquiv.apply_symm_apply, ht.star_eq])
    obtain ⟨a, z, hz⟩ := exists_eq_algebraMap_mul_mul_star_zero ht'
    refine ⟨Units.map e.toMonoidHom a, Units.map (finiteAdeleEquiv L' L e).toMonoidHom z, ?_⟩
    have h := congrArg (finiteAdeleEquiv L' L e) hz
    rw [map_mul, map_mul, e.finiteAdeleEquiv_star, finiteAdeleEquiv_algebraMap, ht'v,
      RingEquiv.apply_symm_apply] at h
    -- The goal is `h`, up to the coercions of `e` and its transport to monoid homs.
    simpa using h
  exact ⟨a, z, star_eq_of_isSelfAdjoint (hz ▸ ht), hz⟩

/-- **Characterisation of self-adjoint finite ideles of a CM field.** A finite idele `t` of a CM
field `L` is self-adjoint exactly when `t = a · z · star z` for some `a ∈ Lˣ` with `star a = a` and
some finite idele `z` of `L`. -/
theorem isSelfAdjoint_iff_exists_eq_algebraMap_mul_mul_star {t : (𝔸ᶠ[L])ˣ} :
    IsSelfAdjoint (t : 𝔸ᶠ[L]) ↔ ∃ (a : Lˣ) (z : (𝔸ᶠ[L])ˣ), star (a : L) = a ∧
      (t : 𝔸ᶠ[L]) = algebraMap L 𝔸ᶠ[L] a * z * star (z : 𝔸ᶠ[L]) := by
  refine ⟨exists_eq_algebraMap_mul_mul_star_of_isSelfAdjoint, ?_⟩
  rintro ⟨a, z, ha, ht⟩
  rw [ht, mul_assoc]
  exact (IsSelfAdjoint.algebraMap _ ha).mul (.mul_star_self _)

end TauCeti.NumberField.IsCMField
