/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal

/-!
# The Levi and radical elements of a complete splitting

Let `E` be a CM field and `V` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`). A complete splitting `P` of `V` (`Matrix.CompleteSplitting`),
read through `P.copy rfl gram_standard`, is a rational isotropic splitting of `V` over the standard
space of rank zero, whose unitary group is trivial, with adelic frames `k` and `l`; for it we
write
* `P.leviElement a = m(a, 1)` for the **Levi element** of `a ∈ GL_p(𝔸)`;
* `P.radicalElement hj ν = n(0, ν)` for the **radical element** of `ν ∈ M_p(𝔸)`: it fixes `k`
  and sends `l` to `l - k ½ j⁻¹ (ν + ν*)`;
* `P.dyadicLevi x = a_x = P.leviElement δ_x` for `x ∈ ℤ^p`, where `δ_x = TauCeti.dyadicDiagonal E x`
  is diagonal with entries `2 ^ x_i` at every infinite place and `1` at every finite place; this
  is the element `a_x` of `TauCeti.IsotropicSplitting.exists_isCompact_parabolic_normal_form`.

## Main definitions

* `Matrix.CompleteSplitting.leviElement`, `Matrix.CompleteSplitting.radicalElement`: the Levi
  homomorphism and the radical elements of a complete splitting.
* `Matrix.CompleteSplitting.dyadicLevi`: `a_x`.

## Main results

* `Matrix.CompleteSplitting.leviElement_smul_kVec`,
  `Matrix.CompleteSplitting.leviElement_smul_lVec`: `m(a, 1)` acts by `a` on `k` and by `(a⁻¹)*`
  on `l`.
* `Matrix.CompleteSplitting.radicalElement_smul_kVec`,
  `Matrix.CompleteSplitting.radicalElement_smul_lVec`: the action of `n(ν)` on the two frames.
* `Matrix.CompleteSplitting.radicalElement_add`: `n(ν + ν') = n(ν) n(ν')`.
* `Matrix.CompleteSplitting.dyadicLevi_add`: `a_{x + y} = a_x a_y`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC): the
elements `P.levi (a, 1)` and `P.levi (dyadicDiag x, 1)` of `New.SiegelWeil.normalisedTorus` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`. There the adele ring is a single ring;
here `GL_p(𝔸)` is written by its archimedean and finite components and the actions are stated on
adelic vectors.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.FramedHermitianSpace

section General

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n p : Type*} [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {V : FramedHermitianSpace E s}
  (P : CompleteSplitting V.gram p)

/-- The **Levi homomorphism** `a ↦ m(a, 1)` of a complete splitting `P` of `V`, for
`a ∈ GL_p(𝔸)`: the adelic Levi element of `P`, read over the standard space of rank zero, with
trivial core part. `m(a, 1)` acts on the frame `k` by `a` and on the frame `l` by `(a⁻¹)*`. -/
def leviElement : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] →* adelicUnitaryGroup E s :=
  (P.copy rfl gram_standard).adelicLevi.comp (MonoidHom.inl _ _)

/-- The definition of the Levi element `m(a, 1)`. -/
theorem leviElement_def :
    P.leviElement = (P.copy rfl gram_standard).adelicLevi.comp (MonoidHom.inl _ _) :=
  (rfl)

/-- The Levi element `m(a, 1)` is the adelic Levi element of `(a, 1)`. -/
theorem leviElement_apply (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    P.leviElement a = (P.copy rfl gram_standard).adelicLevi (a, 1) := by
  rw [leviElement_def, MonoidHom.comp_apply, MonoidHom.inl_apply]

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The **radical element** `n(ν) = n(0, ν)` of a complete splitting `P` of `V`, for an adelic
matrix `ν ∈ M_p(𝔸)`: the adelic unipotent element of `P`, read over the standard space of rank
zero. It fixes the frame `k` and sends `l` to `l - k ½ j⁻¹ (ν + ν*)`. -/
def radicalElement (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup E s :=
  (P.copy rfl gram_standard).adelicUnipotent hj 0 ν

/-- The definition of the radical element `n(ν) = n(0, ν)`. -/
theorem radicalElement_def (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    P.radicalElement hj ν = (P.copy rfl gram_standard).adelicUnipotent hj 0 ν :=
  (rfl)

/-- `n(0) = 1`. -/
@[simp]
theorem radicalElement_zero : P.radicalElement hj 0 = 1 :=
  (P.copy rfl gram_standard).adelicUnipotent_zero_zero hj

/-- `n(ν + ν') = n(ν) n(ν')`. -/
theorem radicalElement_add (ν ν' : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    P.radicalElement hj (ν + ν') = P.radicalElement hj ν * P.radicalElement hj ν' := by
  rw [radicalElement_def, radicalElement_def, radicalElement_def,
    IsotropicSplitting.adelicUnipotent_mul_adelicUnipotent]
  simp [← Prod.mk_add_mk]

/-- The element `a_x = m(δ_x, 1)` of a complete splitting `P`, for `x ∈ ℤ^p`: the Levi element of
the dyadic diagonal `δ_x`, with entries `2 ^ x_i` at every infinite place and `1` at every finite
place. -/
def dyadicLevi (x : p → ℤ) : adelicUnitaryGroup E s :=
  P.leviElement (dyadicDiagonal E x)

/-- The definition of `a_x = m(δ_x, 1)`. -/
theorem dyadicLevi_def (x : p → ℤ) : P.dyadicLevi x = P.leviElement (dyadicDiagonal E x) :=
  (rfl)

/-- `a_0 = 1`. -/
@[simp]
theorem dyadicLevi_zero : P.dyadicLevi 0 = 1 := by
  rw [dyadicLevi_def, dyadicDiagonal_zero, map_one]

/-- `a_{x + y} = a_x a_y`. -/
theorem dyadicLevi_add (x y : p → ℤ) : P.dyadicLevi (x + y) = P.dyadicLevi x * P.dyadicLevi y := by
  rw [dyadicLevi_def, dyadicDiagonal_add, map_mul, dyadicLevi_def, dyadicLevi_def]

end General

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n p : Type*} [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {V : FramedHermitianSpace E s}
  (P : CompleteSplitting V.gram p) {j : Eˣ} (hj : star (j : E) = -j)

/-- The radical element `n(ν)` fixes the vectors `x⁻¹ k v` of the frame `k`. -/
@[simp]
theorem radicalElement_smul_kVec (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (v : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    P.radicalElement hj ν • (P.copy rfl gram_standard).kVec v =
      (P.copy rfl gram_standard).kVec v :=
  (P.copy rfl gram_standard).adelicUnipotent_smul_kVec hj 0 ν v

/-- The radical element `n(ν)` moves the vector `x⁻¹ l w` of the frame `l` to
`x⁻¹ (l w - k ½ j⁻¹ (ν + ν*) w)`, with `j` and `½` read in the infinite and in the finite
adeles. -/
@[simp]
theorem radicalElement_smul_lVec (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (w : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    P.radicalElement hj ν • (P.copy rfl gram_standard).lVec w =
      (P.copy rfl gram_standard).lVec w - (P.copy rfl gram_standard).kVec (Prod.adelicMulVec
        (⅟(2 : InfiniteAdeleRing E) • algebraMap E (InfiniteAdeleRing E) (j⁻¹ : Eˣ) • (ν.1 + ν.1ᴴ),
          ⅟(2 : 𝔸ᶠ[E]) • algebraMap E 𝔸ᶠ[E] (j⁻¹ : Eˣ) • (ν.2 + ν.2ᴴ)) w) := by
  simpa [radicalElement_def, Prod.mk_zero_zero] using
    (P.copy rfl gram_standard).adelicUnipotent_smul_lVec hj 0 ν w

/-- The Levi element `m(a, 1)` moves the vector `x⁻¹ k v` of the frame `k` to `x⁻¹ k (a v)`. -/
@[simp]
theorem leviElement_smul_kVec (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (v : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    P.leviElement a • (P.copy rfl gram_standard).kVec v =
      (P.copy rfl gram_standard).kVec (Prod.adelicMulVec
        ((a.1 : Matrix p p (InfiniteAdeleRing E)), (a.2 : Matrix p p 𝔸ᶠ[E])) v) := by
  rw [leviElement_apply, IsotropicSplitting.adelicLevi_smul_kVec]

/-- The Levi element `m(a, 1)` moves the vector `x⁻¹ l w` of the frame `l` to
`x⁻¹ l ((a⁻¹)* w)`. -/
@[simp]
theorem leviElement_smul_lVec (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
    (w : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    P.leviElement a • (P.copy rfl gram_standard).lVec w =
      (P.copy rfl gram_standard).lVec (Prod.adelicMulVec
        ((a.1 : Matrix p p (InfiniteAdeleRing E))⁻¹ᴴ, (a.2 : Matrix p p 𝔸ᶠ[E])⁻¹ᴴ) w) := by
  rw [leviElement_apply, IsotropicSplitting.adelicLevi_smul_lVec]

end Matrix.CompleteSplitting
