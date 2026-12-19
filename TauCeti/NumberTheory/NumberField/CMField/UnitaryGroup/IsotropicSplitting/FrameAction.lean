/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction

/-!
# The action on the frame and the parabolic elements of a complete splitting

Let `E` be a CM field, `V` a hermitian space with an adelic frame of signs `s`
(`TauCeti.FramedHermitianSpace`) and `D` a rational isotropic splitting of `V` over `V₀` along
`p`, with adelic frame `k`. An element `g ∈ G(s)` **acts on the frame of `D` by**
`a = (a_∞, a_f) ∈ GL_p(𝔸)` if `g k = k a` in adelic coordinates, that is
`g (x⁻¹ k v) = x⁻¹ k (a v)` for every adelic vector `v ∈ 𝔸^p`
(`TauCeti.IsotropicSplitting.ActsOnFrame`). The adelic Levi element `m(a, g₀)` acts on the frame
by `a`, and the adelic unipotent elements act on it trivially.

A complete splitting `P` of `V` (`Matrix.CompleteSplitting`) is a splitting of `V` over the
standard space of rank zero (`Matrix.CompleteSplitting.toFramed`), whose unitary group is
trivial; for it we write
* `P.leviElement a = m(a, 1)` for the **Levi element** of `a ∈ GL_p(𝔸)`;
* `P.radicalElement hj ν = n(0, ν)` for the **radical element** of `ν ∈ M_p(𝔸)`: it fixes `k`
  and sends `l` to `l - k ½ j⁻¹ (ν + ν*)`;
* `P.dyadicLevi x = a_x = P.leviElement δ_x` for `x ∈ ℤ^p`, where
  `δ_x = TauCeti.dyadicDiagonal E x` is diagonal with entries `2 ^ x_i` at every infinite place
  and `1` at every finite place.

## Main definitions

* `TauCeti.IsotropicSplitting.ActsOnFrame`: `g` acts on the adelic frame `k` by `a`.
* `Matrix.CompleteSplitting.toFramed`: a complete splitting as a splitting over the standard space
  of rank zero.
* `Matrix.CompleteSplitting.leviElement`, `Matrix.CompleteSplitting.radicalElement`: the Levi
  homomorphism and the radical elements of a complete splitting.
* `TauCeti.dyadicDiagonal`, `Matrix.CompleteSplitting.dyadicLevi`: `δ_x` and `a_x`.

## Main results

* `TauCeti.IsotropicSplitting.actsOnFrame_adelicLevi`,
  `TauCeti.IsotropicSplitting.actsOnFrame_adelicUnipotent`: `m(a, g₀)` acts on the frame by `a`,
  `n(c, b)` by `1`.
* `Matrix.CompleteSplitting.radicalElement_smul_lVec`: `n(ν)` sends `x⁻¹ l w` to
  `x⁻¹ (l w - k ½ j⁻¹ (ν + ν*) w)`.
* `Matrix.CompleteSplitting.dyadicLevi_add`: `a_{x + y} = a_x a_y`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC): the
predicate `New.Space.Splitting.ActsOnFrame` used in
`grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean`, the elements `P.levi (a, 1)` and
`P.levi (dyadicDiag x, 1)` of `New.SiegelWeil.normalisedTorus` in
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, and `New.Core.dyadicDiag` in
`grh/src/Lib/Adelic/Reduction/MinkowskiTheorems.lean`. There the adele ring is a single ring and
the frame action is stated on matrices; here `GL_p(𝔸)` is written by its archimedean and finite
components and the action is stated on adelic vectors, as in
`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi`.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] {p : Type*} [Fintype p] [DecidableEq p]

variable (E) in
/-- The **dyadic diagonal** `δ_x ∈ GL_p(𝔸)` of `x ∈ ℤ^p`: diagonal with entries `2 ^ x_i` at every
infinite place and `1` at every finite place, by its archimedean and finite components. -/
def dyadicDiagonal (x : p → ℤ) : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] :=
  (GeneralLinearGroup.diagonal fun i ↦ unitOfInvertible (2 : InfiniteAdeleRing E) ^ x i, 1)

/-- The definition of the dyadic diagonal `δ_x`. -/
theorem dyadicDiagonal_def (x : p → ℤ) :
    dyadicDiagonal E x =
      (GeneralLinearGroup.diagonal fun i ↦ unitOfInvertible (2 : InfiniteAdeleRing E) ^ x i, 1) :=
  (rfl)

/-- `δ_0 = 1`. -/
@[simp]
theorem dyadicDiagonal_zero : dyadicDiagonal E (0 : p → ℤ) = 1 := by
  simp [dyadicDiagonal_def, ← Pi.one_def, Prod.mk_one_one]

/-- `δ_{x + y} = δ_x δ_y`. -/
theorem dyadicDiagonal_add (x y : p → ℤ) :
    dyadicDiagonal E (x + y) = dyadicDiagonal E x * dyadicDiagonal E y := by
  simp only [dyadicDiagonal_def, Prod.mk_mul_mk, mul_one, ← map_mul, Pi.add_apply, _root_.zpow_add,
    Pi.mul_def]

namespace IsotropicSplitting

variable [IsCMField E] {n n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- An element `g ∈ G(s)` **acts on the frame** of the splitting `D` by `a ∈ GL_p(𝔸)` if
`g k = k a` in adelic coordinates: `g (x⁻¹ k v) = x⁻¹ k (a v)` for every adelic vector `v`.
This is the hypothesis `hk` of
`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi` and
`TauCeti.IsotropicSplitting.mul_k_of_smul_kVec`. -/
def ActsOnFrame (g : adelicUnitaryGroup E s) (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    Prop :=
  ∀ v, g • D.kVec v = D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
    (a.2 : Matrix p p 𝔸ᶠ[E])) v)

/-- The definition of the action on the frame. -/
theorem actsOnFrame_iff {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} :
    D.ActsOnFrame g a ↔ ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v) :=
  Iff.rfl

/-- If `g` acts on the frame by `a` and `h` by `b`, then `g h` acts on it by `a b`. -/
theorem ActsOnFrame.mul {g h : adelicUnitaryGroup E s}
    {a b : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.ActsOnFrame g a)
    (hh : D.ActsOnFrame h b) : D.ActsOnFrame (g * h) (a * b) := by
  intro v
  rw [mul_smul, hh, hg]
  simp [Prod.adelicMulVec_apply, mulVec_mulVec]

/-- The adelic Levi element `m(a, g₀)` acts on the frame by `a`. -/
theorem actsOnFrame_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    D.ActsOnFrame (D.adelicLevi x) x.1 :=
  D.adelicLevi_smul_kVec x

/-- The adelic unipotent element `n(c, b)` acts on the frame by `1`: it fixes `k`. -/
theorem actsOnFrame_adelicUnipotent {j : Eˣ} (hj : star (j : E) = -j)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.ActsOnFrame (D.adelicUnipotent hj c b) 1 := fun v ↦
  (D.adelicUnipotent_smul_kVec hj c b v).trans (by simp [Prod.adelicMulVec_apply])

end IsotropicSplitting

end TauCeti

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n p : Type*} [Fintype n]
  [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {V : FramedHermitianSpace E s}
  (P : CompleteSplitting V.gram p)

/-- A complete splitting `P` of `V`, read as a splitting of `V` over the standard space of rank
zero. -/
def toFramed : IsotropicSplitting V.gram (standard E Empty).gram p :=
  P.copy rfl gram_standard

/-- The definition of `P` read over the standard space of rank zero. -/
theorem toFramed_def : P.toFramed = P.copy rfl gram_standard :=
  (rfl)

/-- The **Levi homomorphism** `a ↦ m(a, 1)` of a complete splitting `P` of `V`, for
`a ∈ GL_p(𝔸)`: the adelic Levi element of `P`, read over the standard space of rank zero, with
trivial core part. `m(a, 1)` acts on the frame `k` by `a` and on the frame `l` by `(a⁻¹)*`. -/
def leviElement : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] →* adelicUnitaryGroup E s :=
  P.toFramed.adelicLevi.comp (MonoidHom.inl _ _)

/-- The definition of the Levi element `m(a, 1)`. -/
theorem leviElement_def : P.leviElement = P.toFramed.adelicLevi.comp (MonoidHom.inl _ _) :=
  (rfl)

/-- The Levi element `m(a, 1)` is the adelic Levi element of `(a, 1)`. -/
theorem leviElement_apply (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    P.leviElement a = P.toFramed.adelicLevi (a, 1) := by
  rw [leviElement_def, MonoidHom.comp_apply, MonoidHom.inl_apply]

/-- The Levi element `m(a, 1)` acts on the frame of `P` by `a`. -/
theorem actsOnFrame_leviElement (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    P.toFramed.ActsOnFrame (P.leviElement a) a :=
  P.leviElement_apply a ▸ P.toFramed.actsOnFrame_adelicLevi (a, 1)

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The **radical element** `n(ν) = n(0, ν)` of a complete splitting `P` of `V`, for an adelic
matrix `ν ∈ M_p(𝔸)`: the adelic unipotent element of `P`, read over the standard space of rank
zero. It fixes the frame `k` and sends `l` to `l - k ½ j⁻¹ (ν + ν*)`. -/
def radicalElement (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup E s :=
  P.toFramed.adelicUnipotent hj 0 ν

/-- The definition of the radical element `n(ν) = n(0, ν)`. -/
theorem radicalElement_def (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    P.radicalElement hj ν = P.toFramed.adelicUnipotent hj 0 ν :=
  (rfl)

/-- The radical element `n(ν)` acts on the frame of `P` by `1`: it fixes `k`. -/
theorem actsOnFrame_radicalElement (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    P.toFramed.ActsOnFrame (P.radicalElement hj ν) 1 :=
  P.toFramed.actsOnFrame_adelicUnipotent hj 0 ν

/-- The radical element `n(ν)` moves the vector `x⁻¹ l w` of the frame `l` to
`x⁻¹ (l w - k ½ j⁻¹ (ν + ν*) w)`, with `j` and `½` read in the infinite and in the finite
adeles. -/
theorem radicalElement_smul_lVec (ν : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (w : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    P.radicalElement hj ν • P.toFramed.lVec w =
      P.toFramed.lVec w - P.toFramed.kVec (Prod.adelicMulVec
        (⅟(2 : InfiniteAdeleRing E) • algebraMap E (InfiniteAdeleRing E) (j⁻¹ : Eˣ) • (ν.1 + ν.1ᴴ),
          ⅟(2 : 𝔸ᶠ[E]) • algebraMap E 𝔸ᶠ[E] (j⁻¹ : Eˣ) • (ν.2 + ν.2ᴴ)) w) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, radicalElement_def]
  simp only [IsotropicSplitting.kVec_apply, IsotropicSplitting.lVec_apply,
    Prod.adelicMulVec_apply]
  have h₁ := P.toFramed.infiniteSplitting.unipotent_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) 0 ν.1
  have h₂ := P.toFramed.finiteSplitting.unipotent_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) 0 ν.2
  simp only [Units.coe_map_inv, MonoidHom.coe_ofClass, Matrix.mul_zero, sub_zero,
    conjTranspose_zero, Matrix.zero_mul, add_zero] at h₁ h₂
  refine Prod.ext ?_ ?_ <;>
    simp only [IsotropicSplitting.adelicUnipotent_fst, IsotropicSplitting.adelicUnipotent_snd,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub, mulVec_mulVec, h₁, h₂,
      Matrix.sub_mulVec]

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

/-- The element `a_x` acts on the frame of `P` by `δ_x`. -/
theorem actsOnFrame_dyadicLevi (x : p → ℤ) :
    P.toFramed.ActsOnFrame (P.dyadicLevi x) (dyadicDiagonal E x) :=
  P.actsOnFrame_leviElement _

end Matrix.CompleteSplitting
