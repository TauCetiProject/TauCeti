/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FrameAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Restriction

/-!
# The split Weil representation and the normalised torus of a complete splitting

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, containing a primitive fourth and a
primitive seventh root of unity, and `s`, `s′` sign vectors on `n`, `n′`, the signs of hermitian
spaces `S` and `T`. Write `υ₁` for the restriction of the splitting character `υ` of `W` to the
norm-one ideles (`TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicRestriction`). The
**split Weil representation** of `G(S) × G(T)` on the data of `Hom(S, T)` is
`ω = ω_{a,1}` with `a = υ₁ ^ ⌊n / 2⌋` (`TauCeti.WeilData.pairWeilRep`), the twist under which
`G(T)` acts on the values in the Schrödinger model of a complete splitting by substitution.

For a complete splitting `P` of a framed hermitian space `V` of signs `s` into `p` hyperbolic
planes, the **normalised torus** of `P` is

`A_x = 2 ^ (−f · m · Σ_i x_i) · ω(a_x, 1)`, for `x ∈ ℕ ^ p`,

where `f` is the number of infinite places of `E`, `m` the rank of `T`, and
`a_x = P.dyadicLevi x` the Levi element of the dyadic diagonal `δ_x`
(`Matrix.CompleteSplitting.dyadicLevi`).

## Main definitions

* `TauCeti.WeilData.splitWeilRep`: the split Weil representation `ω = ω_{υ₁ ^ ⌊n / 2⌋, 1}`.
* `Matrix.CompleteSplitting.normalizedTorus`: the normalised torus `A_x` of a complete splitting.

## Main results

* `TauCeti.WeilData.splitWeilRep_apply`: `ω(g, h)` is `υ₁(det h) ^ ⌊n / 2⌋` times the Weil
  operator of `x ↦ h x g⁻¹`.
* `TauCeti.WeilData.innerSL_splitWeilRep`: `ω` preserves the inner product.
* `Matrix.CompleteSplitting.normalizedTorus_apply`: `A_x f = 2 ^ (−f · m · Σ_i x_i) • ω(a_x, 1) f`.
* `Matrix.CompleteSplitting.normalizedTorus_zero`, `Matrix.CompleteSplitting.normalizedTorus_add`:
  `A_0 = 1` and `A_{x + y} = A_x A_y`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.splitWeil`, `New.SiegelWeil.normalisedTorus` and
`New.SiegelWeil.normalisedTorus_zero`. There `New.SiegelWeil.splitWeil` is a homomorphism into
continuous linear operators; here it is a jointly continuous representation
(`TauCeti.ContinuousRep`). The multiplicativity `normalizedTorus_add` is new here.
-/

public section
noncomputable section

open NumberField
open TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **split Weil representation** `ω = ω_{a,1}` of `G(s) × G(s′)` on the data of the signs
`(i, j) ↦ s′_i s_j` on `n′ × n`, with `a = υ₁ ^ ⌊n / 2⌋` for the restriction `υ₁` of the splitting
character of `W` to the norm-one ideles: `ω(g, h) = υ₁(det h) ^ ⌊n / 2⌋ · ω(x ↦ h x g⁻¹)`. -/
def splitWeilRep : ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E s') ℂ
    (W.spaceOfData (pairSigns s' s)) :=
  W.pairWeilRep s s' (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇

/-- The split Weil representation is `ω_{υ₁ ^ ⌊n / 2⌋, 1}`. -/
theorem splitWeilRep_def :
    W.splitWeilRep s s' h₄ h₇ =
      W.pairWeilRep s s' (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇ :=
  (rfl)

variable {s s'}

/-- `ω(g, h)` is `υ₁(det h) ^ ⌊n / 2⌋` times the Weil operator of `x ↦ h x g⁻¹`. -/
theorem splitWeilRep_apply (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    W.splitWeilRep s s' h₄ h₇ p f =
      (((normOneAutomorphicRestriction W.υ).val (adelicUnitaryGroup.det E s' p.2) ^
          (Fintype.card n / 2) : ℂˣ) : ℂ) •
        W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p) f := by
  simp [splitWeilRep_def, pairWeilRep_apply]

/-- **`ω` preserves the inner product**: `⟨ω(p) f, ω(p) f'⟩ = ⟨f, f'⟩`. -/
@[simp]
theorem innerSL_splitWeilRep (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f f' : W.spaceOfData (pairSigns s' s)) :
    innerSL (W.splitWeilRep s s' h₄ h₇ p f) (W.splitWeilRep s s' h₄ h₇ p f') = innerSL f f' :=
  W.innerSL_pairWeilRep _ _ h₄ h₇ p f f'

end TauCeti.WeilData

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p) {Φ : CMType E}
  (W : WeilData Φ) (s' : n' → ℤˣ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **normalised torus** `A_x = 2 ^ (−f · m · Σ_i x_i) · ω(a_x, 1)` of a complete splitting
`P` of `V`, for `x ∈ ℕ ^ p`: here `ω` is the split Weil representation of `G(V) × G(s′)`, `f` the
number of infinite places of `E`, `m` the size of `n′` and `a_x = P.dyadicLevi x` the Levi element
of the dyadic diagonal `δ_x`. -/
def normalizedTorus (x : p → ℕ) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s) :=
  ((2 : ℂ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i))⁻¹ •
    (W.splitWeilRep s s' h₄ h₇).toContRepresentation (P.dyadicLevi fun i ↦ (x i : ℤ), 1)

/-- The normalised torus is `2 ^ (−f · m · Σ_i x_i) · ω(a_x, 1)`. -/
theorem normalizedTorus_def (x : p → ℕ) :
    P.normalizedTorus W s' h₄ h₇ x =
      ((2 : ℂ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i))⁻¹ •
        (W.splitWeilRep s s' h₄ h₇).toContRepresentation (P.dyadicLevi fun i ↦ (x i : ℤ), 1) :=
  (rfl)

/-- `A_x f = 2 ^ (−f · m · Σ_i x_i) • ω(a_x, 1) f`. -/
theorem normalizedTorus_apply (x : p → ℕ) (f : W.spaceOfData (pairSigns s' s)) :
    P.normalizedTorus W s' h₄ h₇ x f =
      ((2 : ℂ) ^ (Fintype.card (InfinitePlace E) * Fintype.card n' * ∑ i, x i))⁻¹ •
        W.splitWeilRep s s' h₄ h₇ (P.dyadicLevi fun i ↦ (x i : ℤ), 1) f := by
  simp [normalizedTorus_def]

/-- The normalised torus at `x = 0` is the identity. -/
@[simp]
theorem normalizedTorus_zero : P.normalizedTorus W s' h₄ h₇ 0 = 1 := by
  ext f
  simp [normalizedTorus_apply, ← Pi.zero_def, Prod.mk_one_one]

/-- The normalised torus is multiplicative: `A_{x + y} = A_x A_y`. -/
theorem normalizedTorus_add (x y : p → ℕ) :
    P.normalizedTorus W s' h₄ h₇ (x + y) =
      P.normalizedTorus W s' h₄ h₇ x * P.normalizedTorus W s' h₄ h₇ y := by
  have hcast : (fun i ↦ ((x + y) i : ℤ)) = (fun i ↦ (x i : ℤ)) + fun i ↦ (y i : ℤ) := by
    ext i
    simp
  have hg : ((P.dyadicLevi fun i ↦ ((x + y) i : ℤ)), (1 : adelicUnitaryGroup E s')) =
      (P.dyadicLevi fun i ↦ (x i : ℤ), 1) * (P.dyadicLevi fun i ↦ (y i : ℤ), 1) := by
    rw [hcast, dyadicLevi_add, Prod.mk_mul_mk, one_mul]
  rw [normalizedTorus_def, normalizedTorus_def, normalizedTorus_def, hg, map_mul,
    smul_mul_smul_comm, ← mul_inv, ← pow_add, ← mul_add, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply]

end Matrix.CompleteSplitting
