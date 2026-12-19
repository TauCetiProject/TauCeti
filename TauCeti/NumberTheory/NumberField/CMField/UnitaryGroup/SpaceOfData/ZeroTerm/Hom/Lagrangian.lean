/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Zero terms along Lagrangians

Let `V` be a framed hermitian space of signs `s` on `n` over a CM field `E` and `T` a framed
hermitian space of signs `s′` on `n′`. A complete splitting `P` of the Gram matrix of `V`
(`Matrix.CompleteSplitting`) is a splitting of `V` over the standard space of rank zero, so the
matrix slices `f ↦ f[X]` of `Hom(V, T)` (`TauCeti.IsotropicSplitting.homSlice`) take values in the
data of the rank-zero space `Hom(0, T)`, which a form `θ₀` there turns into numbers: the value
`θ₀(f[X])` of `f` at `X` in the Schrödinger model of `P`. The **zero term along a Lagrangian** `L`
of `V` is the value at `X = 0` for the complete splitting chosen for `L`
(`Matrix.IsLagrangian.chosenSplitting`). For a lattice-invariant `θ` and right-invariant
probability measures it depends on `L` only: for every complete splitting whose Lagrangian is `L`
it is the value at `0` of that splitting.

The forms `θ`, `θ₀` and the measures are parameters, as in `TauCeti.IsotropicSplitting.zeroTerm`.

## Main definitions

* `Matrix.CompleteSplitting.mixedValue`: the value `f ↦ θ₀(f[X])` in the model of a complete
  splitting.
* `Matrix.IsLagrangian.zeroTerm`: the zero term along a Lagrangian.

## Main results

* `Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`: the zero term along `L` is the value at `0`
  of every complete splitting whose Lagrangian is `L`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.homSlice_zero`, `New.SiegelWeil.mixedValue`, `New.SiegelWeil.Lagrangian.zeroTerm`
and `New.SiegelWeil.zeroTerm_lagrangian_eq_theta`. There the theta functionals and measures are
the canonical ones and a single form `θ` is used on every space; here the forms on `Hom(V, T)` and
on `Hom(0, T)` and the measures are parameters, the form on `Hom(0, T)` being the one of the
zero term, and the adelic matrix `X` is given by its archimedean and finite components.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] [Fintype q] [DecidableEq q] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}
  {V : FramedHermitianSpace E s} (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)

namespace Matrix.CompleteSplitting

variable (P : CompleteSplitting V.gram p)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ)

/-- The **value at `X` in the Schrödinger model** of a complete splitting `P` of `V`: the form
`f ↦ θ₀(f[X])` on `𝒮(Hom(V, T))`, where `f[X]` is the matrix slice of `f` at the adelic `n′ × p`
matrix `X`, a datum of the rank-zero space `Hom(0, T)`. -/
def mixedValue (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  θ₀ ∘L (P.copy rfl gram_standard).homSlice T W μ θ θ₀ X

/-- The value at `X` is `θ₀` of the matrix slice at `X`. -/
theorem mixedValue_def (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    P.mixedValue T W μ θ θ₀ X =
      θ₀ ∘L (P.copy rfl gram_standard).homSlice T W μ θ θ₀ X :=
  (rfl)

/-- The value at `0` is `θ₀` of the zero term of the induced splitting of `Hom(V, T)`. -/
theorem mixedValue_zero :
    P.mixedValue T W μ θ θ₀ 0 =
      θ₀ ∘L ((P.copy rfl gram_standard).homSource T).zeroTerm W μ θ θ₀ := by
  rw [mixedValue_def, IsotropicSplitting.homSlice_zero]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

variable {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L)
  (μ : Measure (((n' × Fin (Module.finrank E L) → InfiniteAdeleRing E) ×
    (n' × Fin (Module.finrank E L) → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × Fin (Module.finrank E L))).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
  (θ₀ : W.spaceOfData (pairSigns s' (1 : Empty → ℤˣ)) →L[ℂ] ℂ)

/-- The **zero term along a Lagrangian** `L` of `V`: the value at `0` in the Schrödinger model of
the complete splitting chosen for `L`, a form on `𝒮(Hom(V, T))`. For a lattice-invariant `θ` and
right-invariant probability measures, it is the value at `0` of every complete splitting whose
Lagrangian is `L` (`Matrix.IsLagrangian.zeroTerm_eq_mixedValue_zero`). -/
def zeroTerm : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ :=
  (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W μ θ θ₀ 0

/-- The zero term along `L` is the value at `0` of the chosen splitting. -/
theorem zeroTerm_def :
    hL.zeroTerm T W μ θ θ₀ =
      (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).mixedValue T W μ θ θ₀ 0 :=
  (rfl)

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant] {θ θ₀}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((standard E Empty).hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional ((standard E Empty).hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The zero term along a Lagrangian does not depend on the splitting**: for every complete
splitting `P` of `V` whose Lagrangian is `L`, the zero term along `L` is the value at `0` in the
model of `P`. Here `E` contains primitive fourth and seventh roots of unity, `θ` is invariant under
the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(0, T)` for a
right-invariant probability measure, and the zero terms are taken against right-invariant
probability measures. -/
theorem zeroTerm_eq_mixedValue_zero (P : CompleteSplitting V.gram q) (hP : P.lagrangian = L)
    (μ' : Measure (((n' × q → InfiniteAdeleRing E) × (n' × q → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E (n' × q)).rationalVectors.range))
    [IsProbabilityMeasure μ'] [μ'.IsAddRightInvariant] :
    hL.zeroTerm T W μ θ θ₀ = P.mixedValue T W μ' θ θ₀ 0 := by
  -- The frame `k` of `P` spans `L`, which is the orthogonal of the chosen frame.
  have hk : (hL.chosenSplitting V.isHermitian_gram V.isUnit_gram).lCoord * P.k = 0 := by
    rw [mul_eq_zero_iff_range_mulVecLin_le_ker, IsotropicSplitting.lCoord_def,
      ← orthogonalBilin_range_mulVecLin, ← P.lagrangian_def, ← CompleteSplitting.lagrangian_def,
      hP, lagrangian_chosenSplitting]
    exact (isLagrangian_def.1 hL).ge
  rw [zeroTerm_def, CompleteSplitting.mixedValue_zero, CompleteSplitting.mixedValue_zero,
    ((P.copy rfl gram_standard).homSource T).zeroTerm_eq_of_ι_eq W μ' μ hθ h₄ h₇ hθ₀
      (Subsingleton.elim _ _)]
  -- The induced frames are `J_T⁻¹ ⊗ lCoordᵀ` and `1 ⊗ kᵀ`, orthogonal by `hk`.
  rw [← IsotropicSplitting.lCoord_def, IsotropicSplitting.homSource_lCoord,
    IsotropicSplitting.homSource_k, IsotropicSplitting.copy_k, IsotropicSplitting.copy_lCoord,
    ← mul_kronecker_mul, ← transpose_mul, hk, transpose_zero, kronecker_zero]

end Matrix.IsLagrangian
