/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.Category

/-!
# Reversals of DG bimodules

Let `N` be a differential graded `(𝒜, ℬ)`-bimodule and `N'` a differential graded
`(ℬ', 𝒜')`-bimodule. A **reversal** from `N` to `N'` over maps `rA : A → A'` and `rB : B → B'`
(`TauCeti.DGBimoduleCat.IsReversal`) is a linear map `ρ : N → N'` of degree `0` which commutes with
the differentials and exchanges the two actions with the Koszul sign:

`ρ (a • n) = (-1) ^ (|a| |n|) • ρ n • rA a`,  `ρ (n • b) = (-1) ^ (|b| |n|) • rB b • ρ n`.

The example in view is the reversal of paths, from the chains of the Moore paths from `a` to `b` to
the chains of those from `b` to `a`, over the reversal of loops.

## Main definitions

* `TauCeti.DGBimoduleCat.IsReversal`: a linear map of DG bimodules exchanging the two actions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 7 and 9.
-/

public section

open MulOpposite

namespace TauCeti

universe uR uA uB uA' uB' uN uN'

variable {R : Type uR} [CommRing R]
  {A : Type uA} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
  {A' : Type uA'} [Ring A'] [Algebra R A'] {𝒜' : ℤ → Submodule R A'} [GradedAlgebra 𝒜']
  {dA' : A' →ₗ[R] A'}
  {B : Type uB} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ] {dB : B →ₗ[R] B}
  {B' : Type uB'} [Ring B'] [Algebra R B'] {ℬ' : ℤ → Submodule R B'} [GradedAlgebra ℬ']
  {dB' : B' →ₗ[R] B'}

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hA' : IsDGAlgebra 𝒜' dA'}
  {hB' : IsDGAlgebra ℬ' dB'}

/-- A linear map `ρ : N → N'` from a DG `(𝒜, ℬ)`-bimodule to a DG `(ℬ', 𝒜')`-bimodule **is a
reversal** over the maps `rA : A → A'` and `rB : B → B'`: it has degree `0`, it commutes with the
differentials, and it exchanges the left and right actions, with the Koszul sign. -/
structure DGBimoduleCat.IsReversal {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    {N' : DGBimoduleCat.{uR, uB', uA', uN'} hB' hA'} (rA : A → A') (rB : B → B')
    (ρ : N →ₗ[R] N') : Prop where
  /-- A reversal preserves degrees. -/
  map_mem : ∀ {q : ℤ} {n : N}, n ∈ N.grading q → ρ n ∈ N'.grading q
  /-- A reversal commutes with the differentials. -/
  map_differential : ∀ n, ρ (N.differential n) = N'.differential (ρ n)
  /-- A reversal turns the left action into the right action. -/
  map_smul_of_mem : ∀ {p q : ℤ} {a : A} {n : N}, a ∈ 𝒜 p → n ∈ N.grading q →
    ρ (a • n) = (p * q).negOnePow • (op (rA a) • ρ n)
  /-- A reversal turns the right action into the left action. -/
  map_op_smul_of_mem : ∀ {p q : ℤ} {b : B} {n : N}, b ∈ ℬ p → n ∈ N.grading q →
    ρ (op b • n) = (p * q).negOnePow • (rB b • ρ n)

end TauCeti
