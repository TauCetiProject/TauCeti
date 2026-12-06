/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Diagonal.ZPow
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.DiagonalFrame

/-!
# Hodge bases from diagonal-power period matrices

For a commutative ring `R` with `θ : R →+* ℂ_[p]` and a faithful `R`-algebra `K` (such as
`B_dR⁺ ⊆ B_dR`), a globally invariant diagonal-power period matrix
`H = W.map (algebraMap R K) * diag (t ^ k i)` determines both the Hodge–Tate jump multiset
`Finset.univ.val.map k` (`PadicComplex.hasHodgeTateJumps_of_mul_diagonal_zpow`) and the explicit
Hodge-basis automorphism `Matrix.mapMulDiagonalZPowEquiv W t k : (ι → K) ≃ₗ[K] (ι → K)`
intertwining the twisted Galois action with `φK (j g)` and mapping `R^ι` onto
`∏ i, t ^ (-k i) · R` (`PadicComplex.hodgeBasis_of_mul_diagonal_zpow`).

## Main results

* `PadicComplex.hasHodgeTateJumps_of_mul_diagonal_zpow`: a globally invariant diagonal-power period
  matrix `W.map (algebraMap R K) * diag (t ^ k i)` witnesses `HasHodgeTateJumps j ρ γ` with jump
  multiset `Finset.univ.val.map k`.
* `PadicComplex.hodgeBasis_of_mul_diagonal_zpow`: under the same hypotheses, the explicit
  automorphism `Matrix.mapMulDiagonalZPowEquiv W t k` intertwines the twisted coordinate action of
  every `g : Γ` with `φK (j g)` and maps `R^ι` onto `∏ i, t ^ (-k i) · R`, while `k` gives the
  Hodge–Tate jump multiset of `ρ` at `γ`.

## Provenance

Adapted and generalized from `New.Period.IsPotentiallyCrystalline.exists_hodge_basis` in
`src/Lib/PadicHodge/BlochKato.lean` of grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §6.3.
-/

public section

open Topology Filter Matrix

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {ι Γ A T R K : Type*} [Fintype ι] [DecidableEq ι]
  [Monoid Γ] [CommSemiring A] [AddCommMonoid T] [Module A T]
  [CommRing R] [CommRing K] [Algebra R K] [FaithfulSMul R K]

/-- A globally invariant diagonal-power period matrix `W.map (algebraMap R K) * diag (t ^ k i)`
determines the Hodge–Tate jump multiset `Finset.univ.val.map k` of `ρ` at `γ = θ ∘ α`. -/
theorem hasHodgeTateJumps_of_mul_diagonal_zpow
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation A Γ T} {γ : A →+* ℂ_[p]} (e : Module.Basis ι A T)
    (hγ : ∀ a : A, ∀ᶠ g in comap j (𝓝 1), j g • γ a = γ a)
    {θ : R →+* ℂ_[p]} {α : A →+* R} (hγα : θ.comp α = γ)
    {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
    {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
    {t : Kˣ} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv)
    (W : (Matrix ι ι R)ˣ) (k : ι → ℤ)
    (hinv : ∀ g : Γ,
      (((ρ g).toMatrix e e).map α).map (algebraMap R K) *
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK (j g)) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) :=
  hasHodgeTateJumps_of_cols hj hγ <|
    isHodgeTateFrame_of_mul_diagonal_zpow hγα hφ hθ ht hc
      (W.isUnit.map θ.mapMatrix) (Filter.Eventually.of_forall hinv)

/-- **Hodge basis from an invariant diagonal-power period matrix.** Given `W : (Matrix ι ι R)ˣ` and
`k : ι → ℤ` such that `W.map (algebraMap R K) * diag (t ^ k i)` is invariant under
`M ↦ (((ρ g).toMatrix e e).map α).map (algebraMap R K) * M.map (φK (j g))` for all `g : Γ`,
`k` gives the Hodge–Tate jump multiset of `ρ` at `γ = θ ∘ α`, and the explicit `K`-linear
automorphism `Matrix.mapMulDiagonalZPowEquiv W t k` intertwines the twisted coordinate action with
`φK (j g)` and maps `R^ι` onto `∏ i, t ^ (-k i) · R`. -/
theorem hodgeBasis_of_mul_diagonal_zpow
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation A Γ T} {γ : A →+* ℂ_[p]} (e : Module.Basis ι A T)
    (hγ : ∀ a : A, ∀ᶠ g in comap j (𝓝 1), j g • γ a = γ a)
    {θ : R →+* ℂ_[p]} {α : A →+* R} (hγα : θ.comp α = γ)
    {φR : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → R →+* R}
    {φK : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → K →+* K}
    {t : Kˣ} {c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Rˣ}
    (hφ : ∀ g x, φK g (algebraMap R K x) = algebraMap R K (φR g x))
    (hθ : ∀ g x, θ (φR g x) = g • θ x) (ht : ∀ g, φK g t = algebraMap R K (c g) * t)
    (hc : ∀ g, θ (c g) = twist 1 g.toRingEquiv)
    (W : (Matrix ι ι R)ˣ) (k : ι → ℤ)
    (hinv : ∀ g : Γ,
      (((ρ g).toMatrix e e).map α).map (algebraMap R K) *
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)).map (φK (j g)) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    HasHodgeTateJumps j ρ γ (Finset.univ.val.map k) ∧
      (∀ (g : Γ) (y : ι → K),
        Matrix.mapMulDiagonalZPowEquiv W t k
            ((((ρ g).toMatrix e e).map α).map (algebraMap R K) *ᵥ (φK (j g) ∘ y)) =
          φK (j g) ∘ Matrix.mapMulDiagonalZPowEquiv W t k y) ∧
      (∀ b : ι → K,
        (∃ x : ι → R, Matrix.mapMulDiagonalZPowEquiv W t k (algebraMap R K ∘ x) = b) ↔
          ∀ i : ι, ∃ r : R, b i = algebraMap R K r * ((t ^ (-k i) : Kˣ) : K)) :=
  ⟨hasHodgeTateJumps_of_mul_diagonal_zpow hj e hγ hγα hφ hθ ht hc W k hinv,
    fun g y ↦ Matrix.mapMulDiagonalZPowEquiv_mulVec_comp W t k (hinv g) y,
    Matrix.exists_mapMulDiagonalZPowEquiv_comp_iff W t k⟩

end PadicComplex
