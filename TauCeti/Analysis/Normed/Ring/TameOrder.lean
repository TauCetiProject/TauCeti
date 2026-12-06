/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.Algebra.Group.Hom.TameOrder
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Norm propagation for tame homomorphisms into units of seminormed rings

For a seminormed ring `R` with `[NormMulClass R] [NormOneClass R]` and a homomorphism `ξ : G →* Rˣ`
killing `d`-th powers (`d ≠ 0`) on `ord.ker`, the power identity from
`TauCeti.Algebra.Group.Hom.TameOrder` propagates norms and norm antitonicity from a uniformiser
`ϖ` to any `x` with `ord x = ord ϖ ^ k`:

* `MonoidHom.norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one`: `‖(ξ x : R)‖ = ‖(ξ ϖ : R)‖ ^ k`.
* `MonoidHom.antitone_norm_of_apply_ker_pow_eq_one`: antitonicity of `i ↦ ‖(ξ i ϖ : R)‖`
  propagates to `i ↦ ‖(ξ i x : R)‖`.

## Provenance

Adapted and generalized from `New.IsIwahoriEigen.antitone_norm` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace MonoidHom

/-- If `ξ : G →* Rˣ` kills `d`-th powers (`d ≠ 0`) on `ord.ker`, `ord x = ord ϖ ^ k` (`k : ℕ`),
and `ξ x` commutes with `ξ ϖ`, then `‖(ξ x : R)‖ = ‖(ξ ϖ : R)‖ ^ k`. -/
theorem norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one {G H R : Type*} [Group G] [Group H]
    [SeminormedRing R] [NormMulClass R] [NormOneClass R] (ord : G →* H) (ξ : G →* Rˣ) {d : ℕ}
    (hd : d ≠ 0) (h_tame : ∀ u ∈ ord.ker, ξ u ^ d = 1) {ϖ x : G} {k : ℕ}
    (hord : ord x = ord ϖ ^ k) (hcomm : Commute (ξ x) (ξ ϖ)) :
    ‖(ξ x : R)‖ = ‖(ξ ϖ : R)‖ ^ k := by
  have hpow : ξ x ^ d = ξ ϖ ^ (k * d) := by
    simpa [← zpow_natCast] using pow_eq_zpow_of_apply_ker_pow_eq_one ord ξ h_tame
      (k := (k : ℤ)) (by simpa using hord) hcomm
  have hnorm := congrArg (fun u : Rˣ ↦ ‖(u : R)‖) hpow
  simp only [Units.val_pow_eq_pow_val, norm_pow, pow_mul] at hnorm
  exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) hd).mp hnorm

/-- Antitonicity of norms of tame characters propagates from `ϖ` to `x` with `ord x = ord ϖ ^ k`. -/
theorem antitone_norm_of_apply_ker_pow_eq_one {G H ι R : Type*} [Group G] [Group H] [Preorder ι]
    [SeminormedRing R] [NormMulClass R] [NormOneClass R] (ord : G →* H) (ξ : ι → G →* Rˣ) {d : ℕ}
    (hd : d ≠ 0) (h_tame : ∀ i u, u ∈ ord.ker → ξ i u ^ d = 1) {ϖ x : G} {k : ℕ}
    (hord : ord x = ord ϖ ^ k) (hcomm : ∀ i, Commute (ξ i x) (ξ i ϖ))
    (hanti : Antitone fun i ↦ ‖(ξ i ϖ : R)‖) : Antitone fun i ↦ ‖(ξ i x : R)‖ := by
  intro i j hij
  dsimp only
  rw [norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one ord (ξ i) hd (h_tame i) hord (hcomm i),
    norm_apply_eq_norm_pow_of_apply_ker_pow_eq_one ord (ξ j) hd (h_tame j) hord (hcomm j)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hanti hij) k

end MonoidHom
