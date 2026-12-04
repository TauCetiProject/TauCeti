/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Finite

/-!
# Uniform bounds for translated theta functions of CM lattices

The translated theta function `PeriodPair.translatedTheta L t` of a period pair `L` and a point
`t ∈ ℂ` is the normalised twisted translate of the reduced sigma function `L.reducedSigma` by `t`.
Using its invariance under changes of period basis and lattice translates of `t` and its
compactness along twisted translations (`Weierstrass/TranslatedTheta.lean`), this file shows that
at a CM point it depends only on the lattice, and proves a uniform archimedean bound over all
normalised CM lattices for a fixed discriminant `-d` with `d ≡ 7 mod 8`.

## Main results

* `PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq`: for `d ≡ 7 mod 8`, the translated theta
  function at a CM point depends only on the underlying lattice.
* `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_finite`: for any finite set `S` of
  lattices in `ℂ` and any `N ≠ 0`, the values `‖(ZLattice.sigmaSignData L.lattice).twistedTranslate
  u (L.translatedTheta t) 0‖` are uniformly bounded over all period pairs `L` with `L.lattice ∈ S`,
  all `N`-torsion points `t` (`(N : ℂ) * t ∈ L.lattice`), and all `u ∈ ℂ`.
* `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq` and
  `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le`: for `d ≡ 7 mod 8` (and fixed
  multiplier order `ℤ[ω]`, or `d` squarefree), the values
  `‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖` are bounded
  uniformly in the normalised CM lattice `(L, t, a₁)` and in `u ∈ ℂ`.

## Provenance

`PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq` and
`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le` are adapted from
`New.CMLattice.theta_eq_of_latticeModule_eq` and
`New.CMLattice.exists_norm_twistedTranslate_theta_le` (file `grh/src/Lib/CM/FiniteLattices.lean`)
in grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). The bound for `N`-torsion points of finitely many lattices
(`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_finite`) and the fixed-order bound
without squarefreeness are stated in greater generality here.
-/

public noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace PeriodPair

/-- For `d ≡ 7 mod 8`, the translated theta function at a CM point depends only on the underlying
lattice: the CM point is unique modulo the lattice (`PeriodPair.IsCMPoint.sub_mem_lattice`). -/
theorem IsCMPoint.translatedTheta_eq_of_lattice_eq {d : ℕ} (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' : ℂ} (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hL : L.lattice = L'.lattice) : L.translatedTheta t = L'.translatedTheta t' :=
  translatedTheta_eq_of_lattice_eq_of_sub_mem hL (h.sub_mem_lattice hd (h'.of_lattice_eq hL.symm))

/-! ### Uniform archimedean bounds -/

/-- **Uniform bound over finitely many lattices and their `N`-torsion points.** For any finite set
`S` of lattices in `ℂ` and any `N ≠ 0`, the values `‖(T_u (L.translatedTheta t))(0)‖` are bounded
uniformly over all period pairs `L` with `L.lattice ∈ S`, all `N`-torsion points `t`
(`(N : ℂ) * t ∈ L.lattice`), and all `u ∈ ℂ`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le_of_finite {S : Set (Submodule ℤ ℂ)}
    (hS : S.Finite) {N : ℕ} (hN : N ≠ 0) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t : ℂ), L.lattice ∈ S → (N : ℂ) * t ∈ L.lattice → ∀ u : ℂ,
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖ ≤ M := by
  let T : Set (Submodule ℤ ℂ) := {Λ ∈ S | ∃ L : PeriodPair, L.lattice = Λ}
  have _ : Finite T := (hS.subset (Set.sep_subset S _)).to_subtype
  choose B hB using fun x : T ↦ x.property.2
  let rep (x : T) (p : Fin N × Fin N) : ℂ :=
    (p.1 : ℕ) * ((B x).ω₁ / N) + (p.2 : ℕ) * ((B x).ω₂ / N)
  obtain ⟨M, hM⟩ :=
    (isCompact_iUnion fun q : T × (Fin N × Fin N) ↦
      (B q.1).isCompact_range_norm_twistedTranslate_translatedTheta (rep q.1 q.2)).bddAbove
  refine ⟨M, fun L t hmem hNt u ↦ ?_⟩
  let x : T := ⟨L.lattice, hmem, L, rfl⟩
  have hBx : (B x).lattice = L.lattice := hB x
  have hNt' : (N : ℂ) * t ∈ (B x).lattice := by rwa [hBx]
  obtain ⟨p, hp⟩ := (B x).exists_fin_sub_mem_of_natCast_mul_mem hN hNt'
  have hθ : L.translatedTheta t = (B x).translatedTheta (rep x p) :=
    translatedTheta_eq_of_lattice_eq_of_sub_mem hBx.symm (hBx ▸ hp)
  have hval :
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖ =
        ‖(ZLattice.sigmaSignData (B x).lattice).twistedTranslate u
          ((B x).translatedTheta (rep x p)) 0‖ := by
    rw [ZLattice.sigmaSignData_def, ZLattice.sigmaSignData_def,
      ZLattice.norm_twistedTranslate_appellHumbertData_apply_zero,
      ZLattice.norm_twistedTranslate_appellHumbertData_apply_zero, hBx, hθ]
  rw [hval]
  exact hM (Set.mem_iUnion.mpr ⟨(x, p), ⟨u, rfl⟩⟩)

/-- **Uniform bound for CM lattices of a fixed multiplier order.** For `d ≡ 7 mod 8`, the values
`‖(T_u (L.translatedTheta t))(0)‖` are bounded uniformly over all normalised CM lattices
`(L, t, a₁)` whose multiplier order is the quadratic order of discriminant `-d` and all `u ∈ ℂ`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le_of_leftOrder_eq {d : ℕ} (hd : d % 8 = 7)
    {hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1} :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ →
      L.lattice.leftOrder = TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) hD →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
    (finite_lattices_isCMLattice_of_leftOrder_eq hd (hD := hD)) two_ne_zero
  exact ⟨M, fun L t a₁ hL hord u ↦
    hM L t ⟨L, t, a₁, hL, rfl, hord⟩ (by simpa using hL.isNormalizedPointed.two_mul_mem) u⟩

/-- **Uniform bound for CM lattices.** For squarefree `d ≡ 7 mod 8`, the values
`‖(T_u (L.translatedTheta t))(0)‖` are bounded uniformly over all normalised CM lattices
`(L, t, a₁)` and all `u ∈ ℂ`. -/
theorem exists_norm_twistedTranslate_translatedTheta_le {d : ℕ} (hd : d % 8 = 7)
    (hs : Squarefree d) :
    ∃ M : ℝ, ∀ (L : PeriodPair) (t a₁ : ℂ), L.IsCMLattice d t a₁ →
      ∀ u : ℂ, ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
        (L.translatedTheta t) 0‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_norm_twistedTranslate_translatedTheta_le_of_finite
    (finite_lattices_isCMLattice hd hs) two_ne_zero
  exact ⟨M, fun L t a₁ hL u ↦
    hM L t ⟨L, t, a₁, hL, rfl⟩ (by simpa using hL.isNormalizedPointed.two_mul_mem) u⟩

end PeriodPair
