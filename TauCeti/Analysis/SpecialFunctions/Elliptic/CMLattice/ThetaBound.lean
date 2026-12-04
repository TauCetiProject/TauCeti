/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Finite

/-!
# Lattice invariance and uniform bounds for translated theta functions

The translated theta function `PeriodPair.translatedTheta L t` of a period pair `L` and a point
`t ∈ ℂ` is the normalised twisted translate of the reduced sigma function `L.reducedSigma` by `t`.
This file establishes its invariance under changes of period basis and lattice translates of `t`,
its compactness along twisted translations, and a uniform archimedean bound over all normalised CM
lattices for a fixed discriminant `-d` with `d ≡ 7 mod 8`.

## Main results

* `PeriodPair.translatedTheta_add_mem`, `PeriodPair.translatedTheta_eq_of_sub_mem`: translating
  the base point `t` by a lattice vector leaves `L.translatedTheta t` unchanged.
* `PeriodPair.translatedTheta_eq_of_lattice_eq`,
  `PeriodPair.translatedTheta_eq_of_lattice_eq_of_sub_mem`: `L.translatedTheta t` depends only on
  the underlying lattice `L.lattice` and the class of `t` modulo `L.lattice`.
* `PeriodPair.IsCMPoint.translatedTheta_eq_of_lattice_eq`: for `d ≡ 7 mod 8`, the translated theta
  function at a CM point depends only on the underlying lattice.
* `ZLattice.norm_twistedTranslate_appellHumbertData_apply_zero`: for any lattice `Λ ⊂ ℂ` and
  Appell–Humbert multiplier `χ`, the norm of the twisted translate evaluated at `0` is
  `exp (-π ‖u‖² / (2 covolume Λ)) * ‖f u‖`.
* `PeriodPair.isCompact_range_norm_twistedTranslate_translatedTheta`: for any period pair `L` and
  `t ∈ ℂ`, the range `u ↦ ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u
  (L.translatedTheta t) 0‖` is compact.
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
Anthropic, PBC). The invariance lemmas for general period pairs and `N`-torsion points
(`PeriodPair.translatedTheta_add_mem`, `PeriodPair.translatedTheta_eq_of_lattice_eq_of_sub_mem`,
`PeriodPair.exists_norm_twistedTranslate_translatedTheta_le_of_finite`) and the fixed-order bound
without squarefreeness are stated in greater generality here.
-/

public noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace ZLattice

/-- Explicit norm of the twisted translate by `u` evaluated at `0` for a plane lattice
Appell–Humbert datum: `‖(T_u f)(0)‖ = exp (-π ‖u‖² / (2 covolume Λ)) * ‖f u‖`. -/
theorem norm_twistedTranslate_appellHumbertData_apply_zero (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {χ : Λ → Circle} (hχ : IsAppellHumbertMultiplier Λ χ)
    (f : ℂ → ℂ) (u : ℂ) :
    ‖(appellHumbertData Λ χ hχ).twistedTranslate u f 0‖ =
      Real.exp (-(π * ‖u‖ ^ 2 / (2 * covolume Λ))) * ‖f u‖ := by
  have hform : (appellHumbertData Λ χ hχ).form u u =
      ((π * ‖u‖ ^ 2 / covolume Λ : ℝ) : ℂ) := by
    rw [form_appellHumbertData_apply, Complex.conj_mul', ← Complex.ofReal_pow]
    push_cast
    ring
  simp only [AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, hform, norm_mul,
    Complex.norm_exp]
  congr 2
  rw [neg_re, div_ofNat_re, ofReal_re]
  ring

end ZLattice

namespace PeriodPair

/-! ### Invariance under lattice translates and basis changes -/

/-- Translating the base point `t` by a lattice element leaves `L.translatedTheta t` unchanged. -/
theorem translatedTheta_add_mem (L : PeriodPair) (t : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    L.translatedTheta (t + l) = L.translatedTheta t := by
  ext z
  let D := ZLattice.sigmaSignData L.lattice
  let l' : L.lattice := ⟨l, hl⟩
  have h1 := AppellHumbertData.apply_add_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData l' (z + t)
  have h2 := AppellHumbertData.apply_add_of_mem_thetaSpace
    L.reducedSigma_mem_thetaSpace_sigmaSignData l' t
  have hχ : (D.semichar l' : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [translatedTheta_def, translatedTheta_def, ← add_assoc, h1, h2]
  simp only [AppellHumbertData.factor_def, map_add, _root_.add_apply, l']
  have hexp :
      exp (-(D.form t z + D.form l z)) * exp (D.form l z + D.form l t + D.form l l / 2) /
        exp (D.form l t + D.form l l / 2) = exp (-D.form t z) := by
    rw [← exp_add, ← exp_sub]
    congr 1
    ring
  calc _ = (exp (-(D.form t z + D.form l z)) * exp (D.form l z + D.form l t + D.form l l / 2) /
        exp (D.form l t + D.form l l / 2)) * (L.reducedSigma (z + t) / L.reducedSigma t) := by
        rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hχ]
        ring
    _ = _ := by rw [hexp]

/-- Two base points congruent modulo `L.lattice` define the same translated theta function. -/
theorem translatedTheta_eq_of_sub_mem {L : PeriodPair} {t t' : ℂ} (h : t - t' ∈ L.lattice) :
    L.translatedTheta t = L.translatedTheta t' := by
  rw [show t = t' + (t - t') by ring, L.translatedTheta_add_mem t' h]

/-- The translated theta function at a given base point `t` depends only on the lattice of `L`. -/
theorem translatedTheta_eq_of_lattice_eq {L L' : PeriodPair} (hL : L.lattice = L'.lattice)
    (t : ℂ) : L.translatedTheta t = L'.translatedTheta t := by
  ext z
  rw [translatedTheta_def, translatedTheta_def, ZLattice.form_sigmaSignData_apply,
    ZLattice.form_sigmaSignData_apply, hL, reducedSigma_eq_of_lattice_eq hL]

/-- The translated theta function depends only on the underlying lattice and the class of the base
point modulo the lattice. -/
theorem translatedTheta_eq_of_lattice_eq_of_sub_mem {L L' : PeriodPair} {t t' : ℂ}
    (hL : L.lattice = L'.lattice) (ht : t - t' ∈ L.lattice) :
    L.translatedTheta t = L'.translatedTheta t' :=
  (translatedTheta_eq_of_sub_mem ht).trans (translatedTheta_eq_of_lattice_eq hL t')

/-- For `d ≡ 7 mod 8`, the translated theta function at a CM point depends only on the underlying
lattice: the CM point is unique modulo the lattice (`PeriodPair.IsCMPoint.sub_mem_lattice`). -/
theorem IsCMPoint.translatedTheta_eq_of_lattice_eq {d : ℕ} (hd : d % 8 = 7)
    {L L' : PeriodPair} {t t' : ℂ} (h : L.IsCMPoint d t) (h' : L'.IsCMPoint d t')
    (hL : L.lattice = L'.lattice) : L.translatedTheta t = L'.translatedTheta t' :=
  translatedTheta_eq_of_lattice_eq_of_sub_mem hL (h.sub_mem_lattice hd (h'.of_lattice_eq hL.symm))

/-! ### Compactness of twisted translates -/

/-- For any period pair `L` and base point `t`, the normalised twisted-translate values
`u ↦ ‖(T_u (L.translatedTheta t))(0)‖` form a compact subset of `ℝ`. -/
theorem isCompact_range_norm_twistedTranslate_translatedTheta (L : PeriodPair) (t : ℂ) :
    IsCompact (Set.range fun u : ℂ ↦
      ‖(ZLattice.sigmaSignData L.lattice).twistedTranslate u (L.translatedTheta t) 0‖) := by
  let D := ZLattice.sigmaSignData L.lattice
  let D' := D + AppellHumbertData.ofAddChar (D.riemannChar t)
  have htw (u : ℂ) : D.twistedTranslate u = D'.twistedTranslate u :=
    D.twistedTranslate_eq_of_form_eq
      (AppellHumbertData.form_add_ofAddChar D (D.riemannChar t)).symm u
  simpa only [D, htw] using
    AppellHumbertData.isCompact_range_norm_twistedTranslate (L.translatedTheta_mem_thetaSpace t)

/-! ### Uniform archimedean bounds -/

/-- Every `N`-torsion point `t` (`(N : ℂ) * t ∈ L.lattice`, `N ≠ 0`) is congruent modulo
`L.lattice` to one of the `N²` representatives `(a : ℕ) * (L.ω₁ / N) + (b : ℕ) * (L.ω₂ / N)` for
`a, b : Fin N`. -/
private theorem exists_fin_sub_mem_of_natCast_mul_mem (L : PeriodPair) {N : ℕ} (hN : N ≠ 0)
    {t : ℂ} (ht : (N : ℂ) * t ∈ L.lattice) :
    ∃ p : Fin N × Fin N,
      t - ((p.1 : ℕ) * (L.ω₁ / N) + (p.2 : ℕ) * (L.ω₂ / N)) ∈ L.lattice := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp ht
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hNpos : (0 : ℤ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hm : (m % (N : ℤ)).toNat < N := by
    have h1 := Int.emod_nonneg m hN0
    have h2 := Int.emod_lt_of_pos m hNpos
    omega
  have hn : (n % (N : ℤ)).toNat < N := by
    have h1 := Int.emod_nonneg n hN0
    have h2 := Int.emod_lt_of_pos n hNpos
    omega
  refine ⟨(⟨(m % (N : ℤ)).toNat, hm⟩, ⟨(n % (N : ℤ)).toNat, hn⟩),
    mem_lattice.mpr ⟨m / N, n / N, ?_⟩⟩
  have hm' : (m : ℂ) = (N : ℂ) * (m / (N : ℤ) : ℤ) + ((m % (N : ℤ)).toNat : ℕ) := by
    have h1 := Int.emod_nonneg m hN0
    have h2 : (N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ) = m := Int.mul_ediv_add_emod m N
    have h3 : m = (N : ℤ) * (m / (N : ℤ)) + ((m % (N : ℤ)).toNat : ℕ) := by omega
    exact_mod_cast h3
  have hn' : (n : ℂ) = (N : ℂ) * (n / (N : ℤ) : ℤ) + ((n % (N : ℤ)).toNat : ℕ) := by
    have h1 := Int.emod_nonneg n hN0
    have h2 : (N : ℤ) * (n / (N : ℤ)) + n % (N : ℤ) = n := Int.mul_ediv_add_emod n N
    have h3 : n = (N : ℤ) * (n / (N : ℤ)) + ((n % (N : ℤ)).toNat : ℕ) := by omega
    exact_mod_cast h3
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  field_simp [hNc]
  linear_combination hmn - L.ω₁ * hm' - L.ω₂ * hn'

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
