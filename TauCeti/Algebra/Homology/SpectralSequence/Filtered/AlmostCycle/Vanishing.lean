/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.AlmostCycle.Comparison

/-!
# Vanishing of the pages of a filtration by submodules

For a decreasing filtration `F^s Kⁿ` of a cochain complex of `R`-modules in degrees `ℕ`, the pages
`E_r^{s,n} = Z_r^{s,n} / (Z_{r-1}^{s+1,n} + B_{r-1}^{s,n})` of almost cycles in total degree `n`
vanish whenever the graded piece `F^s Kⁿ / F^{s+1} Kⁿ` vanishes. This includes the cases
`F^s Kⁿ = 0` and `F^{s+1} Kⁿ = Kⁿ`. The spectral sequence
`CochainComplex.SubmoduleFiltration.spectralSequence` is moreover zero in negative total degrees,
where `K` has no cochains.

## Main results

* `CochainComplex.SubmoduleFiltration.subsingleton_page_of_F_le`: `E_r^{s,n} = 0` when
  `F^s Kⁿ ≤ F^{s+1} Kⁿ`.
* `CochainComplex.SubmoduleFiltration.subsingleton_page_of_F_eq_bot`: `E_r^{s,n} = 0` if
  `F^s Kⁿ = 0`.
* `CochainComplex.SubmoduleFiltration.subsingleton_page_of_F_succ_eq_top`: `E_r^{s,n} = 0` if
  `F^{s+1} Kⁿ = Kⁿ`.
* `CochainComplex.SubmoduleFiltration.isZero_spectralSequence_page_X_of_neg`: the entry
  `E_r^{s,t}` of the spectral sequence is zero if `s + t < 0`.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2, proof of Theorem 2.6.
* J. P. May, *A primer on spectral sequences*: the spectral sequence of a filtered complex.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace SubmoduleFiltration

variable {K : CochainComplex (ModuleCat.{v} R) ℕ} (𝓕 : SubmoduleFiltration K)

/-- Every page vanishes where the associated graded piece is zero. -/
theorem subsingleton_page_of_F_le {s : ℤ} {n : ℕ} (h : 𝓕.F s n ≤ 𝓕.F (s + 1) n) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  Submodule.Quotient.subsingleton_iff.2 <| top_unique fun x _ ↦
    Submodule.mem_sup_left <| 𝓕.mem_almostCycles_iff.2
      ⟨h (𝓕.mem_F_of_mem_almostCycles x.property), by
        rw [show s + 1 + (r - 1) = s + r by omega]
        exact 𝓕.d_mem_F_of_mem_almostCycles x.property⟩

/-- Every page vanishes at `(s, n)` when `F^s Kⁿ = 0`. -/
theorem subsingleton_page_of_F_eq_bot {s : ℤ} {n : ℕ} (h : 𝓕.F s n = ⊥) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  𝓕.subsingleton_page_of_F_le (by rw [h]; exact bot_le) r

/-- Every page vanishes at `(s, n)` when `F^{s+1} Kⁿ = Kⁿ`. -/
theorem subsingleton_page_of_F_succ_eq_top {s : ℤ} {n : ℕ} (h : 𝓕.F (s + 1) n = ⊤) (r : ℤ) :
    Subsingleton (𝓕.page r s n) :=
  𝓕.subsingleton_page_of_F_le (by rw [h]; exact le_top) r

/-- The spectral sequence of a filtration of a cochain complex in degrees `ℕ` is zero in negative
total degrees: `E_r^{s,t} = 0` if `s + t < 0`. -/
theorem isZero_spectralSequence_page_X_of_neg {r : ℤ} (hr : 1 ≤ r) {s t : ℤ} (h : s + t < 0) :
    IsZero ((𝓕.spectralSequence.page r).X (s, t)) := by
  have hs : -(s + r) ≤ -s := by omega
  -- The entry is a quotient of the cohomology of `F^s/F^{s+r}` in degree `s + t`.
  have hH : IsZero ((cokernel (𝓕.extendFiltrationFunctor.map
      (TauCeti.eIntHomOfLE hs))).homology (s + t)) :=
    ((𝓕.quotient (-(-s)) (-(-(s + r)))).extend_exactAt ComplexShape.embeddingUpNat (s + t)
      fun j ↦ by simp; omega).isZero_homology.of_iso
        ((homologyFunctor _ _ (s + t)).mapIso (𝓕.cokernelExtendIso hs))
  exact (hH.of_epi (toSpectralSequencePageX 𝓕.extendFiltrationFunctor (r + 1) (by omega)
    (2 * s + t + 1, -s - 1) (-(s + r)) (-s) (by dsimp; omega) (by dsimp; omega) (s + t)
    (by dsimp; omega))).of_iso
      (decreasingFiltrationSpectralSequencePageXIso _ _ r (r + 1) hr rfl s t _ _ rfl rfl)

end SubmoduleFiltration

end CochainComplex
