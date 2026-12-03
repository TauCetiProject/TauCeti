/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.OddCover

/-!
# The realizations of the normal operator of a torus on its double covers

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus may occur with multiplicity, and the
multiply covered tori are governed by the normal operators on the unbranched covers of `C`. A
nonzero sign character `ι : Λ → ℤ/2` defines the double cover `C' = ℂ ⧸ Λ'` with
`Λ' = ker ι ⊆ Λ`, and the normal operator of `C'` is `D` with the same coefficients, pulled back.
This file compares the Fredholm realizations `W^{1,p} → Lᵖ` of these operators
(`TauCeti.torusCauchyRiemannSobolevL`), extending to them the splitting of twisted solutions of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel`.

**`C¹` solutions.** The kernel of a realization on `ℂ ⧸ Λ` is identified with the periodic
elements of `TauCeti.contDiffCauchyRiemannKernel ν μ`, the `C¹` solutions of
`∂bar v + ν v + μ conj v = 0` (`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`), and the kernel of
the realization of the periodic operator in the phase frame of a sign character `χ` with the `C¹`
solutions of `D` twisted by `χ` (`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`).

**The double cover.** For `Λ' = ker ι`, the sections of the trivial line over `C'` are the maps
periodic along `ker ι`, and these split into maps periodic along `Λ` and maps twisted by `ι`.
Hence, with `D_ι` the realization on `C` of the operator twisted by `ι` in the phase frame of `ι`:

* the realization on `C'` is injective exactly when the realizations of `D` and of `D_ι` on `C`
  are (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`): the normal operator of
  the double cover is nondegenerate exactly when `D` and its twist by `ι` are;
* for `ι ≠ 0` and `p > 1` the dimension of its kernel is the sum of theirs
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`).

**Twisted operators.** The same holds for the operator of `C'` twisted by the restriction of any
sign character `χ` of `Λ`, in a phase frame: the maps twisted along `ker ι` by the restriction of
`χ` split into maps twisted by `χ` and by `χ + ι` along `Λ`
(`TauCeti.signTwisted_domRestrict_ker_inf_eq_sup`). So that operator is nondegenerate exactly when
the operators of `C` twisted by `χ` and by `χ + ι` are
(`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict`), and for `ι ≠ 0`
its kernel has the sum of their dimensions
(`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict`). This is the
kernel-level counterpart of the sign `s χ * s (χ + ι)` of the restriction of `χ`
(`TauCeti.coverTwistSign_ker_domRestrict`); the two statements above are the case `χ = 0`. The
sign characters of `ker ι` that are not restrictions give operators with kernels of even dimension,
on every finite cover (`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`).

The coefficients are given on each torus, with the relations between their lifts to the plane as
hypotheses, so the statements apply to any choice of realization of the coefficients.

## Main results

* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict`: nondegeneracy
  of the twisted operators of the double cover.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict`: the kernel of a
  twisted operator of the double cover is the sum of two twisted kernels on the torus.
* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`,
  `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`: the untwisted operator of the
  double cover, from the periodic and the `ι`-twisted kernels.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

/-! ### The double cover -/

section DoubleCover

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {ι : Λ →+ ZMod 2}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {ν μ ν' μ' νc μc : ℂ ⧸ Λ → ℂ} {ν'' μ'' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc) (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc)
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')
  (c : ℂ →L[ℝ] ℝ)

/-- **Nondegeneracy of twisted operators on a double cover.** Let `ι` be a sign character of `Λ`
and `Λ' = ker ι`, so that `ℂ ⧸ Λ'` is a double cover of the torus `ℂ ⧸ Λ` when `ι ≠ 0`, and let `χ`
be a sign character of `Λ`. Let the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be those of the
pulled-back operator `∂bar + ν + μ conj` in the phase frame `e_c'` of a lift `c'` of the
restriction of `χ` to `ker ι`, and let `ν'`, `μ'` and `νc`, `μc` be the coefficients of the
operator on `ℂ ⧸ Λ` in the phase frames `e_d` and `e_c` of lifts `d` of `χ` and `c` of `χ + ι`. For
`p > 1`, the realization on `ℂ ⧸ Λ'` of the operator twisted by the restriction of `χ` is injective
exactly when the realizations on `ℂ ⧸ Λ` of the operators twisted by `χ` and by `χ + ι` are. This
is the kernel-level counterpart of the sign `s χ * s (χ + ι)` of the restriction of `χ`
(`TauCeti.coverTwistSign_ker_domRestrict`). -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict
    (hΛ' : Λ' = ι.ker.map Λ.subtype) {χ : Λ →+ ZMod 2} (c' : ℂ →L[ℝ] ℝ)
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype.domRestrict ι.ker g)) =
      (((-1 : ℤˣ) ^ χ.domRestrict ι.ker g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c' 1 + I * c' I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c') z) (d : ℂ →L[ℝ] ℝ)
    (hd : ∀ g, cexp (2 * π * I * d (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z + π * I * (d 1 + I * d I))
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z * linearPhase (-2 • d) z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ (χ + ι) g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥ ↔
      (torusCauchyRiemannSobolevL A hν' hμ' p).ker = ⊥ ∧
        (torusCauchyRiemannSobolevL A hνc hμc p).ker = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c' hc' hν''_eq
      hμ''_eq hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν' hμ' d hd hν'_eq hμ'_eq
      hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq
      hp).toEquiv.subsingleton_congr]
  -- The solutions twisted along `ker ι` by the restriction of `χ` split into those twisted by `χ`
  -- and by `χ + ι`.
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.subsingleton_iff_eq_bot,
    Submodule.subsingleton_iff_eq_bot, signTwisted_domRestrict_ker_inf_eq_sup
      (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g), sup_eq_bot_iff]

/-- **Nondegeneracy on a double cover.** Let `ι` be a sign character of `Λ` and `Λ' = ker ι`, so
that `ℂ ⧸ Λ'` is a double cover of the torus `ℂ ⧸ Λ` when `ι ≠ 0`. Let the coefficients `ν''`, `μ''`
on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`, and let `νc`, `μc` be the coefficients of
`∂bar + ν + μ conj` in the phase frame `e_c` of a lift `c` of `ι`. For `p > 1`, the realization of
the pulled-back operator on `ℂ ⧸ Λ'` is injective exactly when the realizations on `ℂ ⧸ Λ` of the
operator and of its twist by `ι`, in the phase frame, are. This is the untwisted case `χ = 0` of
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict`. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ ι g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥ ↔
      (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ ∧
        (torusCauchyRiemannSobolevL A hνc hμc p).ker = ⊥ :=
  -- The untwisted operators are twisted by `0` in the trivial phase frame.
  ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict A A' (hν' := hν)
    (hμ' := hμ) hνc hμc hν'' hμ'' c hΛ' (χ := 0) 0 (by simp) (by simp [hν''_eq])
    (by simp [hμ''_eq, linearPhase_apply]) 0 (by simp) (by simp) (by simp [linearPhase_apply])
    (by simpa using hc) hνc_eq hμc_eq hp

/-- **The kernel of a twisted operator on a double cover.** In the setting of
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker_of_domRestrict`, with `ι ≠ 0`, the
kernel of the realization on the double cover `ℂ ⧸ ker ι` of the operator twisted by the
restriction of `χ` has dimension the sum of the dimensions of the kernels of the realizations on
`ℂ ⧸ Λ` of the operators twisted by `χ` and by `χ + ι`, in their phase frames. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict
    (hΛ' : Λ' = ι.ker.map Λ.subtype) (hι : ι ≠ 0) {χ : Λ →+ ZMod 2} (c' : ℂ →L[ℝ] ℝ)
    (hc' : ∀ g, cexp (2 * π * I * c' (Λ.subtype.domRestrict ι.ker g)) =
      (((-1 : ℤˣ) ^ χ.domRestrict ι.ker g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c' 1 + I * c' I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c') z) (d : ℂ →L[ℝ] ℝ)
    (hd : ∀ g, cexp (2 * π * I * d (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z + π * I * (d 1 + I * d I))
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z * linearPhase (-2 • d) z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ (χ + ι) g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker =
      Module.finrank ℝ (torusCauchyRiemannSobolevL A hν' hμ' p).ker +
        Module.finrank ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker := by
  -- The two summands are finite-dimensional: at `p = 2` they are kernels of Fredholm operators.
  have := (isFredholm_torusCauchyRiemannSobolevL A hν' hμ' 2 ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).finite_ker
  have := (isFredholm_torusCauchyRiemannSobolevL A hνc hμc 2 ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).finite_ker
  have := Module.Finite.equiv (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν' hμ' d hd hν'_eq
    hμ'_eq ENNReal.one_lt_two)
  have := Module.Finite.equiv (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq
    hμc_eq ENNReal.one_lt_two)
  -- They are disjoint, as maps twisted by `χ` and by `χ + ι` with `ι ≠ 0`.
  have hdisj : signTwisted ℝ Λ.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊓
        (signTwisted ℝ Λ.subtype (χ + ι) ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) = ⊥ :=
    ((disjoint_signTwisted_add hι).mono inf_le_left inf_le_left).eq_bot
  rw [(kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c' hc' hν''_eq
      hμ''_eq hp).finrank_eq,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν' hμ' d hd hν'_eq hμ'_eq hp).finrank_eq,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq hp).finrank_eq,
    signTwisted_domRestrict_ker_inf_eq_sup
      (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g),
    ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj, finrank_bot, add_zero]

/-- **The kernel on a double cover.** In the setting of
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`, with `ι ≠ 0`, the kernel of the
realization of the pulled-back operator on the double cover `ℂ ⧸ ker ι` has dimension the sum of
the dimensions of the kernels of the realizations on `ℂ ⧸ Λ` of the operator and of its twist by
`ι`, in the phase frame. This is the untwisted case `χ = 0` of
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict`. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ ι g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker =
      Module.finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker +
        Module.finrank ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker :=
  -- The untwisted operators are twisted by `0` in the trivial phase frame.
  finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict A A' (hν' := hν)
    (hμ' := hμ) hνc hμc hν'' hμ'' c hΛ' hι (χ := 0) 0 (by simp) (by simp [hν''_eq])
    (by simp [hμ''_eq, linearPhase_apply]) 0 (by simp) (by simp) (by simp [linearPhase_apply])
    (by simpa using hc) hνc_eq hμc_eq hp

end DoubleCover

end TauCeti
