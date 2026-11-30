/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Algebra.Order.Ring.Square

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
* for `ι ≠ 0` and `1 < p < ∞` the dimension of its kernel is the sum of theirs
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`);
* for a sign character `φ` of `ker ι` that is not the restriction of a sign character of `Λ`, the
  realization on `C'` of the operator twisted by `φ`, in the phase frame of `φ`, has a kernel of
  even dimension (`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`). The
  translation by an element `ω₀ ∈ Λ` with `ι ω₀ = 1` squares to `-1` on the twisted solutions
  (`TauCeti.signTwistedTranslate_mul_self`), a complex structure on the kernel; so the kernels of
  these operators can only change by even dimensions.

The coefficients are given on each torus, with the relations between their lifts to the plane as
hypotheses, so the statements apply to any choice of realization of the coefficients.

## Main results

* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`: nondegeneracy on the double
  cover.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`: the kernel on the double cover
  is the sum of the periodic and the twisted kernels.
* `TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`: the twists of the double
  cover that are not pulled back from the torus have even-dimensional kernels.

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

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- On the double cover `ℂ ⧸ ker ι`, the periodic `C¹` solutions of the pulled-back operator are
the `C¹` solutions periodic along `ker ι`, which split into those periodic along `Λ` and those
twisted by `ι`. -/
private theorem signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup
    (hΛ' : Λ' = ι.ker.map Λ.subtype) (ν μ : ℂ ⧸ Λ → ℂ) :
    signTwisted ℝ Λ'.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) =
      signTwisted ℝ Λ.subtype 0 ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊔
        signTwisted ℝ Λ.subtype ι ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
  subst hΛ'
  have hz : (0 : Λ →+ ZMod 2).domRestrict ι.ker = 0 := by ext; simp
  have h := signTwisted_domRestrict_ker_inf_eq_sup (j := Λ.subtype) (χ := 0) (ι := ι)
    (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g)
  rw [hz, zero_add] at h
  rw [signTwisted_subtype_map_zero, h]

variable {ν μ ν' μ' νc μc : ℂ ⧸ Λ → ℂ} {ν'' μ'' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc) (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc)
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')
  (c : ℂ →L[ℝ] ℝ)

/-- **Nondegeneracy on a double cover.** Let `ι` be a sign character of `Λ` and `Λ' = ker ι`, so
that `ℂ ⧸ Λ'` is a double cover of the torus `ℂ ⧸ Λ` when `ι ≠ 0`. Let the coefficients `ν''`, `μ''`
on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`, and let `νc`, `μc` be the coefficients of
`∂bar + ν + μ conj` in the phase frame `e_c` of a lift `c` of `ι`. For `p > 1`, the realization of
the pulled-back operator on `ℂ ⧸ Λ'` is injective exactly when the realizations on `ℂ ⧸ Λ` of the
operator and of its twist by `ι`, in the phase frame, are. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (ι g) : ℤ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥ ↔
      (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ ∧
        (torusCauchyRiemannSobolevL A hνc hμc p).ker = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).toEquiv.subsingleton_congr,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq
      hp).toEquiv.subsingleton_congr]
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.subsingleton_iff_eq_bot,
    Submodule.subsingleton_iff_eq_bot, funext hν''_eq, funext hμ''_eq,
    signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup hΛ', sup_eq_bot_iff]

/-- **The kernel on a double cover.** In the setting of
`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_iff_of_eq_map_ker`, with `ι ≠ 0` and
`1 < p < ∞`, the kernel of the realization of the pulled-back operator on the double cover
`ℂ ⧸ ker ι` has dimension the sum of the dimensions of the kernels of the realizations on `ℂ ⧸ Λ`
of the operator and of its twist by `ι`, in the phase frame. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (ι g) : ℤ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (c 1 + I * c I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker =
      Module.finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker +
        Module.finrank ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker := by
  have e₀ := kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp
  have eι := kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq hp
  -- The two summands are finite-dimensional, as kernels of Fredholm operators.
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A hν hμ p hp hp_top).finite_ker
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A hνc hμc p hp hp_top).finite_ker
  have := Module.Finite.equiv e₀
  have := Module.Finite.equiv eι
  -- They are disjoint, as maps periodic along `Λ` and maps twisted by `ι ≠ 0`.
  have hdisj : signTwisted ℝ Λ.subtype 0 ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊓
        (signTwisted ℝ Λ.subtype ι ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) = ⊥ := by
    have h := disjoint_signTwisted_add (R := ℝ) (E := ℂ) (j := Λ.subtype) (χ := 0) hι
    rw [zero_add] at h
    exact (h.mono inf_le_left inf_le_left).eq_bot
  rw [(kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).finrank_eq, e₀.finrank_eq,
    eι.finrank_eq, funext hν''_eq, funext hμ''_eq,
    signTwisted_zero_inf_contDiffCauchyRiemannKernel_eq_sup hΛ',
    ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj, finrank_bot, add_zero]

omit [DiscreteTopology Λ] in
/-- **Even kernels on a double cover.** Let `ι` be a sign character of `Λ`, `Λ' = ker ι`, and `φ` a
sign character of `ker ι` that is not the restriction of a sign character of `Λ`. Let `c` be a
real linear form lifting `φ`, `exp (2π i c ω) = (-1) ^ φ ω` on `ker ι`, and let the coefficients
`ν''`, `μ''` on `ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj` in the phase frame
`e_c`. For `p > 1`, the realization on the double cover `ℂ ⧸ Λ'` has a kernel of even dimension:
the translation by an element `ω₀` of `Λ` with `ι ω₀ = 1` is a complex structure on it
(`TauCeti.signTwistedTranslate_mul_self`). (An infinite-dimensional space has `finrank` zero.) -/
theorem even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker
    (hΛ' : Λ' = ι.ker.map Λ.subtype) {φ : ι.ker →+ ZMod 2}
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict ι.ker g)) =
      ((hilbertSign (φ g) : ℤ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    Even (Module.finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker) := by
  subst hΛ'
  rw [(kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).finrank_eq,
    signTwisted_subtype_map_zero, funext hν''_eq, funext hμ''_eq,
    (phaseContDiffKernelEquiv c hc _ _).finrank_eq]
  exact even_finrank_signTwisted_domRestrict_ker_inf not_isSquare_neg_one
    (fun g _ ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g) hφ

end DoubleCover

end TauCeti
