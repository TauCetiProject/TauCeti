/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeckEigenspace
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Pullback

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

**Determinant signs.** The sign itself splits in the same way: for `ι ≠ 0`, a full lattice `Λ`
and `1 < p < ∞`, the determinant sign of the canonical orientation of the operator of `C'` twisted
by the restriction of `χ` is `s χ * s (χ + ι)`, where `s` are the twisted determinant signs of `C`
(`TauCeti.torusTwistSign`); this is
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_signTwisted`, with the
untwisted case `s' 0 = s 0 * s ι` as
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`. So the signs that
`TauCeti.coverTwistSign` prescribes to the restricted characters of the double cover are its
determinant signs. The proof splits the realizations of `C'` along the eigenspaces of the deck
translation, which multiplies canonical determinant signs
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). The invariant
sections and `(0,1)`-forms are the pullbacks from `C`
(`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Pullback`), on which the operator of `C'` is
that of `C`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`).
Multiplication by the phase frame of a lift of `ι`, which changes sign under the deck translation,
exchanges the two eigenspaces
(`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeckEigenspace`) and turns the
anti-invariant part into the invariant part of the pullback of the operator twisted by `ι`.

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
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_signTwisted`: the
  determinant sign of a twisted operator of the double cover is the product of two twisted
  determinant signs of the torus.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`: the untwisted case,
  `s' 0 = s 0 * s ι`.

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
  let e := kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν' hμ' d hd hν'_eq hμ'_eq hp
  let e' := kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc c hc hνc_eq hμc_eq hp
  -- The two summands are finite-dimensional, as kernels of realizations.
  have := finiteDimensional_ker_torusCauchyRiemannSobolevL A hν' hμ' hp
  have := finiteDimensional_ker_torusCauchyRiemannSobolevL A hνc hμc hp
  have := Module.Finite.equiv e
  have := Module.Finite.equiv e'
  -- They are disjoint, as maps twisted by `χ` and by `χ + ι` with `ι ≠ 0`.
  have hdisj : signTwisted ℝ Λ.subtype χ ⊓
      contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ⊓
        (signTwisted ℝ Λ.subtype (χ + ι) ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) = ⊥ :=
    ((disjoint_signTwisted_add hι).mono inf_le_left inf_le_left).eq_bot
  rw [(kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c' hc' hν''_eq
      hμ''_eq hp).finrank_eq, e.finrank_eq, e'.finrank_eq,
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

/-! ### Determinant signs on the double cover -/

section DeterminantSign

open ComplexConjugate SmoothAlmostComplexStructure

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- A map on `ℂ ⧸ Λ'` pulled back from `ℂ ⧸ Λ` is invariant under translation by the class of
any vector of `Λ`. -/
private theorem add_apply_eq_of_eq {β : Type*} {f' : ℂ ⧸ Λ' → β} {f : ℂ ⧸ Λ → β}
    (hf : ∀ z : ℂ, f' z = f z) (ω₀ : Λ) (x : ℂ ⧸ Λ') : f' ((ω₀ : ℂ) + x) = f' x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, hf, hf, QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff (ω₀ : ℂ)).2 ω₀.property, zero_add]

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- The vectors of `Λ` in the kernel of `ι` lie in `Λ' = ker ι`. -/
private theorem mem_of_apply_eq_zero {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype) {g : Λ}
    (hg : ι g = 0) : (g : ℂ) ∈ Λ' :=
  hΛ' ▸ AddSubgroup.mem_map.2 ⟨g, hg, rfl⟩

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- The fibres of the double cover `ℂ ⧸ ker ι → ℂ ⧸ Λ` are the orbits of the translation by the
class of a vector `ω₀` with `ι ω₀ = 1`. -/
private theorem eq_or_eq_add_of_quotientMapOfLE_eq {ι : Λ →+ ZMod 2}
    (hΛ' : Λ' = ι.ker.map Λ.subtype) (hΛ : Λ' ≤ Λ) {ω₀ : Λ} (hω₀ : ι ω₀ = 1) {x x' : ℂ ⧸ Λ'}
    (h : AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x') :
    x' = x ∨ x' = ((ω₀ : ℂ) : ℂ ⧸ Λ') + x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective x'
  rw [AddSubgroup.quotientMapOfLE_apply_mk, AddSubgroup.quotientMapOfLE_apply_mk,
    QuotientAddGroup.eq] at h
  -- `z' - z` lies in `Λ`; it lies in `Λ'` or differs from `ω₀` by an element of `Λ'`.
  set g : Λ := ⟨-z + z', h⟩
  have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases h2 (ι g) with hg | hg
  · left
    rw [eq_comm, QuotientAddGroup.eq]
    exact mem_of_apply_eq_zero hΛ' hg
  · right
    rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq]
    have h' := mem_of_apply_eq_zero hΛ' (g := g - ω₀) (by rw [map_sub, hg, hω₀, sub_self])
    convert h' using 1
    simp only [g, AddSubgroup.coe_sub]
    ring

omit [DiscreteTopology Λ'] in
/-- The phase of the chosen lift of `ι` is periodic along `Λ' = ker ι`, so it is a function on the
double cover. -/
private theorem cexp_signCharacterLift_eq_one [IsZLattice ℝ Λ.toIntSubmodule] {ι : Λ →+ ZMod 2}
    (hΛ' : Λ' = ι.ker.map Λ.subtype) (g : Λ') : cexp (2 * π * I * signCharacterLift ι g) = 1 := by
  obtain ⟨h, hh, hhg⟩ :=
    AddSubgroup.mem_map.1 (show (g : ℂ) ∈ ι.ker.map Λ.subtype from hΛ' ▸ g.property)
  have h' := cexp_signCharacterLift ι h
  rw [AddMonoidHom.mem_ker.1 hh, uzpow_zero] at h'
  simpa [← hhg] using h'

omit [DiscreteTopology Λ'] in
/-- The phase of the chosen lift of `ι` changes sign along a vector `ω₀` with `ι ω₀ = 1`. -/
private theorem cexp_signCharacterLift_eq_neg_one [IsZLattice ℝ Λ.toIntSubmodule]
    {ι : Λ →+ ZMod 2} {ω₀ : Λ} (hω₀ : ι ω₀ = 1) :
    cexp (2 * π * I * signCharacterLift ι (ω₀ : ℂ)) = -1 := by
  have h' := cexp_signCharacterLift ι ω₀
  rw [hω₀, uzpow_one] at h'
  simpa using h'

include hν hμ in
/-- **The invariant part on a double cover.** Let `ℂ ⧸ Λ' → ℂ ⧸ Λ` be a cover whose fibres are the
orbits of the translation by `a`, and let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` lift to the same
functions on `ℂ` as `ν`, `μ` on `ℂ ⧸ Λ`. The restriction of the realization of
`∂bar + ν' + μ' conj` to the sections and forms invariant under the deck translation has the
determinant sign of the realization of `∂bar + ν + μ conj` on `ℂ ⧸ Λ`: the pullbacks are
isomorphisms onto the invariant sections and forms that intertwine the operators. -/
private theorem detLineSign_restrictEigenspace_one_eq (hΛ : Λ' ≤ Λ) {a : ℂ ⧸ Λ'}
    (hqa : ∀ x, AddSubgroup.quotientMapOfLE hΛ (a + x) = AddSubgroup.quotientMapOfLE hΛ x)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      x' = x ∨ x' = a + x)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {σE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {σF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hσE_def : σE = SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a)
      volume p 1) (hσF_def : σF = torusZeroOneTranslateL A' p 0 a)
    (hσE : Function.Involutive σE) (hσF : Function.Involutive σF)
    (hJE : ∀ x, σE (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1 (σE x))
    (hJF : ∀ y, σF (zeroOneSobolevSections.almostComplexStructure A' volume p 0 y) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0 (σF y))
    (hAσ : (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p))
    (hBσ : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p)) :
    (((isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p).restrictEigenspace hJE hJF hAσ
        1).canonicalDetLineOrientation
        ((isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp
          hp_top).restrictEigenspace_one hσE hσF hAσ)
        ((isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ'
          hp_top).restrictEigenspace_sub hAσ hBσ 1)).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  have hq := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞)
  have hqs := AddSubgroup.quotientMapOfLE_surjective hΛ
  have hqa' (x : ℂ ⧸ Λ') : AddSubgroup.quotientMapOfLE hΛ
      (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a x) = AddSubgroup.quotientMapOfLE hΛ x := by
    rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
    exact hqa x
  have hfib' (x x' : ℂ ⧸ Λ') (h : AddSubgroup.quotientMapOfLE hΛ x =
      AddSubgroup.quotientMapOfLE hΛ x') :
      x' = x ∨ x' = Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a x := by
    rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
    exact hfib x x' h
  -- The pullbacks are injective, complex linear and onto the invariant sections and forms, and
  -- they intertwine the operators.
  have hE := SobolevSection.range_compLocalDiffeomorphL_eq_eigenspace (A := A') (B := A)
    (μ := volume) (p := p) (k := 1) hq hqs hqa' hfib'
  have hF := range_torusZeroOnePullbackL_eq_eigenspace (hΛ := hΛ) (A := A) (A' := A') (p := p)
    (k := 0) hqa hfib
  rw [← hσE_def] at hE
  rw [← hσF_def] at hF
  have hAP : (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p).comp
      (SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE hΛ) hq hqs volume p
        1) = (torusZeroOnePullbackL hΛ A A' p 0).comp
          (torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p) :=
    torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL hΛ hν contMDiff_const hν'
      contMDiff_const hν'_eq (fun _ ↦ rfl) hp_top
  have hBP : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp
      (SobolevSection.compLocalDiffeomorphL A' A (AddSubgroup.quotientMapOfLE hΛ) hq hqs volume p
        1) = (torusZeroOnePullbackL hΛ A A' p 0).comp (torusCauchyRiemannSobolevL A hν hμ p) :=
    torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL hΛ hν hμ hν' hμ' hν'_eq hμ'_eq hp_top
  have key := IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq
    (A₀ := torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)
    (B₀ := torusCauchyRiemannSobolevL A hν hμ p)
    (J₀ := SobolevSection.almostComplexStructure A volume p 1)
    (J₀' := zeroOneSobolevSections.almostComplexStructure A volume p 0)
    hσE hσF hJE hJF (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top) hAσ hBσ
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (SobolevSection.compLocalDiffeomorphL_injective (A := A') (B := A) (hf := hq) (hfs := hqs))
    (torusZeroOnePullbackL_injective hΛ A A' p 0)
    (ContinuousLinearMap.ext fun u ↦ by
      have hu := hE ▸ LinearMap.mem_range_self _ u
      rw [Module.End.mem_eigenspace_iff, one_smul] at hu
      exact hu)
    (ContinuousLinearMap.ext fun u ↦ by
      have hu := hF ▸ LinearMap.mem_range_self _ u
      rw [Module.End.mem_eigenspace_iff, one_smul] at hu
      exact hu)
    (fun x hx ↦ by
      have hx' : x ∈ Module.End.eigenspace (σE : Module.End ℝ _) 1 := by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        exact hx
      rw [← hE] at hx'
      exact hx')
    (fun y hy ↦ by
      have hy' : y ∈ Module.End.eigenspace (σF : Module.End ℝ _) 1 := by
        rw [Module.End.mem_eigenspace_iff, one_smul]
        exact hy
      rw [← hF] at hy'
      exact hy')
    (SobolevSection.compLocalDiffeomorphL_almostComplexStructure hq hqs)
    (torusZeroOnePullbackL_almostComplexStructure (hΛ := hΛ)) hAP hBP
  exact key.trans (congrArg Module.Ray.detLineSign
    (torusCanonicalDetLineOrientation_def A hν hμ hp hp_top).symm)

/-- **Exchanging the eigenspaces by an anti-invariant frame.** On a cover with deck translation
by `a`, let `e` be a smooth nowhere vanishing function changing sign under the translation, and
let `ν''`, `μ''` be the coefficients of `∂bar + ν' + μ' conj` in the frame changed by `e`. The
restriction of the realization of `∂bar + ν' + μ' conj` to the anti-invariant sections and forms
has the determinant sign of the restriction of the realization of `∂bar + ν'' + μ'' conj` to the
invariant ones: multiplication by `e` exchanges the eigenspaces and conjugates the operators. -/
private theorem detLineSign_restrictEigenspace_neg_one_eq_of_frame {a : ℂ ⧸ Λ'}
    {ν'' μ'' e : ℂ ⧸ Λ' → ℂ} (hν''s : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'')
    (hμ''s : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'') (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e)
    (he₀ : ∀ x, e x ≠ 0) (hea : ∀ x, e (a + x) = -e x)
    (hν''e : ∀ x, ν'' x = ν' x + (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction e x (1 : ℂ) / e x)
    (hμ''e : ∀ x, μ'' x = μ' x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {σE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {σF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hσE_def : σE = SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a)
      volume p 1) (hσF_def : σF = torusZeroOneTranslateL A' p 0 a)
    (hσE : Function.Involutive σE) (hσF : Function.Involutive σF)
    (hJE : ∀ x, σE (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1 (σE x))
    (hJF : ∀ y, σF (zeroOneSobolevSections.almostComplexStructure A' volume p 0 y) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0 (σF y))
    (hAσ : (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p))
    (hBσ : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p))
    (hA'σ : (torusCauchyRiemannSobolevL A' hν''s (μ := fun _ ↦ 0) contMDiff_const p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν''s (μ := fun _ ↦ 0) contMDiff_const p))
    (hB'σ : (torusCauchyRiemannSobolevL A' hν''s hμ''s p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν''s hμ''s p)) :
    (((isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p).restrictEigenspace hJE hJF hAσ
        (-1)).canonicalDetLineOrientation
        ((isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp
          hp_top).restrictEigenspace_neg_one hσE hσF hAσ)
        ((isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ'
          hp_top).restrictEigenspace_sub hAσ hBσ (-1))).detLineSign =
      (((isComplexLinearMap_torusCauchyRiemannSobolevL A' hν''s p).restrictEigenspace hJE hJF
        hA'σ 1).canonicalDetLineOrientation
        ((isFredholm_torusCauchyRiemannSobolevL A' hν''s contMDiff_const p hp
          hp_top).restrictEigenspace_one hσE hσF hA'σ)
        ((isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν''s p hμ''s
          hp_top).restrictEigenspace_sub hA'σ hB'σ 1)).detLineSign := by
  have h0e (x : ℂ ⧸ Λ') : (0 : ℂ) = 0 * conj (e x) / e x := by
    rw [zero_mul, zero_div]
  have hg : σE.comp (torusFrameSobolevEquiv A' p he he₀ : SobolevSection A' volume p 1 →L[ℝ] _) =
      -(torusFrameSobolevEquiv A' p he he₀ : SobolevSection A' volume p 1 →L[ℝ] _).comp σE := by
    rw [hσE_def]
    exact compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv A' p he he₀ hea
  have hg' : σF.comp (torusFrameZeroOneEquiv A' p he he₀ :
      zeroOneSobolevSections A' volume p 0 →L[ℝ] _) =
        -(torusFrameZeroOneEquiv A' p he he₀ :
          zeroOneSobolevSections A' volume p 0 →L[ℝ] _).comp σF := by
    rw [hσF_def]
    exact torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv A' p he he₀ hea
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq
    (A' := torusCauchyRiemannSobolevL A' hν''s (μ := fun _ ↦ 0) contMDiff_const p)
    (B' := torusCauchyRiemannSobolevL A' hν''s hμ''s p)
    hσE hσF hJE hJF (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top) hAσ hBσ
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν''s p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν''s contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν''s p hμ''s hp_top) hA'σ hB'σ hg hg'
    (torusFrameSobolevEquiv_almostComplexStructure he he₀ hp_top)
    (torusFrameZeroOneEquiv_almostComplexStructure he he₀ hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A' hν' contMDiff_const hν''s
      contMDiff_const he he₀ hν''e h0e hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A' hν' hμ' hν''s hμ''s he he₀ hν''e
      hμ''e hp_top)

include hν hμ in
/-- **The anti-invariant part on a double cover.** On the double cover `ℂ ⧸ ker ι` of `ℂ ⧸ Λ`,
with deck translation by the class of `ω₀`, `ι ω₀ = 1`, the restriction of the realization of the
pulled-back operator to the sections and forms changing sign under the deck translation has the
determinant sign of the operator of `ℂ ⧸ Λ` twisted by `ι`: multiplication by the phase frame of a
lift of `ι`, which changes sign under the deck translation, exchanges the two eigenspaces and turns
the operator into the pullback of the operator twisted by `ι`. -/
private theorem detLineSign_restrictEigenspace_neg_one_eq [IsZLattice ℝ Λ.toIntSubmodule]
    {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype) (hΛ : Λ' ≤ Λ) {ω₀ : Λ} (hω₀ : ι ω₀ = 1)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {σE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {σF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hσE_def : σE = SobolevSection.compDiffeomorphL A' A'
      (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ ((ω₀ : ℂ) : ℂ ⧸ Λ')) volume p 1)
    (hσF_def : σF = torusZeroOneTranslateL A' p 0 ((ω₀ : ℂ) : ℂ ⧸ Λ'))
    (hσE : Function.Involutive σE) (hσF : Function.Involutive σF)
    (hJE : ∀ x, σE (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1 (σE x))
    (hJF : ∀ y, σF (zeroOneSobolevSections.almostComplexStructure A' volume p 0 y) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0 (σF y))
    (hAσ : (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p))
    (hBσ : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p)) :
    (((isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p).restrictEigenspace hJE hJF hAσ
        (-1)).canonicalDetLineOrientation
        ((isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp
          hp_top).restrictEigenspace_neg_one hσE hσF hAσ)
        ((isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ'
          hp_top).restrictEigenspace_sub hAσ hBσ (-1))).detLineSign =
      torusTwistSign A hν hμ hp hp_top ι := by
  -- The phase frame `e` of the lift of `ι` is a function on `ℂ ⧸ ker ι` changing sign under the
  -- deck translation.
  have hd := cexp_signCharacterLift_eq_one hΛ'
  have hd₂ : ∀ g : Λ', cexp (2 * π * I * (-2 • signCharacterLift ι) g) = 1 := fun g ↦
    cexp_neg_two_smul_signCharacterLift ι ⟨g, hΛ g.property⟩
  have he := contMDiff_torusLinearPhase hd
  have he₀ := torusLinearPhase_ne_zero hd
  have hea := torusLinearPhase_add_eq_neg hd (cexp_signCharacterLift_eq_neg_one hω₀)
  -- The coefficients of the operator in the frame `e` are those of the twist by `ι`, pulled back.
  have hν''s : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
      ν' x + π * I * (signCharacterLift ι 1 + I * signCharacterLift ι I) :=
    hν'.add contMDiff_const
  have hμ''s : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
      μ' x * torusLinearPhase Λ' (-2 • signCharacterLift ι) hd₂ x :=
    contDiff_mul.comp_contMDiff (hμ'.prodMk_space (contMDiff_torusLinearPhase hd₂))
  have hν''e (x : ℂ ⧸ Λ') : ν' x + π * I * (signCharacterLift ι 1 + I * signCharacterLift ι I) =
      ν' x + (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (torusLinearPhase Λ' _ hd) x (1 : ℂ) /
        torusLinearPhase Λ' _ hd x := by
    rw [dbarFunction_torusLinearPhase, mul_div_cancel_right₀ _ (he₀ x)]
  have hμ''e (x : ℂ ⧸ Λ') : μ' x * torusLinearPhase Λ' (-2 • signCharacterLift ι) hd₂ x =
      μ' x * conj (torusLinearPhase Λ' _ hd x) / torusLinearPhase Λ' _ hd x := by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [torusLinearPhase_mk, torusLinearPhase_mk, mul_div_assoc, conj_linearPhase_div]
  -- The operators in the frame `e` commute with the deck translation.
  have hν'a := add_apply_eq_of_eq hν'_eq ω₀
  have hA'σ : (torusCauchyRiemannSobolevL A' hν''s (μ := fun _ ↦ 0) contMDiff_const p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν''s (μ := fun _ ↦ 0) contMDiff_const p) := by
    rw [hσE_def, hσF_def]
    exact torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame hν' contMDiff_const hν''s
      contMDiff_const he he₀ hν'a (fun _ ↦ rfl) hea hν''e (fun _ ↦ by rw [zero_mul, zero_div])
      hp_top
  have hB'σ : (torusCauchyRiemannSobolevL A' hν''s hμ''s p).comp σE =
      σF.comp (torusCauchyRiemannSobolevL A' hν''s hμ''s p) := by
    rw [hσE_def, hσF_def]
    exact torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame hν' hμ' hν''s hμ''s he he₀
      hν'a (add_apply_eq_of_eq hμ'_eq ω₀) hea hν''e hμ''e hp_top
  -- The sign on the anti-invariant part is the sign on the invariant part in the frame `e`, which
  -- is the sign of the operator of `ℂ ⧸ Λ` twisted by `ι`.
  refine Eq.trans ?_ (torusTwistSign_def A hν hμ hp hp_top ι).symm
  exact (detLineSign_restrictEigenspace_neg_one_eq_of_frame A' hν' hμ' hν''s hμ''s he he₀ hea
    hν''e hμ''e hp hp_top hσE_def hσF_def hσE hσF hJE hJF hAσ hBσ hA'σ hB'σ).trans
    (detLineSign_restrictEigenspace_one_eq A A' _ _ hν''s hμ''s hΛ
      (add_apply_eq_of_eq (f := id) (AddSubgroup.quotientMapOfLE_apply_mk hΛ) ω₀)
      (fun _ _ h ↦ eq_or_eq_add_of_quotientMapOfLE_eq hΛ' hΛ hω₀ h) (fun z ↦ by simp only [hν'_eq])
      (fun z ↦ by rw [hμ'_eq, torusLinearPhase_mk, torusLinearPhase_mk]) hp hp_top hσE_def
      hσF_def hσE hσF hJE hJF hA'σ hB'σ)

include hν hμ in
/-- **The determinant sign of the double cover of a torus.** Let `ι` be a nonzero sign character of
a full lattice `Λ`, and `Λ' = ker ι`, so that `ℂ ⧸ Λ'` is the double cover of the torus `ℂ ⧸ Λ`
cut out by `ι`. Let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on
`ℂ ⧸ Λ`, as for the normal operator of the doubly covered torus. For `1 < p < ∞`, the determinant
sign of the canonical orientation of the realization of `∂bar + ν' + μ' conj` on the double cover
is the product of the twisted determinant signs (`TauCeti.torusTwistSign`) of `∂bar + ν + μ conj`
at the trivial character and at `ι`:

`s'(0) = s(0) s(ι)`.

This is the sign `TauCeti.coverTwistSign` prescribes to the trivial character of the double
cover (`TauCeti.coverTwistSign_ker_zero`). The deck translation is an involution commuting with
the operator, so the sign is the product of the signs on its two eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). The invariant
sections and forms are the pullbacks from `ℂ ⧸ Λ`, on which the operator is `∂bar + ν + μ conj`.
Multiplication by the phase frame of a lift of `ι` exchanges the two eigenspaces and identifies
the anti-invariant part with the pullback of the operator twisted by `ι`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker
    [IsZLattice ℝ Λ.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      torusTwistSign A hν hμ hp hp_top 0 * torusTwistSign A hν hμ hp hp_top ι := by
  have hΛ : Λ' ≤ Λ := by
    rw [hΛ']
    exact AddSubgroup.map_subtype_le _
  -- A vector `ω₀` with `ι ω₀ = 1`, whose class is the deck translation of the double cover.
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Λ, ι ω₀ = 1 := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hι
    have h2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    exact ⟨g, (h2 (ι g)).resolve_left hg⟩
  -- The deck translation by the class `a` of `ω₀` is an involution commuting with the operators.
  have ha : ((ω₀ : ℂ) : ℂ ⧸ Λ') + ((ω₀ : ℂ) : ℂ ⧸ Λ') = 0 := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact mem_of_apply_eq_zero hΛ' (g := ω₀ + ω₀) (by rw [map_add, hω₀]; decide)
  have hν'a := add_apply_eq_of_eq hν'_eq ω₀
  have hμ'a := add_apply_eq_of_eq hμ'_eq ω₀
  have hσE := SobolevSection.compDiffeomorphL_constVAdd_involutive A' volume p 1 ha
  have hσF := torusZeroOneTranslateL_involutive A' p 0 ha
  have hAσ := torusCauchyRiemannSobolevL_comp_compDiffeomorphL (A := A') (μ := fun _ ↦ 0)
    (a := ((ω₀ : ℂ) : ℂ ⧸ Λ')) hν' contMDiff_const hν'a (fun _ ↦ rfl) hp_top
  have hBσ := torusCauchyRiemannSobolevL_comp_compDiffeomorphL (A := A')
    (a := ((ω₀ : ℂ) : ℂ ⧸ Λ')) hν' hμ' hν'a hμ'a hp_top
  have hJE := SobolevSection.compDiffeomorphL_almostComplexStructure (A := A') (B := A')
    (φ := Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ ((ω₀ : ℂ) : ℂ ⧸ Λ')) (μ := volume) (p := p) (k := 1)
  have hJF := torusZeroOneTranslateL_almostComplexStructure (A := A') (p := p) (k := 0)
    ((ω₀ : ℂ) : ℂ ⧸ Λ')
  rw [torusTwistSign_zero, torusCanonicalDetLineOrientation_def,
    IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul hσE hσF hJE hJF
      (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
      (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
      (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top) hAσ hBσ]
  exact congrArg₂ (· * ·)
    (detLineSign_restrictEigenspace_one_eq A A' hν hμ hν' hμ' hΛ
      (add_apply_eq_of_eq (f := id) (AddSubgroup.quotientMapOfLE_apply_mk hΛ) ω₀)
      (fun _ _ h ↦ eq_or_eq_add_of_quotientMapOfLE_eq hΛ' hΛ hω₀ h) hν'_eq hμ'_eq hp hp_top rfl
      rfl hσE hσF hJE hJF hAσ hBσ)
    (detLineSign_restrictEigenspace_neg_one_eq A A' hν hμ hν' hμ' hΛ' hΛ hω₀ hν'_eq hμ'_eq hp
      hp_top rfl rfl hσE hσF hJE hJF hAσ hBσ)

include hν hμ in
/-- **The twisted determinant signs of the double cover of a torus.** Let `ι` be a nonzero sign
character of a full lattice `Λ` and `Λ' = ker ι`, so that `ℂ ⧸ Λ'` is the double cover of the
torus `ℂ ⧸ Λ` cut out by `ι`, and let `χ` be a sign character of `Λ`, with a lift `c`. Let the
coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj` in
the phase frame `e_c`, that is of the operator of the double cover twisted by the restriction of
`χ` to `ker ι`. For `1 < p < ∞`, the determinant sign of the canonical orientation of its
realization is the product of the twisted determinant signs of `∂bar + ν + μ conj` at the two
sign characters `χ` and `χ + ι` restricting to it:

`s'(χ|ker ι) = s(χ) s(χ + ι)`.

This is the sign that `TauCeti.coverTwistSign` prescribes to the restriction of `χ`
(`TauCeti.coverTwistSign_ker_domRestrict`). The case `χ = 0` is
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`, applied here to the
operator of `ℂ ⧸ Λ` twisted by `χ`, whose own twist by `ι` is its twist by `χ + ι`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_signTwisted
    [IsZLattice ℝ Λ.toIntSubmodule] {ι χ : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z + π * I * (c 1 + I * c I))
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      torusTwistSign A hν hμ hp hp_top χ * torusTwistSign A hν hμ hp hp_top (χ + ι) := by
  -- The operator of `ℂ ⧸ Λ` twisted by `χ`, in the phase frame `e_c`.
  have hc₂ (g : Λ) : cexp (2 * π * I * (-2 • c) g) = 1 := by
    simpa [linearPhase_apply] using linearPhase_neg_two_smul_periodic c hc g 0
  have hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν x + π * I * (c 1 + I * c I) :=
    hν.add contMDiff_const
  have hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ x * torusLinearPhase Λ (-2 • c) hc₂ x :=
    contDiff_mul.comp_contMDiff (hμ.prodMk_space (contMDiff_torusLinearPhase hc₂))
  -- A lift of `χ + ι`.
  have hcd (g : Λ) : cexp (2 * π * I * (c + signCharacterLift ι) (Λ.subtype g)) =
      (((-1 : ℤˣ) ^ (χ + ι) g : ℤˣ) : ℂ) := by
    rw [AddMonoidHom.add_apply, uzpow_add, Units.val_mul, Int.cast_mul, ← hc g,
      ← cexp_signCharacterLift ι g, ← Complex.exp_add]
    congr 1
    simp only [add_apply, Complex.ofReal_add]
    ring
  rw [detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker A A' hνc hμc hν' hμ' hΛ' hι
    hν'_eq (fun z ↦ by rw [hμ'_eq, torusLinearPhase_mk]) hp hp_top]
  congr 1
  · rw [torusTwistSign_zero]
    exact (torusTwistSign_eq_detLineSign A hν hμ hp hp_top c hc hνc hμc (fun _ ↦ rfl)
      (fun _ ↦ by rw [torusLinearPhase_mk])).symm
  · rw [torusTwistSign_def]
    refine (torusTwistSign_eq_detLineSign A hν hμ hp hp_top (c + signCharacterLift ι) hcd _ _
      (fun z ↦ ?_) (fun z ↦ ?_)).symm
    · simp only [add_apply, Complex.ofReal_add]
      ring
    · rw [torusLinearPhase_mk, torusLinearPhase_mk, mul_assoc]
      congr 1
      simp only [linearPhase_apply, ← Complex.exp_add]
      congr 1
      simp only [smul_apply, add_apply]
      push_cast
      ring

end DeterminantSign

end TauCeti
