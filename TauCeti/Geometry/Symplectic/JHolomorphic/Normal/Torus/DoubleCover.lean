/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Commute
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeckEigenspace
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
import TauCeti.GroupTheory.Index.DomRestrict
import TauCeti.LinearAlgebra.FreeModule.Int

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
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`, with the
untwisted case `s' 0 = s 0 * s ι` as
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`. So the signs that
`TauCeti.coverTwistSign` prescribes to the restricted characters of the double cover are its
determinant signs; in terms of the twisted signs of the double cover with pulled-back coefficients,
`s'(χ|ker ι) = s χ * s (χ + ι)` (`TauCeti.torusTwistSign_comp_inclusion_of_eq_map_ker`). The proof
splits the sign of the operator of `C'` into the signs of the deck-invariant parts of the operator
and of the operator in the phase frame of a lift of `ι`, which changes sign under the deck
translation (`TauCeti.torusDeckDetLineSign`,
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_mul`). The invariant sections and
`(0,1)`-forms are the pullbacks from `C`
(`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Pullback`), on which the operator of
`C'` is that of `C` and the operator in the phase frame is that of `C` twisted by `ι`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`).
The twisted case is the untwisted one applied to the operator of `C` twisted by `χ`, whose own
twist by `ι` is its twist by `χ + ι`.

**Characters that are not restrictions.** For a sign character `φ` of `ker ι` that is not the
restriction of a sign character of `Λ`, the determinant sign of the operator of `C'` twisted by `φ`
is not `-1`, so it is `1` when the operator is nondegenerate
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`): this is the sign
`+` that `TauCeti.coverTwistSign` prescribes to `φ`; in terms of the twisted signs of the double
cover, `TauCeti.torusTwistSign_ne_neg_one_of_eq_map_ker`. For `ι ω₀ = 1` the character `φ` is `1`
at `ω₀ + ω₀`, so in the phase frame of a lift of `φ` the coefficient of `conj` changes sign under
the deck translation `τ`, while that of the complex-linear part `∂bar + ν'` does not. The operator
is therefore complex linear for the almost complex structure `-i τ`, which commutes with `i`; its
canonical orientation is its complex orientation for `-i τ`, up to the sign `(-1)` to the complex
index of the deck-invariant part of `∂bar + ν'`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_ne_neg_one_of_comp_eq`). That
part is conjugate, through the pullbacks, to the operator `∂bar + ν` of `C` with the same lift to
the plane, which has index `0`.

**The cover by twice the lattice.** The cover `ℂ ⧸ 2Λ` of degree four, on which every sign
character of `Λ` becomes trivial, is a double cover of a double cover: for a nonzero sign
character `ι` and a `χ` other than `0` and `ι`, `2Λ` is the kernel in `ker ι` of the restriction of
`χ`, since the sign characters of a free abelian group detect its multiples of two
(`TauCeti.exists_two_smul_eq_iff_of_finrank_eq_two`). Applying the two statements above in turn,
the determinant sign of the pulled-back operator on `ℂ ⧸ 2Λ` is the product
`s 0 * s ι * s χ * s (χ + ι)` of all four twisted signs of `C`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_two_smul`), the sign that
`TauCeti.coverTwistSign` prescribes to this cover. More generally, a cover of degree a power of two
is a tower of double covers, and its twisted signs are compared with the cover signs in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwoPowerCover`, and those of every finite
cover in `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign`.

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
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict`: the
  determinant sign of a twisted operator of the double cover is the product of two twisted
  determinant signs of the torus.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`: the untwisted case,
  `s' 0 = s 0 * s ι`.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker`: a twist of the
  double cover by a sign character that is not a restriction has determinant sign `1` or `0`.
* `TauCeti.torusTwistSign_comp_inclusion_of_eq_map_ker`,
  `TauCeti.torusTwistSign_ne_neg_one_of_eq_map_ker`: the same two statements for the twisted
  determinant signs of the double cover with pulled-back coefficients.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_two_smul`: the determinant sign of
  the cover `ℂ ⧸ 2Λ` is the product of the four twisted determinant signs of the torus.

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

/-- On a cover `ℂ ⧸ Λ' → ℂ ⧸ Λ` whose fibres are the orbits of the translation by `a`, the pullbacks
of Sobolev sections and of `(0,1)`-forms are onto the sections and forms invariant under the
translation. -/
private theorem range_pullback_eq_eigenspace (hΛ : Λ' ≤ Λ) {a : ℂ ⧸ Λ'}
    (hqa : ∀ x, AddSubgroup.quotientMapOfLE hΛ (a + x) = AddSubgroup.quotientMapOfLE hΛ x)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      x' = x ∨ x' = a + x) :
    LinearMap.range (SobolevSection.compLocalDiffeomorphL A' A _
        (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞))
        (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1 :
        SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A' volume p 1) =
      Module.End.eigenspace (SobolevSection.compDiffeomorphL A' A'
        (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 :
        Module.End ℝ (SobolevSection A' volume p 1)) 1 ∧
    LinearMap.range (torusZeroOneCoverL hΛ A A' p 0 :
        zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A' volume p 0) =
      Module.End.eigenspace (torusZeroOneTranslateL A' p 0 a :
        Module.End ℝ (zeroOneSobolevSections A' volume p 0)) 1 := by
  have hq0 : AddSubgroup.quotientMapOfLE hΛ (0 : ℂ ⧸ Λ') = 0 :=
    AddSubgroup.quotientMapOfLE_apply_mk hΛ 0
  refine ⟨SobolevSection.range_compLocalDiffeomorphL_eq_eigenspace _ _
    (fun x ↦ by rw [Diffeomorph.constVAdd_apply, vadd_eq_add]; exact hqa x)
    fun x x' h ↦ by rw [Diffeomorph.constVAdd_apply, vadd_eq_add]; exact hfib x x' h, ?_⟩
  exact range_torusZeroOneCoverL_eq_eigenspace (by simpa [hq0] using hqa 0)
    fun x hx ↦ by simpa using hfib 0 x (hq0.trans hx.symm)

include hν hμ in
/-- **The invariant part on a double cover.** Let `ℂ ⧸ Λ' → ℂ ⧸ Λ` be a cover whose fibres are the
orbits of the translation by `a`, with `a + a = 0`, and let the coefficients `ν'`, `μ'` on
`ℂ ⧸ Λ'` lift to the same functions on `ℂ` as `ν`, `μ` on `ℂ ⧸ Λ`. The determinant sign of the
deck-invariant part of the realization of `∂bar + ν' + μ' conj` (`TauCeti.torusDeckDetLineSign`)
is that of the realization of `∂bar + ν + μ conj` on `ℂ ⧸ Λ`: the pullbacks are isomorphisms onto
the invariant sections and forms that intertwine the operators. -/
private theorem torusDeckDetLineSign_eq_of_quotientMapOfLE (hΛ : Λ' ≤ Λ) {a : ℂ ⧸ Λ'}
    (ha : a + a = 0) (hν'a : ∀ x, ν' (a + x) = ν' x) (hμ'a : ∀ x, μ' (a + x) = μ' x)
    (hqa : ∀ x, AddSubgroup.quotientMapOfLE hΛ (a + x) = AddSubgroup.quotientMapOfLE hΛ x)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      x' = x ∨ x' = a + x)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusDeckDetLineSign A' hν' hμ' ha hν'a hμ'a hp hp_top =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  have hq := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞)
  have hqs := AddSubgroup.quotientMapOfLE_surjective hΛ
  -- The pullbacks are injective, complex linear and onto the invariant sections and forms, and
  -- they intertwine the operators.
  obtain ⟨hE, hF⟩ := range_pullback_eq_eigenspace (p := p) A A' hΛ hqa hfib
  have hqν := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hν'_eq
  have hqμ := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hμ'_eq
  -- The two sides are those of the abstract statement, by `torusCanonicalDetLineOrientation_def`
  -- and the definitions of `torusDeckDetLineSign` and of the sign of the invariant part.
  rw [torusDeckDetLineSign, IsComplexLinearMap.restrictEigenspaceOneDetLineSign_def]
  refine Eq.trans ?_ (congrArg Module.Ray.detLineSign
    (torusCanonicalDetLineOrientation_def A hν hμ hp hp_top).symm)
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq
    (J := SobolevSection.almostComplexStructure A' volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A' volume p 0)
    (σE := SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1)
    (σF := torusZeroOneTranslateL A' p 0 a)
    (A := torusCauchyRiemannSobolevL A' hν' (μ := fun _ ↦ 0) contMDiff_const p)
    (B := torusCauchyRiemannSobolevL A' hν' hμ' p)
    (A₀ := torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)
    (B₀ := torusCauchyRiemannSobolevL A hν hμ p)
    (J₀ := SobolevSection.almostComplexStructure A volume p 1)
    (J₀' := zeroOneSobolevSections.almostComplexStructure A volume p 0)
    (SobolevSection.compDiffeomorphL_constVAdd_involutive A' volume p 1 ha)
    (torusZeroOneTranslateL_involutive A' p 0 ha)
    (fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _)
    (torusZeroOneTranslateL_almostComplexStructure a)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν' contMDiff_const hν'a (fun _ ↦ rfl)
      hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν' hμ' hν'a hμ'a hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (SobolevSection.compLocalDiffeomorphL_injective (A := A') (B := A) (hf := hq) (hfs := hqs))
    (torusZeroOneCoverL_injective hΛ A A' p 0) hE hF
    (SobolevSection.compLocalDiffeomorphL_almostComplexStructure (hf := hq) (hfs := hqs))
    (torusZeroOneCoverL_almostComplexStructure (h := hΛ))
    (torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE hΛ hν contMDiff_const
      hν' contMDiff_const hqν (fun _ ↦ rfl) hp_top)
    (torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE hΛ hν hμ hν' hμ' hqν hqμ
      hp_top)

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
cover (`TauCeti.coverTwistSign_ker_zero`). -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker
    [IsZLattice ℝ Λ.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hι : ι ≠ 0) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      torusTwistSign A hν hμ hp hp_top 0 * torusTwistSign A hν hμ hp hp_top ι := by
  have hΛ : Λ' ≤ Λ := hΛ' ▸ AddSubgroup.map_subtype_le _
  -- A vector `ω₀` with `ι ω₀ = 1`, whose class is the deck translation of the double cover.
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Λ, ι ω₀ = 1 := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hι
    exact ⟨g, ZMod.ne_zero_iff_eq_one.1 hg⟩
  -- The class `a` of `ω₀` is the deck translation of the double cover, an involution.
  have ha : ((ω₀ : ℂ) : ℂ ⧸ Λ') + ((ω₀ : ℂ) : ℂ ⧸ Λ') = 0 := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact hΛ' ▸ AddSubgroup.mem_map_of_mem _ (x := ω₀ + ω₀)
      (by rw [ι.mem_ker, map_add, hω₀]; decide)
  have hqa := AddSubgroup.quotientMapOfLE_mk_add_of_mem hΛ ω₀.property
  -- The coefficients `ν'`, `μ'` are pulled back from `ℂ ⧸ Λ`, so they are deck invariant.
  have hqν := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hν'_eq
  have hqμ := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hμ'_eq
  have hfib (x x' : ℂ ⧸ Λ') (h : AddSubgroup.quotientMapOfLE hΛ x =
      AddSubgroup.quotientMapOfLE hΛ x') : x' = x ∨ x' = ((ω₀ : ℂ) : ℂ ⧸ Λ') + x :=
    (AddSubgroup.eq_or_eq_add_of_quotientMapOfLE_eq hΛ hΛ' hω₀ h).imp_right
      (·.trans (add_comm _ _))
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
  -- The sign on the double cover is the product of the signs of the deck-invariant parts of the
  -- operator and of the operator in the frame `e`, which are the untwisted and the `ι`-twisted
  -- signs of `ℂ ⧸ Λ`.
  refine (detLineSign_torusCanonicalDetLineOrientation_eq_mul A' hν' hμ' hν''s hμ''s he he₀ ha
    (fun x ↦ by rw [hqν, hqν, hqa]) (fun x ↦ by rw [hqμ, hqμ, hqa]) hea hν''e hμ''e hp
    hp_top).trans ?_
  rw [torusTwistSign_zero]
  refine congrArg₂ (· * ·) (torusDeckDetLineSign_eq_of_quotientMapOfLE A A' hν hμ hν' hμ' hΛ ha _ _
    hqa hfib hν'_eq hμ'_eq hp hp_top) ?_
  refine Eq.trans ?_ (torusTwistSign_def A hν hμ hp hp_top ι).symm
  exact torusDeckDetLineSign_eq_of_quotientMapOfLE A A' _ _ hν''s hμ''s hΛ ha _ _ hqa hfib
    (fun z ↦ by simp only [hν'_eq])
    (fun z ↦ by rw [hμ'_eq, torusLinearPhase_mk, torusLinearPhase_mk]) hp hp_top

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
(`TauCeti.coverTwistSign_ker_domRestrict`). For `χ = 0` this is
`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict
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
  have hcd := cexp_add_apply_eq_neg_one_uzpow c hc (cexp_signCharacterLift ι)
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
    · rw [torusLinearPhase_mk, torusLinearPhase_mk, mul_assoc, smul_add, linearPhase_add_left]

include hν hμ in
/-- **The twisted signs of a double cover at restricted characters.** Let `ι` be a nonzero sign
character of a full lattice `Λ` and `Λ' = ker ι`, so that `ℂ ⧸ Λ'` is the double cover of the
torus `ℂ ⧸ Λ` cut out by `ι`, and let the coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from
`ν`, `μ` on `ℂ ⧸ Λ`. The twisted determinant sign (`TauCeti.torusTwistSign`) of the double cover at
the restriction of a sign character `χ` of `Λ` is

`s'(χ|Λ') = s(χ) s(χ + ι)`,

the sign `TauCeti.coverTwistSign` prescribes (`TauCeti.coverTwistSign_ker_domRestrict`). -/
theorem torusTwistSign_comp_inclusion_of_eq_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hΛ : Λ' ≤ Λ) (hι : ι ≠ 0) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    (χ : Λ →+ ZMod 2) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A' hν' hμ' hp hp_top (χ.comp (AddSubgroup.inclusion hΛ)) =
      torusTwistSign A hν hμ hp hp_top χ * torusTwistSign A hν hμ hp hp_top (χ + ι) := by
  -- In the phase frame of a lift `c` of `χ`, which also lifts the restriction of `χ`, the twisted
  -- operator of `ℂ ⧸ Λ'` is the pullback of the operator of `ℂ ⧸ Λ` twisted by `χ`.
  set c := signCharacterLift χ
  have hc' (g : Λ') : cexp (2 * π * I * c (Λ'.subtype g)) =
      (((-1 : ℤˣ) ^ χ.comp (AddSubgroup.inclusion hΛ) g : ℤˣ) : ℂ) :=
    cexp_signCharacterLift χ ⟨g, hΛ g.property⟩
  have hc₂ (g : Λ') : cexp (2 * π * I * (-2 • c) g) = 1 :=
    cexp_neg_two_smul_signCharacterLift χ ⟨g, hΛ g.property⟩
  have hν'c : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν' x + π * I * (c 1 + I * c I) :=
    hν'.add contMDiff_const
  have hμ'c : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ' x * torusLinearPhase Λ' (-2 • c) hc₂ x :=
    contDiff_mul.comp_contMDiff (hμ'.prodMk_space (contMDiff_torusLinearPhase hc₂))
  rw [torusTwistSign_eq_detLineSign A' hν' hμ' hp hp_top c hc' hν'c hμ'c (fun _ ↦ rfl)
    (fun _ ↦ by rw [torusLinearPhase_mk])]
  exact detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker_of_domRestrict A A' hν hμ
    hν'c hμ'c hΛ' hι c (cexp_signCharacterLift χ) (fun _ ↦ by simp only [hν'_eq])
    (fun _ ↦ by simp only [hμ'_eq, torusLinearPhase_mk]) hp hp_top

end DeterminantSign

/-! ### Twists of the double cover that are not restrictions -/

section NonRestricted

open ComplexConjugate SmoothAlmostComplexStructure

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

omit [DiscreteTopology Λ] in
/-- **A sign character of `ker ι` that is not a restriction is `1` at twice a vector off `ker ι`.**
If `φ` is not the restriction of a sign character of `Λ`, there is `ω₀ ∈ Λ` with `ι ω₀ = 1` at
which `φ (ω₀ + ω₀) = 1`
(`AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne`). So a lift `c`
of `φ` has phase `e_(-2 c) (ω₀) = -1`. -/
private theorem exists_linearPhase_neg_two_smul_eq_neg_one {ι : Λ →+ ZMod 2}
    {φ : ι.ker →+ ZMod 2} (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict ι.ker g)) =
      (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ)) :
    ∃ ω₀ : Λ, ι ω₀ = 1 ∧ linearPhase (-2 • c) (ω₀ : ℂ) = -1 := by
  obtain ⟨ω₀, hω₀, hφ₀⟩ :=
    AddMonoidHom.exists_eq_one_and_apply_add_self_eq_one_of_forall_domRestrict_ne hφ
  refine ⟨ω₀, hω₀, ?_⟩
  -- `e_(-2 c) (ω₀)` is the inverse of `exp (2π i c (ω₀ + ω₀)) = (-1) ^ φ (ω₀ + ω₀) = -1`.
  have h := hc ⟨ω₀ + ω₀, ι.add_self_mem_ker_zmod_two ω₀⟩
  simp only [AddMonoidHom.domRestrict_apply, AddSubgroup.coe_subtype, hφ₀, uzpow_one,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, map_add] at h
  rw [linearPhase_apply, show (-1 : ℂ) = (-1)⁻¹ by norm_num, ← h, ← Complex.exp_neg]
  congr 1
  simp only [smul_apply, zsmul_eq_mul]
  push_cast
  ring

include hν in
/-- **Operators on a double cover with anti-invariant antilinear term have no negative sign.** Let
`ℂ ⧸ Λ' → ℂ ⧸ Λ` be a cover whose fibres are the orbits of the translation `τ` by `a`, with
`a + a = 0`, let `ν'` on `ℂ ⧸ Λ'` lift to the same function on `ℂ` as `ν` on `ℂ ⧸ Λ`, and let
`μ' (a + x) = -μ' x`. Then the determinant sign of the canonical orientation of the realization of
`∂bar + ν' + μ' conj` is not `-1`: the realization satisfies `B (i τ w) = i τ (B w)`, and the
realization of `∂bar + ν'` commutes with `τ`, with deck-invariant part of index `0`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_ne_neg_one_of_comp_eq`). -/
private theorem detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_anti
    [IsZLattice ℝ Λ.toIntSubmodule] (hΛ : Λ' ≤ Λ) {a : ℂ ⧸ Λ'} (ha : a + a = 0)
    (hqa : ∀ x, AddSubgroup.quotientMapOfLE hΛ (a + x) = AddSubgroup.quotientMapOfLE hΛ x)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      x' = x ∨ x' = a + x)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hνa : ∀ x, ν' (a + x) = ν' x)
    (hμa : ∀ x, μ' (a + x) = -μ' x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign ≠ -1 := by
  -- The realization of `∂bar + ν'` commutes with the deck translation, and the realization `B`
  -- of `∂bar + ν' + μ' conj` intertwines `i` composed with it.
  have hAσ := torusCauchyRiemannSobolevL_comp_compDiffeomorphL (A := A') (μ := fun _ ↦ 0) hν'
    contMDiff_const hνa (fun _ ↦ rfl) hp_top
  have hBσ (w : SobolevSection A' volume p 1) :
      torusCauchyRiemannSobolevL A' hν' hμ' p (SobolevSection.almostComplexStructure A' volume p 1
        (SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 w)) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0
        (torusZeroOneTranslateL A' p 0 a (torusCauchyRiemannSobolevL A' hν' hμ' p w)) := by
    rw [torusCauchyRiemannSobolevL_almostComplexStructure_eq_almostComplexStructure_neg_coeff A' hν'
        hμ' hp_top, ← ContinuousLinearMap.comp_apply,
      torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add hν' hμ'.neg hν' hμ' hνa
        (fun x ↦ hμa x) hp_top, ContinuousLinearMap.comp_apply]
  rw [torusCanonicalDetLineOrientation_def]
  -- The structures and involutions are given explicitly: unifying them from the hypotheses is
  -- expensive.
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_ne_neg_one_of_comp_eq
    (J := SobolevSection.almostComplexStructure A' volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A' volume p 0)
    (σE := SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1)
    (σF := torusZeroOneTranslateL A' p 0 a)
    SobolevSection.continuous_almostComplexStructure
    (SobolevSection.compDiffeomorphL_constVAdd_involutive A' volume p 1 ha)
    (torusZeroOneTranslateL_involutive A' p 0 ha)
    (fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _)
    (torusZeroOneTranslateL_almostComplexStructure a)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
    (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top) hAσ hBσ
    (by
      -- The invariant part of the realization of `∂bar + ν'` has index zero: through the
      -- pullbacks it is conjugate to the realization of `∂bar + ν` on `ℂ ⧸ Λ`, which has index
      -- `0` by the Riemann–Roch theorem.
      obtain ⟨A⟩ : Nonempty (FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) :=
        FiniteBundleAtlas.nonempty
      -- The pullbacks are injective and onto the invariant sections and forms, and they conjugate
      -- the realization on `ℂ ⧸ Λ` to that on `ℂ ⧸ Λ'`.
      have hq := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞)
      have hqs := AddSubgroup.quotientMapOfLE_surjective hΛ
      obtain ⟨hE, hF⟩ := range_pullback_eq_eigenspace (p := p) A A' hΛ hqa hfib
      have hP := SobolevSection.compLocalDiffeomorphL_injective (A := A') (B := A) (μ := volume)
        (p := p) (k := 1) (hf := hq) (hfs := hqs)
      have hQ := torusZeroOneCoverL_injective hΛ A A' p 0
      have hAP := torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE (A := A)
        (A' := A') (μ := fun _ ↦ 0) (μ' := fun _ ↦ 0) hΛ hν contMDiff_const hν' contMDiff_const
        (AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hν'_eq) (fun _ ↦ rfl) hp_top
      -- On `ℂ ⧸ Λ` the kernel and the cokernel have the same dimension.
      have h₀ := ContinuousLinearMap.index_eq_finrank_sub
        (torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)
      rw [index_torusCauchyRiemannSobolevL_eq_zero A hν contMDiff_const hp hp_top] at h₀
      rw [ContinuousLinearMap.finrank_ker_restrictEigenspace_eq_of_comp_eq hAσ hP hQ hE hF hAP,
        ContinuousLinearMap.finrank_coker_restrictEigenspace_eq_of_comp_eq hAσ hP hQ hE hF hAP]
      omega)

include hν in
/-- **The twists of a double cover by characters that are not restrictions have no negative
sign.** Let `ι` be a sign character of a full lattice `Λ` and `Λ' = ker ι`, so that `ℂ ⧸ Λ'` is
the double cover of the torus `ℂ ⧸ Λ` cut out by `ι`, and let `φ` be a sign character of `ker ι`
that is not the restriction of any sign character of `Λ`, with a lift `c`. Let the coefficients
`ν'`, `μ'` on `ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj` in the phase frame
`e_c`, that is of the operator of the double cover twisted by `φ`. For `1 < p < ∞`, the
determinant sign of the canonical orientation of its realization is not `-1`: it is `1` when the
realization is bijective, and `0` otherwise.

This is the sign `+` that `TauCeti.coverTwistSign` prescribes to such a twist
(`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`), at regular data, and the determinant
counterpart of the evenness of its kernel
(`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`). For `ι g₀ = 1`, such a `φ` takes
the value `1` at `g₀ + g₀`, so the deck translation `τ` by the class of `g₀` anticommutes with the
term `μ' conj` and commutes with `∂bar + ν'`: the operator is complex linear for the complex
structure `-i τ`, and the complex orientations for `i` and for `-i τ` agree on the realization of
`∂bar + ν'`, whose deck-invariant part has index `0`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker
    [IsZLattice ℝ Λ.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    {φ : ι.ker →+ ZMod 2} (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict ι.ker ≠ φ) {μ : ℂ ⧸ Λ → ℂ}
    (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict ι.ker g)) =
      (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z + π * I * (c 1 + I * c I))
    (hμ'_eq : ∀ z : ℂ, μ' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign ≠ -1 := by
  have hΛ : Λ' ≤ Λ := hΛ' ▸ AddSubgroup.map_subtype_le _
  obtain ⟨ω₀, hω₀, hcω₀⟩ := exists_linearPhase_neg_two_smul_eq_neg_one hφ c hc
  -- The deck translation `a`, the class of `ω₀`.
  set a : ℂ ⧸ Λ' := ((ω₀ : ℂ) : ℂ ⧸ Λ')
  have ha : a + a = 0 := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
    exact hΛ' ▸ AddSubgroup.mem_map_of_mem _ (x := ω₀ + ω₀)
      (by rw [ι.mem_ker, map_add, hω₀]; decide)
  have hω₀0 : ((ω₀ : ℂ) : ℂ ⧸ Λ) = 0 := (QuotientAddGroup.eq_zero_iff (ω₀ : ℂ)).2 ω₀.property
  -- `ν'` is invariant and `μ'` anti-invariant under the deck translation.
  refine detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_anti A'
    (hν.add contMDiff_const) hν' hμ' hΛ ha
    (AddSubgroup.quotientMapOfLE_mk_add_of_mem hΛ ω₀.property)
    (fun x x' h ↦ (AddSubgroup.eq_or_eq_add_of_quotientMapOfLE_eq hΛ hΛ' hω₀ h).imp_right
      (·.trans (add_comm _ _))) hν'_eq (fun x ↦ ?_) (fun x ↦ ?_) hp hp_top
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_add, hν'_eq, hν'_eq, QuotientAddGroup.mk_add, hω₀0, zero_add]
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_add, hμ'_eq, hμ'_eq, QuotientAddGroup.mk_add, hω₀0, zero_add,
      linearPhase_add, hcω₀]
    ring

include hν in
/-- **Twists of a double cover by characters that are not restrictions have no negative sign.**
Let `ι` be a sign character of a full lattice `Λ` and `Λ' = ker ι`, and let the coefficients
`ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`. If a sign character `φ` of `Λ'` is
not the restriction of any sign character of `Λ`, the twisted determinant sign
(`TauCeti.torusTwistSign`) of the double cover at `φ` is not `-1`: it is `1` when the twisted
operator is bijective, the sign `TauCeti.coverTwistSign` prescribes to `φ`
(`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`), and `0` otherwise. -/
theorem torusTwistSign_ne_neg_one_of_eq_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hΛ : Λ' ≤ Λ) {μ : ℂ ⧸ Λ → ℂ} (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    {φ : Λ' →+ ZMod 2} (hφ : ∀ χ : Λ →+ ZMod 2, χ.comp (AddSubgroup.inclusion hΛ) ≠ φ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) : torusTwistSign A' hν' hμ' hp hp_top φ ≠ -1 := by
  -- `φ` read as a sign character of `ker ι`, along the isomorphism `ker ι ≃ Λ'`.
  let e : ι.ker →+ Λ' := (Λ.subtype.comp ι.ker.subtype).codRestrict Λ' fun g ↦
    hΛ' ▸ AddSubgroup.mem_map_of_mem Λ.subtype g.property
  rw [torusTwistSign_def]
  refine detLineSign_torusCanonicalDetLineOrientation_ne_neg_one_of_eq_map_ker A' hν _ _ hΛ'
    (φ := φ.comp e) (fun χ hχ ↦ hφ χ ?_) (μ := μ) (signCharacterLift φ)
    (fun g ↦ cexp_signCharacterLift φ (e g)) (fun z ↦ by simp only [hν'_eq])
    (fun z ↦ by simp only [hμ'_eq, torusLinearPhase_mk]) hp hp_top
  -- A sign character of `Λ` restricting to `φ` along `ker ι` restricts to `φ` along `Λ'`.
  ext ⟨g, hg⟩
  obtain ⟨h, hh, rfl⟩ := AddSubgroup.mem_map.1 (hΛ' ▸ hg)
  exact DFunLike.congr_fun hχ ⟨h, hh⟩

end NonRestricted

/-! ### The cover by twice the lattice -/

section TwoSMul

open _root_.Module
open scoped Pointwise

variable {Λ Λ'' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ''] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν'' μ'' : ℂ ⧸ Λ'' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A'' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ'') ℂ (Trivial (ℂ ⧸ Λ'') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')

omit [DiscreteTopology Λ] in
/-- **The cover by twice the lattice is the double cover of a double cover.** If `ι` and `χ`
are sign characters of `Λ` such that `2Λ` is the common kernel of `ι` and `χ`, then `2Λ ⊆ ℂ` is the
kernel of the restriction of `χ` to `Λ₁ = ker ι`. -/
private theorem two_smul_eq_map_ker {ι χ : Λ →+ ZMod 2}
    (h2 : ∀ v : Λ, (∃ y : Λ, 2 • y = v) ↔ ι v = 0 ∧ χ v = 0) :
    2 • Λ = (χ.comp (AddSubgroup.inclusion (AddSubgroup.map_subtype_le ι.ker))).ker.map
      (ι.ker.map Λ.subtype).subtype := by
  ext z
  rw [AddSubgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := (h2 (2 • ⟨g, hg⟩)).1 ⟨_, rfl⟩
    exact AddSubgroup.mem_map.2 ⟨⟨_, AddSubgroup.mem_map.2 ⟨_, h1, rfl⟩⟩, h2, rfl⟩
  · intro hz
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hz
    obtain ⟨v, hv, hvw⟩ := AddSubgroup.mem_map.1 w.property
    obtain rfl : v = ⟨w, AddSubgroup.map_subtype_le _ w.property⟩ := Subtype.ext hvw
    obtain ⟨y, hy⟩ := (h2 _).2 ⟨hv, hw⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

include hν hμ in
/-- **The determinant sign of the four-fold cover of a torus by twice its lattice.** Let `Λ` be
a full lattice, so that `ℂ ⧸ 2Λ` is the cover of the torus `ℂ ⧸ Λ` of degree four on which every
sign character of `Λ` becomes trivial, and let the coefficients `ν''`, `μ''` on `ℂ ⧸ 2Λ` be pulled
back from `ν`, `μ` on `ℂ ⧸ Λ`, as for the normal operator of a torus covered four times by
`ℂ ⧸ 2Λ`. For `1 < p < ∞`, the determinant sign of the canonical orientation of the realization
of `∂bar + ν'' + μ'' conj` on `ℂ ⧸ 2Λ` is the product of the twisted determinant signs
(`TauCeti.torusTwistSign`) of `∂bar + ν + μ conj` at the four sign characters of `Λ`:

`s''(0) = s(0) s(ι) s(χ) s(χ + ι)`,

for any nonzero `ι` and any `χ` other than `0` and `ι`. This is the sign that
`TauCeti.coverTwistSign` prescribes to the trivial character of this cover
(`TauCeti.coverTwistSign_zero_of_forall_domRestrict_eq_zero`). -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_eq_two_smul
    [IsZLattice ℝ Λ.toIntSubmodule] (hΛ'' : Λ'' = 2 • Λ) (hν''_eq : ∀ z : ℂ, ν'' z = ν z)
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A'' hν'' hμ'' hp hp_top).detLineSign =
      ∏ᶠ χ, torusTwistSign A hν hμ hp hp_top χ := by
  -- `Λ` is free of rank two, with the four sign characters `0`, `ι`, `χ` and `χ + ι`.
  have : Module.Free ℤ Λ := inferInstanceAs (Module.Free ℤ Λ.toIntSubmodule)
  have : Module.Finite ℤ Λ := inferInstanceAs (Module.Finite ℤ Λ.toIntSubmodule)
  have hrank : finrank ℤ Λ = 2 := (ZLattice.rank ℝ Λ.toIntSubmodule).trans (by simp)
  obtain ⟨ι, hι, -⟩ := exists_ne_zero_ne_of_finrank_eq_two hrank 0
  obtain ⟨χ, hχ₀, hχι⟩ := exists_ne_zero_ne_of_finrank_eq_two hrank ι
  have h2 := exists_two_smul_eq_iff_of_finrank_eq_two hrank hι hχ₀ hχι
  -- The double cover `ℂ ⧸ Λ₁` of `ℂ ⧸ Λ`, `Λ₁ = ker ι`, a full lattice of index two, and the
  -- restriction `ι₁` of `χ` to `Λ₁`, which is nonzero, and whose kernel `2Λ` cuts out `ℂ ⧸ Λ''`.
  have hindex : (ι.ker.map Λ.subtype).relIndex Λ ≠ 0 := by
    have := AddSubgroup.relIndex_map_map_of_injective ι.ker ⊤ Λ.subtype_injective
    rw [← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype,
      AddSubgroup.relIndex_top_right] at this
    exact this ▸ AddSubgroup.index_ne_zero_of_finite
  set Λ₁ : AddSubgroup ℂ := ι.ker.map Λ.subtype
  have hΛ₁ : Λ₁ ≤ Λ := AddSubgroup.map_subtype_le _
  have : DiscreteTopology Λ₁ := .of_subset ‹DiscreteTopology Λ› hΛ₁
  have : IsZLattice ℝ Λ₁.toIntSubmodule :=
    IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hindex
  set ι₁ : Λ₁ →+ ZMod 2 := χ.comp (AddSubgroup.inclusion hΛ₁)
  have hι₁ : ι₁ ≠ 0 := fun h ↦ ((AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι).1
    (AddMonoidHom.ext fun v ↦ congr($h ⟨v, AddSubgroup.mem_map.2 ⟨v, v.property, rfl⟩⟩))).elim
      hχ₀ hχι
  -- The pullbacks of the coefficients to `ℂ ⧸ Λ₁`, for any atlas of `ℂ ⧸ Λ₁`.
  let A₁ : FiniteBundleAtlas ℂ (ℂ ⧸ Λ₁) ℂ (Trivial (ℂ ⧸ Λ₁) ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ₁ hΛ₁ (I := 𝓘(ℝ, ℂ))
    (n := ∞)).contMDiff
  have hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ν ∘ AddSubgroup.quotientMapOfLE hΛ₁) := hν.comp hq
  have hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (μ ∘ AddSubgroup.quotientMapOfLE hΛ₁) := hμ.comp hq
  have hν₁_eq (z : ℂ) : (ν ∘ AddSubgroup.quotientMapOfLE hΛ₁) z = ν z := by
    rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
  have hμ₁_eq (z : ℂ) : (μ ∘ AddSubgroup.quotientMapOfLE hΛ₁) z = μ z := by
    rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
  -- The sign of `ℂ ⧸ Λ''` is the sign of `ℂ ⧸ Λ₁`, which is `s 0 * s ι`, times its sign twisted by
  -- `ι₁`, which is `s χ * s (χ + ι)`.
  have hA := detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker A A₁ hν hμ hν₁ hμ₁ rfl hι
    hν₁_eq hμ₁_eq hp hp_top
  have hB := detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker A₁ A'' hν₁ hμ₁ hν'' hμ''
    (hΛ''.trans (two_smul_eq_map_ker h2)) hι₁ hν''_eq hμ''_eq hp hp_top
  rw [hB, torusTwistSign_zero, hA,
    torusTwistSign_comp_inclusion_of_eq_map_ker A A₁ hν hμ hν₁ hμ₁ rfl hΛ₁ hι hν₁_eq hμ₁_eq,
    finprod_addMonoidHom_zmod_two_eq_of_finrank_eq_two hrank hι hχ₀ hχι, ← mul_assoc]

end TwoSMul

end TauCeti
