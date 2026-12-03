/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
public import TauCeti.Algebra.Module.SignTwisted
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# The realizations of the normal operator of a torus on its finite covers

Let `C = ℂ ⧸ Λ` be a torus and `D = ∂bar + ν + μ conj` the normal Cauchy–Riemann operator of an
embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of its normal line. In Taubes's
count of pseudoholomorphic curves a square-zero torus may occur with multiplicity, and the
multiply covered tori are governed by the normal operators on the unbranched covers of `C`. A
subgroup `Λ' ⊆ Λ` of finite index `d` defines the cover `C' = ℂ ⧸ Λ'` of degree `d`, and the normal
operator of `C'` is `D` with the same coefficients, pulled back. This file compares the Fredholm
realizations `W^{1,p} → Lᵖ` of these operators (`TauCeti.torusCauchyRiemannSobolevL`); the double
covers are treated in `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover`.

The kernel of a realization on `ℂ ⧸ Λ` is identified with the `C¹` solutions of
`∂bar v + ν v + μ conj v = 0` on the plane that are periodic along `Λ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`), and the kernel on `ℂ ⧸ Λ'` with those periodic
along `Λ'`.

* **Nondegeneracy descends.** A solution periodic along `Λ` is periodic along `Λ'`, so if the
  realization on a cover `ℂ ⧸ Λ'`, of any degree, is injective, so is the realization on
  `ℂ ⧸ Λ` (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_le`).
* **Covers of odd degree.** If `Λ'` has odd index in `Λ`, then for `1 < p < ∞` the kernels of the
  realizations on `ℂ ⧸ Λ` and on `ℂ ⧸ Λ'` have the same dimension modulo `2`
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_odd_index`). For `ω ∈ Λ` whose class
  modulo `Λ'` has odd order `n`, the translation by `ω` acts on the solutions periodic along
  `Λ'` with order `n`, and its fixed solutions are those periodic along `Λ' + ℤ ω`; over `ℝ` an
  endomorphism of odd order fixes a subspace of the same dimension modulo `2`
  (`LinearMap.finrank_fixedSubmodule_modEq_of_pow_eq_one`,
  `TauCeti.finrank_signTwisted_inf_modEq_of_odd_index`). So the kernel can change only by even
  dimensions when the torus is replaced by a cover of odd degree, as for the twists of a cover
  that are not pulled back from the torus (below).
* **Covers of any finite degree.** If `Λ'` has finite index in `Λ`, then for `p > 1` the kernel of
  the realization on `ℂ ⧸ Λ'` has, modulo `2`, the dimension of the sum over the sign characters
  `χ` of `Λ` trivial on `Λ'` of the spaces of `C¹` solutions on the plane twisted by `χ`
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum`,
  from `TauCeti.finrank_signTwisted_domRestrict_inf_modEq_finsum`). These are the kernels of the
  realizations on `ℂ ⧸ Λ` of the operators twisted by the `χ`, in phase frames.

**Twisted operators on covers.** In Taubes's labels a square-zero torus carries the determinant
signs of its normal operator twisted by its sign characters, and a cover `ℂ ⧸ Λ'`, with `Λ'` the
image of a subgroup `H` of `Λ`, carries those of the operators twisted by the sign characters `φ`
of `H`. The signs that the splitting of the flat bundle of `φ` along the cover prescribes are
`s' φ = ∏ s χ` over the sign characters `χ` of `Λ` restricting to `φ` (`TauCeti.coverTwistSign`).
In a phase frame of a lift of `φ`, the kernel of the realization on `ℂ ⧸ Λ'` of the operator twisted
by `φ` is the space of `C¹` solutions twisted along `H` by `φ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict`). At the level of kernels:

* for `H` of finite index, the kernel has, modulo `2`, the dimension of the sum over these `χ` of
  the twisted kernels on the torus
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`), the counterpart of
  `s' φ = ∏ s χ`. The untwisted case `φ = 0` is the statement above;
* if `φ` is not a restriction, the kernel has even dimension
  (`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`), the counterpart of
  `s' φ = +` (`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`);
* if restriction to `H` is injective, as for a cover of odd degree, the kernel of the twist by the
  restriction of `χ` has the dimension of the kernel of the twist by `χ` on the torus modulo `2`
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_injective`), the counterpart of
  `TauCeti.coverTwistSign_domRestrict_of_injective`;
* for every `H`, if the twist by `φ` is nondegenerate on the cover, so is the twist by every `χ`
  restricting to `φ` on the torus (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_eq_map`).

The determinant signs of these operators are not compared here. For double covers the kernels
split exactly
(`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker_of_domRestrict`).

As in the double cover file, the coefficients are given on each torus, with the relations between
their lifts to the plane as hypotheses.

## Main definitions

* `TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict`: the kernel of a twisted
  operator on a cover as twisted `C¹` solutions on the plane.

## Main results

* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_le`: an injective realization on a finite
  cover forces an injective realization on the torus.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_odd_index`: on a cover of odd degree
  the kernel has the dimension of the kernel on the torus modulo `2`.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`: on a cover of any finite
  degree the kernel of the operator twisted by `φ` has, modulo `2`, the total dimension of the
  twisted kernels on the torus over the sign characters restricting to `φ`; for `φ = 0`,
  `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum`.
* `TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map`: the twists of a finite cover that
  are not pulled back from the torus have even-dimensional kernels.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_injective`: twisted kernels on covers on
  which restriction of sign characters is injective.
* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_eq_map`: nondegeneracy of twisted operators
  descends from covers.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν'' μ'' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν'') (hμ'' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ'')

/-- **Nondegeneracy descends from covers.** Let `Λ' ⊆ Λ`, so that `ℂ ⧸ Λ'` covers the torus
`ℂ ⧸ Λ`, and let the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on
`ℂ ⧸ Λ`. For `p > 1`, if the realization of the pulled-back operator on `ℂ ⧸ Λ'` is injective,
so is the realization on `ℂ ⧸ Λ`. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_of_le (hΛ : Λ' ≤ Λ)
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z) (hμ''_eq : ∀ z : ℂ, μ'' z = μ z) (hp : 1 < p)
    (h : (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥) :
    (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, funext hν''_eq, funext hμ''_eq] at h
  rw [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot]
  -- A solution periodic along `Λ` is periodic along `Λ'`.
  refine eq_bot_mono (inf_le_inf_right _ fun v hv ↦ ?_) h
  exact mem_signTwisted_zero.2 fun g z ↦ mem_signTwisted_zero.1 hv ⟨g, hΛ g.property⟩ z

/-- **The kernel on a cover of odd degree.** Let `Λ' ⊆ Λ` have odd index, so that `ℂ ⧸ Λ'` is a
cover of the torus `ℂ ⧸ Λ` of odd degree, and let the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be
pulled back from `ν`, `μ` on `ℂ ⧸ Λ`. For `1 < p < ∞`, the kernels of the realizations on
`ℂ ⧸ Λ` and of the pulled-back operator on `ℂ ⧸ Λ'` have the same dimension modulo `2`. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_modEq_of_odd_index (hΛ : Λ' ≤ Λ)
    (hodd : Odd (Λ'.relIndex Λ)) (hν''_eq : ∀ z : ℂ, ν'' z = ν z)
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (torusCauchyRiemannSobolevL A hν hμ p).ker ≡
      finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker [MOD 2] := by
  -- `Λ'` is the image of the subgroup `Λ' ∩ Λ` of `Λ`, whose index is the relative index.
  obtain ⟨H, rfl, hH⟩ : ∃ H : AddSubgroup Λ, Λ' = H.map Λ.subtype ∧ Odd H.index :=
    ⟨Λ'.addSubgroupOf Λ, by rw [AddSubgroup.addSubgroupOf_map_subtype, inf_of_le_left hΛ], hodd⟩
  -- The periodic maps along the image of `H` are those along `H`, twisted by the trivial sign.
  have hz : (0 : Λ →+ ZMod 2).domRestrict H = 0 := by ext; simp
  have e' := kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp
  rw [funext hν''_eq, funext hμ''_eq, signTwisted_subtype_map_zero, ← hz] at e'
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A' hν'' hμ'' p hp hp_top).finite_ker
  have := Module.Finite.equiv e'
  rw [(kerTorusCauchyRiemannSobolevLEquiv A hν hμ hp).finrank_eq, e'.finrank_eq]
  exact finrank_signTwisted_inf_modEq_of_odd_index
    (fun g _ hv ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g hv) hH

/-! ### Twisted operators on finite covers -/

section Twisted

open Complex
open scoped Real

variable {H : AddSubgroup Λ} {φ : H →+ ZMod 2}

omit [DiscreteTopology Λ] in
/-- **The kernel of a twisted operator on a cover, in its phase frame.** Let `H` be a subgroup of
`Λ` with image `Λ'`, so that `ℂ ⧸ Λ'` covers the torus `ℂ ⧸ Λ`, and let `c` be a real linear form
lifting a sign character `φ` of `H`, `exp (2π i c ω) = (-1) ^ φ ω` on `H`. Let the coefficients on
`ℂ ⧸ Λ'` be those of `∂bar + ν₀ + μ₀ conj` in the phase frame `e_c`:
`ν'' = ν₀ + π i (c 1 + i c i)` and `μ'' = μ₀ e_(-2c)` on `ℂ`. For `p > 1`, the kernel of the
realization on `ℂ ⧸ Λ'` is linearly equivalent, by lifting and multiplying by `e_c`, to the `C¹`
solutions of `∂bar v + ν₀ v + μ₀ conj v = 0` twisted along `H` by `φ`. For `H = Λ` this is
`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`. -/
def kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict (hΛ' : Λ' = H.map Λ.subtype)
    (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν'' z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ'' z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≃ₗ[ℝ]
      ↥(signTwisted ℝ (Λ.subtype.domRestrict H) φ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀) :=
  (kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp).trans
    ((LinearEquiv.ofEq _ _ (by subst hΛ'; rw [signTwisted_subtype_map_zero, funext hν₀,
      funext hμ₀])).trans (phaseContDiffKernelEquiv c hc ν₀ μ₀))

omit [DiscreteTopology Λ] in
@[simp]
theorem coe_kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict_apply
    (hΛ' : Λ' = H.map Λ.subtype) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν'' z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ'' z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p)
    (w : (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker) :
    (kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c hc hν₀ hμ₀ hp w :
      ℂ → ℂ) = linearPhase c * kerTorusCauchyRiemannSobolevLLift A' hν'' hμ'' hp w := by
  simp [kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict]

omit [DiscreteTopology Λ] in
/-- **The kernel of a twisted operator on a finite cover.** Let `H` be a subgroup of finite index
of `Λ` with image `Λ'`, so that `ℂ ⧸ Λ'` is a finite cover of the torus `ℂ ⧸ Λ`, and let `φ` be a
sign character of `H`, lifted by a real linear form `c`. Let the coefficients `ν''`, `μ''` on
`ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj` in the phase frame `e_c`. For
`p > 1`, the kernel of their realization on `ℂ ⧸ Λ'`, the normal operator of the cover twisted by
`φ`, has, modulo `2`, the dimension of the sum, over the sign characters `χ` of `Λ` restricting to
`φ`, of the spaces of `C¹` solutions of `∂bar v + ν v + μ conj v = 0` twisted by `χ`. These are
the kernels of the realizations on `ℂ ⧸ Λ` of the operators twisted by `χ`, in phase frames
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`). This is the kernel-level counterpart of
the signs of a cover, `s' φ = ∏ s χ` over the same `χ` (`TauCeti.coverTwistSign_domRestrict`). -/
theorem finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map [H.FiniteIndex]
    (hΛ' : Λ' = H.map Λ.subtype) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≡
      ∑ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ},
        finrank ℝ ↥(signTwisted ℝ Λ.subtype χ ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) [MOD 2] := by
  -- The twisted solutions are finite-dimensional: at `p = 2` they are the kernel of a Fredholm
  -- realization.
  have := (isFredholm_torusCauchyRiemannSobolevL A' hν'' hμ'' 2 ENNReal.one_lt_two
    ENNReal.ofNat_ne_top).finite_ker
  have := Module.Finite.equiv (kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ''
    hΛ' c hc hν''_eq hμ''_eq ENNReal.one_lt_two)
  rw [(kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c hc hν''_eq
    hμ''_eq hp).finrank_eq]
  exact finrank_signTwisted_domRestrict_inf_modEq_finsum
    (fun g _ hv ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g hv) H φ

omit [DiscreteTopology Λ] in
/-- **The kernel on a finite cover.** Let `Λ' ⊆ Λ` have finite index, so that `ℂ ⧸ Λ'` is a finite
cover of the torus `ℂ ⧸ Λ`, and let the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be pulled back from
`ν`, `μ` on `ℂ ⧸ Λ`. For `p > 1`, the kernel of the realization of the pulled-back operator on
`ℂ ⧸ Λ'` has, modulo `2`, the dimension of the sum, over the sign characters `χ` of `Λ` trivial on
`Λ'`, of the spaces of `C¹` solutions of `∂bar v + ν v + μ conj v = 0` twisted by `χ`. The term of
`χ = 0` is the kernel of the realization on `ℂ ⧸ Λ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`), and the term of `χ` is the kernel of the
realization of the operator twisted by `χ` in a phase frame of `χ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`). This is the untwisted case `φ = 0` of
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum (hΛ : Λ' ≤ Λ)
    [(Λ'.addSubgroupOf Λ).FiniteIndex] (hν''_eq : ∀ z : ℂ, ν'' z = ν z)
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z) (hp : 1 < p) :
    finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≡
      ∑ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict (Λ'.addSubgroupOf Λ) = 0},
        finrank ℝ ↥(signTwisted ℝ Λ.subtype χ ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) [MOD 2] :=
  -- The periodic maps along `Λ'` are those twisted by `0` along the subgroup `Λ' ∩ Λ` of `Λ`, in
  -- the trivial phase frame.
  finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map A' hν'' hμ''
    (by rw [AddSubgroup.addSubgroupOf_map_subtype, inf_of_le_left hΛ]) 0 (by simp)
    (by simp [hν''_eq]) (by simp [hμ''_eq, linearPhase_apply]) hp

omit [DiscreteTopology Λ] in
/-- **Twists of a finite cover that are not pulled back have even kernels.** In the setting of
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`, if the sign character `φ`
of the finite cover is not the restriction of a sign character of `Λ`, the kernel of the
realization on `ℂ ⧸ Λ'` of the operator twisted by `φ` has even dimension. This is the
kernel-level counterpart of the sign `+` of such a twist
(`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`). -/
theorem even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map [H.FiniteIndex]
    (hΛ' : Λ' = H.map Λ.subtype) (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H ≠ φ) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (hp : 1 < p) :
    Even (finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker) := by
  have h := finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map A' hν'' hμ'' hΛ' c hc
    hν''_eq hμ''_eq hp
  rw [show {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ} = ∅ from
    Set.eq_empty_of_forall_notMem fun χ hχ ↦ hφ χ hχ, finsum_mem_empty] at h
  exact Nat.even_iff.2 h

/-- **Twists of a finite cover on which restriction is injective.** In the setting of
`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map`, suppose that no nonzero
sign character of `Λ` vanishes on `H`, as for a cover of odd degree, and that `φ` is the restriction
of a sign character `χ` of `Λ`. Let `νc`, `μc` be the coefficients of `∂bar + ν + μ conj` in the
phase frame `e_d` of a lift `d` of `χ`. Then the kernels of the realizations of the twisted
operators, by `φ` on `ℂ ⧸ Λ'` and by `χ` on `ℂ ⧸ Λ`, have the same dimension modulo `2`. This is
the kernel-level counterpart of `TauCeti.coverTwistSign_domRestrict_of_injective`. -/
theorem finrank_ker_torusCauchyRiemannSobolevL_modEq_of_injective [H.FiniteIndex]
    {νc μc : ℂ ⧸ Λ → ℂ} (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc)
    (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc) (hΛ' : Λ' = H.map Λ.subtype)
    (hH : Function.Injective (AddMonoidHom.domRestrictHom H (ZMod 2))) {χ : Λ →+ ZMod 2}
    (hχ : χ.domRestrict H = φ) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (d : ℂ →L[ℝ] ℝ)
    (hd : ∀ g, cexp (2 * π * I * d (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (d 1 + I * d I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • d) z) (hp : 1 < p) :
    finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≡
      finrank ℝ (torusCauchyRiemannSobolevL A hνc hμc p).ker [MOD 2] := by
  -- `χ` is the only sign character of `Λ` restricting to `φ`.
  have hset : {χ' : Λ →+ ZMod 2 | χ'.domRestrict H = φ} = {χ} := by
    ext χ'
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← hχ, ← AddMonoidHom.domRestrictHom_apply,
      ← AddMonoidHom.domRestrictHom_apply, hH.eq_iff]
  have h := finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum_of_eq_map A' hν'' hμ'' hΛ' c hc
    hν''_eq hμ''_eq hp
  rwa [hset, finsum_mem_singleton, ← (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc d
    hd hνc_eq hμc_eq hp).finrank_eq] at h

/-- **Nondegeneracy of twisted operators descends from covers.** Let `H` be a subgroup of `Λ` with
image `Λ'`, `φ` a sign character of `H` and `χ` a sign character of `Λ` restricting to `φ`. Let
the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be those of the pulled-back operator `∂bar + ν + μ conj`
in the phase frame `e_c` of a lift `c` of `φ`, and `νc`, `μc` those on `ℂ ⧸ Λ` in the phase frame
`e_d` of a lift `d` of `χ`. For `p > 1`, if the realization on `ℂ ⧸ Λ'` of the operator twisted by
`φ` is injective, so is the realization on `ℂ ⧸ Λ` of the operator twisted by `χ`: a solution
twisted by `χ` along `Λ` is twisted by `φ` along `H`. -/
theorem ker_torusCauchyRiemannSobolevL_eq_bot_of_eq_map {νc μc : ℂ ⧸ Λ → ℂ}
    (hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νc) (hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μc)
    (hΛ' : Λ' = H.map Λ.subtype) {χ : Λ →+ ZMod 2} (hχ : χ.domRestrict H = φ) (c : ℂ →L[ℝ] ℝ)
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype.domRestrict H g)) = (((-1 : ℤˣ) ^ φ g : ℤˣ) : ℂ))
    (hν''_eq : ∀ z : ℂ, ν'' z = ν z + π * I * (c 1 + I * c I))
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z * linearPhase (-2 • c) z) (d : ℂ →L[ℝ] ℝ)
    (hd : ∀ g, cexp (2 * π * I * d (Λ.subtype g)) = (((-1 : ℤˣ) ^ χ g : ℤˣ) : ℂ))
    (hνc_eq : ∀ z : ℂ, νc z = ν z + π * I * (d 1 + I * d I))
    (hμc_eq : ∀ z : ℂ, μc z = μ z * linearPhase (-2 • d) z) (hp : 1 < p)
    (h : (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker = ⊥) :
    (torusCauchyRiemannSobolevL A hνc hμc p).ker = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquivSignTwistedDomRestrict A' hν'' hμ'' hΛ' c hc hν''_eq hμ''_eq
      hp).toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot] at h
  rw [← Submodule.subsingleton_iff_eq_bot,
    (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hνc hμc d hd hνc_eq hμc_eq
      hp).toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot]
  refine eq_bot_mono (inf_le_inf_right _ ?_) h
  rw [← hχ]
  exact signTwisted_le_signTwisted_domRestrict H

end Twisted

end TauCeti
