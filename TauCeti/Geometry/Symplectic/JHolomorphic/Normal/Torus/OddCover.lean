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
  dimensions when the torus is replaced by a cover of odd degree, as for the twists of a double
  cover that are not pulled back from the torus
  (`TauCeti.even_finrank_ker_torusCauchyRiemannSobolevL_of_eq_map_ker`).
* **Covers of any finite degree.** If `Λ'` has finite index in `Λ`, then for `1 < p < ∞` the kernel
  of the realization on `ℂ ⧸ Λ'` has, modulo `2`, the dimension of the sum over the sign characters
  `χ` of `Λ` trivial on `Λ'` of the spaces of `C¹` solutions on the plane twisted by `χ`
  (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum`,
  from `TauCeti.finrank_signTwisted_domRestrict_inf_modEq_finsum`). These are the kernels of the
  realizations on `ℂ ⧸ Λ` of the operators twisted by the `χ`, in phase frames.

As in the double cover file, the coefficients are given on each torus, with the relations between
their lifts to the plane as hypotheses.

## Main results

* `TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_le`: an injective realization on a finite
  cover forces an injective realization on the torus.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_odd_index`: on a cover of odd degree
  the kernel has the dimension of the kernel on the torus modulo `2`.
* `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum`: on a cover of any finite degree
  the kernel has, modulo `2`, the total dimension of the twisted kernels on the torus over the sign
  characters trivial on the cover.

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

omit [DiscreteTopology Λ] in
/-- **The kernel on a finite cover.** Let `Λ' ⊆ Λ` have finite index, so that `ℂ ⧸ Λ'` is a finite
cover of the torus `ℂ ⧸ Λ`, and let the coefficients `ν''`, `μ''` on `ℂ ⧸ Λ'` be pulled back from
`ν`, `μ` on `ℂ ⧸ Λ`. For `1 < p < ∞`, the kernel of the realization of the pulled-back operator on
`ℂ ⧸ Λ'` has, modulo `2`, the dimension of the sum, over the sign characters `χ` of `Λ` trivial on
`Λ'`, of the spaces of `C¹` solutions of `∂bar v + ν v + μ conj v = 0` twisted by `χ`. The term of
`χ = 0` is the kernel of the realization on `ℂ ⧸ Λ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`), and the term of `χ` is the kernel of the
realization of the operator twisted by `χ` in a phase frame of `χ`
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`). -/
theorem finrank_ker_torusCauchyRiemannSobolevL_modEq_finsum (hΛ : Λ' ≤ Λ)
    [(Λ'.addSubgroupOf Λ).FiniteIndex] (hν''_eq : ∀ z : ℂ, ν'' z = ν z)
    (hμ''_eq : ∀ z : ℂ, μ'' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker ≡
      ∑ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict (Λ'.addSubgroupOf Λ) = 0},
        finrank ℝ ↥(signTwisted ℝ Λ.subtype χ ⊓
          contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z)) [MOD 2] := by
  -- The periodic maps along `Λ'` are those along the subgroup `Λ' ∩ Λ` of `Λ`.
  have hmap : (Λ'.addSubgroupOf Λ).map Λ.subtype = Λ' := by
    rw [AddSubgroup.addSubgroupOf_map_subtype, inf_of_le_left hΛ]
  have hsub : signTwisted ℝ Λ'.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) =
      signTwisted ℝ (Λ.subtype.domRestrict (Λ'.addSubgroupOf Λ)) 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) := by
    rw [← signTwisted_subtype_map_zero, hmap]
  have e' := kerTorusCauchyRiemannSobolevLEquiv A' hν'' hμ'' hp
  rw [funext hν''_eq, funext hμ''_eq] at e'
  have e := e'.trans (LinearEquiv.ofEq _ _ hsub)
  have : FiniteDimensional ℝ (torusCauchyRiemannSobolevL A' hν'' hμ'' p).ker :=
    (isFredholm_torusCauchyRiemannSobolevL A' hν'' hμ'' p hp hp_top).finite_ker
  have := Module.Finite.equiv e
  rw [e.finrank_eq]
  exact finrank_signTwisted_domRestrict_inf_modEq_finsum
    (fun g _ hv ↦ translate_mem_contDiffCauchyRiemannKernel_quotientMk ν μ g hv) _ 0

end TauCeti
