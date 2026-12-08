/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.OddOrder
import TauCeti.Analysis.Fredholm.Involution
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DbarKernel
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FiniteCover
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation

/-!
# Determinant signs of the normal operator of a torus on its covers of odd degree

Let `C = ℂ ⧸ Λ` be a torus, for a full lattice `Λ`, and `D = ∂bar + ν + μ conj` the normal
Cauchy–Riemann operator of an embedded pseudoholomorphic torus in a `Λ`-periodic unitary frame of
its normal line. In Taubes's count of pseudoholomorphic curves a square-zero torus may occur with
multiplicity, and its contribution is read off the twisted determinant signs
(`TauCeti.torusTwistSign`) of the normal operators of its finite unbranched covers. A subgroup
`Λ' ⊆ Λ` of finite index defines the cover `C' = ℂ ⧸ Λ'`, whose normal operator is `D` pulled back.
When the index is odd, restriction of sign characters `Λ → ℤ/2` to `Λ'` is a bijection, and the
signs that the splitting of the flat bundles along the cover prescribes are `s'(χ|Λ') = s(χ)`
(`TauCeti.coverTwistSign_domRestrict_of_odd_index`). This file proves that the determinant signs
satisfy this law.

* **Covers of odd degree.** For `Λ'` of odd index in `Λ`, coefficients `ν'`, `μ'` pulled back from
  `ν`, `μ` and `1 < p < ∞`, if the realization of `∂bar + ν' + μ' conj` on `C'` is bijective, its
  determinant sign is that of `D` on `C`
  (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_odd_relIndex`).
* **Twisted signs.** For a sign character `χ` of `Λ` whose restriction to `Λ'` is a nondegenerate
  twist of `C'`, `s'(χ|Λ') = s(χ)` (`TauCeti.torusTwistSign_comp_inclusion_of_odd_relIndex`): in
  the phase frame of a lift of `χ`, the twisted operator of `C'` is pulled back from the twisted
  operator of `C`. The kernel-level counterpart is
  `TauCeti.finrank_ker_torusCauchyRiemannSobolevL_modEq_of_injective`.

**Cyclic covers.** Suppose first that the fibres of `C' → C` are the orbits of the translation by
the class `a` of a lattice vector, with `n • a = 0` for an odd `n`. The deck translation `σ` acts on
the Sobolev sections and `(0,1)`-forms of `C'` with `σ ^ n = 1`
(`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_nsmul`, `TauCeti.torusZeroOneTranslateL_nsmul`),
commuting with multiplication by `i`, with `∂bar` and with the operator `B` of `C'`. Its cyclic
reflection `τ = 2 e(σ) - 1` (`TauCeti.cyclicReflectionPoly`) is an involution whose `1`-eigenspace
consists of the vectors fixed by `σ`
(`TauCeti.eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace`), the pullbacks from `C`; on its
`-1`-eigenspace `f(σ)` (`TauCeti.cyclicComplexStructurePoly`) is a complex structure commuting with
both operators. Read from the complex-linear reference `∂bar`
(`TauCeti.torusCanonicalDetLineOrientation_eq_canonicalDetLineOrientation_zero`), the determinant
sign of `B` is then that of its restriction to the pullbacks
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`),
provided `∂bar` and `B` are bijective on the `-1`-eigenspaces. For `B` this follows from its
bijectivity. For `∂bar` it holds because its kernel and cokernel have real dimension two on both
tori and its restriction to the pullbacks is conjugate to `∂bar` on `C`
(`ContinuousLinearMap.bijective_restrictEigenspace_neg_one_of_comp_eq`). Through the pullbacks the
restriction of `B` is the operator of `C`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`).

**General covers of odd degree.** With a basis `ω₁, ω₂` of `Λ`, the cover factors as
`ℂ ⧸ Λ' → ℂ ⧸ (Λ' + ℤ ω₁) → ℂ ⧸ Λ`, two cyclic covers whose deck translations are the classes of
`ω₁` and `ω₂`, of order dividing the odd index. Nondegeneracy descends from `C'` to the intermediate
torus (`TauCeti.ker_torusCauchyRiemannSobolevL_eq_bot_of_le`).

The nondegeneracy of the operator of the cover is a hypothesis: at a degenerate twist the
determinant sign of the cover is `0`.

## Main results

* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_odd_relIndex`: the determinant sign of
  the pulled-back operator on a cover of odd degree is that of the operator on the torus.
* `TauCeti.torusTwistSign_comp_inclusion_of_odd_relIndex`: the twisted determinant signs of a cover
  of odd degree at restricted characters, `s'(χ|Λ') = s(χ)`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (orientations of determinant lines through
  the complex-linear part).
-/

public section

noncomputable section

open Bundle MeasureTheory Complex Module Module.End Polynomial ContinuousLinearMap
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

/-! ### Cyclic covers -/

/-- **The pullbacks along a cyclic cover are the fixed vectors of the deck translation.** If the
fibres of `ℂ ⧸ Λ' → ℂ ⧸ Λ` are the orbits of the translation by `a`, the pulled-back Sobolev
sections and `(0,1)`-forms are those fixed by the translation by `a`. -/
private theorem range_pullback_eq_eigenspace_of_cyclic (hΛ : Λ' ≤ Λ) {a : ℂ ⧸ Λ'}
    (hqa : AddSubgroup.quotientMapOfLE hΛ a = 0)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      ∃ k : ℕ, k • a + x = x') :
    LinearMap.range (SobolevSection.compLocalDiffeomorphL A' A _
        (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞))
        (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1 :
        SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A' volume p 1) =
      eigenspace (SobolevSection.compDiffeomorphL A' A'
        (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 :
        Module.End ℝ (SobolevSection A' volume p 1)) 1 ∧
    LinearMap.range (torusZeroOneCoverL hΛ A A' p 0 :
        zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A' volume p 0) =
      eigenspace (torusZeroOneTranslateL A' p 0 a :
        Module.End ℝ (zeroOneSobolevSections A' volume p 0)) 1 := by
  refine ⟨?_, ?_⟩
  · -- The deck transformations are the translations by the multiples of `a`.
    ext w
    rw [SobolevSection.mem_range_compLocalDiffeomorphL_iff _ _
      (g := fun k : ℕ ↦ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ (k • a))
      (fun k x ↦ by
        rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
        induction k generalizing x with
        | zero => rw [zero_nsmul, zero_add]
        | succ k ih =>
          rw [succ_nsmul, add_assoc, ih, AddSubgroup.quotientMapOfLE_add, hqa, zero_add])
      (fun x x' h ↦ (hfib x x' h).imp fun k hk ↦ by
        rw [Diffeomorph.constVAdd_apply, vadd_eq_add, hk]),
      mem_eigenspace_iff, one_smul]
    simp_rw [SobolevSection.compDiffeomorphL_constVAdd_nsmul]
    refine ⟨fun h ↦ by simpa using h 1, fun h k ↦ ?_⟩
    rw [pow_apply_eq_iterate]
    exact Function.IsFixedPt.iterate h k
  · ext w
    rw [mem_range_torusZeroOneCoverL_iff, mem_eigenspace_iff, one_smul,
      ContinuousLinearMap.coe_coe]
    refine ⟨fun h ↦ h a hqa, fun h b hb ↦ ?_⟩
    -- A deck transformation is the translation by a multiple of `a`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, k • a = b := by
      obtain ⟨k, hk⟩ := hfib 0 b
        (by rw [hb, ← QuotientAddGroup.mk_zero, AddSubgroup.quotientMapOfLE_apply_mk]; rfl)
      exact ⟨k, by simpa using hk⟩
    rw [torusZeroOneTranslateL_nsmul, pow_apply_eq_iterate]
    exact Function.IsFixedPt.iterate h k

/-- On a cover of a torus by a torus, translation by a deck transformation `a` of order dividing
`n` is an endomorphism of order dividing `n` of the Sobolev sections and of the `(0,1)`-forms. -/
private theorem pow_compDiffeomorphL_constVAdd_eq_one {a : ℂ ⧸ Λ'} {n : ℕ} (hna : n • a = 0) :
    SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 ^ n = 1 ∧
      torusZeroOneTranslateL A' p 0 a ^ n = 1 := by
  rw [← SobolevSection.compDiffeomorphL_constVAdd_nsmul, ← torusZeroOneTranslateL_nsmul, hna,
    Diffeomorph.constVAdd_zero, SobolevSection.compDiffeomorphL_refl, torusZeroOneTranslateL_zero]
  exact ⟨rfl, rfl⟩

omit [Fact (1 ≤ p)] in
/-- The kernel and the cokernel of `∂bar` on a torus `ℂ ⧸ Λ`, for a full lattice given as an
additive subgroup, have real dimension two (`TauCeti.finrank_ker_torusCauchyRiemannSobolevL_zero`,
`TauCeti.finrank_cokernel_torusCauchyRiemannSobolevL_zero`). -/
private theorem finrank_ker_dbar_eq_two_and_finrank_coker_dbar_eq_two [Fact (1 ≤ p)]
    (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    finrank ℝ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).ker = 2 ∧
    finrank ℝ (_ ⧸ (torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).range) = 2 := by
  -- The lemmas are stated for `ℤ`-submodules of `ℂ`.
  obtain ⟨L, rfl⟩ : ∃ L : Submodule ℤ ℂ, L.toAddSubgroup = Λ :=
    ⟨Λ.toIntSubmodule, AddSubgroup.toIntSubmodule_toAddSubgroup Λ⟩
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology L.toAddSubgroup)
  have : IsZLattice ℝ L := ⟨by
    have h := (‹IsZLattice ℝ L.toAddSubgroup.toIntSubmodule›).span_top
    rwa [Submodule.toAddSubgroup_toIntSubmodule] at h⟩
  exact ⟨finrank_ker_torusCauchyRiemannSobolevL_zero A hp,
    finrank_cokernel_torusCauchyRiemannSobolevL_zero A hp hp_top⟩

/-- **`∂bar` off the pullbacks.** Let `τE`, `τF` be involutions of the Sobolev sections and
`(0,1)`-forms on `ℂ ⧸ Λ'`, commuting with `∂bar`, whose `1`-eigenspaces are the pullbacks from
`ℂ ⧸ Λ`, for full lattices `Λ' ≤ Λ`. Then the realization of `∂bar` on `ℂ ⧸ Λ'` is bijective on
the `-1`-eigenspaces: its kernel and cokernel have real dimension two on `ℂ ⧸ Λ'` and on `ℂ ⧸ Λ`,
and its restriction to the `1`-eigenspaces is conjugate, through the pullbacks, to `∂bar` on
`ℂ ⧸ Λ` (`ContinuousLinearMap.bijective_restrictEigenspace_neg_one_of_comp_eq`). -/
private theorem bijective_restrictEigenspace_neg_one_dbar [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ)
    {τE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {τF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hτE : Function.Involutive τE) (hτF : Function.Involutive τF)
    (hAτ : (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).comp τE = τF.comp (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0)
        (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p))
    (hE : LinearMap.range (SobolevSection.compLocalDiffeomorphL A' A _
        (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞))
        (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1 :
        SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A' volume p 1) =
      eigenspace (τE : Module.End ℝ (SobolevSection A' volume p 1)) 1)
    (hF : LinearMap.range (torusZeroOneCoverL hΛ A A' p 0 :
        zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A' volume p 0) =
      eigenspace (τF : Module.End ℝ (zeroOneSobolevSections A' volume p 0)) 1)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Bijective ((torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).restrictEigenspace hAτ (-1)) := by
  have hP := SobolevSection.compLocalDiffeomorphL_injective (A := A') (B := A) (μ := volume)
    (p := p) (k := 1)
    (hf := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞))
    (hfs := AddSubgroup.quotientMapOfLE_surjective hΛ)
  have hDP := torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE (A := A)
    (A' := A') (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) (ν' := fun _ ↦ 0) (μ' := fun _ ↦ 0) hΛ
    contMDiff_const contMDiff_const contMDiff_const contMDiff_const (fun _ ↦ rfl) (fun _ ↦ rfl)
    hp_top
  have hDF := isFredholm_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
    contMDiff_const contMDiff_const p hp hp_top
  have := hDF.finite_ker
  have := hDF.finite_coker
  -- On both tori the kernel and the cokernel of `∂bar` have real dimension two.
  obtain ⟨hk, hc⟩ := finrank_ker_dbar_eq_two_and_finrank_coker_dbar_eq_two Λ' A' hp hp_top
  obtain ⟨hk₀, hc₀⟩ := finrank_ker_dbar_eq_two_and_finrank_coker_dbar_eq_two Λ A hp hp_top
  exact bijective_restrictEigenspace_neg_one_of_comp_eq _ hτE hτF hAτ hP
    (torusZeroOneCoverL_injective hΛ A A' p 0) hE hF hDP (hk.trans hk₀.symm) (hc.trans hc₀.symm)

include hν hμ in
/-- **The invariant part on a cover.** Let `τE`, `τF` be involutions of the Sobolev sections and
`(0,1)`-forms on `ℂ ⧸ Λ'`, commuting with multiplication by `i`, with `∂bar` and with the
realization of `∂bar + ν' + μ' conj`, whose `1`-eigenspaces are the pullbacks from `ℂ ⧸ Λ`, and let
`ν'`, `μ'` be pulled back from `ν`, `μ`. Then the determinant sign of the restriction to the
`1`-eigenspaces, read from `∂bar`, is the determinant sign of `∂bar + ν + μ conj` on `ℂ ⧸ Λ`: the
pullbacks identify the two operators
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq`). -/
private theorem detLineSign_restrictEigenspace_one_eq_detLineSign (hΛ : Λ' ≤ Λ)
    {τE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {τF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hτE : Function.Involutive τE) (hτF : Function.Involutive τF)
    (hJE : ∀ x, τE (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1 (τE x))
    (hJF : ∀ y, τF (zeroOneSobolevSections.almostComplexStructure A' volume p 0 y) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0 (τF y))
    (hAτ : (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).comp τE = τF.comp (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0)
        (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p))
    (hBτ : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp τE =
      τF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p))
    (hE : LinearMap.range (SobolevSection.compLocalDiffeomorphL A' A _
        (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞))
        (AddSubgroup.quotientMapOfLE_surjective hΛ) volume p 1 :
        SobolevSection A volume p 1 →ₗ[ℝ] SobolevSection A' volume p 1) =
      eigenspace (τE : Module.End ℝ (SobolevSection A' volume p 1)) 1)
    (hF : LinearMap.range (torusZeroOneCoverL hΛ A A' p 0 :
        zeroOneSobolevSections A volume p 0 →ₗ[ℝ] zeroOneSobolevSections A' volume p 0) =
      eigenspace (τF : Module.End ℝ (zeroOneSobolevSections A' volume p 0)) 1)
    (hqν : ∀ x, ν' x = ν (AddSubgroup.quotientMapOfLE hΛ x))
    (hqμ : ∀ x, μ' x = μ (AddSubgroup.quotientMapOfLE hΛ x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (((isComplexLinearMap_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) contMDiff_const
      p).restrictEigenspace hJE hJF hAτ 1).canonicalDetLineOrientation
        ((isFredholm_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
          contMDiff_const contMDiff_const p hp hp_top).restrictEigenspace_one hτE hτF hAτ)
        ((isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A' hν' p hμ'
          contMDiff_const contMDiff_const hp_top).restrictEigenspace_sub hAτ hBτ 1)).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  have hq := AddSubgroup.isLocalDiffeomorph_quotientMapOfLE Λ' hΛ (I := 𝓘(ℝ, ℂ)) (n := ∞)
  have hqs := AddSubgroup.quotientMapOfLE_surjective hΛ
  rw [torusCanonicalDetLineOrientation_eq_canonicalDetLineOrientation_zero]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_one_eq
    (J := SobolevSection.almostComplexStructure A' volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A' volume p 0)
    (J₀ := SobolevSection.almostComplexStructure A volume p 1)
    (J₀' := zeroOneSobolevSections.almostComplexStructure A volume p 0) hτE hτF hJE hJF
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) contMDiff_const p)
    (isFredholm_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A' hν' p hμ'
      contMDiff_const contMDiff_const hp_top) hAτ hBτ
    (isComplexLinearMap_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) contMDiff_const p)
    (isFredholm_torusCauchyRiemannSobolevL A (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A hν p hμ
      contMDiff_const contMDiff_const hp_top)
    (SobolevSection.compLocalDiffeomorphL_injective (A := A') (B := A) (hf := hq) (hfs := hqs))
    (torusZeroOneCoverL_injective hΛ A A' p 0) hE hF
    (SobolevSection.compLocalDiffeomorphL_almostComplexStructure (hf := hq) (hfs := hqs))
    (torusZeroOneCoverL_almostComplexStructure (h := hΛ))
    (torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE hΛ contMDiff_const
      contMDiff_const contMDiff_const contMDiff_const (fun _ ↦ rfl) (fun _ ↦ rfl) hp_top)
    (torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_quotientMapOfLE hΛ hν hμ hν' hμ' hqν hqμ
      hp_top)

/-- **The sign on a cover through its invariant part.** Let `τE`, `τF` be involutions of the
Sobolev sections and `(0,1)`-forms on `ℂ ⧸ Λ'` commuting with multiplication by `i`, with `∂bar`
and with the realization `B` of `∂bar + ν' + μ' conj`, and `KE`, `KF` maps commuting with them and
with the operators that square to `-1` on the `-1`-eigenspaces. If `∂bar` and `B` are bijective on
the `-1`-eigenspaces, the determinant sign of `B` is that of its restriction to the
`1`-eigenspaces, read from `∂bar`
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one`). -/
private theorem detLineSign_torusCanonicalDetLineOrientation_eq_restrictEigenspace_one
    {τE KE : SobolevSection A' volume p 1 →L[ℝ] SobolevSection A' volume p 1}
    {τF KF : zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0}
    (hτE : Function.Involutive τE) (hτF : Function.Involutive τF)
    (hJE : ∀ x, τE (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1 (τE x))
    (hJF : ∀ y, τF (zeroOneSobolevSections.almostComplexStructure A' volume p 0 y) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0 (τF y))
    (hAτ : (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).comp τE = τF.comp (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0)
        (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p))
    (hBτ : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp τE =
      τF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p))
    (hKτE : KE.comp τE = τE.comp KE) (hKτF : KF.comp τF = τF.comp KF)
    (hKE : ∀ x, τE x = -x → KE (KE x) = -x) (hKF : ∀ y, τF y = -y → KF (KF y) = -y)
    (hAK : (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p).comp KE = KF.comp (torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0)
        (μ := fun _ ↦ 0) contMDiff_const contMDiff_const p))
    (hBK : (torusCauchyRiemannSobolevL A' hν' hμ' p).comp KE =
      KF.comp (torusCauchyRiemannSobolevL A' hν' hμ' p))
    (hAc : Function.Bijective ((torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
      contMDiff_const contMDiff_const p).restrictEigenspace hAτ (-1)))
    (hBc : Function.Bijective ((torusCauchyRiemannSobolevL A' hν' hμ' p).restrictEigenspace hBτ
      (-1))) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (((isComplexLinearMap_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) contMDiff_const
        p).restrictEigenspace hJE hJF hAτ 1).canonicalDetLineOrientation
          ((isFredholm_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0)
            contMDiff_const contMDiff_const p hp hp_top).restrictEigenspace_one hτE hτF hAτ)
          ((isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A' hν' p
            hμ' contMDiff_const contMDiff_const hp_top).restrictEigenspace_sub hAτ hBτ
              1)).detLineSign := by
  rw [torusCanonicalDetLineOrientation_eq_canonicalDetLineOrientation_zero]
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_restrictEigenspace_one hτE
    hτF hJE hJF
    (isComplexLinearMap_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) contMDiff_const p)
    (isFredholm_torusCauchyRiemannSobolevL A' (ν := fun _ ↦ 0) (μ := fun _ ↦ 0) contMDiff_const
      contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub_torusCauchyRiemannSobolevL A' hν' p hμ'
      contMDiff_const contMDiff_const hp_top) hAτ hBτ hKτE hKτF hKE hKF hAK hBK hAc hBc

include hν hμ in
/-- **The determinant sign on an odd cyclic cover.** Let `ℂ ⧸ Λ' → ℂ ⧸ Λ` be a cover of tori whose
fibres are the orbits of the translation by `a`, of odd order dividing `n`, and let the
coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`. If the realization of
`∂bar + ν' + μ' conj` on the cover is bijective, its determinant sign is that of
`∂bar + ν + μ conj` on `ℂ ⧸ Λ`. Read from `∂bar`, the sign on the cover is that of its restriction
to the vectors fixed by the deck translation
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`), which the
pullbacks identify with the operator on `ℂ ⧸ Λ`. -/
private theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_cyclic
    [IsZLattice ℝ Λ.toIntSubmodule] [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ)
    {a : ℂ ⧸ Λ'} (hqa : AddSubgroup.quotientMapOfLE hΛ a = 0)
    (hfib : ∀ x x', AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x' →
      ∃ k : ℕ, k • a + x = x') {n : ℕ} (hn : Odd n) (hna : n • a = 0)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective (torusCauchyRiemannSobolevL A' hν' hμ' p)) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  obtain ⟨hσE, hσF⟩ := pow_compDiffeomorphL_constVAdd_eq_one (p := p) A' hna
  have hqa' (x : ℂ ⧸ Λ') : AddSubgroup.quotientMapOfLE hΛ (a + x) =
      AddSubgroup.quotientMapOfLE hΛ x := by
    rw [AddSubgroup.quotientMapOfLE_add, hqa, zero_add]
  have hqν := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hν'_eq
  have hqμ := AddSubgroup.apply_eq_apply_quotientMapOfLE hΛ hμ'_eq
  -- `∂bar` and the operator on the cover commute with the deck translation.
  have hAσ := torusCauchyRiemannSobolevL_comp_compDiffeomorphL (A := A') (ν := fun _ ↦ 0)
    (μ := fun _ ↦ 0) contMDiff_const contMDiff_const (a := a) (fun _ ↦ rfl) (fun _ ↦ rfl) hp_top
  have hBσ := torusCauchyRiemannSobolevL_comp_compDiffeomorphL (A := A') hν' hμ' (a := a)
    (fun x ↦ by rw [hqν, hqν, hqa']) (fun x ↦ by rw [hqμ, hqμ, hqa']) hp_top
  have hJE : ∀ x, SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a)
      volume p 1 (SobolevSection.almostComplexStructure A' volume p 1 x) =
      SobolevSection.almostComplexStructure A' volume p 1
        (SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 x) :=
    fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _
  have hJF := torusZeroOneTranslateL_almostComplexStructure (A := A') (p := p) (k := 0) a
  -- The vectors fixed by the deck translation are the pullbacks from `ℂ ⧸ Λ`.
  obtain ⟨hE, hF⟩ := range_pullback_eq_eigenspace_of_cyclic (p := p) A A' hΛ hqa hfib
  rw [← eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace hn.pos.ne' hσE] at hE
  rw [← eigenspace_aeval_cyclicReflectionPoly_one_eq_eigenspace hn.pos.ne' hσF] at hF
  -- The cyclic reflections `τ = 2 e(σ) - 1`, and the complex structures `K = f(σ)` on their
  -- `-1`-eigenspaces, which commute with them.
  have hKτE := ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map
    (aeval (SobolevSection.compDiffeomorphL A' A' (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p
      1))).eq
  have hKτF := ((Commute.all (cyclicComplexStructurePoly n) (cyclicReflectionPoly n)).map
    (aeval (torusZeroOneTranslateL A' p 0 a))).eq
  have hτE := involutive_aeval_cyclicReflectionPoly hσE
  have hτF := involutive_aeval_cyclicReflectionPoly hσF
  have hJτE := (SobolevSection.almostComplexStructure A' volume p 1).aeval_apply_comm hJE
    (cyclicReflectionPoly n)
  have hJτF := (zeroOneSobolevSections.almostComplexStructure A' volume p 0).aeval_apply_comm hJF
    (cyclicReflectionPoly n)
  have hAτ := comp_aeval_eq_aeval_comp hAσ (cyclicReflectionPoly n)
  have hBτ := comp_aeval_eq_aeval_comp hBσ (cyclicReflectionPoly n)
  -- Off the pullbacks, `∂bar` is bijective, and so is the operator, which is bijective.
  have hAc := bijective_restrictEigenspace_neg_one_dbar A A' hΛ hτE hτF hAτ hE hF hp hp_top
  have hBc := ((bijective_iff_bijective_restrictEigenspace_one_and_neg_one
    (torusCauchyRiemannSobolevL A' hν' hμ' p) hτE hτF hBτ).1 hb).2
  exact (detLineSign_torusCanonicalDetLineOrientation_eq_restrictEigenspace_one A' hν' hμ' hτE hτF
    hJτE hJτF hAτ hBτ hKτE hKτF (fun _ hx ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσE hx)
    (fun _ hy ↦ aeval_cyclicComplexStructurePoly_apply_apply hn hσF hy)
    (comp_aeval_eq_aeval_comp hAσ _) (comp_aeval_eq_aeval_comp hBσ _) hAc hBc hp hp_top).trans
    (detLineSign_restrictEigenspace_one_eq_detLineSign A A' hν hμ hν' hμ' hΛ hτE hτF hJτE hJτF hAτ
      hBτ hE hF hqν hqμ hp hp_top)

omit [DiscreteTopology Λ] [DiscreteTopology Λ'] in
/-- **The fibres of a cyclic cover.** If `Λ` is generated by `Λ' ⊆ Λ` and `v`, with `N • v ∈ Λ'`
for some `N ≠ 0`, the fibres of `ℂ ⧸ Λ' → ℂ ⧸ Λ` are the orbits of the translation by the class of
`v`. -/
private theorem exists_nsmul_add_eq_of_quotientMapOfLE_eq (hΛ : Λ' ≤ Λ) {v : ℂ}
    (hgen : ∀ g ∈ Λ, ∃ j : ℤ, g - j • v ∈ Λ') {N : ℕ} (hN : N ≠ 0) (hNv : N • v ∈ Λ')
    {x x' : ℂ ⧸ Λ'} (h : AddSubgroup.quotientMapOfLE hΛ x = AddSubgroup.quotientMapOfLE hΛ x') :
    ∃ k : ℕ, k • ((v : ℂ) : ℂ ⧸ Λ') + x = x' := by
  obtain ⟨g, rfl⟩ := AddSubgroup.exists_add_eq_of_quotientMapOfLE_eq hΛ h
  obtain ⟨j, hj⟩ := hgen g g.property
  -- The class of `g` is `j • [v]`, and `N • [v] = 0`, so it is `(j % N) • [v]`.
  have hg : ((g : ℂ) : ℂ ⧸ Λ') = j • ((v : ℂ) : ℂ ⧸ Λ') := by
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_iff_sub_mem]
    exact hj
  have hNa : (N : ℤ) • ((v : ℂ) : ℂ ⧸ Λ') = 0 := by
    rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hNv
  refine ⟨(j % N).toNat, ?_⟩
  rw [hg, add_comm, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN))]
  conv_rhs => rw [← Int.emod_add_mul_ediv j N, add_zsmul, mul_comm, mul_zsmul, hNa, zsmul_zero,
    add_zero]

include hν hμ in
/-- **The determinant sign on an odd cyclic cover, from the lattices.** If `Λ` is generated by
`Λ' ⊆ Λ` and a vector `v`, with `N • v ∈ Λ'` for an odd `N`, the cover `ℂ ⧸ Λ' → ℂ ⧸ Λ` is cyclic,
with deck translation the class of `v`, and a bijective pulled-back operator on `ℂ ⧸ Λ'` has the
determinant sign of the operator on `ℂ ⧸ Λ`. -/
private theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_odd_nsmul_mem
    [IsZLattice ℝ Λ.toIntSubmodule] [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {v : ℂ}
    (hv : v ∈ Λ) (hgen : ∀ g ∈ Λ, ∃ j : ℤ, g - j • v ∈ Λ') {N : ℕ} (hN : Odd N) (hNv : N • v ∈ Λ')
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective (torusCauchyRiemannSobolevL A' hν' hμ' p)) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign :=
  detLineSign_torusCanonicalDetLineOrientation_eq_of_cyclic A A' hν hμ hν' hμ' hΛ
    (a := ((v : ℂ) : ℂ ⧸ Λ'))
    (by rw [AddSubgroup.quotientMapOfLE_apply_mk, QuotientAddGroup.eq_zero_iff]; exact hv)
    (fun _ _ h ↦ exists_nsmul_add_eq_of_quotientMapOfLE_eq hΛ hgen hN.pos.ne' hNv h) hN
    (by rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hNv) hν'_eq hμ'_eq hp
    hp_top hb

include hν hμ in
/-- **The determinant sign on a cover of odd degree.** Let `Λ' ⊆ Λ` be a subgroup of odd index in a
full lattice, so that `ℂ ⧸ Λ'` is a cover of the torus `ℂ ⧸ Λ` of odd degree, and let the
coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`. For `1 < p < ∞`, if the
realization of `∂bar + ν' + μ' conj` on the cover is bijective, its determinant sign is that of
`∂bar + ν + μ conj` on `ℂ ⧸ Λ`.

With a basis `ω₁, ω₂` of `Λ` the cover factors through `ℂ ⧸ (Λ' + ℤ ω₁)` into two cyclic covers of
odd degree. On each, the deck translation has odd order, and the sign is that of the deck-invariant
part (`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_of_pow_eq_one`): the
complement of the pulled-back sections carries the complex structure `f(σ)` of
`TauCeti.cyclicComplexStructurePoly`, on which `∂bar` and the operator are bijective. -/
theorem detLineSign_torusCanonicalDetLineOrientation_of_odd_relIndex
    [IsZLattice ℝ Λ.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hodd : Odd (Λ'.relIndex Λ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hb : Function.Bijective (torusCauchyRiemannSobolevL A' hν' hμ' p)) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  have hN : Λ'.relIndex Λ ≠ 0 := hodd.pos.ne'
  have : IsZLattice ℝ Λ'.toIntSubmodule :=
    IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hN
  have hNmem (g : ℂ) (hg : g ∈ Λ) : Λ'.relIndex Λ • g ∈ Λ' :=
    AddSubgroup.mem_addSubgroupOf.1 (AddSubgroup.nsmul_index_mem (Λ'.addSubgroupOf Λ) ⟨g, hg⟩)
  -- A basis `ω₁, ω₂` of `Λ`, and the intermediate lattice `Λ₁ = Λ' + ℤ ω₁`.
  obtain ⟨L, hL⟩ := Λ.exists_periodPair_mem_iff_of_isZLattice
  have hω₁ : L.ω₁ ∈ Λ := (hL _).2 ⟨1, 0, by simp⟩
  have hω₂ : L.ω₂ ∈ Λ := (hL _).2 ⟨0, 1, by simp⟩
  set Λ₁ : AddSubgroup ℂ := Λ' ⊔ AddSubgroup.zmultiples L.ω₁
  have hΛ'₁ : Λ' ≤ Λ₁ := le_sup_left
  have hω₁₁ : L.ω₁ ∈ Λ₁ := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have hΛ₁ : Λ₁ ≤ Λ := sup_le hΛ (AddSubgroup.zmultiples_le.2 hω₁)
  have : DiscreteTopology Λ₁ := .of_subset ‹DiscreteTopology Λ› hΛ₁
  have : IsZLattice ℝ Λ₁.toIntSubmodule := IsZLattice.of_le (L₁ := Λ'.toIntSubmodule) hΛ'₁
  have hgen₁ (g : ℂ) (hg : g ∈ Λ₁) : ∃ j : ℤ, g - j • L.ω₁ ∈ Λ' := by
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hg
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨j, by simpa using hy⟩
  have hgen₂ (g : ℂ) (hg : g ∈ Λ) : ∃ j : ℤ, g - j • L.ω₂ ∈ Λ₁ := by
    obtain ⟨m, n, rfl⟩ := (hL g).1 hg
    refine ⟨n, ?_⟩
    simpa [← zsmul_eq_mul] using AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem_zmultiples L.ω₁ m)
  -- The pulled-back coefficients on `ℂ ⧸ Λ₁`, for any atlas.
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
  -- Nondegeneracy descends to `ℂ ⧸ Λ₁`.
  have hker : (torusCauchyRiemannSobolevL A' hν' hμ' p).ker = ⊥ := LinearMap.ker_eq_bot.2 hb.1
  have hb₁ := bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A₁ hν₁ hμ₁ hp hp_top
    (ker_torusCauchyRiemannSobolevL_eq_bot_of_le A₁ A' hν₁ hμ₁ hν' hμ' hΛ'₁
      (fun z ↦ (hν'_eq z).trans (hν₁_eq z).symm) (fun z ↦ (hμ'_eq z).trans (hμ₁_eq z).symm) hp
      hker)
  -- The two cyclic covers `ℂ ⧸ Λ' → ℂ ⧸ Λ₁ → ℂ ⧸ Λ` have deck translations of odd order.
  rw [detLineSign_torusCanonicalDetLineOrientation_eq_of_odd_nsmul_mem A₁ A' hν₁ hμ₁ hν' hμ' hΛ'₁
    hω₁₁ hgen₁ hodd (hNmem _ hω₁) (fun z ↦ (hν'_eq z).trans (hν₁_eq z).symm)
    (fun z ↦ (hμ'_eq z).trans (hμ₁_eq z).symm) hp hp_top hb]
  exact detLineSign_torusCanonicalDetLineOrientation_eq_of_odd_nsmul_mem A A₁ hν hμ hν₁ hμ₁ hΛ₁ hω₂
    hgen₂ hodd (hΛ'₁ (hNmem _ hω₂)) hν₁_eq hμ₁_eq hp hp_top hb₁

include hν hμ in
/-- **The twisted determinant signs of a cover of odd degree.** Let `Λ' ⊆ Λ` be a subgroup of odd
index in a full lattice, so that `ℂ ⧸ Λ'` is a cover of the torus `ℂ ⧸ Λ` of odd degree, and let the
coefficients `ν'`, `μ'` on `ℂ ⧸ Λ'` be pulled back from `ν`, `μ` on `ℂ ⧸ Λ`. For `1 < p < ∞` and a
sign character `χ` of `Λ` whose restriction to `Λ'` is a nondegenerate twist of the cover, the
twisted determinant sign of the cover at the restriction of `χ` is the twisted determinant sign of
the torus at `χ` (`TauCeti.torusTwistSign`):

`s'(χ|Λ') = s(χ)`.

On a cover of odd degree every sign character of `Λ'` is the restriction of exactly one sign
character of `Λ`, and this is the sign that `TauCeti.coverTwistSign` prescribes to it
(`TauCeti.coverTwistSign_domRestrict_of_odd_index`). In the phase frame of the chosen lift of `χ`,
the twisted operator of the cover is pulled back from the twisted operator of the torus, and the
untwisted comparison applies
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_odd_relIndex`). -/
theorem torusTwistSign_comp_inclusion_of_odd_relIndex [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) (hodd : Odd (Λ'.relIndex Λ))
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {χ : Λ →+ ZMod 2}
    (hχ : torusTwistSign A' hν' hμ' hp hp_top (χ.comp (AddSubgroup.inclusion hΛ)) ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top (χ.comp (AddSubgroup.inclusion hΛ)) =
      torusTwistSign A hν hμ hp hp_top χ := by
  -- The phase frame of the chosen lift `c` of `χ` serves on both tori.
  set c := signCharacterLift χ
  have hc₂ := cexp_neg_two_smul_signCharacterLift χ
  have hc₂' (g : Λ') : cexp (2 * π * I * (-2 • c) g) = 1 := hc₂ ⟨g, hΛ g.property⟩
  have hνc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν x + π * I * (c 1 + I * c I) :=
    hν.add contMDiff_const
  have hμc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ x * torusLinearPhase Λ (-2 • c) hc₂ x :=
    contDiff_mul.comp_contMDiff (hμ.prodMk_space (contMDiff_torusLinearPhase hc₂))
  have hν'c : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν' x + π * I * (c 1 + I * c I) :=
    hν'.add contMDiff_const
  have hμ'c : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ' x * torusLinearPhase Λ' (-2 • c) hc₂' x :=
    contDiff_mul.comp_contMDiff (hμ'.prodMk_space (contMDiff_torusLinearPhase hc₂'))
  have h' := torusTwistSign_eq_detLineSign A' hν' hμ' hp hp_top c
    (χ := χ.comp (AddSubgroup.inclusion hΛ)) (fun g ↦ cexp_signCharacterLift χ ⟨g, hΛ g.property⟩)
    hν'c hμ'c (fun _ ↦ rfl) (fun _ ↦ by rw [torusLinearPhase_mk])
  rw [h'] at hχ ⊢
  rw [torusTwistSign_eq_detLineSign A hν hμ hp hp_top c (cexp_signCharacterLift χ) hνc hμc
    (fun _ ↦ rfl) (fun _ ↦ by rw [torusLinearPhase_mk])]
  exact detLineSign_torusCanonicalDetLineOrientation_of_odd_relIndex A A' hνc hμc hν'c hμ'c hΛ hodd
    (fun z ↦ by simp only [hν'_eq])
    (fun z ↦ by rw [torusLinearPhase_mk, torusLinearPhase_mk, hμ'_eq]) hp hp_top
    (not_not.1 (mt (Module.Ray.detLineSign_eq_zero_iff _).2 hχ))

end TauCeti
