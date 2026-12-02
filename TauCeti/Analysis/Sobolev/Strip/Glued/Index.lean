/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.Topology.Algebra.Module.Complement
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Sobolev.Cylinder.Stabilizer
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Fredholm.StabilizedPerturbation

/-!
# The kernel and the index of glued operators over the strip

Let `S` be a space of sections `ξ : ℝ × ℝ → V` over the strip `ℝ × [0, 1]` with jets in `Lᵖ`,
`1 ≤ p < ∞`, invariant under translation in `s` and under multiplication by `C²` functions of `s`,
and let `jetClosure p S` be the closure of its jets, a Sobolev space `W^{1,p}`. The two examples
are the test sections of the strip with boundary values in two subspaces `F₀` and `F₁`, whose
closure is `W^{1,p}_F(ℝ × [0, 1], V)` (`TauCeti.StripSobolev.W1p F₀ F₁ p`), and the test sections
of the cylinder `ℝ × S¹`, whose closure is `W^{1,p}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.W1p V p`).

Let `D₁` and `D₂` be first-order operators `D ξ = M (ξ, ∂s ξ, ∂t ξ)` from `jetClosure p S` to
`Lᵖ(ℝ × [0, 1], W)`, with essentially bounded coefficient fields `M₁` and `M₂` whose ends match:
`M₁(s, t) → M(t)` as `s → +∞` and `M₂(s, t) → M(t)` as `s → -∞`. Gluing them along a neck of
length `2 R` gives the operator `D_R` of the coefficient field `M_R = gluedCoeff M₁ M₂ R`, equal to
`M₁(· + R, ·)` on `s < 0` and to `M₂(· - R, ·)` on `s ≥ 0`, on the same domain `jetClosure p S`:
the boundary conditions, or the periodicity in `t`, are those of the pieces. This file proves that
the index is additive under this gluing: for `p = 2`, if `D₁` and `D₂` are Fredholm, then so is
`D_R` for every sufficiently long neck, and

`ind D_R = ind D₁ + ind D₂`

(`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`).
For linearized Floer operators along trajectories this is the additivity of the index under the
catenation of trajectories at a common nondegenerate orbit; for linearized Cauchy–Riemann
operators along holomorphic strips with boundary on two Lagrangians, it is the additivity under
the catenation of strips at a common transverse chord, the boundary conditions being the tangent
spaces of the Lagrangians.

**Stabilized kernels.** The pieces need not be onto. Let `ιᵢ : Sᵢ → Lᵖ` be stabilizers whose
sections vanish near the glued ends and such that the stabilized operators
`Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` have bounded right inverses `Qᵢ`, and let `A_R` be the stabilized glued
operator `(ξ, σ₁, σ₂) ↦ D_R ξ + j_R (σ₁, σ₂)`, with the translated stabilizers
`j_R = gluedStabilizer ι₁ ι₂ R`. For long necks `A_R` has right inverses `Q` of norm at most
`4 (‖Q₁‖ + ‖Q₂‖)`
(`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`).
The main theorem
(`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`) compares
the kernels: when the kernels `Eᵢ` of `Aᵢ` are finite-dimensional, then for long necks the kernel
`E_R` of `A_R` is finite-dimensional, of dimension `dim E₁ + dim E₂`. The index additivity
follows, since a surjective stabilization by a finite-dimensional space `Λ` has index
`ind D + dim Λ` and kernel `E`, so that `ind D = dim E - dim Λ`
(`ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective`).
For `p = 2`, stabilizers made of test sections, which vanish for `|s|` large, exist for every
Fredholm piece (`ContinuousLinearMap.IsFredholm.exists_le_testSectionLp_isTopCompl`). The kernel
comparison, the gluing isomorphism and the exact sequence below hold for every finite `p`.

The two inequalities between `dim E_R` and `dim E₁ + dim E₂` come from two injective linear maps.
Write `β = neckCutoff (-(2 / R))` for the cutoff equal to `1` on `s ≤ 0` and to `0` on `s ≥ R / 2`.

* **Cutting.** An element `(ξ, σ₁, σ₂)` of `E_R` is cut into the pieces `((β ξ)(· - R, ·), σ₁)`
  and `(((1 - β) ξ)(· + R, ·), σ₂)`, translated back to the pieces. They nearly lie in the kernels
  of `A₁` and `A₂` (`TauCeti.StripSobolev.norm_coprod_translate_cutoffL_le`): on the support of
  `β` the glued field is close to the translate of `M₁`, the derivative of `β` is `O(1 / R)`, and
  the stabilizers are supported where `β` is `1` or `0`. Projecting the pieces to `Eᵢ` along the
  ranges of the `Qᵢ` is injective on `E_R`, since the pieces add up to `(ξ, σ₁, σ₂)`.
* **Pregluing.** Two elements `(ξᵢ, σᵢ)` of `E₁` and `E₂` are preglued to
  `(β ξ₁(· + R, ·) + (1 - β) ξ₂(· - R, ·), σ₁, σ₂)`, which nearly lies in `E_R`
  (`TauCeti.StripSobolev.norm_jetOperator_cutoffL_translate_add_le`), and corrected into `E_R`
  along the range of `Q` (`TauCeti.StripSobolev.neckPreglue`,
  `TauCeti.StripSobolev.gluingKerMap`).
  This is injective, because the pregluing is `ξ₁(· + R, ·)` on `s < 0` and `ξ₂(· - R, ·)` on
  `s > R / 2`, so it controls `ξ₁` and `ξ₂` up to their tails beyond the neck. These tails are
  uniformly small on the finite-dimensional spaces `Eᵢ` for long necks
  (`TauCeti.StripSobolev.eventually_forall_norm_indicatorMultiplication_le`).

**The gluing isomorphism and the obstruction map.** Since the dimensions agree, the corrected
pregluing is a linear isomorphism `E₁ × E₂ ≃ E_R` for long necks and every right inverse `Q` of
`A_R` with `‖Q‖ ≤ C`, for any given bound `C`; right inverses with `‖Q‖ ≤ 4 (‖Q₁‖ + ‖Q₂‖)` exist
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). Reading off its
stabilizer components gives the obstruction map `b_R : E₁ × E₂ → S₁ × S₂`
(`TauCeti.StripSobolev.gluingObstruction`). Through the gluing isomorphism, the exact sequence
`0 → ker D_R → E_R → S₁ × S₂ → coker D_R → 0` of the stabilization `A_R`
(`ContinuousLinearMap.kerCoprodHom_injective`,
`ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
`ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective` for the last map, which
is onto as `A_R` has the right inverse `Q`) becomes, whenever the gluing map is bijective, the
exact sequence of linear gluing

`0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`,

with middle map `b_R` (`TauCeti.StripSobolev.gluingKerInclusion_injective`,
`TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`,
`TauCeti.StripSobolev.exact_gluingObstruction_parameterToCoker`; the last map is the same as
for `A_R`). When the stabilizers
`Sᵢ` project isomorphically onto the cokernels of the `Dᵢ`, as for the test-section stabilizers
above, `Eᵢ` is a copy of `ker Dᵢ`, and the sequence compares the kernels and cokernels of the
pieces with those of `D_R`. The kernel and the cokernel of `D_R` are `E₁ × E₂` and `S₁ × S₂`
exactly when `b_R` vanishes (`TauCeti.StripSobolev.gluingKerInclusion_surjective_iff`,
`TauCeti.StripSobolev.parameterToCoker_injective_iff_gluingObstruction_eq_zero`); in general a
kernel element of one piece can cancel against a cokernel element of the other, so only the index
is additive.

## Main definitions

* `TauCeti.StripSobolev.neckPreglue`: the pregluing along a neck of length `2 R`.
* `TauCeti.StripSobolev.gluingKerMap`: the gluing map `E₁ × E₂ → E_R`, the pregluing
  corrected along the range of a right inverse of `A_R`. It is affine in the right inverse
  (`TauCeti.StripSobolev.gluingKerMap_smul_add_smul`), and commutes with enlarging the
  stabilizers along maps `κᵢ` with `ιᵢ = ιᵢ' ∘ κᵢ`, together with the right inverse
  (`TauCeti.StripSobolev.rightInverse_prodMap_comp`,
  `TauCeti.StripSobolev.gluingKerMap_kerCoprodMap`).
* `TauCeti.StripSobolev.gluingObstruction`: the obstruction map `b_R : E₁ × E₂ → S₁ × S₂`.
* `TauCeti.StripSobolev.gluingKerInclusion`: the map `ker D_R → E₁ × E₂`.

## Main results

* `exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`: the
  kernel of the stabilized glued operator has dimension `dim E₁ + dim E₂` for long necks.
* `TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`: for every bound `C`
  and long necks the gluing map along any right inverse of norm at most `C` is a linear isomorphism
  `E₁ × E₂ ≃ E_R`.
* `TauCeti.StripSobolev.gluingKerInclusion_injective`,
  `TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`,
  `TauCeti.StripSobolev.exact_gluingObstruction_parameterToCoker`: when the gluing map is
  bijective (as it is for long necks), the exact sequence
  `0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`, whose last map is onto by
  `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`.
* `TauCeti.StripSobolev.gluingKerInclusion_surjective_iff`,
  `TauCeti.StripSobolev.parameterToCoker_injective_iff_gluingObstruction_eq_zero`: the kernel
  and the cokernel of `D_R` split as those of the pieces exactly when the obstruction map
  vanishes.
* `TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`: the
  glued operator of two Fredholm operators is Fredholm for long necks, with
  `ind D_R = ind D₁ + ind D₂`.
* `exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le`: so
  is every operator within a fixed distance `ε` of `D_R`, with `ε` independent of `R`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3 (the Fredholm index of the linearized Floer operator and
  its behaviour under gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Module
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Cutting one piece off.** Let `ξ ∈ W^{1,p}` and `σ ∈ U`, let `N` be a coefficient field and `β`
a cutoff, and suppose that `-(ι σ)(· + a, ·)` is `β D_N ξ`. If `M(· + a, ·)` is within `ε` of `N`
wherever `β ≠ 0`, with `‖M‖ ≤ B` and `|β'| ≤ d`, then the cut piece `β ξ`, translated by `-a`, with
`σ` nearly lies in the kernel of the stabilized operator `(ξ, σ) ↦ D_M ξ + ι σ`: its image has norm
at most `(ε + d B) ‖ξ‖`. -/
theorem norm_coprod_translate_cutoffL_le {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure)
    {ι : U →L[ℝ] Lp W p stripMeasure} (a : ℝ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) {B d ε : ℝ}
    (hB : ∀ᵐ z ∂stripMeasure, ‖M (z + (a, 0))‖ ≤ B) (hd : ∀ s, |deriv β s| ≤ d) (hε : 0 ≤ ε)
    (hMN : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖M (z + (a, 0)) - N z‖ ≤ ε) {ξ : jetClosure p S} {σ : U}
    (hζ : ∀ᵐ z ∂stripMeasure, (-translateLp a (ι σ)) z =
      β z.1 • jetOperator p stripMeasure N (ξ : Lp (V × V × V) p stripMeasure) z) :
    ‖(((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι)
        (translate p S (-a) (cutoffL p hβ hβ1 hβ'1 ξ), σ)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  have hG := hM.comp_measurePreserving (measurePreserving_add_strip a)
  rw [← (translateLp (E := W) (p := p) a).norm_map]
  have key : translateLp a
      ((((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι)
        (translate p S (-a) (cutoffL p hβ hβ1 hβ'1 ξ), σ)) =
      jetOperator p stripMeasure (fun z ↦ M (z + (a, 0)))
        (cutoffL p hβ hβ1 hβ'1 ξ : Lp (V × V × V) p stripMeasure) - -translateLp a (ι σ) := by
    simp [translateLp_jetOperator hM, translateLp_translateLp]
  rw [key]
  exact norm_jetOperator_cutoffL_sub_le hG hN hβ hβ1 hβ'1 hB hd hε hMN hζ

/-- **Pregluing one piece.** Let `(ξ, σ)` lie in the kernel of the stabilized operator
`(ξ, σ) ↦ D_M ξ + ι σ`, and let `β` be a cutoff equal to `1` wherever the translated stabilizer
`(ι σ)(· + a, ·)` does not vanish. If `N` is within `ε` of `M(· + a, ·)` wherever `β ≠ 0`, with
`‖N‖ ≤ B` and `|β'| ≤ d`, then `D_N` of the translated cut-off piece `β ξ(· + a, ·)` plus
`(ι σ)(· + a, ·)` has norm at most `(ε + d B) ‖ξ‖`. -/
theorem norm_jetOperator_cutoffL_translate_add_le {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure)
    {ι : U →L[ℝ] Lp W p stripMeasure} (a : ℝ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) {B d ε : ℝ}
    (hB : ∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ B) (hd : ∀ s, |deriv β s| ≤ d) (hε : 0 ≤ ε)
    (hNM : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖N z - M (z + (a, 0))‖ ≤ ε) {ξ : jetClosure p S} {σ : U}
    (hξ : (((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι) (ξ, σ) = 0)
    (hβι : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 1 → translateLp a (ι σ) z = 0) :
    ‖jetOperator p stripMeasure N
        (cutoffL p hβ hβ1 hβ'1 (translate p S a ξ) : Lp (V × V × V) p stripMeasure) +
      translateLp a (ι σ)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  have hG := hM.comp_measurePreserving (measurePreserving_add_strip a)
  -- `D_{M(· + a)}` of the translate of `ξ` is the translate of `D_M ξ = -ι σ`.
  have hD : jetOperator p stripMeasure (fun z ↦ M (z + (a, 0)))
      (translate p S a ξ : Lp (V × V × V) p stripMeasure) = -translateLp a (ι σ) := by
    have h : jetOperator p stripMeasure M (ξ : Lp (V × V × V) p stripMeasure) = -ι σ :=
      eq_neg_of_add_eq_zero_left (by simpa using hξ)
    rw [coe_translate, ← translateLp_jetOperator hM, h, map_neg]
  have hζ : ∀ᵐ z ∂stripMeasure, (-translateLp a (ι σ)) z = β z.1 • jetOperator p stripMeasure
      (fun z ↦ M (z + (a, 0))) (translate p S a ξ : Lp (V × V × V) p stripMeasure)
        z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp a (ι σ)), hβι] with z h₁ h₂
    by_cases hz : β z.1 = 1
    · rw [hz, one_smul]
    · rw [h₁, Pi.neg_apply, h₂ hz, neg_zero, smul_zero]
  have h := norm_jetOperator_cutoffL_sub_le hN hG hβ hβ1 hβ'1 hB hd hε hNM hζ
  rwa [sub_neg_eq_add, LinearIsometryEquiv.norm_map] at h


variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- The two pieces cut off an element `(ξ, σ₁, σ₂)` of the kernel of the stabilized glued
operator, translated back to the pieces, nearly lie in the kernels of the stabilized pieces. -/
private theorem norm_coprod_cut_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B) (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {ξ : jetClosure p S} {σ : S₁ × S₂}
    (hx : (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) (ξ, σ) = 0) :
    ‖(((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
        (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 ξ), σ.1)‖ ≤ (ε + d * B) * ‖ξ‖ ∧
      ‖(((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
        (translate p S R (cutoffL p hγ hγ1 hγ'1 ξ), σ.2)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  set G := Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R)
  have hG := (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
  -- `D_G ξ = -j_R σ`.
  have hD : jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) =
      -(translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)) :=
    eq_neg_of_add_eq_zero_left (by simpa using hx)
  have hv₁ := ae_translateLp_eq_zero_of_sub_lt hι₁ R σ.1
  have hv₂ := ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-R) σ.2
  have hζ₁ : ∀ᵐ z ∂stripMeasure, (-translateLp R (ι₁ σ.1)) z =
      β z.1 • jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp R (ι₁ σ.1)),
      Lp.coeFn_neg (translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_add (translateLp R (ι₁ σ.1)) (translateLp (-R) (ι₂ σ.2)), hv₁, hv₂]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, h₃, Pi.add_apply]
    rcases le_or_gt z.1 (T - R) with hz | hz
    · rw [hβ0 _ (by linarith), one_smul, h₅ (by linarith), add_zero]
    rw [h₄ hz, neg_zero, zero_add]
    rcases lt_or_ge z.1 (-T - -R) with hz' | hz'
    · rw [h₅ hz', neg_zero, smul_zero]
    · rw [hβR _ (by linarith), zero_smul]
  have hζ₂ : ∀ᵐ z ∂stripMeasure, (-translateLp (-R) (ι₂ σ.2)) z =
      (1 - β z.1) • jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_neg (translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_add (translateLp R (ι₁ σ.1)) (translateLp (-R) (ι₂ σ.2)), hv₁, hv₂]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, h₃, Pi.add_apply]
    rcases le_or_gt (-T - -R) z.1 with hz | hz
    · rw [hβR _ (by linarith), sub_zero, one_smul, h₄ (by linarith), zero_add]
    rw [h₅ hz, neg_zero, add_zero]
    rcases lt_or_ge (T - R) z.1 with hz' | hz'
    · rw [h₄ hz', neg_zero, smul_zero]
    · rw [hβ0 _ (by linarith), sub_self, zero_smul]
  refine ⟨norm_coprod_translate_cutoffL_le hM₁ hG R hβ hβ1 hβ'1
    ((measurePreserving_add_strip R).quasiMeasurePreserving.ae hB₁) hβd hε
    (hn₁.mono fun z h hz ↦ (norm_sub_rev _ _).trans_le (h hz)) hζ₁, ?_⟩
  have h := norm_coprod_translate_cutoffL_le hM₂ hG (-R) hγ hγ1 hγ'1
    ((measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae hB₂) hγd hε
    (hn₂.mono fun z h hz ↦ (norm_sub_rev _ _).trans_le (h hz)) hζ₂
  rwa [neg_neg] at h

/-- Pregluing two elements of the kernels of the stabilized pieces gives an element nearly in the
kernel of the stabilized glued operator. -/
private theorem norm_coprod_preglue_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {ξ₁ ξ₂ : jetClosure p S} {σ₁ : S₁} {σ₂ : S₂}
    (hk₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
      (ξ₁, σ₁) = 0)
    (hk₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
      (ξ₂, σ₂) = 0) :
    ‖(((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
        (cutoffL p hβ hβ1 hβ'1 (translate p S R ξ₁) +
          cutoffL p hγ hγ1 hγ'1 (translate p S (-R) ξ₂), (σ₁, σ₂))‖ ≤
      (ε + d * B) * (‖ξ₁‖ + ‖ξ₂‖) := by
  set G := Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R)
  have hG := (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
  have hv₁ := ae_translateLp_eq_zero_of_sub_lt hι₁ R σ₁
  have hv₂ := ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-R) σ₂
  have e₁ := norm_jetOperator_cutoffL_translate_add_le hM₁ hG R hβ hβ1 hβ'1 hB hβd hε hn₁ hk₁
    (hv₁.mono fun z h hz ↦ h (by
      by_contra hz'
      exact hz (hβ0 _ (by linarith))))
  have e₂ := norm_jetOperator_cutoffL_translate_add_le hM₂ hG (-R) hγ hγ1 hγ'1 hB hγd hε hn₂ hk₂
    (hv₂.mono fun z h hz ↦ h (by
      by_contra hz'
      exact hz (by simp only [hβR z.1 (by linarith), sub_zero])))
  calc _ = ‖(jetOperator p stripMeasure G
          (cutoffL p hβ hβ1 hβ'1 (translate p S R ξ₁) :
            Lp (V × V × V) p stripMeasure) + translateLp R (ι₁ σ₁)) + (jetOperator p stripMeasure G
          (cutoffL p hγ hγ1 hγ'1 (translate p S (-R) ξ₂) :
            Lp (V × V × V) p stripMeasure) + translateLp (-R) (ι₂ σ₂))‖ := by
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, map_add, gluedStabilizer_apply]
        abel_nf
    _ ≤ (ε + d * B) * ‖ξ₁‖ + (ε + d * B) * ‖ξ₂‖ := (norm_add_le _ _).trans (add_le_add e₁ e₂)
    _ = _ := by ring

omit [IsTranslationInvariant S] in
/-- The pregluing `β f₁ + γ f₂` of two sections with complementary cutoffs, `β = 1` and `γ = 0` on
`s < 0` and `β = 0` and `γ = 1` on `s > R / 2`, is `f₁` on `s < 0` and `f₂` on `s > R / 2`; so it
controls `f₁` and `f₂` up to their parts on `s ≥ 0` and `s ≤ R / 2`. -/
private theorem norm_le_norm_cutoffL_add_cutoffL {R : ℝ} {β γ : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) (hγ : ContDiff ℝ 2 γ)
    (hγ1 : ∀ s, |γ s| ≤ 1) (hγ'1 : ∀ s, |deriv γ s| ≤ 1)
    (hβ₀ : ∀ s < 0, β =ᶠ[𝓝 s] fun _ ↦ 1) (hγ₀ : ∀ s < 0, γ =ᶠ[𝓝 s] fun _ ↦ 0)
    (hβR : ∀ s, R / 2 < s → β =ᶠ[𝓝 s] fun _ ↦ 0) (hγR : ∀ s, R / 2 < s → γ =ᶠ[𝓝 s] fun _ ↦ 1)
    (f₁ f₂ : jetClosure p S) :
    ‖f₁‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 < 0}ᶜ)
          (measurableSet_lt measurable_fst measurable_const).compl
          (f₁ : Lp (V × V × V) p stripMeasure)‖ ∧
      ‖f₂‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R / 2 < z.1}ᶜ)
          (measurableSet_lt measurable_const measurable_fst).compl
          (f₂ : Lp (V × V × V) p stripMeasure)‖ := by
  set g := cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂
  have key {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (f : jetClosure p S)
      (hg : Lp.indicatorMultiplication ℝ p hA (g : Lp (V × V × V) p stripMeasure) =
        Lp.indicatorMultiplication ℝ p hA (f : Lp (V × V × V) p stripMeasure)) :
      ‖f‖ ≤ ‖g‖ + ‖Lp.indicatorMultiplication ℝ p hA.compl
        (f : Lp (V × V × V) p stripMeasure)‖ := by
    set m := Lp.indicatorMultiplication ℝ p hA.compl (f : Lp (V × V × V) p stripMeasure)
    calc ‖f‖ = ‖Lp.indicatorMultiplication ℝ p hA (g : Lp (V × V × V) p stripMeasure) + m‖ := by
          rw [hg, Lp.indicatorMultiplication_add_compl, Submodule.norm_coe]
      _ ≤ ‖g‖ + ‖m‖ := (norm_add_le _ _).trans (add_le_add_left
          ((Lp.norm_indicatorMultiplication_apply_le hA _).trans_eq (Submodule.norm_coe g)) _)
  refine ⟨key (measurableSet_lt measurable_fst measurable_const) f₁ ?_,
    key (measurableSet_lt measurable_const measurable_fst) f₂ ?_⟩
  · rw [Submodule.coe_add, map_add,
      indicatorMultiplication_cutoffL hβ hβ1 hβ'1 _ (fun z hz ↦ hβ₀ z.1 hz),
      indicatorMultiplication_cutoffL hγ hγ1 hγ'1 _ (fun z hz ↦ hγ₀ z.1 hz),
      one_smul, zero_smul, add_zero]
  · rw [Submodule.coe_add, map_add,
      indicatorMultiplication_cutoffL hβ hβ1 hβ'1 _ (fun z hz ↦ hβR z.1 hz),
      indicatorMultiplication_cutoffL hγ hγ1 hγ'1 _ (fun z hz ↦ hγR z.1 hz),
      one_smul, zero_smul, zero_add]

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- The kernel of an operator on `W^{1,p} × U` is a free module. (The instance is found through
its image in `Lᵖ × U`, where instance search identifies the additive structures directly.) -/
private theorem free_ker {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : jetClosure p S × U →L[ℝ] Y) :
    Module.Free ℝ A.ker :=
  Module.Free.of_equiv (Submodule.equivMapOfInjective
    (((jetClosure p S).subtype.prodMap LinearMap.id : jetClosure p S × U →ₗ[ℝ] _ × U))
    ((jetClosure p S).injective_subtype.prodMap Function.injective_id) A.ker).symm

/-- If `x ≤ c x` with `c < 1`, then `x ≤ 0`. -/
private theorem nonpos_of_le_mul_of_lt_one {x c : ℝ} (h : x ≤ c * x) (hc : c < 1) : x ≤ 0 := by
  nlinarith

/-- A bound `‖x‖ ≤ ‖a‖ + ‖b‖` on the first components bounds `(x, s₁, s₂)` by `(a, s₁)` and
`(b, s₂)`. -/
private theorem norm_mk_mk_le {X Y₁ Y₂ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] {x a b : X} (s₁ : Y₁) (s₂ : Y₂)
    (h : ‖x‖ ≤ ‖a‖ + ‖b‖) : ‖(x, (s₁, s₂))‖ ≤ ‖(a, s₁)‖ + ‖(b, s₂)‖ :=
  norm_prod_le_iff.2 ⟨h.trans (add_le_add (norm_fst_le (a, s₁)) (norm_fst_le (b, s₂))),
    norm_prod_le_iff.2 ⟨(norm_snd_le (a, s₁)).trans (le_add_of_nonneg_right (norm_nonneg _)),
      (norm_snd_le (b, s₂)).trans (le_add_of_nonneg_left (norm_nonneg _))⟩⟩

/-- An element of the kernel of the stabilized glued operator whose two cut pieces are fixed by the
projections `id - Qᵢ Aᵢ` vanishes, once the pieces' errors are small compared with
`‖Q₁‖ + ‖Q₂‖`: each piece is then bounded by `‖Qᵢ‖` times its small error, and the pieces add up
to the element. -/
private theorem eq_zero_of_cut {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hβd : ∀ s, |deriv β s| ≤ d)
    (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hsmall : (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) < 1) {v : jetClosure p S × (S₁ × S₂)}
    (hv : (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) v = 0)
    (h₁ : ((translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1) : jetClosure p S × S₁) =
      Q₁ ((((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
        (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1)))
    (h₂ : ((translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2) : jetClosure p S × S₂) =
      Q₂ ((((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
        (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2))) :
    v = 0 := by
  obtain ⟨e₁, e₂⟩ := norm_coprod_cut_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1
    hβ0 hβR hB₁ hB₂ hβd hγd hε hn₁ hn₂ (ξ := v.1) (σ := v.2) (by simpa using hv)
  have hδ : 0 ≤ ε + d * B := add_nonneg hε (mul_nonneg ((abs_nonneg _).trans (hβd 0)) hB0)
  -- The cutoffs add up to `1` and the translations are isometries, so `v` is bounded by the pieces.
  have hξ : ‖v.1‖ ≤ ‖translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1)‖ +
      ‖translate p S R (cutoffL p hγ hγ1 hγ'1 v.1)‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    conv_lhs => rw [← cutoffL_add_cutoffL hβ hβ1 hβ'1 hγ hγ1 hγ'1 (funext fun s ↦ by simp) v.1]
    exact norm_add_le _ _
  set p₁ : jetClosure p S × S₁ := (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1)
  set p₂ : jetClosure p S × S₂ := (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2)
  have key : ‖v‖ ≤ (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) * ‖v‖ :=
    calc ‖v‖ ≤ ‖p₁‖ + ‖p₂‖ := norm_mk_mk_le v.2.1 v.2.2 hξ
      _ ≤ ‖Q₁‖ * ((ε + d * B) * ‖v.1‖) + ‖Q₂‖ * ((ε + d * B) * ‖v.1‖) :=
        add_le_add (((congrArg norm h₁).trans_le (Q₁.le_opNorm _)).trans
          (mul_le_mul_of_nonneg_left e₁ (norm_nonneg _)))
          (((congrArg norm h₂).trans_le (Q₂.le_opNorm _)).trans
            (mul_le_mul_of_nonneg_left e₂ (norm_nonneg _)))
      _ = (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) * ‖v.1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)
  exact norm_le_zero_iff.1 (nonpos_of_le_mul_of_lt_one key hsmall)

/-- **The kernel of the glued operator is at most as large as those of the pieces.** Cutting an
element of the kernel of `D_R ⊕ j_R` along the neck and projecting the two pieces to the kernels of
`Dᵢ ⊕ ιᵢ` along the ranges of the right inverses `Qᵢ` is injective once the pieces' errors are
small compared with `‖Q₁‖ + ‖Q₂‖`. -/
private theorem finiteDimensional_and_finrank_ker_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hβd : ∀ s, |deriv β s| ≤ d)
    (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (hsmall : (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) < 1) :
    FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ≤
      finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
        finrank ℝ
          (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker := by
  have hzero (v) := eq_zero_of_cut hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR hB0
    hB₁ hB₂ hβd hγd hε hn₁ hn₂ hsmall (v := v)
  set A₁ := ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁
  set A₂ := ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂
  set A := ((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)
  -- The cut pieces, translated back to the pieces.
  set c₁ : jetClosure p S × (S₁ × S₂) →L[ℝ] jetClosure p S × S₁ :=
    ((translate p S (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((cutoffL p hβ hβ1 hβ'1).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hc₁def
  set c₂ : jetClosure p S × (S₁ × S₂) →L[ℝ] jetClosure p S × S₂ :=
    ((translate p S R).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((cutoffL p hγ hγ1 hγ'1).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hc₂def
  have hc₁ (v : jetClosure p S × (S₁ × S₂)) :
      c₁ v = (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1) := by
    simp [hc₁def]
  have hc₂ (v : jetClosure p S × (S₁ × S₂)) :
      c₂ v = (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2) := by
    simp [hc₂def]
  have hr₁ := ContinuousLinearMap.rightInverse_of_comp hQ₁
  have hr₂ := ContinuousLinearMap.rightInverse_of_comp hQ₂
  clear_value A₁ A₂ A c₁ c₂
  -- The cut pieces projected to the kernels of the pieces along the ranges of `Q₁` and `Q₂`.
  let Φ : A.ker →ₗ[ℝ] A₁.ker × A₂.ker :=
    (((A₁.projKerOfRightInverse Q₁ hr₁).comp c₁ : _ →ₗ[ℝ] _) ∘ₗ A.ker.subtype).prod
      (((A₂.projKerOfRightInverse Q₂ hr₂).comp c₂ : _ →ₗ[ℝ] _) ∘ₗ A.ker.subtype)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    rw [← sub_eq_zero]
    have h : Φ (x - y) = 0 := (map_sub Φ x y).trans (by rw [hxy]; exact sub_self (Φ y))
    generalize x - y = w at h ⊢
    obtain ⟨v, hv⟩ := w
    have h₁ : c₁ v - Q₁ (A₁ (c₁ v)) = 0 :=
      congrArg (fun y ↦ ((y.1 : A₁.ker) : jetClosure p S × S₁)) h
    have h₂ : c₂ v - Q₂ (A₂ (c₂ v)) = 0 :=
      congrArg (fun y ↦ ((y.2 : A₂.ker) : jetClosure p S × S₂)) h
    rw [sub_eq_zero, hc₁] at h₁
    rw [sub_eq_zero, hc₂] at h₂
    exact Subtype.ext (hzero v hv h₁ h₂)
  have := free_ker A₁
  have := free_ker A₂
  have := isNoetherian_of_isNoetherianRing_of_finite ℝ (A₁.ker × A₂.ker)
  exact ⟨Module.Finite.of_injective Φ hinj,
    (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq Module.finrank_prod⟩

/-- The pregluing `β f₁(· + R, ·) + (1 - β) f₂(· - R, ·)` controls `f₁` up to its part on
`s ≥ R` and `f₂` up to its part on `s ≤ -R / 2`, the parts that the cutoffs move beyond the neck. -/
private theorem norm_le_norm_preglue_add {R : ℝ} {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s)
    (hγ1 : ∀ s, |1 - β s| ≤ 1) (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0) (f₁ f₂ : jetClosure p S) :
    ‖f₁‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 (translate p S R f₁) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) f₂)‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
          (measurableSet_le measurable_const measurable_fst)
          (f₁ : Lp (V × V × V) p stripMeasure)‖ ∧
      ‖f₂‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 (translate p S R f₁) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) f₂)‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
          (measurableSet_le measurable_fst measurable_const)
          (f₂ : Lp (V × V × V) p stripMeasure)‖ := by
  have hβ₀ (s : ℝ) (hs : s < 0) : β =ᶠ[𝓝 s] fun _ ↦ 1 :=
    (eventually_lt_nhds hs).mono fun t ht ↦ hβ0 t ht.le
  have hβR' (s : ℝ) (hs : R / 2 < s) : β =ᶠ[𝓝 s] fun _ ↦ 0 :=
    (eventually_gt_nhds hs).mono fun t ht ↦ hβR t ht.le
  obtain ⟨l₁, l₂⟩ := norm_le_norm_cutoffL_add_cutoffL (V := V) hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ₀
    (fun s hs ↦ (hβ₀ s hs).mono fun t ht ↦ by simp [ht]) hβR'
    (fun s hs ↦ (hβR' s hs).mono fun t ht ↦ by simp [ht]) (translate p S R f₁)
    (translate p S (-R) f₂)
  -- The parts of the translates beyond the neck are the tails of the original sections.
  rw [LinearIsometryEquiv.norm_map, coe_translate,
    ← translateLp_indicatorMultiplication (A := {z : ℝ × ℝ | R ≤ z.1})
      (measurableSet_le measurable_const measurable_fst) _ R (fun z ↦ by simp),
    LinearIsometryEquiv.norm_map] at l₁
  rw [LinearIsometryEquiv.norm_map, coe_translate,
    ← translateLp_indicatorMultiplication (A := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
      (measurableSet_le measurable_fst measurable_const) _ (-R) (fun z ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, Prod.fst_add, not_lt]
        constructor <;> intro h <;> linarith), LinearIsometryEquiv.norm_map] at l₂
  exact ⟨l₁, l₂⟩

/-- Two elements of the kernels of the stabilized pieces whose pregluing is fixed by the
projection `id - Q A` onto the kernel of the stabilized glued operator vanish, once the pregluing
error is small compared with `‖Q‖` and their tails beyond the neck are small: the pregluing is
then bounded by `‖Q‖` times its small error, and it controls both elements up to their tails. -/
private theorem eq_zero_of_preglue {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (ht₁ : ∀ k ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst)
        ((k : jetClosure p S × S₁).1 : Lp (V × V × V) p stripMeasure)‖ ≤ θ * ‖k‖)
    (ht₂ : ∀ k ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
        (measurableSet_le measurable_fst measurable_const)
        ((k : jetClosure p S × S₂).1 : Lp (V × V × V) p stripMeasure)‖ ≤ θ * ‖k‖)
    (hsmall : 2 * ‖Q‖ * (ε + d * B) + θ < 1) {k₁ : jetClosure p S × S₁} {k₂ : jetClosure p S × S₂}
    (hk₁ : k₁ ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker)
    (hk₂ : k₂ ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker)
    (h : ((cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1), (k₁.2, k₂.2)) :
          jetClosure p S × (S₁ × S₂)) = Q ((((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
          (cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
            cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1), (k₁.2, k₂.2)))) :
    k₁ = 0 ∧ k₂ = 0 := by
  set g := cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
    cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1)
  have eA := norm_coprod_preglue_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1
    hβ0 hβR hB hβd hγd hε hn₁ hn₂ (ξ₁ := k₁.1) (σ₁ := k₁.2) (ξ₂ := k₂.1)
    (σ₂ := k₂.2) (by simpa using hk₁) (by simpa using hk₂)
  have eP := ((congrArg norm h).trans_le (Q.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left eA (norm_nonneg Q))
  obtain ⟨l₁, l₂⟩ := norm_le_norm_preglue_add hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR k₁.1 k₂.1
  -- With `N = ‖(k₁, k₂)‖`, both elements are at most `(2 ‖Q‖ δ + θ) N`, so `N = 0`.
  set N := ‖((k₁, k₂) : (jetClosure p S × S₁) × (jetClosure p S × S₂))‖
  have hδ : 0 ≤ ε + d * B := add_nonneg hε (mul_nonneg ((abs_nonneg _).trans (hβd 0)) hB0)
  have hg := norm_fst_le ((g, (k₁.2, k₂.2)) : jetClosure p S × (S₁ × S₂))
  have hs₁ := (norm_fst_le (k₁.2, k₂.2)).trans (norm_snd_le ((g, (k₁.2, k₂.2)) :
    jetClosure p S × (S₁ × S₂)))
  have hs₂ := (norm_snd_le (k₁.2, k₂.2)).trans (norm_snd_le ((g, (k₁.2, k₂.2)) :
    jetClosure p S × (S₁ × S₂)))
  have hN₁ : ‖k₁‖ ≤ N := norm_fst_le (k₁, k₂)
  have hN₂ : ‖k₂‖ ≤ N := norm_snd_le (k₁, k₂)
  have hpreN : ‖((g, (k₁.2, k₂.2)) : jetClosure p S × (S₁ × S₂))‖ ≤ 2 * ‖Q‖ * (ε + d * B) * N :=
    calc _ ≤ ‖Q‖ * ((ε + d * B) * (2 * N)) := eP.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [norm_fst_le k₁, norm_fst_le k₂]) hδ)
          (norm_nonneg _))
      _ = _ := by ring
  have hθ₁ : θ * ‖k₁‖ ≤ θ * N := mul_le_mul_of_nonneg_left hN₁ hθ
  have hθ₂ : θ * ‖k₂‖ ≤ θ * N := mul_le_mul_of_nonneg_left hN₂ hθ
  have hθN : 0 ≤ θ * N := mul_nonneg hθ (norm_nonneg _)
  have key : N ≤ (2 * ‖Q‖ * (ε + d * B) + θ) * N := norm_prod_le_iff.2
    ⟨norm_prod_le_iff.2 ⟨by linarith [ht₁ k₁ hk₁], by linarith⟩,
      norm_prod_le_iff.2 ⟨by linarith [ht₂ k₂ hk₂], by linarith⟩⟩
  have hN0 := nonpos_of_le_mul_of_lt_one key hsmall
  exact ⟨norm_le_zero_iff.1 (hN₁.trans hN0), norm_le_zero_iff.1 (hN₂.trans hN0)⟩

/-! ### The gluing map of the stabilized kernels -/

/-- The neck cutoff is at most `1 + |a| L`, for the supremum `L` of the derivative of the smooth
transition. -/
private theorem abs_neckCutoff_le_add (a s : ℝ) :
    |neckCutoff a s| ≤ 1 + |a| * ⨆ t, deriv Real.smoothTransition t :=
  (abs_neckCutoff_le_one a s).trans
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg a) Real.smoothTransition.iSup_deriv_nonneg))

/-- The derivative of the neck cutoff is at most `1 + |a| L`. -/
private theorem abs_deriv_neckCutoff_le_add (a s : ℝ) :
    |deriv (neckCutoff a) s| ≤ 1 + |a| * ⨆ t, deriv Real.smoothTransition t :=
  (abs_deriv_neckCutoff_le (fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.deriv_nonneg t)]
      exact Real.smoothTransition.deriv_le_iSup t) a s).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The complementary neck cutoff is at most `1 + |a| L`. -/
private theorem abs_one_sub_neckCutoff_le_add (a s : ℝ) :
    |1 - neckCutoff a s| ≤ 1 + |a| * ⨆ t, deriv Real.smoothTransition t :=
  (abs_one_sub_neckCutoff_le_one a s).trans
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg a) Real.smoothTransition.iSup_deriv_nonneg))

/-- The derivative of the complementary neck cutoff is at most `1 + |a| L`. -/
private theorem abs_deriv_one_sub_neckCutoff_le_add (a s : ℝ) :
    |deriv (fun s ↦ 1 - neckCutoff a s) s| ≤ 1 + |a| * ⨆ t, deriv Real.smoothTransition t := by
  rw [abs_deriv_one_sub_neckCutoff]
  exact abs_deriv_neckCutoff_le_add a s

/-- **Pregluing along a neck of length `2 R`.** The map sending `((ξ₁, σ₁), (ξ₂, σ₂))` to
`(β ξ₁(· + R, ·) + (1 - β) ξ₂(· - R, ·), (σ₁, σ₂))`, for the cutoff `β = neckCutoff (-(2 / R))`,
which for `R > 0` equals `1` on `s ≤ 0` and `0` on `s ≥ R / 2`. It translates the two pieces to
the two ends of the neck, where `TauCeti.gluedCoeff` places their coefficient fields, splices
them by the cutoffs (`TauCeti.StripSobolev.coe_fst_neckPreglue_apply`) and keeps the
stabilizer components (`TauCeti.StripSobolev.neckPreglue_apply_snd`). -/
def neckPreglue (R : ℝ) :
    (jetClosure p S × S₁) × (jetClosure p S × S₂) →L[ℝ] jetClosure p S × (S₁ × S₂) :=
  (((cutoffL p (contDiff_neckCutoff (-(2 / R))) (abs_neckCutoff_le_add _)
        (abs_deriv_neckCutoff_le_add _)).comp
      ((translate p S R).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))) +
    ((cutoffL p (β := fun s ↦ 1 - neckCutoff (-(2 / R)) s)
        (contDiff_const.sub (contDiff_neckCutoff _)) (abs_one_sub_neckCutoff_le_add _)
        (abs_deriv_one_sub_neckCutoff_le_add _)).comp
      ((translate p S (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The pregluing keeps the stabilizer components. -/
@[simp]
theorem neckPreglue_apply_snd (R : ℝ) (k : (jetClosure p S × S₁) × (jetClosure p S × S₂)) :
    (neckPreglue R k).2 = (k.1.2, k.2.2) := by
  simp [neckPreglue]

/-- As an `Lᵖ` jet, the first component of the pregluing is
`β ξ₁(· + R, ·) + (1 - β) ξ₂(· - R, ·)` for the cutoff `β = neckCutoff (-(2 / R))`. -/
@[simp]
theorem coe_fst_neckPreglue_apply (R : ℝ) (k : (jetClosure p S × S₁) × (jetClosure p S × S₂)) :
    ((neckPreglue R k).1 : Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (cutoffCoeff V (neckCutoff (-(2 / R))))
          (translate p S R k.1.1 : Lp (V × V × V) p stripMeasure) +
        jetOperator p stripMeasure (cutoffCoeff V fun s ↦ 1 - neckCutoff (-(2 / R)) s)
          (translate p S (-R) k.2.1 : Lp (V × V × V) p stripMeasure) := by
  simp [neckPreglue]

/-- The pregluing is `(β ξ₁(· + R, ·) + (1 - β) ξ₂(· - R, ·), (σ₁, σ₂))` for the cutoff
`β = neckCutoff (-(2 / R))`, with its cutoff operators written for any bounds of the cutoffs. -/
theorem neckPreglue_apply {R B₁ B₂ : ℝ} (hβ : ContDiff ℝ 2 (neckCutoff (-(2 / R))))
    (hβB : ∀ s, |neckCutoff (-(2 / R)) s| ≤ B₁)
    (hβ'B : ∀ s, |deriv (neckCutoff (-(2 / R))) s| ≤ B₁)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - neckCutoff (-(2 / R)) s)
    (hγB : ∀ s, |1 - neckCutoff (-(2 / R)) s| ≤ B₂)
    (hγ'B : ∀ s, |deriv (fun s ↦ 1 - neckCutoff (-(2 / R)) s) s| ≤ B₂)
    (k : (jetClosure p S × S₁) × (jetClosure p S × S₂)) :
    neckPreglue R k = (cutoffL p hβ hβB hβ'B (translate p S R k.1.1) +
      cutoffL p hγ hγB hγ'B (translate p S (-R) k.2.1), (k.1.2, k.2.2)) := by
  rw [cutoffL_congr (p := p) hβ (contDiff_neckCutoff _) hβB hβ'B (abs_neckCutoff_le_add _)
      (abs_deriv_neckCutoff_le_add _),
    cutoffL_congr (p := p) hγ (contDiff_const.sub (contDiff_neckCutoff _)) hγB hγ'B
      (abs_one_sub_neckCutoff_le_add _) (abs_deriv_one_sub_neckCutoff_le_add _)]
  simp [neckPreglue]

/-- **The pregluing commutes with maps of the stabilizing spaces.** Applying `κ₁` and `κ₂` to the
stabilizer components of the two pieces applies `κ₁ × κ₂` to the stabilizer component of their
pregluing, and leaves its first component unchanged. -/
theorem neckPreglue_prodMap_prodMap {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] (R : ℝ) (κ₁ : S₁ →L[ℝ] S₁')
    (κ₂ : S₂ →L[ℝ] S₂') (ξ₁ : jetClosure p S) (σ₁ : S₁) (ξ₂ : jetClosure p S) (σ₂ : S₂) :
    neckPreglue R ((ξ₁, κ₁ σ₁), (ξ₂, κ₂ σ₂)) =
      (ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁.prodMap κ₂)
        (neckPreglue R ((ξ₁, σ₁), (ξ₂, σ₂))) :=
  Prod.ext (Subtype.ext (by simp)) (by simp)

/-- **The gluing map of the stabilized kernels.** Let `Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` be the stabilized
pieces, with kernels `Eᵢ`, and `A_R (ξ, σ₁, σ₂) = D_R ξ + j_R (σ₁, σ₂)` the stabilized glued
operator (`TauCeti.StripSobolev.gluedStabilizer`), with kernel `E_R`. For a right inverse `Q`
of `A_R`, the gluing map `E₁ × E₂ → E_R` preglues (`TauCeti.StripSobolev.neckPreglue`) and
corrects the result into `E_R` along the range of `Q`: it sends `k` to `p - Q (A_R p)` for the
pregluing `p` of `k` (`TauCeti.StripSobolev.coe_gluingKerMap_apply`). For long necks and
uniformly bounded right inverses it is a linear isomorphism
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). -/
def gluingKerMap {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
    {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))) :
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
        (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker →L[ℝ]
      (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker :=
  ((((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse Q
          hQ).comp
    ((neckPreglue R).comp
      ((((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod
        ι₁).ker.subtypeL.prodMap
          (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
            ι₂).ker.subtypeL))

/-- The gluing map sends `k` to `p - Q (A_R p)`, for the pregluing `p` of `k`. -/
@[simp]
theorem coe_gluingKerMap_apply {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    (gluingKerMap hQ k : jetClosure p S × (S₁ × S₂)) =
      neckPreglue R ((k.1 : jetClosure p S × S₁), (k.2 : jetClosure p S × S₂)) -
        Q ((((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
              (neckPreglue R ((k.1 : jetClosure p S × S₁), (k.2 : jetClosure p S × S₂)))) :=
  (rfl)

/-- **The gluing map is affine in the right inverse.** For right inverses `Q` and `Q'` of the
stabilized glued operator `A_R` and `a + b = 1`, the combination `a Q + b Q'` is again a right
inverse (`ContinuousLinearMap.rightInverse_smul_add_smul`), and its gluing map is `a` times the
gluing map of `Q` plus `b` times that of `Q'`. -/
theorem gluingKerMap_smul_add_smul {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    {a b : ℝ} (hab : a + b = 1)
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    gluingKerMap (ContinuousLinearMap.rightInverse_smul_add_smul hQ hQ' hab) k =
      a • gluingKerMap hQ k + b • gluingKerMap hQ' k := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  refine Subtype.ext ?_
  simp only [coe_gluingKerMap_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    Submodule.coe_add, Submodule.coe_smul]
  module

section Enlargement

variable {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
  [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
  {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure}
  {ι₁' : S₁' →L[ℝ] Lp W p stripMeasure} {ι₂' : S₂' →L[ℝ] Lp W p stripMeasure}
  {κ₁ : S₁ →L[ℝ] S₁'} {κ₂ : S₂ →L[ℝ] S₂'} {R : ℝ}

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- **Enlarging the stabilizers of the glued operator.** If the stabilizers factor as
`ιᵢ = ιᵢ' ∘ κᵢ`, then for every operator `D` the operator `(ξ, σ') ↦ D ξ + j_R' σ'` stabilized
by the glued stabilizer of `ι₁'` and `ι₂'` takes at `(ξ, (κ₁ σ₁, κ₂ σ₂))` the value that
`(ξ, σ) ↦ D ξ + j_R σ` takes at `(ξ, (σ₁, σ₂))`. -/
theorem coprod_gluedStabilizer_prodMap_apply (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) (D : jetClosure p S →L[ℝ] Lp W p stripMeasure)
    (x : jetClosure p S × (S₁ × S₂)) :
    D.coprod (gluedStabilizer ι₁' ι₂' R)
        ((ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁.prodMap κ₂) x) =
      D.coprod (gluedStabilizer ι₁ ι₂ R) x := by
  simp [hκ₁, hκ₂]

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- **Enlarging the stabilizers of a right inverse.** If the stabilizers factor as
`ιᵢ = ιᵢ' ∘ κᵢ`, a right inverse `Q` of the stabilized glued operator `A_R` gives the right
inverse `(id × (κ₁ × κ₂)) ∘ Q` of the glued operator `A_R'` stabilized by `ι₁'` and `ι₂'`. -/
theorem rightInverse_prodMap_comp (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))) :
    Function.RightInverse (((ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁.prodMap
      κ₂)).comp Q)
      (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁' ι₂' R)) := fun y ↦ by
  rw [ContinuousLinearMap.comp_apply, coprod_gluedStabilizer_prodMap_apply hκ₁ hκ₂, hQ y]

/-- **The gluing map commutes with enlarging the stabilizers.** If the stabilizers factor as
`ιᵢ = ιᵢ' ∘ κᵢ`, the gluing map along the enlarged right inverse `(id × (κ₁ × κ₂)) ∘ Q`
(`TauCeti.StripSobolev.rightInverse_prodMap_comp`) restricts, on the stabilized kernels of the
smaller stabilizers embedded by `(ξ, σ) ↦ (ξ, κ σ)` (`ContinuousLinearMap.kerCoprodMap`), to the
gluing map along `Q`. -/
theorem gluingKerMap_kerCoprodMap (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (k₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker)
    (k₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    gluingKerMap (rightInverse_prodMap_comp hκ₁ hκ₂ hQ)
        (ContinuousLinearMap.kerCoprodMap _ (ι := (κ₁ : S₁ →ₗ[ℝ] S₁')) hκ₁ k₁,
          ContinuousLinearMap.kerCoprodMap _ (ι := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₂ k₂) =
      ContinuousLinearMap.kerCoprodMap _
        (ι := ((κ₁ : S₁ →ₗ[ℝ] S₁').prodMap (κ₂ : S₂ →ₗ[ℝ] S₂')))
        (fun σ ↦ by simp [hκ₁, hκ₂]) (gluingKerMap hQ (k₁, k₂)) := by
  refine Subtype.ext ?_
  simp only [coe_gluingKerMap_apply, ContinuousLinearMap.coe_kerCoprodMap,
    ContinuousLinearMap.coe_coe]
  simp only [neckPreglue_prodMap_prodMap, coprod_gluedStabilizer_prodMap_apply hκ₁ hκ₂,
    ContinuousLinearMap.comp_apply, ← map_sub]
  simp only [ContinuousLinearMap.coe_prodMap', LinearMap.prodMap_apply, Prod.map_apply',
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, Prod.mk.eta]

/-- Along the enlarged right inverse `(id × (κ₁ × κ₂)) ∘ Q`, the gluing map changes the stabilizer
components of its argument only by elements of the images of `κ₁` and `κ₂`. -/
theorem gluingKerMap_snd_sub_mem_range (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁').ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂').ker) :
    (gluingKerMap (rightInverse_prodMap_comp hκ₁ hκ₂ hQ) k : jetClosure p S × (S₁' × S₂')).2.1 -
        (k.1 : jetClosure p S × S₁').2 ∈ LinearMap.range (κ₁ : S₁ →ₗ[ℝ] S₁') ∧
      (gluingKerMap (rightInverse_prodMap_comp hκ₁ hκ₂ hQ) k : jetClosure p S × (S₁' × S₂')).2.2 -
        (k.2 : jetClosure p S × S₂').2 ∈ LinearMap.range (κ₂ : S₂ →ₗ[ℝ] S₂') := by
  simp only [coe_gluingKerMap_apply, Prod.snd_sub, Prod.fst_sub, neckPreglue_apply_snd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_snd,
    Prod.map_fst, sub_sub_cancel_left]
  exact ⟨⟨_, map_neg κ₁ _⟩, ⟨_, map_neg κ₂ _⟩⟩

end Enlargement

/-- The gluing map is injective as soon as the pairs of elements of the kernels of the pieces
whose pregluing `p` satisfies `p = Q (A_R p)` all vanish. -/
private theorem gluingKerMap_injective_of_forall {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (h : ∀ k₁ ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker,
      ∀ k₂ ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker,
        neckPreglue R (k₁, k₂) = Q ((((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) (neckPreglue R (k₁, k₂))) →
          k₁ = 0 ∧ k₂ = 0) :
    Function.Injective (gluingKerMap hQ) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ hk ↦ ?_
  have h' := congrArg Subtype.val hk
  rw [coe_gluingKerMap_apply, ZeroMemClass.coe_zero, sub_eq_zero] at h'
  obtain ⟨rfl, rfl⟩ := h k₁ hk₁ k₂ hk₂ h'
  rfl

/-- The first components of a space of elements of `W^{1,p} × U`, as `Lᵖ` jets. -/
private abbrev jetComponents {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (K : Submodule ℝ (jetClosure p S × U)) : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  K.map ((jetClosure p S).subtype ∘ₗ LinearMap.fst ℝ (jetClosure p S) U)

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- A bound on the tails of the `Lᵖ` jets of a space of elements of `W^{1,p} × U` bounds the
tails of its elements. -/
private theorem norm_indicatorMultiplication_fst_le {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {K : Submodule ℝ (jetClosure p S × U)} {A : Set (ℝ × ℝ)} (hA : MeasurableSet
      A)
    (ht : ∀ f ∈ jetComponents K, ‖Lp.indicatorMultiplication ℝ p hA f‖ ≤ 1 / 2 * ‖f‖)
    {k : jetClosure p S × U} (hk : k ∈ K) :
    ‖Lp.indicatorMultiplication ℝ p hA (k.1 : Lp (V × V × V) p stripMeasure)‖ ≤ 1 / 2 * ‖k‖ :=
  (ht _ (Submodule.mem_map_of_mem hk)).trans (mul_le_mul_of_nonneg_left
    ((Submodule.norm_coe _).trans_le (norm_fst_le k)) (by norm_num))

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- For `p < ∞`, the `Lᵖ` jets of a finite-dimensional space of elements of `W^{1,p} × U` have
uniformly small parts on `s ≥ R` and on `s ≤ -R` for large `R`. -/
private theorem eventually_forall_norm_indicatorMultiplication_jetComponents_le (hp : p ≠ ∞)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (K : Submodule ℝ (jetClosure p S × U))
    [FiniteDimensional ℝ K] :
    (∀ᶠ R in atTop, ∀ f ∈ jetComponents K,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst) f‖ ≤ 1 / 2 * ‖f‖) ∧
      ∀ᶠ R in atTop, ∀ f ∈ jetComponents K,
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -R})
          (measurableSet_le measurable_fst measurable_const) f‖ ≤ 1 / 2 * ‖f‖ :=
  -- Instance search times out on `FiniteDimensional` of the jet components of a kernel (the
  -- instance mismatch of `free_ker`), so it is passed explicitly.
  @eventually_forall_norm_indicatorMultiplication_le p _ (V × V × V) _ _ hp _
    (Module.Finite.map _ _) (1 / 2) (by norm_num)

/-- **The kernels for one neck length.** For a neck length `R` at which the cutting and
pregluing errors are small, the kernel of `D_R ⊕ j_R` has the dimension of the kernels of the
pieces, and the gluing map into it is injective. -/
private theorem finiteDimensional_and_finrank_ker_eq {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    (hR : 0 < R) {L : ℝ} (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L) (hRL : 2 / R * L ≤ 1)
    {B ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hε : 0 ≤ ε) (hn : ∀ᵐ z ∂stripMeasure, neckCutoff (-(2 / R)) z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (ht₁ : ∀ f ∈
      jetComponents (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod
        ι₁).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst) f‖ ≤ 1 / 2 * ‖f‖)
    (ht₂ : ∀ f ∈
      jetComponents (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
        ι₂).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
        (measurableSet_le measurable_fst measurable_const) f‖ ≤ 1 / 2 * ‖f‖)
    (hsmall₁ : (‖Q₁‖ + ‖Q₂‖) * (ε + 2 / R * L * B) < 1)
    (hsmall₂ : 2 * ‖Q‖ * (ε + 2 / R * L * B) + 1 / 2 < 1) :
    FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
      finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
        finrank ℝ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker ∧
    Function.Injective (gluingKerMap hQ) := by
  -- The cutoff `β = neckCutoff (-(2 / R))`, equal to `1` on `s ≤ 0` and `0` on `s ≥ R / 2`.
  set β := neckCutoff (-(2 / R))
  have hβ : ContDiff ℝ 2 β := contDiff_neckCutoff _
  have hβ1 (s : ℝ) : |β s| ≤ 1 := abs_neckCutoff_le_one _ s
  have hβd (s : ℝ) : |deriv β s| ≤ 2 / R * L :=
    (abs_deriv_neckCutoff_le hL _ s).trans_eq (by rw [abs_neg, abs_of_pos (by positivity)])
  have hβ'1 (s : ℝ) : |deriv β s| ≤ 1 := (hβd s).trans hRL
  have hγ : ContDiff ℝ 2 fun s ↦ 1 - β s := contDiff_const.sub hβ
  have hγ1 (s : ℝ) : |1 - β s| ≤ 1 := abs_one_sub_neckCutoff_le_one _ s
  have hγd (s : ℝ) : |deriv (fun s ↦ 1 - β s) s| ≤ 2 / R * L :=
    (abs_deriv_one_sub_neckCutoff _ s).trans_le (hβd s)
  have hγ'1 (s : ℝ) : |deriv (fun s ↦ 1 - β s) s| ≤ 1 := (hγd s).trans hRL
  have hβ0 (s : ℝ) (hs : s ≤ 0) : β s = 1 := neckCutoff_neg_two_div_eq_one hR.le hs
  have hβR (s : ℝ) (hs : R / 2 ≤ s) : β s = 0 := neckCutoff_neg_two_div_eq_zero hR hs
  -- On the support of `1 - β`, where `s > 0`, the glued field is `M₂(· - R, ·)`.
  have hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε :=
    ae_of_all _ fun z hz ↦ by
      have h0 : 0 ≤ z.1 := by
        by_contra h
        exact hz (by rw [hβ0 _ (not_le.1 h).le, sub_self])
      rw [uncurry_gluedCoeff_of_nonneg _ _ _ h0, sub_self, norm_zero]
      exact hε
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_ker_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1
    hγ hγ1 hγ'1 hβ0 hβR hB0 hB₁ hB₂ hβd hγd hε hn hn₂ hQ₁ hQ₂ hsmall₁
  -- The gluing map is injective: an element of its kernel has a pregluing fixed by `Q A_R`.
  have hinj := gluingKerMap_injective_of_forall hQ fun k₁ hk₁ k₂ hk₂ h ↦ eq_zero_of_preglue hM₁
    hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR hB0 hB hβd hγd hε hn hn₂ (by norm_num)
    (fun _ hk ↦ norm_indicatorMultiplication_fst_le _ ht₁ hk)
    (fun _ hk ↦ norm_indicatorMultiplication_fst_le _ ht₂ hk) hsmall₂ hk₁ hk₂
    (by rwa [neckPreglue_apply hβ hβ1 hβ'1 hγ hγ1 hγ'1] at h)
  have := free_ker (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
  have := free_ker (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
  exact ⟨hfin, le_antisymm hle (Module.finrank_prod.symm.trans_le
    (LinearMap.finrank_le_finrank_of_injective (f := (gluingKerMap hQ).toLinearMap) hinj)), hinj⟩

/-- The choice of `ε` and of the neck length making the cutting and the pregluing errors
`2 ε + 2 L B / R` small: with `ε = 1 / (64 (K + 1))` and `R ≥ 128 L B (K + 1)`, they are at most
`3 / (64 (K + 1))`. -/
private theorem small_errors {K L B ε R q : ℝ} (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hB0 : 0 ≤ B)
    (hε : ε = 1 / (64 * (K + 1))) (hR : 0 < R) (hRLB : 128 * L * B * (K + 1) ≤ R)
    (hq : q ≤ 4 * K) :
    K * (2 * ε + 2 / R * L * B) < 1 ∧ 2 * q * (2 * ε + 2 / R * L * B) + 1 / 2 < 1 := by
  have hδ0 : 0 ≤ 2 * ε + 2 / R * L * B := by rw [hε]; positivity
  have hδ : (K + 1) * (2 * ε + 2 / R * L * B) ≤ 3 / 64 := by
    have h₁ : (K + 1) * (2 * ε) = 1 / 32 := by rw [hε]; field_simp; ring
    have h₂ : (K + 1) * (2 / R * L * B) ≤ 1 / 64 := by
      rw [show (K + 1) * (2 / R * L * B) = 2 * L * B * (K + 1) / R by ring, div_le_iff₀ hR]
      linarith
    linarith [mul_add (K + 1) (2 * ε) (2 / R * L * B)]
  constructor <;> nlinarith [hq]

variable [CompleteSpace W] in
/-- The kernels of glued stabilized operators for long necks: the stabilized glued operator has
uniformly bounded right inverses, and for each right inverse of norm at most a given bound `C` the
kernel `E_R` has dimension `dim E₁ + dim E₂` and the gluing map `E₁ × E₂ → E_R` is injective. -/
private theorem exists_forall_ge_forall_rightInverse
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
      Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) ∧ ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖)) ∧
      ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C →
        FiniteDimensional ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
        finrank ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
          finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker
            +
            finrank ℝ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
              ι₂).ker ∧
        Function.Injective (gluingKerMap hQ) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- Opaque names for the constants keep the arithmetic below away from the operator norms. The
  -- constant `K` bounds both the right inverses of the pieces and the given bound `C`.
  obtain ⟨K, hK⟩ : ∃ K, K = max (‖Q₁‖ + ‖Q₂‖) C := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact le_max_of_le_left (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact add_nonneg lpNorm_nonneg lpNorm_nonneg
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (64 * (K + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h₁ ε hε0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 h₂ ε hε0)
  obtain ⟨R₁, hR₁⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂
    h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  -- The kernels of the pieces have uniformly small tails beyond the neck.
  obtain ⟨ht₁, -⟩ := eventually_forall_norm_indicatorMultiplication_jetComponents_le hp
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker
  obtain ⟨-, ht₂⟩ := eventually_forall_norm_indicatorMultiplication_jetComponents_le hp
    (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atTop.1 (ht₁.and ((tendsto_id.atTop_div_const two_pos).eventually ht₂))
  refine ⟨max (max R₁ R₂) (max (max (2 * T₁) (-2 * T₂))
    (max (max (T + 1) (2 * T)) (max 1 (max (2 * L) (128 * L * B * (K + 1)))))), fun R hR ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨hRR₁, hRR₂⟩, ⟨hRT₁, hRT₂⟩, ⟨hRT, h2TR⟩, hR1, hR2L, hRLB⟩ := hR
  have hRpos : 0 < R := by linarith
  refine ⟨?_, fun Q hQ hQn ↦ ?_⟩
  · obtain ⟨Q, hQ, hQn⟩ := hR₁ R hRR₁
    exact ⟨Q, ContinuousLinearMap.rightInverse_of_comp hQ, hQn⟩
  obtain ⟨hR₂₁, hR₂₂⟩ := hR₂ R hRR₂
  have hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B := (ae_le_lpNorm_exponent_top hM₁).mono fun z h ↦
    h.trans (by rw [hB]; exact le_add_of_nonneg_right lpNorm_nonneg)
  have hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B := (ae_le_lpNorm_exponent_top hM₂).mono fun z h ↦
    h.trans (by rw [hB]; exact le_add_of_nonneg_left lpNorm_nonneg)
  have hRL : 2 / R * L ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hRpos]; linarith
  have hQK : ‖Q‖ ≤ 4 * K := by
    have : C ≤ K := hK ▸ le_max_right _ _
    linarith [norm_nonneg Q]
  obtain ⟨hsmall₁, hsmall₂⟩ := small_errors hK0 hL0 hB0 hε hRpos hRLB hQK
  have hsmall₁ : (‖Q₁‖ + ‖Q₂‖) * (2 * ε + 2 / R * L * B) < 1 :=
    (mul_le_mul_of_nonneg_right (hK ▸ le_max_left _ _) (by positivity)).trans_lt hsmall₁
  exact finiteDimensional_and_finrank_ker_eq hM₁ hM₂ hι₁ hι₂ (by linarith) h2TR hRpos hL hRL hB0
    hB₁ hB₂ ((memLp_uncurry_gluedCoeff hM₁ hM₂ R).2.mono fun z h ↦ hB ▸ h) (by positivity)
    (ae_norm_uncurry_gluedCoeff_sub_le_left hT₁ hT₂ hε0.le hRpos hRT₁ hRT₂) hQ₁ hQ₂ hQ hR₂₁ hR₂₂
    hsmall₁ hsmall₂


variable [CompleteSpace W] in
/-- **The kernels of glued stabilized operators.** Let `D₁` and `D₂` be first-order operators over
the strip with essentially bounded coefficient fields `M₁` and `M₂` whose ends match,
`M₁(s, t) → M(t)` as `s → +∞` and `M₂(s, t) → M(t)` as `s → -∞` uniformly in `t`. Let
`ιᵢ : Sᵢ → Lᵖ` be stabilizers, the sections `ι₁ σ₁` vanishing for `s > T` and `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `(ξ, σ) ↦ Dᵢ ξ + ιᵢ σ` have bounded linear right
inverses and finite-dimensional kernels `Eᵢ`. Then for every sufficiently long neck the kernel
`E_R` of the stabilized glued operator `(ξ, σ₁, σ₂) ↦ D_R ξ + j_R (σ₁, σ₂)`
(`TauCeti.StripSobolev.gluedStabilizer`) is finite-dimensional, of dimension
`dim E₁ + dim E₂`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker] :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
          finrank ℝ
            (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_rightInverse hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
    (4 * (‖Q₁‖ + ‖Q₂‖))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨⟨Q, hQ, hQn⟩, h⟩ := hR₀ R hR
  obtain ⟨hfin, hrank, -⟩ := h Q hQ hQn
  exact ⟨hfin, hrank⟩

variable [CompleteSpace W] in
/-- **The gluing isomorphism of the stabilized kernels.** Let `D₁` and `D₂` be first-order
operators over the strip with essentially bounded coefficient fields `M₁` and `M₂` whose ends
match, `M₁(s, t) → M(t)` as `s → +∞` and `M₂(s, t) → M(t)` as `s → -∞` uniformly in `t`. Let
`ιᵢ : Sᵢ → Lᵖ` be stabilizers, the sections `ι₁ σ₁` vanishing for `s > T` and `ι₂ σ₂` for
`s < -T`, such that the stabilized operators `Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` have bounded linear right
inverses `Qᵢ` and finite-dimensional kernels `Eᵢ`. Then for every sufficiently long neck the
stabilized glued operator `A_R (ξ, σ₁, σ₂) = D_R ξ + j_R (σ₁, σ₂)` has right inverses `Q` with
`‖Q‖ ≤ 4 (‖Q₁‖ + ‖Q₂‖)`, and, for any given bound `C`, for every right inverse `Q` with `‖Q‖ ≤ C`
the gluing map
(`TauCeti.StripSobolev.gluingKerMap`), which preglues and corrects along the range of `Q`, is
a linear isomorphism `E₁ × E₂ ≃ E_R`. -/
theorem exists_forall_ge_forall_gluingKerMap_bijective
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
      Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) ∧ ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖)) ∧
      ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (gluingKerMap hQ) := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_rightInverse hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂ C
  refine ⟨R₀, fun R hR ↦ ⟨(hR₀ R hR).1, fun Q hQ hQn ↦ ?_⟩⟩
  obtain ⟨hfin, hrank, hinj⟩ := (hR₀ R hR).2 Q hQ hQn
  have := free_ker (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
  have := free_ker (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
  -- An injective linear map between spaces of the same finite dimension is onto.
  have hr := LinearMap.finrank_range_of_inj (f := (gluingKerMap hQ).toLinearMap) hinj
  -- `hfin` is passed explicitly: instance search for it times out.
  exact ⟨hinj, LinearMap.range_eq_top.1 (@Submodule.eq_top_of_finrank_eq _ _ _ _ _ hfin _
    (hr.trans (Module.finrank_prod.trans hrank.symm)))⟩

section Fredholm

variable [HasLpJets 2 S]

variable [CompleteSpace V] [CompleteSpace W] in
/-- **Index additivity under gluing.** Let `D₁` and `D₂` be first-order operators over the strip,
from `jetClosure 2 S` to `L²`, with essentially bounded coefficient fields `M₁` and `M₂` whose
ends match: `M₁(s, t) → M(t)` as `s → +∞` and `M₂(s, t) → M(t)` as `s → -∞`, uniformly in `t`.
If `D₁` and `D₂` are Fredholm, then for every sufficiently long neck the operator `D_R` of the glued
coefficient field `M_R` (`TauCeti.gluedCoeff`, neck length `2 R`) is Fredholm, and
`ind D_R = ind D₁ + ind D₂`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator 2 stripMeasure M₁).comp (jetClosure 2 S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator 2 stripMeasure M₂).comp (jetClosure 2 S).subtypeL).IsFredholm) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ((jetOperator 2 stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure 2 S).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure 2 S).subtypeL).index =
        ((jetOperator 2 stripMeasure M₁).comp (jetClosure 2 S).subtypeL).index +
          ((jetOperator 2 stripMeasure M₂).comp (jetClosure 2 S).subtypeL).index := by
  obtain ⟨S₁, -, -, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ := hD₁.exists_le_testSectionLp_isTopCompl
  obtain ⟨S₂, -, -, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ := hD₂.exists_le_testSectionLp_isTopCompl
  have hι₁ := CylinderSobolev.ae_subtypeL_eq_zero_of_lt hT₁ (le_max_left T₁ T₂)
  have hι₂ := CylinderSobolev.ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)
  have := hD₁.finite_ker
  have := hD₂.finite_ker
  have := (hD₁.coprod_of_finiteDimensional S₁.subtypeL).finite_ker
  have := (hD₂.coprod_of_finiteDimensional S₂.subtypeL).finite_ker
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq
      ENNReal.ofNat_ne_top hM₁ hM₂
      h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  obtain ⟨R₁, hR₁⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂
    h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  refine ⟨max R₀ R₁, fun R hR ↦ ?_⟩
  obtain ⟨hfin, hrank⟩ := hR₀ R (le_of_max_le_left hR)
  obtain ⟨Q, hQ, -⟩ := hR₁ R (le_of_max_le_right hR)
  set D := (jetOperator 2 stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure 2 S).subtypeL
  have hsurj := (ContinuousLinearMap.rightInverse_of_comp hQ).surjective
  have hF := ContinuousLinearMap.IsFredholm.of_surjective_coprod D _ hsurj hfin
  have := hF.finite_ker
  refine ⟨hF, ?_⟩
  rw [ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _ hsurj,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _
      (ContinuousLinearMap.rightInverse_of_comp hQ₁).surjective,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _
      (ContinuousLinearMap.rightInverse_of_comp hQ₂).surjective, hrank, Module.finrank_prod]
  push_cast
  ring

variable [CompleteSpace V] [CompleteSpace W] in
/-- **Index additivity under gluing, for every nearby operator.** Under the hypotheses of
`TauCeti.StripSobolev.exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq`, there are
`ε > 0` and `R₀` such that for every neck `R ≥ R₀`, every operator `P` from `jetClosure 2 S` to
`L²` within `ε` in operator norm of the glued operator `D_R` is Fredholm, of index
`ind D₁ + ind D₂`.

The radius `ε` does not depend on `R`. So an operator `P_R` that approaches `D_R` as `R → ∞`, such
as the linearized operator along a map pre-glued with neck length `2 R`, is Fredholm of index
`ind D₁ + ind D₂` for every long neck. A radius taken from the openness of the Fredholm operators
at each `D_R` separately could shrink as `R` grows. -/
theorem exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    (hD₁ : ((jetOperator 2 stripMeasure M₁).comp (jetClosure 2 S).subtypeL).IsFredholm)
    (hD₂ : ((jetOperator 2 stripMeasure M₂).comp (jetClosure 2 S).subtypeL).IsFredholm) :
    ∃ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ P : jetClosure 2 S →L[ℝ] Lp W 2 stripMeasure,
      ‖P - (jetOperator 2 stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure 2 S).subtypeL‖ ≤ ε →
      P.IsFredholm ∧
        P.index = ((jetOperator 2 stripMeasure M₁).comp (jetClosure 2 S).subtypeL).index +
          ((jetOperator 2 stripMeasure M₂).comp (jetClosure 2 S).subtypeL).index := by
  -- The stabilized glued operators have right inverses bounded by `C`, independently of `R`.
  obtain ⟨S₁, -, -, hS₁, ⟨T₁, hT₁⟩, Q₁, hQ₁⟩ := hD₁.exists_le_testSectionLp_isTopCompl
  obtain ⟨S₂, -, -, hS₂, ⟨T₂, hT₂⟩, Q₂, hQ₂⟩ := hD₂.exists_le_testSectionLp_isTopCompl
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂
    h₁ h₂ (CylinderSobolev.ae_subtypeL_eq_zero_of_lt hT₁ (le_max_left T₁ T₂))
    (CylinderSobolev.ae_subtypeL_eq_zero_of_lt_neg hT₂ (le_max_right T₁ T₂)) hQ₁ hQ₂
  set C := 4 * (‖Q₁‖ + ‖Q₂‖)
  obtain ⟨R₁, hR₁⟩ :=
    exists_forall_ge_isFredholm_and_index_jetOperator_gluedCoeff_eq hM₁ hM₂ h₁ h₂ hD₁ hD₂
  refine ⟨1 / (4 * (|C| + 1)), by positivity, max R₀ R₁, fun R hR P hP ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R (le_of_max_le_left hR)
  obtain ⟨hF, hind⟩ := hR₁ R (le_of_max_le_right hR)
  rw [← hind]
  refine hF.isFredholm_and_index_eq_of_norm_sub_mul_lt hQ ?_
  calc _ ≤ 1 / (4 * (|C| + 1)) * |C| := mul_le_mul hP (hQn.trans (le_abs_self C))
        (ContinuousLinearMap.opNorm_nonneg Q) (by positivity)
    _ < 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
      linarith [abs_nonneg C]

end Fredholm

/-! ### The obstruction map and the exact sequence of linear gluing -/

section ExactSequence

open ContinuousLinearMap

variable {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
  {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
  {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
  (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))

/-- **The obstruction map of linear gluing.** The map `b_R : E₁ × E₂ → S₁ × S₂` reading off the
stabilizer components of the gluing map (`TauCeti.StripSobolev.gluingKerMap`): the
pregluing keeps the stabilizer components `(σ₁, σ₂)` of the two pieces, and `b_R` records them
after the correction along the range of `Q`
(`TauCeti.StripSobolev.gluingObstruction_apply`). When the gluing map is bijective, `b_R` is
the middle map of the exact sequence
`0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`
(`TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`,
`TauCeti.StripSobolev.exact_gluingObstruction_parameterToCoker`). -/
def gluingObstruction :
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
        (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker →L[ℝ]
      S₁ × S₂ :=
  (parameterProj ((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)).comp (gluingKerMap hQ)

/-- The obstruction map is the stabilizer component `(σ₁, σ₂) - (Q (A_R p)).2` of the gluing
map, for the pregluing `p` of `((ξ₁, σ₁), (ξ₂, σ₂))`. -/
theorem gluingObstruction_apply
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    gluingObstruction hQ k = ((k.1 : jetClosure p S × S₁).2, (k.2 : jetClosure p S × S₂).2) -
      (Q ((((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
        (neckPreglue R ((k.1 : jetClosure p S × S₁), (k.2 : jetClosure p S × S₂))))).2 := by
  simp [gluingObstruction]

/-- **The kernel of the glued operator in the kernels of the pieces.** When the gluing map
`E₁ × E₂ → E_R` is bijective, the map `ker D_R → E₁ × E₂` sending `ξ` to the preimage of
`(ξ, 0) ∈ E_R` under the gluing map
(`TauCeti.StripSobolev.gluingKerMap_gluingKerInclusion`). It is the first map of the exact
sequence of linear gluing. -/
noncomputable def gluingKerInclusion (h : Function.Bijective (gluingKerMap hQ)) :
    ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).ker →ₗ[ℝ]
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
        (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker :=
  (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h).symm.toLinearMap ∘ₗ
    (kerCoprodHom ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)).toLinearMap

/-- The gluing map sends the image of `ξ ∈ ker D_R` in `E₁ × E₂` to `(ξ, 0) ∈ E_R`. -/
theorem gluingKerMap_gluingKerInclusion (h : Function.Bijective (gluingKerMap hQ))
    (ξ : ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).ker) :
    gluingKerMap hQ (gluingKerInclusion hQ h ξ) =
      kerCoprodHom ((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R) ξ :=
  (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h).apply_symm_apply _

/-- **Exactness at `ker D_R`.** The map `ker D_R → E₁ × E₂` is injective. -/
theorem gluingKerInclusion_injective (h : Function.Bijective (gluingKerMap hQ)) :
    Function.Injective (gluingKerInclusion hQ h) :=
  (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h).symm.injective.comp
    (kerCoprodHom_injective _ _)

/-- **Exactness at `E₁ × E₂`.** When the gluing map is bijective, the elements of `E₁ × E₂`
with vanishing obstruction are exactly the images of `ker D_R`. -/
theorem exact_gluingKerInclusion_gluingObstruction (h : Function.Bijective (gluingKerMap hQ)) :
    Function.Exact (gluingKerInclusion hQ h) (gluingObstruction hQ) :=
  (LinearEquiv.conj_exact_iff_exact _ _
    (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h).symm).2
      (exact_kerCoprodHom_parameterProj _ _)

/-- **Exactness at `S₁ × S₂`.** When the gluing map is onto, the obstructions are exactly the
stabilizer directions whose images vanish in the cokernel `Lᵖ / range D_R`. Together with the
surjectivity of `S₁ × S₂ → coker D_R`
(`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`, as `A_R` has the right
inverse `Q`), this completes the exact sequence `0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`.
-/
theorem exact_gluingObstruction_parameterToCoker (h : Function.Surjective (gluingKerMap hQ)) :
    Function.Exact (gluingObstruction hQ) (parameterToCoker ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)) :=
  (Function.Surjective.comp_exact_iff_exact (p := (gluingKerMap hQ).toLinearMap) h).2
    (exact_parameterProj_parameterToCoker _ _)

/-- **Splitting of the kernel.** When the gluing map is bijective, `ker D_R → E₁ × E₂` is onto,
so that `ker D_R ≃ E₁ × E₂`, exactly when the obstruction map vanishes. -/
theorem gluingKerInclusion_surjective_iff (h : Function.Bijective (gluingKerMap hQ)) :
    Function.Surjective (gluingKerInclusion hQ h) ↔ gluingObstruction hQ = 0 := by
  have hex := exact_gluingKerInclusion_gluingObstruction hQ h
  refine ⟨fun hs ↦ ContinuousLinearMap.ext fun k ↦ ?_, fun h0 k ↦ (hex k).1 (by simp [h0])⟩
  obtain ⟨ξ, rfl⟩ := hs k
  exact hex.apply_apply_eq_zero ξ

/-- **Splitting of the cokernel.** When the gluing map is onto, `S₁ × S₂ → coker D_R` is
injective, so that `S₁ × S₂ ≃ coker D_R`, exactly when the obstruction map vanishes. -/
theorem parameterToCoker_injective_iff_gluingObstruction_eq_zero
    (h : Function.Surjective (gluingKerMap hQ)) :
    Function.Injective (parameterToCoker ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)) ↔ gluingObstruction hQ = 0 := by
  have hex := exact_gluingObstruction_parameterToCoker hQ h
  refine ⟨fun hi ↦ ContinuousLinearMap.ext fun k ↦ hi ?_,
    fun h0 ↦ (injective_iff_map_eq_zero _).2 fun σ hσ ↦ ?_⟩
  · rw [hex.apply_apply_eq_zero, zero_apply, map_zero]
  · obtain ⟨k, rfl⟩ := (hex σ).1 hσ
    simp [h0]

end ExactSequence

end TauCeti.StripSobolev
