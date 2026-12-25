/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
public import TauCeti.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The gluing map and exact sequence of glued operators over the strip

Let `S` be a space of sections `ξ : ℝ × ℝ → V` over the strip `ℝ × [0, 1]` with jets in `Lᵖ`,
`1 ≤ p`, invariant under translation in `s` and under multiplication by `C²` functions of `s`,
and let `jetClosure p S` be the closure of its jets, a Sobolev space `W^{1,p}`. Let `D₁` and `D₂`
be first-order operators `D ξ = M (ξ, ∂s ξ, ∂t ξ)` from `jetClosure p S` to `Lᵖ(ℝ × [0, 1], W)`,
and let `D_R` be the operator of the glued coefficient field `M_R = gluedCoeff M₁ M₂ R` along a
neck of length `2 R`.

Stabilize the pieces by bounded linear maps `ιᵢ : Sᵢ → Lᵖ`, giving stabilized operators
`Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` with kernels `Eᵢ`, and stabilize `D_R` by the translated stabilizers
`j_R = gluedStabilizer ι₁ ι₂ R`, giving `A_R (ξ, σ₁, σ₂) = D_R ξ + j_R (σ₁, σ₂)` with kernel `E_R`.
This file defines the fixed-neck pregluing map, the gluing map on stabilized kernels, its behaviour
under enlarging the stabilizers, and the obstruction map and exact sequence of linear gluing; none
of these constructions requires `p ≠ ∞`, matching ends, or completeness.

* **Pregluing and the gluing map.** Write `β = neckCutoff (-(2 / R))` for the cutoff equal to `1`
  on `s ≤ 0` and to `0` on `s ≥ R / 2` (when `R > 0`). The pregluing map
  `TauCeti.StripSobolev.neckPreglue` sends `((ξ₁, σ₁), (ξ₂, σ₂))` to
  `(β ξ₁(· + R, ·) + (1 - β) ξ₂(· - R, ·), (σ₁, σ₂))`. For a right inverse `Q` of `A_R`,
  correcting the pregluing into `E_R` along the range of `Q` gives the gluing map
  `TauCeti.StripSobolev.gluingKerMap : E₁ × E₂ →L[ℝ] E_R`, sending `k` to `p - Q (A_R p)` for the
  pregluing `p` of `k` (`TauCeti.StripSobolev.coe_gluingKerMap_apply`). It is affine in the right
  inverse (`TauCeti.StripSobolev.gluingKerMap_smul_add_smul`) and commutes with enlarging the
  stabilizers along maps `κᵢ` with `ιᵢ = ιᵢ' ∘ κᵢ`, together with the right inverse
  (`TauCeti.StripSobolev.rightInverse_prodMap_comp`, an instance of
  `ContinuousLinearMap.rightInverse_prodMap_comp_coprod`, and
  `TauCeti.StripSobolev.gluingKerMap_kerCoprodMap`).
* **Gluing onto a nearby kernel.** For an operator `D` stabilized like `D_R`, with
  `A' = D.coprod j_R` and a right inverse `Q'` of `A'`, projecting the gluing map to the kernel of
  `A'` along the range of `Q'` gives `TauCeti.StripSobolev.projGluingKerMap : E₁ × E₂ →L[ℝ] ker A'`,
  sending `k` to `g - Q' (A' g)` for the image `g` of `k` under the gluing map
  (`TauCeti.StripSobolev.coe_projGluingKerMap_apply`). When `A'` is close to `A_R` and the gluing
  map is bijective, so is this map (`TauCeti.StripSobolev.projGluingKerMap_bijective`).
* **The obstruction map and exact sequence.** Reading off the stabilizer components of the gluing
  map gives the obstruction map `b_R : E₁ × E₂ →L[ℝ] S₁ × S₂`
  (`TauCeti.StripSobolev.gluingObstruction`). Through a bijective gluing map (as holds for long
  necks and `p ≠ ∞`; see `TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`),
  the exact sequence `0 → ker D_R → E_R → S₁ × S₂ → coker D_R → 0` of the stabilization `A_R`
  (`ContinuousLinearMap.kerCoprodHom_injective`,
  `ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
  `ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
  `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective` for the last map, which
  is onto as `A_R` has the right inverse `Q`) becomes the exact sequence of linear gluing

  `0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`,

  with first map `TauCeti.StripSobolev.gluingKerInclusion` and middle map `b_R`
  (`TauCeti.StripSobolev.gluingKerInclusion_injective`,
  `TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`,
  `TauCeti.StripSobolev.exact_gluingObstruction_parameterToCoker`). The kernel and the cokernel of
  `D_R` split as `E₁ × E₂` and `S₁ × S₂` exactly when `b_R` vanishes
  (`TauCeti.StripSobolev.gluingKerInclusion_surjective_iff`,
  `TauCeti.StripSobolev.parameterToCoker_injective_iff_gluingObstruction_eq_zero`). These are
  instances of the exact sequence of a stabilization read through an isomorphism of its kernel
  (`ContinuousLinearMap.exact_symm_comp_kerCoprodHom_parameterProj_comp`,
  `ContinuousLinearMap.exact_parameterProj_comp_parameterToCoker`).

## Main definitions

* `TauCeti.StripSobolev.neckPreglue`: the pregluing along a neck of length `2 R`.
* `TauCeti.StripSobolev.gluingKerMap`: the gluing map `E₁ × E₂ → E_R`, the pregluing
  corrected along the range of a right inverse of `A_R`.
* `TauCeti.StripSobolev.projGluingKerMap`: the gluing map `E₁ × E₂ → ker (D.coprod j_R)` onto the
  kernel of a nearby operator, the gluing map followed by a projection along the range of a right
  inverse.
* `TauCeti.StripSobolev.gluingObstruction`: the obstruction map `b_R : E₁ × E₂ → S₁ × S₂`.
* `TauCeti.StripSobolev.gluingKerInclusion`: the map `ker D_R → E₁ × E₂`.

## Main results

* `TauCeti.StripSobolev.gluingKerMap_smul_add_smul`: the gluing map is affine in the right inverse.
* `TauCeti.StripSobolev.projGluingKerMap_bijective`: the gluing map onto the kernel of a nearby
  operator is bijective when the gluing map is.
* `TauCeti.StripSobolev.exists_injective_and_mem_ker_of_injective_projGluingKerMap`: with zero
  stabilizers, an injective gluing map onto the kernel of another stabilized operator
  `A'_R (ξ, σ) = D ξ` gives an injective map into the kernel of `D`.
* `TauCeti.StripSobolev.rightInverse_prodMap_comp`,
  `TauCeti.StripSobolev.gluingKerMap_kerCoprodMap`,
  `TauCeti.StripSobolev.gluingKerMap_snd_sub_mem_range`: compatibility of the right inverse and the
  gluing map with enlarging the stabilizers.
* `TauCeti.StripSobolev.gluingKerInclusion_injective`,
  `TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`,
  `TauCeti.StripSobolev.exact_gluingObstruction_parameterToCoker`: when the gluing map is
  bijective, the exact sequence `0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`, whose last map
  is onto by `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`.
* `TauCeti.StripSobolev.gluingKerInclusion_surjective_iff`,
  `TauCeti.StripSobolev.parameterToCoker_injective_iff_gluingObstruction_eq_zero`: the kernel
  and the cokernel of `D_R` split as those of the pieces exactly when the obstruction map
  vanishes.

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

open MeasureTheory
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-! ### The gluing map of the stabilized kernels -/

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

/-- **The gluing map onto the kernel of a nearby operator.** Let `D` be an operator from
`jetClosure p S` to `Lᵖ`, such as the linearization along a pre-glued map, stabilized by the
translated stabilizers `j_R` like the glued operator `A_R`, and let `Q` and `Q'` be right inverses
of `A_R` and of `A' = D.coprod j_R`. The gluing map `E₁ × E₂ → ker A'` sends `k` to `g - Q' (A' g)`,
where `g` is the image of `k` under the gluing map `TauCeti.StripSobolev.gluingKerMap` of `Q`
(`TauCeti.StripSobolev.coe_projGluingKerMap_apply`). -/
def projGluingKerMap {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
    {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ} {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R))) :
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
        (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker →L[ℝ]
      (D.coprod (gluedStabilizer ι₁ ι₂ R)).ker :=
  ((D.coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse Q' hQ').comp
    ((Submodule.subtypeL _).comp (gluingKerMap hQ))

/-- The gluing map onto the kernel of `A' = D.coprod j_R` is the projection to the kernel of `A'`
along the range of `Q'` (`ContinuousLinearMap.projKerOfRightInverse`) of the gluing map of `Q`. -/
theorem projGluingKerMap_apply {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    projGluingKerMap hQ hQ' k = (D.coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse Q' hQ'
      (gluingKerMap hQ k : jetClosure p S × (S₁ × S₂)) :=
  (rfl)

/-- The gluing map onto the kernel of `A' = D.coprod j_R` sends `k` to `g - Q' (A' g)`, for the
image `g` of `k` under the gluing map of `Q`. -/
@[simp]
theorem coe_projGluingKerMap_apply {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker ×
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker) :
    (projGluingKerMap hQ hQ' k : jetClosure p S × (S₁ × S₂)) =
      (gluingKerMap hQ k : jetClosure p S × (S₁ × S₂)) -
        Q' (D.coprod (gluedStabilizer ι₁ ι₂ R) (gluingKerMap hQ k)) := by
  rw [projGluingKerMap_apply, ContinuousLinearMap.coe_projKerOfRightInverse_apply]

/-- **The gluing map onto a nearby kernel is bijective.** Let the stabilized kernels `E₁` and `E₂`
be finite-dimensional, let the gluing map of a right inverse `Q` of `A_R` be bijective, and let
`A' = D.coprod j_R`, with right inverse `Q'`, be close to `A_R`: `‖Q‖ ‖A_R - A'‖ < 1` and
`‖Q'‖ ‖A_R - A'‖ < 1`. Then the gluing map onto the kernel of `A'` is bijective, by the comparison
of the kernels of nearby onto operators
(`ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`). -/
theorem projGluingKerMap_bijective {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (D.coprod (gluedStabilizer ι₁ ι₂ R)))
    (hg : Function.Bijective (gluingKerMap hQ))
    (h : ‖Q‖ * ‖((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R) -
          D.coprod (gluedStabilizer ι₁ ι₂ R)‖ < 1)
    (h' : ‖Q'‖ * ‖((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R) -
          D.coprod (gluedStabilizer ι₁ ι₂ R)‖ < 1) :
    Function.Bijective (projGluingKerMap hQ hQ') := by
  -- The kernel of `A_R` is finite-dimensional, as the image of `E₁ × E₂`.
  have := Module.Finite.of_surjective (gluingKerMap hQ).toLinearMap hg.2
  exact (ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective hQ' hQ h' h).comp hg

/-- **Kernel vectors from an injective gluing map, with zero stabilizers.** Stabilize the pieces
by the zero maps on the zero space `Unit`, let `Q` be a right inverse of the stabilized glued
operator `A_R`, and let `Q'` be a right inverse of an operator `D` from `jetClosure p S` to `Lᵖ`
stabilized by the same zero maps, `A'_R (ξ, σ) = D ξ`. If the gluing map onto the kernel of `A'_R`
(`TauCeti.StripSobolev.projGluingKerMap`) is injective, then reading off its first component gives
an injective continuous linear map `L` from `E₁ × E₂` into the kernel of `D`. -/
theorem exists_injective_and_mem_ker_of_injective_projGluingKerMap
    {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {R : ℝ}
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (Unit × Unit)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod
          (gluedStabilizer (0 : Unit →L[ℝ] Lp W p stripMeasure) 0 R)))
    {D : jetClosure p S →L[ℝ] Lp W p stripMeasure}
    {Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (Unit × Unit)}
    (hQ' : Function.RightInverse Q'
      (D.coprod (gluedStabilizer (0 : Unit →L[ℝ] Lp W p stripMeasure) 0 R)))
    (hinj : Function.Injective (projGluingKerMap hQ hQ')) :
    ∃ L : _ →L[ℝ] jetClosure p S,
      (∀ k, L k = (projGluingKerMap hQ hQ' k : jetClosure p S × (Unit × Unit)).1) ∧
      Function.Injective L ∧ ∀ k, L k ∈ D.ker := by
  refine ⟨(ContinuousLinearMap.fst ℝ (jetClosure p S) (Unit × Unit)).comp
    ((Submodule.subtypeL _).comp (projGluingKerMap hQ hQ')), fun _ ↦ rfl, fun k k' h ↦ ?_,
    fun k ↦ ?_⟩
  -- The first projection is injective on `jetClosure p S × (Unit × Unit)`.
  · exact hinj (Subtype.ext (Prod.ext h (Subsingleton.elim _ _)))
  · simpa [gluedStabilizer_zero] using (projGluingKerMap hQ hQ' k).property

section Enlargement

variable {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
  [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
  {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure}
  {ι₁' : S₁' →L[ℝ] Lp W p stripMeasure} {ι₂' : S₂' →L[ℝ] Lp W p stripMeasure}
  {κ₁ : S₁ →L[ℝ] S₁'} {κ₂ : S₂ →L[ℝ] S₂'} {R : ℝ}

/-- **Enlarging the glued stabilizer.** If the stabilizers factor as `ιᵢ = ιᵢ' ∘ κᵢ`, the glued
stabilizer of `ι₁'` and `ι₂'` factors as the glued stabilizer of `ι₁` and `ι₂` followed by
`κ₁ × κ₂`. -/
theorem gluedStabilizer_prodMap_apply (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l)
    (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l) (σ : S₁ × S₂) :
    gluedStabilizer ι₁' ι₂' R (κ₁.prodMap κ₂ σ) = gluedStabilizer ι₁ ι₂ R σ := by
  simp [hκ₁, hκ₂]

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- **Enlarging the stabilizers of a right inverse.** If the stabilizers factor as
`ιᵢ = ιᵢ' ∘ κᵢ`, a right inverse `Q` of the stabilized glued operator `A_R` gives the right
inverse `(id × (κ₁ × κ₂)) ∘ Q` of the glued operator `A_R'` stabilized by `ι₁'` and `ι₂'`
(`ContinuousLinearMap.rightInverse_prodMap_comp_coprod`). -/
theorem rightInverse_prodMap_comp (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))) :
    Function.RightInverse (((ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁.prodMap
      κ₂)).comp Q)
      (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁' ι₂' R)) :=
  ContinuousLinearMap.rightInverse_prodMap_comp_coprod (gluedStabilizer_prodMap_apply hκ₁ hκ₂) hQ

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
  simp only [neckPreglue_prodMap_prodMap,
    ContinuousLinearMap.coprod_apply_prodMap (gluedStabilizer_prodMap_apply hκ₁ hκ₂),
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
  injective_symm_comp_kerCoprodHom _ _ _

/-- **Exactness at `E₁ × E₂`.** When the gluing map is bijective, the elements of `E₁ × E₂`
with vanishing obstruction are exactly the images of `ker D_R`. -/
theorem exact_gluingKerInclusion_gluingObstruction (h : Function.Bijective (gluingKerMap hQ)) :
    Function.Exact (gluingKerInclusion hQ h) (gluingObstruction hQ) :=
  exact_symm_comp_kerCoprodHom_parameterProj_comp _ _
    (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h)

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
  exact_parameterProj_comp_parameterToCoker _ _ (g := (gluingKerMap hQ).toLinearMap) h

/-- **Splitting of the kernel.** When the gluing map is bijective, `ker D_R → E₁ × E₂` is onto,
so that `ker D_R ≃ E₁ × E₂`, exactly when the obstruction map vanishes. -/
theorem gluingKerInclusion_surjective_iff (h : Function.Bijective (gluingKerMap hQ)) :
    Function.Surjective (gluingKerInclusion hQ h) ↔ gluingObstruction hQ = 0 :=
  (surjective_symm_comp_kerCoprodHom_iff _ _
    (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h)).trans <| by
      rw [← toLinearMap_zero]
      exact coe_inj (f := gluingObstruction hQ)

/-- **Splitting of the cokernel.** When the gluing map is onto, `S₁ × S₂ → coker D_R` is
injective, so that `S₁ × S₂ ≃ coker D_R`, exactly when the obstruction map vanishes. -/
theorem parameterToCoker_injective_iff_gluingObstruction_eq_zero
    (h : Function.Surjective (gluingKerMap hQ)) :
    Function.Injective (parameterToCoker ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL) (gluedStabilizer ι₁ ι₂ R)) ↔ gluingObstruction hQ = 0 :=
  (parameterToCoker_injective_iff _ _ (g := (gluingKerMap hQ).toLinearMap) h).trans <| by
    rw [← toLinearMap_zero]
    exact coe_inj (f := gluingObstruction hQ)

end ExactSequence

end TauCeti.StripSobolev
