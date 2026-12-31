/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.Lp.Operator.IndicatorTail

/-!
# The kernels of a cylinder operator glued into the end of an operator on a domain with a band chart

At the boundary of a one-parameter family of Floer solutions on a punctured Riemann surface, a
solution breaks off a Floer cylinder at one of its ends, and gluing reverses the breaking. The glued
solutions near a broken configuration are parametrized by the kernels of the linearized operators
of the pieces: the linear part of gluing is a map from these kernels into the kernel of the
linearized operator of the glued configuration. This file constructs that map for first-order
operators on a domain `U` of the plane with a conformal band chart `φ`
(`TauCeti.ConformalBandChart`), into whose end the operator of a cylinder is glued, and proves that
it is injective for long necks. The end charts of the pair of pants and the end lift of the PSS
planes are such charts.

The setting is that of `TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing`. The operator `D` on
`U` acts from `W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially bounded coefficient field `M`
on the conformal jets of a weight `ρ`, the operator `D_N` of the cylinder through an essentially
bounded coefficient field `N`, and their ends match along `φ`. Sections of the cylinder are moved
to `U` by a far-end transfer `Tr`, which on `L²` jets is the transfer along `φ` with a cutoff `β`
whose jet coefficient is essentially bounded and, beyond some height `a`, is that of the cutoff
`1`. The pieces
are stabilized by bounded linear maps `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²`, the sections `ι₂ σ`
vanishing for `s < -T`, with finite-dimensional kernels `E₁` and `E₂` of the stabilized operators
`(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ`. A first-order operator `D'` on `U` whose
coefficient field is close to `M` below the height `R` and to the translated cylinder field
`N(s - 2R, t)` beyond it is stabilized by the glued stabilizer `j_R`
(`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel `E'` of
`A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)`.

* **Pregluing.** Two elements `(ξ₁, σ₁) ∈ E₁` and `(ξ₂, σ₂) ∈ E₂` are preglued to
  `(ξ₁ + Tr (β_R ξ₂(· - 2R, ·)), σ₁, σ₂)` (`TauCeti.ConformalBandChart.endPreglue`): the cylinder
  section is translated along the neck, cut off by the slowly varying cutoff
  `β_R(s) = ψ(2 s / R - 1)` and transferred to the end. This nearly lies in `E'`: its image under
  `A'` is at most `δ ‖ξ₁‖` below `R`, a multiple of the part of `ξ₁` beyond `R`, and the error
  `(ε + 2 L B / R) ‖ξ₂‖` of the cylinder piece, by
  `TauCeti.StripSobolev.norm_jetOperator_cutoffL_translate_add_le`.
* **The gluing map.** For a right inverse `Q` of `A'`, the gluing map `E₁ × E₂ → E'`
  (`TauCeti.ConformalBandChart.endGluingKerMap`) corrects the pregluing `p` of `k` to
  `p - Q (A' p)`.
* **Injectivity.** Below the height `R / 2` the pregluing is `ξ₁`, and beyond `R + 1` its cylinder
  piece is the transfer of the translated `ξ₂`, which loses at most a factor `2` where the
  conformal scale `r` and the weight satisfy `r √ρ ≥ 1`
  (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_transferCoeff_one`). So the pregluing controls
  both elements up to their tails beyond the neck, which are uniformly small on the
  finite-dimensional kernels for long necks. Hence for every bound `C` and every long neck, the
  gluing map along any right inverse of norm at most `C` is injective
  (`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective`). Right inverses
  bounded independently of `R` exist
  (`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`),
  so `dim E₁ + dim E₂ ≤ dim E'` for long necks
  (`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`).

This is the analogue, for a cylinder glued into the end of a domain of the plane, of the pregluing
half of the kernel comparison for two cylinder operators glued along a long neck
(`TauCeti.StripSobolev.gluingKerMap`).

## Main definitions

* `TauCeti.ConformalBandChart.endPreglue`: pregluing a cylinder section into the end.
* `TauCeti.ConformalBandChart.endGluingKerMap`: the gluing map `E₁ × E₂ → E'` of the stabilized
  kernels.
* `TauCeti.ConformalBandChart.endPreglueKerEquiv`: for unstabilized kernels, the projection of
  the pregluing to the kernel of the glued operator, when it is a bijection, as a linear
  isomorphism.

## Main results

* `TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective`: the gluing map
  is injective for long necks and uniformly bounded right inverses.
* `TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`: for
  long necks the kernel of the stabilized glued operator has dimension at least `dim E₁ + dim E₂`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through pregluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open scoped ENNReal Topology

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ : ℝ × ℝ → ℝ}

/-- **Pregluing a cylinder into the end of a domain.** For a far-end transfer
`Tr : W^{1,2}(ℝ × S¹, V) → W^{1,2}_0(U, V)`, the map sending `((ξ₁, σ₁), (ξ₂, σ₂))` to
`(ξ₁ + Tr (β_R ξ₂(· - 2R, ·)), (σ₁, σ₂))`: the cylinder section is translated by `2R` along the
neck, cut off by the slowly varying cutoff `β_R(s) = ψ(2 s / R - 1)` (`TauCeti.slowCutoff`), which
is `0` below `R / 2` and `1` beyond `R`, and transferred to `U`; the stabilizer components are kept
(`TauCeti.ConformalBandChart.endPreglue_apply`). The section on `U` is not cut off. These are the
splicing conventions of the glued stabilizer `TauCeti.ConformalBandChart.endGluedStabilizer` and of
the right inverses of `exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`. -/
def endPreglue (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) (R : ℝ) :
    (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂) →L[ℝ]
      ConformalSobolev.H1 V U ρ × (S₁ × S₂) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) +
    Tr.comp ((cutoffL 2 (contDiff_slowCutoff R)
      (fun s ↦ by rw [slowCutoff_apply]; exact abs_neckCutoff_le_add _ _)
      (fun s ↦ by rw [deriv_slowCutoff]; exact abs_deriv_neckCutoff_le_add _ _)).comp
        ((translate 2 (CylinderSobolev.testSection V)
          (-(2 * R))).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The pregluing at an end keeps the stabilizer components. -/
@[simp]
theorem endPreglue_apply_snd (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) (R : ℝ)
    (k : (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂)) :
    (endPreglue Tr R k).2 = (k.1.2, k.2.2) := by
  simp [endPreglue]

/-- The pregluing at an end is `(ξ₁ + Tr (β_R ξ₂(· - 2R, ·)), (σ₁, σ₂))`, with the cutoff operator
written for any bounds of the slow cutoff `β_R`. -/
theorem endPreglue_apply (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) {R B : ℝ}
    (hβ : ContDiff ℝ 2 (slowCutoff R))
    (hβB : ∀ s, |slowCutoff R s| ≤ B)
    (hβ'B : ∀ s, |deriv (slowCutoff R) s| ≤ B)
    (k : (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂)) :
    endPreglue Tr R k = (k.1.1 + Tr (cutoffL 2 hβ hβB hβ'B
      (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) k.2.1)), (k.1.2, k.2.2)) := by
  simp [endPreglue, cutoffL_congr (contDiff_slowCutoff R) hβ _ _ hβB hβ'B]

/-- **The gluing map of the stabilized kernels at an end.** Let `A₁ (ξ, σ) = D ξ + ι₁ σ` and
`A₂ (ξ, σ) = D_N ξ + ι₂ σ` be the stabilized operators on `U` and on the cylinder, with
coefficient fields `M` and `N` and kernels `E₁` and `E₂`, and let
`A' (ξ, σ₁, σ₂) = D' ξ + j_R (σ₁, σ₂)` be a stabilized operator on `U` with the glued stabilizer
`j_R = Φ.endGluedStabilizer ι₁ ι₂ R`, with kernel `E'`. For a far-end transfer `Tr` and a right
inverse `Q` of `A'`, the gluing map `E₁ × E₂ → E'` preglues
(`TauCeti.ConformalBandChart.endPreglue`) and corrects the result into `E'` along the range of `Q`:
it sends `k` to `p - Q (A' p)` for the pregluing `p` of `k`
(`TauCeti.ConformalBandChart.coe_endGluingKerMap_apply`). For long necks, operators `D'` close to
the glued operator and uniformly bounded right inverses it is injective
(`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective`). -/
def endGluingKerMap (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) {R : ℝ}
    (M N : ℝ × ℝ → V × V × V →L[ℝ] W) {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    {Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))) :
    (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker →L[ℝ]
    (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker :=
  (ContinuousLinearMap.projKerOfRightInverse _ Q hQ).comp
    ((endPreglue Tr R).comp ((Submodule.subtypeL _).prodMap (Submodule.subtypeL _)))

/-- The gluing map at an end sends `k` to `p - Q (A' p)`, for the pregluing `p` of `k`. -/
@[simp]
theorem coe_endGluingKerMap_apply (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {R : ℝ} (M N : ℝ × ℝ → V × V × V →L[ℝ] W) {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    {Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)))
    (k : (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker ×
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker) :
    (Φ.endGluingKerMap Tr M N hQ k : ConformalSobolev.H1 V U ρ × (S₁ × S₂)) =
      endPreglue Tr R ((k.1 : _ × S₁), (k.2 : _ × S₂)) -
        Q ((((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))
            (endPreglue Tr R ((k.1 : _ × S₁), (k.2 : _ × S₂)))) :=
  (rfl)

/-- **The gluing isomorphism of unstabilized kernels at an end.** Let `K₁` be a subspace of
`W^{1,2}_0(U, V)` and `K₂` one of `W^{1,2}(ℝ × S¹, V)`, such as the kernels of surjective operators
on `U` and on the cylinder, and let `Q` be a right inverse of an operator `D'` on `U`. If pregluing
`(k₁, k₂)` (`TauCeti.ConformalBandChart.endPreglue`, with no stabilizers) and projecting the result
`p` to the kernel of `D'` along `Q`, `p ↦ p - Q (D' p)`, is a bijection `K₁ × K₂ → ker D'`, as it
is for long necks and right inverses of bounded norm, this is that bijection as a linear
isomorphism (`TauCeti.ConformalBandChart.endPreglueKerEquiv_apply`). -/
def endPreglueKerEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) (R : ℝ)
    {K₁ : Submodule ℝ (ConformalSobolev.H1 V U ρ)} {K₂ : Submodule ℝ (CylinderSobolev.H1 V)}
    {D' : ConformalSobolev.H1 V U ρ →L[ℝ] F} {Q : F →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q D')
    (h : Function.Bijective fun k : K₁ × K₂ ↦ D'.projKerOfRightInverse Q hQ
      (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    (K₁ × K₂) ≃ₗ[ℝ] D'.ker := by
  -- Elaborating `h` against the bijectivity goal only once the linear map is built avoids a slow
  -- unification of the two functions while the map still has metavariables.
  refine LinearEquiv.ofBijective
    { toFun := fun k ↦ D'.projKerOfRightInverse Q hQ
        (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1
      map_add' := fun k k' ↦ by
        rw [← map_add, ← Prod.fst_add, ← map_add]
        -- The pairs `((k₁, ()), (k₂, ()))` add componentwise, and `Unit` has a single element.
        rfl
      map_smul' := fun c k ↦ by
        rw [RingHom.id_apply, ← map_smul, ← Prod.smul_fst, ← map_smul]
        -- Scalars act on the pairs `((k₁, ()), (k₂, ()))` componentwise.
        rfl } ?_
  exact h

/-- `TauCeti.ConformalBandChart.endPreglueKerEquiv` sends `(k₁, k₂)` to the projection
`p - Q (D' p)` to the kernel of `D'` of the pregluing `p` of `(k₁, k₂)`. -/
@[simp]
theorem endPreglueKerEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) (R : ℝ)
    {K₁ : Submodule ℝ (ConformalSobolev.H1 V U ρ)} {K₂ : Submodule ℝ (CylinderSobolev.H1 V)}
    {D' : ConformalSobolev.H1 V U ρ →L[ℝ] F} {Q : F →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q D')
    (h : Function.Bijective fun k : K₁ × K₂ ↦ D'.projKerOfRightInverse Q hQ
      (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (k : K₁ × K₂) :
    endPreglueKerEquiv Tr R hQ h k = D'.projKerOfRightInverse Q hQ
      (endPreglue (S₁ := Unit) (S₂ := Unit) Tr R (((k.1 : _), ()), ((k.2 : _), ()))).1 :=
  (rfl)

/-! ### The pregluing error and the control of the pieces -/

section Preglue

variable {β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ}

/-- The stabilized glued operator applied to the pregluing of `(ξ₁, σ₁)` in the kernel of the
stabilized operator on `U` and `(ξ₂, σ₂)`: the difference of the operators of `M'` and `M` on `ξ₁`,
split at the height `R`, plus, read along the chart, the operator of the coefficient field of `D'`
on the cut-off translated `ξ₂` plus the translated stabilizer. -/
private theorem coprod_endPreglue_eq
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure) {R : ℝ}
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM' : MemLp M' ∞ (volume.restrict U))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    {ξ₁ : ConformalSobolev.H1 V U ρ} {σ₁ : S₁} {ξ₂ : CylinderSobolev.H1 V} {σ₂ : S₂}
    (hk₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁) (ξ₁, σ₁) = 0) :
    (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))
          (endPreglue Tr R ((ξ₁, σ₁), (ξ₂, σ₂))) =
      (Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord R)
          (jetOperator 2 (volume.restrict U) M' ξ₁.val -
            jetOperator 2 (volume.restrict U) M ξ₁.val) +
        Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord R).compl
          (jetOperator 2 (volume.restrict U) M' ξ₁.val -
            jetOperator 2 (volume.restrict U) M ξ₁.val)) +
      Φ.lpEquiv (jetOperator 2 stripMeasure
        (fun ζ ↦ (M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ))
          (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
            (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂) :
              Lp (V × V × V) 2 stripMeasure) + translateLp (-(2 * R)) (ι₂ σ₂)) := by
  have hMξ : jetOperator 2 (volume.restrict U) M ξ₁.val + ι₁ σ₁ = 0 := by
    simpa using hk₁
  rw [Lp.indicatorMultiplication_add_compl, endPreglue_apply Tr (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ]
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, hTr, endGluedStabilizer_apply, map_add]
  rw [Φ.jetOperator_transfer hβN hM', eq_neg_of_add_eq_zero_right hMξ]
  abel

/-- **The error of the pregluing.** Let `(ξ₁, σ₁)` and `(ξ₂, σ₂)` lie in the kernels of the
stabilized operators on `U` and on the cylinder. Then the stabilized glued operator applied to their
pregluing is at most `δ ‖ξ₁‖`, from below `R`, where `M'` is within `δ` of `M`, plus `Bd` times the
part of `ξ₁` beyond `R`, plus the error `(ε + 2 L B' τ / R) ‖ξ₂‖` of the cylinder piece, where the
coefficient field of `D'` read along the chart is within `ε` of the translated cylinder field. -/
private theorem norm_coprod_endPreglue_le
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure) {τ : ℝ}
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    {R L δ ε Bd B' T : ℝ} (hR : 0 < R)
    (hRT : T ≤ R) (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict U)) (hM' : MemLp M' ∞ (volume.restrict U))
    (hN : MemLp N ∞ stripMeasure)
    (hMB' : ∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B')
    (hBd : ∀ᵐ z ∂(volume.restrict U), ‖M' z - M z‖ ≤ Bd)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ ε)
    {ξ₁ : ConformalSobolev.H1 V U ρ} {σ₁ : S₁} {ξ₂ : CylinderSobolev.H1 V} {σ₂ : S₂}
    (hk₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁) (ξ₁, σ₁) = 0)
    (hk₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂)
      (ξ₂, σ₂) = 0) :
    ‖(((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))
          (endPreglue Tr R ((ξ₁, σ₁), (ξ₂, σ₂)))‖ ≤
      δ * ‖ξ₁‖ + Bd * ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord R)
        (ξ₁ : Lp (V × V × V) 2 (volume.restrict U))‖ +
        (ε + 2 / R * L * (B' * τ)) * ‖ξ₂‖ := by
  set f : Lp (V × V × V) 2 (volume.restrict U) := ξ₁.val with hf_def
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂)
  have hGR := (hM'.comp_quasiMeasurePreserving_top Φ.quasiMeasurePreserving_chart).clm_comp ∞ hβN
  have hB' : 0 ≤ B' := nonneg_of_ae_norm_le_stripMeasure (Φ.quasiMeasurePreserving_chart.ae hMB')
  have hGRB : ∀ᵐ ζ ∂stripMeasure, ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ)‖ ≤ B' * τ := by
    filter_upwards [Φ.quasiMeasurePreserving_chart.ae hMB', hτ] with ζ hζ hτζ
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hζ hτζ (norm_nonneg _) hB')
  -- The cylinder piece nearly solves the equation of the translated cylinder.
  have hβι : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 1 →
      translateLp (-(2 * R)) (ι₂ σ₂) ζ = 0 := by
    filter_upwards [ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ₂] with ζ h hζ
    exact h (lt_of_not_ge fun hle ↦ hζ (slowCutoff_eq_one hR.le (by linarith)))
  have hcyl := StripSobolev.norm_jetOperator_cutoffL_translate_add_le hN hGR (-(2 * R))
    (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ hGRB
    (abs_deriv_slowCutoff_le hR hL) hε hGN hk₂ hβι
  -- The piece on `U` only sees the difference of `M'` and `M`.
  have hcore' := (norm_indicatorMultiplication_jetOperator_sub_le
    (Φ.measurableSet_le_fst_bandCoord R).compl hM hM'
      (hcore.mono fun _ h hz ↦ h (by simpa using hz)) f).trans
    (mul_le_mul_of_nonneg_left (Lp.norm_indicatorMultiplication_apply_le _ f) hδ)
  rw [hf_def, Submodule.norm_coe] at hcore'
  have hfar := norm_indicatorMultiplication_jetOperator_sub_le
    (Φ.measurableSet_le_fst_bandCoord R) hM hM' (hBd.mono fun _ h _ ↦ h) f
  have hX : ‖jetOperator 2 stripMeasure
      (fun ζ ↦ (M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ))
        (y : Lp (V × V × V) 2 stripMeasure) + translateLp (-(2 * R)) (ι₂ σ₂)‖ ≤
      (ε + 2 / R * L * (B' * τ)) * ‖ξ₂‖ := hcyl
  rw [Φ.coprod_endPreglue_eq hTr hβN hβ hM' hk₁]
  refine (norm_add₃_le).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  linarith

/-- **The pregluing controls the piece on `U` up to its tail.** Below the height `R / 2`, where the
slow cutoff vanishes, the pregluing `ξ₁ + Tr (β_R ξ₂(· - 2R, ·))` is `ξ₁`, so it bounds `ξ₁` up to
the part of `ξ₁` beyond `R / 2`. -/
private theorem norm_le_norm_endPreglue_add_fst
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure) {R : ℝ} (hR : 0 < R)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (ξ₁ : ConformalSobolev.H1 V U ρ) (ξ₂ : CylinderSobolev.H1 V) :
    ‖ξ₁‖ ≤ ‖ξ₁ + Tr (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
          (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂))‖ +
      ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord (R / 2))
        (ξ₁ : Lp (V × V × V) 2 (volume.restrict U))‖ := by
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂) with hy_def
  set f : Lp (V × V × V) 2 (volume.restrict U) := ξ₁.val with hf_def
  set g : Lp (V × V × V) 2 (volume.restrict U) := (Tr y).val with hg_def
  have hy := coeFn_cutoffL (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂)
  rw [← hy_def, coe_translate] at hy
  have hb := Φ.measurableSet_le_fst_bandCoord (R / 2)
  -- Below `R / 2` the transferred piece vanishes.
  have hg0 : Lp.indicatorMultiplication ℝ 2 hb.compl g = 0 := by
    refine Lp.ext ?_
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hb.compl g,
      Φ.coeFn_transfer hβN (y : Lp (V × V × V) 2 stripMeasure),
      Φ.quasiMeasurePreserving_bandCoord.ae hy,
      Lp.coeFn_zero (V × V × V) 2 (volume.restrict U)] with z h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.zero_apply]
    by_cases hz : z ∈ {z : ℝ × ℝ | R / 2 ≤ (Φ.bandCoord z).1}ᶜ
    · have hs : (Φ.bandCoord z).1 < R / 2 := by simpa using hz
      have h0 := slowCutoff_eventuallyEq_zero hR hs
      rw [indicator_of_mem hz, hg_def, hTr, h₂, h₃, cutoffCoeff_apply, h0.eq_of_nhds, h0.deriv_eq,
        deriv_const]
      simp [Prod.mk_zero_zero]
    · rw [indicator_of_notMem hz]
  have hcompl : Lp.indicatorMultiplication ℝ 2 hb.compl f =
      Lp.indicatorMultiplication ℝ 2 hb.compl (f + g) := by
    rw [map_add, hg0, add_zero]
  have h1 : ‖ξ₁‖ ≤ ‖Lp.indicatorMultiplication ℝ 2 hb f‖ +
      ‖Lp.indicatorMultiplication ℝ 2 hb.compl f‖ := by
    rw [← Submodule.norm_coe ξ₁, ← hf_def]
    exact Lp.norm_le_norm_indicatorMultiplication_add_compl hb f
  have hfg : ‖f + g‖ = ‖ξ₁ + Tr y‖ := by
    rw [hf_def, hg_def, ← Submodule.coe_add, Submodule.norm_coe]
  rw [hcompl] at h1
  rw [← hfg]
  linarith [Lp.norm_indicatorMultiplication_apply_le (𝕜 := ℝ) hb.compl (f + g)]

/-- Beyond the height `R + 1 ≥ a`, where the slow cutoff is `1` and the cutoff `β` of the transfer
is `1` to first order, the cut-off translated cylinder section `β_R ξ₂(· - 2R, ·)` is
`ξ₂(· - 2R, ·)` itself, and the jet coefficient of the transfer loses at most a factor `2` on it
where `r √ρ ≥ 1` (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_transferCoeff_one`). -/
private theorem norm_indicatorMultiplication_translateLp_le_two_mul
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure) {a : ℝ}
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {R : ℝ}
    (hR : 2 ≤ R) (hRa : a ≤ R + 1) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (ξ₂ : CylinderSobolev.H1 V) :
    ‖Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | R + 1 ≤ z.1})
        (translateLp (-(2 * R)) (ξ₂ : Lp (V × V × V) 2 stripMeasure))‖ ≤
      2 * ‖Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | R + 1 ≤ z.1})
        (jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
          (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
            (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂) :
              Lp (V × V × V) 2 stripMeasure))‖ := by
  have hy := coeFn_cutoffL (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂)
  rw [coe_translate] at hy
  have hB : MeasurableSet {z : ℝ × ℝ | R + 1 ≤ z.1} :=
    measurableSet_le measurable_const measurable_fst
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hB
      (translateLp (-(2 * R)) (ξ₂ : Lp (V × V × V) 2 stripMeasure)),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hB (jetOperator 2 stripMeasure (Φ.transferCoeff ρ β)
        (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
          (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂) :
            Lp (V × V × V) 2 stripMeasure)),
    coeFn_jetOperator hβN
      (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
        (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂) :
          Lp (V × V × V) 2 stripMeasure), hy] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  by_cases hζ : ζ ∈ {z : ℝ × ℝ | R + 1 ≤ z.1}
  · have hζ' : R + 1 ≤ ζ.1 := hζ
    have h1 := slowCutoff_eventuallyEq_one (by linarith : (0 : ℝ) ≤ R) (s := ζ.1) (by linarith)
    rw [indicator_of_mem hζ, indicator_of_mem hζ, h₃, h₄, cutoffCoeff_apply,
      h1.eq_of_nhds, h1.deriv_eq, deriv_const, hβ1 ζ (by linarith)]
    simpa using Φ.norm_le_two_mul_norm_transferCoeff_one (hρ ζ (by linarith))
      ((translateLp (-(2 * R)) (ξ₂ : Lp (V × V × V) 2 stripMeasure)) ζ)
  · simp [indicator_of_notMem hζ]

/-- **The pregluing controls the cylinder piece up to its tail.** Beyond the height `R + 1 ≥ a`,
where the slow cutoff is `1`, the cylinder piece of the pregluing `ξ₁ + Tr (β_R ξ₂(· - 2R, ·))` is
the transfer of `ξ₂(· - 2R, ·)` itself, which loses at most a factor `2` where `r √ρ ≥ 1`, so the
pregluing bounds the part of `ξ₂` on `s ≥ 1 - R` up to the part of `ξ₁` beyond `R + 1`. -/
private theorem norm_le_norm_endPreglue_add_snd
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure) {a : ℝ}
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {R : ℝ}
    (hR : 2 ≤ R) (hRa : a ≤ R + 1) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (ξ₁ : ConformalSobolev.H1 V U ρ) (ξ₂ : CylinderSobolev.H1 V) :
    ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - R}ᶜ)
        (measurableSet_lt measurable_fst measurable_const).compl
          (ξ₂ : Lp (V × V × V) 2 stripMeasure)‖ ≤
      2 * (‖ξ₁ + Tr (cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
          (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂))‖ +
        ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord (R + 1))
          (ξ₁ : Lp (V × V × V) 2 (volume.restrict U))‖) := by
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) ξ₂)
  set f : Lp (V × V × V) 2 (volume.restrict U) := ξ₁.val with hf_def
  set g : Lp (V × V × V) 2 (volume.restrict U) := (Tr y).val with hg_def
  have hb := Φ.measurableSet_le_fst_bandCoord (R + 1)
  have hB : MeasurableSet {z : ℝ × ℝ | R + 1 ≤ z.1} :=
    measurableSet_le measurable_const measurable_fst
  -- The part of `ξ₂` on `s ≥ 1 - R` is the part of its translate beyond `R + 1`.
  have htr := translateLp_indicatorMultiplication
    (measurableSet_lt measurable_fst measurable_const :
      MeasurableSet {z : ℝ × ℝ | z.1 < 1 - R}).compl hB (-(2 * R)) (fun z ↦ by
      simp only [mem_ofPred_eq, mem_compl_iff, Prod.fst_add, not_lt]
      constructor <;> intro h <;> linarith) (ξ₂ : Lp (V × V × V) 2 stripMeasure)
  -- Beyond `R + 1` the cutoff is `1`, and the transfer loses at most a factor `2`.
  have hlow := Φ.norm_indicatorMultiplication_translateLp_le_two_mul hβN hβ1 hρ hR hRa hβ ξ₂
  -- The transferred piece beyond `R + 1` is the pregluing beyond `R + 1` minus `ξ₁` there.
  have hgle : ‖Lp.indicatorMultiplication ℝ 2 hb g‖ ≤ ‖f + g‖ +
      ‖Lp.indicatorMultiplication ℝ 2 hb f‖ := by
    have : Lp.indicatorMultiplication ℝ 2 hb g =
        Lp.indicatorMultiplication ℝ 2 hb (f + g) - Lp.indicatorMultiplication ℝ 2 hb f := by
      rw [map_add, add_sub_cancel_left]
    rw [this]
    exact (norm_sub_le _ _).trans (by
      linarith [Lp.norm_indicatorMultiplication_apply_le (𝕜 := ℝ) hb (f + g)])
  have hfg : ‖f + g‖ = ‖ξ₁ + Tr y‖ := by
    rw [hf_def, hg_def, ← Submodule.coe_add, Submodule.norm_coe]
  -- The transferred piece beyond `R + 1` is the transfer of the cylinder piece beyond `R + 1`.
  have hind : Lp.indicatorMultiplication ℝ 2 hb g = Φ.lpEquiv (Lp.indicatorMultiplication ℝ 2 hB
      (jetOperator 2 stripMeasure (Φ.transferCoeff ρ β) (y : Lp (V × V × V) 2 stripMeasure))) := by
    rw [hg_def, hTr, transfer_apply, Φ.lpEquiv_indicatorMultiplication]
  rw [hind, LinearIsometryEquiv.norm_map, hfg] at hgle
  rw [← LinearIsometryEquiv.norm_map (translateLp (E := V × V × V) (p := 2) (-(2 * R))), htr]
  linarith

end Preglue

/-- **Uniformly small tails of the kernels.** For finite-dimensional kernels `E₁` and `E₂` of the
stabilized operators on `U` and on the cylinder and `θ > 0`, there is `R₁` such that for every
`a ≥ R₁` the elements of `E₁` have their parts beyond the height `a` of the chart, and the elements
of `E₂` their parts on `s < 1 - a`, at most `θ` times their norms. -/
private theorem exists_forall_ge_norm_indicatorMultiplication_ker_le
    {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] {θ : ℝ} (hθ : 0 < θ) :
    ∃ R₁ : ℝ, ∀ a ≥ R₁,
      (∀ k ∈ (((jetOperator 2 (volume.restrict U) M).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker,
        ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord a)
          ((k : ConformalSobolev.H1 V U ρ × S₁).1 : Lp (V × V × V) 2 (volume.restrict U))‖ ≤
            θ * ‖k‖) ∧
      ∀ k ∈ (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).ker, ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - a})
          (measurableSet_lt measurable_fst measurable_const)
            ((k : CylinderSobolev.H1 V × S₂).1 : Lp (V × V × V) 2 stripMeasure)‖ ≤ θ * ‖k‖ := by
  have h₁ := Lp.eventually_forall_norm_indicatorMultiplication_le_mul ENNReal.ofNat_ne_top
    ((((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker.map
        ((ConformalSobolev.H1 V U ρ).subtype ∘ₗ LinearMap.fst ℝ _ S₁))
    Φ.measurableSet_le_fst_bandCoord (fun _ _ hab _ hz ↦ hab.trans hz)
    (eq_empty_of_forall_notMem fun z hz ↦ by
      have := mem_iInter.1 hz ((Φ.bandCoord z).1 + 1)
      simp only [mem_ofPred_eq] at this
      linarith) hθ
  have h₂ := Lp.eventually_forall_norm_indicatorMultiplication_le_mul ENNReal.ofNat_ne_top
    ((((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker.map
      ((CylinderSobolev.H1 V).subtype ∘ₗ LinearMap.fst ℝ _ S₂))
    (s := fun a ↦ {z : ℝ × ℝ | z.1 < 1 - a})
    (fun _ ↦ measurableSet_lt measurable_fst measurable_const)
    (fun _ _ hab _ hz ↦ by simp only [mem_ofPred_eq] at hz ⊢; linarith)
    (eq_empty_of_forall_notMem fun z hz ↦ by
      have := mem_iInter.1 hz (1 - z.1)
      simp only [mem_ofPred_eq] at this
      linarith) hθ
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (h₁.and h₂)
  exact ⟨R₁, fun a ha ↦ ⟨fun k hk ↦ ((hR₁ a ha).1 _ ⟨k, hk, rfl⟩).trans
      (mul_le_mul_of_nonneg_left (by simpa using norm_fst_le k) hθ.le),
    fun k hk ↦ ((hR₁ a ha).2 _ ⟨k, hk, rfl⟩).trans
      (mul_le_mul_of_nonneg_left (by simpa using norm_fst_le k) hθ.le)⟩⟩

section Injective

variable {β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {τ a : ℝ}

/-- **The pregluing bounds the pair of kernel elements.** If the pregluing of `(k₁, k₂)` has norm at
most `X`, and the parts of the element `k₁` on `U` beyond the heights `R / 2` and `R + 1` and the
part of the cylinder element `k₂` on `s < 1 - R` are at most `θ ‖(k₁, k₂)‖`, then
`‖(k₁, k₂)‖ ≤ 2 X + 3 θ ‖(k₁, k₂)‖`. -/
private theorem norm_le_of_norm_endPreglue_le
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) {R X θ : ℝ}
    (hR : 2 ≤ R) (hRa : a ≤ R + 1) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1)
    (k₁ : ConformalSobolev.H1 V U ρ × S₁) (k₂ : CylinderSobolev.H1 V × S₂)
    (hP : ‖endPreglue Tr R (k₁, k₂)‖ ≤ X)
    (ht₁ : ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord (R / 2))
      (k₁.1 : Lp (V × V × V) 2 (volume.restrict U))‖ ≤ θ * ‖(k₁, k₂)‖)
    (ht₁' : ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord (R + 1))
      (k₁.1 : Lp (V × V × V) 2 (volume.restrict U))‖ ≤ θ * ‖(k₁, k₂)‖)
    (ht₂ : ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - R})
      (measurableSet_lt measurable_fst measurable_const)
        (k₂.1 : Lp (V × V × V) 2 stripMeasure)‖ ≤ θ * ‖(k₁, k₂)‖) :
    ‖(k₁, k₂)‖ ≤ 2 * X + 3 * (θ * ‖(k₁, k₂)‖) := by
  have hPe := endPreglue_apply Tr (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (k₁, k₂)
  have l₁ := Φ.norm_le_norm_endPreglue_add_fst hTr hβN (by linarith) hβ k₁.1 k₂.1
  have l₂ := Φ.norm_le_norm_endPreglue_add_snd hTr hβN hβ1 hρ hR hRa hβ k₁.1 k₂.1
  set y := cutoffL 2 (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
    (translate 2 (CylinderSobolev.testSection V) (-(2 * R)) k₂.1)
  -- The components of the pregluing.
  have hF : ‖k₁.1 + Tr y‖ ≤ X :=
    calc _ = ‖(endPreglue Tr R (k₁, k₂)).1‖ := by rw [hPe]
      _ ≤ X := (norm_fst_le _).trans hP
  have hσ₁ : ‖k₁.2‖ ≤ X :=
    calc _ = ‖(endPreglue Tr R (k₁, k₂)).2.1‖ := by rw [hPe]
      _ ≤ X := ((norm_fst_le _).trans (norm_snd_le _)).trans hP
  have hσ₂ : ‖k₂.2‖ ≤ X :=
    calc _ = ‖(endPreglue Tr R (k₁, k₂)).2.2‖ := by rw [hPe]
      _ ≤ X := ((norm_snd_le _).trans (norm_snd_le _)).trans hP
  -- The cylinder element is its part on `s ≥ 1 - R` plus its tail.
  have hsplit₂ : ‖k₂.1‖ ≤ ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - R})
        (measurableSet_lt measurable_fst measurable_const)
          ((k₂.1 : CylinderSobolev.H1 V) : Lp (V × V × V) 2 stripMeasure)‖ +
      ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - R}ᶜ)
        (measurableSet_lt measurable_fst measurable_const).compl
          ((k₂.1 : CylinderSobolev.H1 V) : Lp (V × V × V) 2 stripMeasure)‖ := by
    rw [← Submodule.norm_coe k₂.1]
    exact Lp.norm_le_norm_indicatorMultiplication_add_compl _ _
  have hX : 0 ≤ X := (norm_nonneg _).trans hP
  have hθN : 0 ≤ θ * ‖(k₁, k₂)‖ := (norm_nonneg _).trans ht₁
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩ <;>
    linarith

/-- Two elements of the kernels of the stabilized pieces whose pregluing `p` satisfies
`p = Q (A' p)` vanish, once the pregluing error is small compared with `‖Q‖` and the tails of the
elements on `U` beyond the neck and of the cylinder elements before it are small: the pregluing is
then bounded by `‖Q‖` times its small error, and it controls both elements up to their tails. -/
private theorem eq_zero_of_endPreglue_eq
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {R L δ ε Bd B' T θ : ℝ} (hR : 2 ≤ R) (hRa : a ≤ R + 1)
    (hRT : T ≤ R) (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {M M' N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict U)) (hM' : MemLp M' ∞ (volume.restrict U))
    (hN : MemLp N ∞ stripMeasure)
    (hMB' : ∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B')
    (hBd : ∀ᵐ z ∂(volume.restrict U), ‖M' z - M z‖ ≤ Bd)
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)} {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    (hcore : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ + (-(2 * R), 0))‖ ≤ ε) (hθ : 0 ≤ θ)
    (ht₁ : ∀ a' ≥ R / 2, ∀ k ∈ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker,
        ‖Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord a')
          ((k : ConformalSobolev.H1 V U ρ × S₁).1 : Lp (V × V × V) 2 (volume.restrict U))‖ ≤
            θ * ‖k‖)
    (ht₂ : ∀ k ∈ (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂).ker, ‖Lp.indicatorMultiplication ℝ 2 (s := {z : ℝ × ℝ | z.1 < 1 - R})
        (measurableSet_lt measurable_fst measurable_const)
          ((k : CylinderSobolev.H1 V × S₂).1 : Lp (V × V × V) 2 stripMeasure)‖ ≤ θ * ‖k‖)
    {Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hsmall : 2 * ‖Q‖ * (δ + Bd * θ + (ε + 2 / R * L * (B' * τ))) + 3 * θ < 1)
    {k₁ : ConformalSobolev.H1 V U ρ × S₁} {k₂ : CylinderSobolev.H1 V × S₂}
    (hk₁ : k₁ ∈ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker)
    (hk₂ : k₂ ∈ (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
      ι₂).ker)
    (h : endPreglue Tr R (k₁, k₂) = Q ((((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))
        (endPreglue Tr R (k₁, k₂)))) :
    k₁ = 0 ∧ k₂ = 0 := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hτ0 : 0 ≤ τ := nonneg_of_ae_norm_le_stripMeasure hτ
  have hB' : 0 ≤ B' := nonneg_of_ae_norm_le_stripMeasure (Φ.quasiMeasurePreserving_chart.ae hMB')
  have hBd0 : 0 ≤ Bd := nonneg_of_ae_norm_le_stripMeasure (Φ.quasiMeasurePreserving_chart.ae hBd)
  set Nk := ‖((k₁, k₂) : (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂))‖
  have hN₁ : ‖k₁‖ ≤ Nk :=
    norm_fst_le ((k₁, k₂) : (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂))
  have hN₂ : ‖k₂‖ ≤ Nk :=
    norm_snd_le ((k₁, k₂) : (ConformalSobolev.H1 V U ρ × S₁) × (CylinderSobolev.H1 V × S₂))
  have hξ₁ : ‖k₁.1‖ ≤ Nk := (norm_fst_le k₁).trans hN₁
  have hξ₂ : ‖k₂.1‖ ≤ Nk := (norm_fst_le k₂).trans hN₂
  -- The pregluing error is at most `e Nk`, so the pregluing is at most `‖Q‖ e Nk`.
  have eA := Φ.norm_coprod_endPreglue_le hTr hβN hτ hR0 hRT hL hβ hδ hε hM hM' hN hMB' hBd hι₂
    hcore hGN (ξ₁ := k₁.1) (σ₁ := k₁.2) (ξ₂ := k₂.1) (σ₂ := k₂.2) (LinearMap.mem_ker.1 hk₁)
    (LinearMap.mem_ker.1 hk₂)
  have htR := (ht₁ R (by linarith) k₁ hk₁).trans (mul_le_mul_of_nonneg_left hN₁ hθ)
  set e := δ + Bd * θ + (ε + 2 / R * L * (B' * τ))
  have eA' : ‖(((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))
        (endPreglue Tr R (k₁, k₂))‖ ≤ e * Nk := by
    have h1 : δ * ‖k₁.1‖ ≤ δ * Nk := mul_le_mul_of_nonneg_left hξ₁ hδ
    have h2 := mul_le_mul_of_nonneg_left htR hBd0
    have h3 : (ε + 2 / R * L * (B' * τ)) * ‖k₂.1‖ ≤ (ε + 2 / R * L * (B' * τ)) * Nk :=
      mul_le_mul_of_nonneg_left hξ₂ (by positivity)
    calc _ ≤ _ := eA
      _ ≤ e * Nk := by nlinarith
  have hPn : ‖endPreglue Tr R (k₁, k₂)‖ ≤ ‖Q‖ * (e * Nk) :=
    ((congrArg norm h).trans_le (Q.le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left eA' (norm_nonneg Q))
  -- The pregluing controls both elements up to their tails, so `Nk ≤ (2 ‖Q‖ e + 3 θ) Nk`.
  have key := Φ.norm_le_of_norm_endPreglue_le hTr hβN hβ1 hρ hR hRa hβ k₁ k₂ hPn
    ((ht₁ (R / 2) le_rfl k₁ hk₁).trans (mul_le_mul_of_nonneg_left hN₁ hθ))
    ((ht₁ (R + 1) (by linarith) k₁ hk₁).trans (mul_le_mul_of_nonneg_left hN₁ hθ))
    ((ht₂ k₂ hk₂).trans (mul_le_mul_of_nonneg_left hN₂ hθ))
  have hN0 : Nk ≤ 0 := by nlinarith [key, hsmall]
  exact ⟨norm_le_zero_iff.1 (hN₁.trans hN0), norm_le_zero_iff.1 (hN₂.trans hN0)⟩

/-- The arithmetic of the injectivity of the gluing map: with `θ = 1 / (64 (C' + 1) (Bd + 1))`,
`δ = 1 / (64 (C' + 1) (τ + 2))`, `ε₀ = 1 / (64 (C' + 1))` and `R ≥ 64 (C' + 1) L B' τ + 1`, the
pregluing error times twice a right inverse of norm at most `C'`, plus three tails, is below `1`. -/
private theorem endGluingKer_arith {X C' Bd τ L B' R δ θ ε₀ : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ C')
    (hBd : 0 ≤ Bd) (hτ : 0 ≤ τ) (hR : 0 < R) (hθ : θ = 1 / (64 * (C' + 1) * (Bd + 1)))
    (hδ : δ = 1 / (64 * (C' + 1) * (τ + 2)))
    (hε₀ : ε₀ = 1 / (64 * (C' + 1))) (hRB : 64 * (C' + 1) * L * B' * τ + 1 ≤ R) :
    2 * X * (δ + Bd * θ + ((δ * (τ + 1) + 2 * ε₀) + 2 / R * L * (B' * τ))) + 3 * θ < 1 := by
  have hc : 0 < C' + 1 := by linarith
  set u := 1 / (64 * (C' + 1)) with hu
  have hXu : X * u ≤ 1 / 64 := by
    rw [hu, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδτ : δ + δ * (τ + 1) = u := by
    rw [hδ, hu]
    field_simp
    ring
  have hBθ : Bd * θ ≤ u := by
    rw [hθ, hu, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hθu : θ ≤ 1 / 64 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hRt : 2 / R * L * (B' * τ) ≤ 2 * u := by
    rw [hu, show 2 / R * L * (B' * τ) = 2 * (L * B' * τ) / R by ring,
      show 2 * (1 / (64 * (C' + 1))) = 2 / (64 * (C' + 1)) by ring,
      div_le_div_iff₀ hR (by positivity)]
    nlinarith
  have hsum : δ + Bd * θ + ((δ * (τ + 1) + 2 * ε₀) + 2 / R * L * (B' * τ)) ≤ 6 * u := by
    linarith
  calc _ ≤ 2 * X * (6 * u) + 3 * θ := by gcongr
    _ < 1 := by nlinarith

/-- **The gluing map at an end is injective for long necks.** Let `φ` be a conformal band chart of
a domain `U` of the plane, and let `Tr : W^{1,2}(ℝ × S¹, V) → W^{1,2}_0(U, V)` be a far-end
transfer: on `L²` jets it is the transfer along `φ` with a cutoff `β` whose jet coefficient is
essentially bounded and, beyond some height `a`, is that of the cutoff `1`. Suppose that the
conformal scale `r` and the weight `ρ` satisfy `r √ρ ≥ 1` beyond the height `a`. Let `D` be a
first-order operator on `U`, realized from `W^{1,2}_0(U, V)` to `L²(U, W)` through an essentially
bounded coefficient field `M` on the conformal jets of `ρ`, and let `D_N` be a first-order operator
on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`, whose ends match: read
along `φ`, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges
to `G(t)` as `s → -∞`, uniformly in `t`. Let `ι₁ : S₁ → L²(U)` and `ι₂ : S₂ → L²` be bounded
linear maps, the sections `ι₂ σ₂` vanishing for `s < -T`, and suppose that the kernels `E₁` and
`E₂` of the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ` and `(ξ, σ) ↦ D_N ξ + ι₂ σ` are
finite-dimensional.

Then for every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every
`R ≥ R₀` and every first-order operator `D'` on `U` whose coefficient field `M'` is bounded by `B`,
is within `δ` of `M` where the height `s` is below `R`, and, read along `φ`, is within `δ` of the
translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the gluing map `E₁ × E₂ → E'`
(`TauCeti.ConformalBandChart.endGluingKerMap`) into the kernel `E'` of the stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)`, along any right inverse of norm at most `C`, is injective.
Right inverses bounded independently of `R` exist when the stabilized pieces are onto
(`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_injective
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Injective (Φ.endGluingKerMap Tr M N hQ) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  -- The transfer coefficient is essentially bounded.
  obtain ⟨τ, hτ⟩ : ∃ τ, ∀ᵐ ζ ∂stripMeasure, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ :=
    ⟨_, ae_le_lpNorm_exponent_top hβN⟩
  have hτ0 : 0 ≤ τ := nonneg_of_ae_norm_le_stripMeasure hτ
  -- Opaque names for the constants keep the arithmetic away from the operator norms.
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 0 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = max C 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  have hC'0 : 0 ≤ C' := hC' ▸ le_max_right _ _
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = B' + max (lpNorm M ∞ (volume.restrict U)) 0 := ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := hBd ▸ add_nonneg hB'0 (le_max_right _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (64 * (C' + 1) * (Bd + 1)) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (64 * (C' + 1) * (τ + 2)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (64 * (C' + 1)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := hθ ▸ by positivity
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  -- The tails of the kernels of the pieces are uniformly small far out on the neck.
  obtain ⟨R₁, hR₁⟩ := Φ.exists_forall_ge_norm_indicatorMultiplication_ker_le (ρ := ρ) (M := M)
    (N := N) (ι₁ := ι₁) (ι₂ := ι₂) hθ0
  refine ⟨δ, hδ0, max (max (max 4 T) (max (2 * T₁) (-T₂)))
      (max (max (2 * L) (64 * (C' + 1) * L * B' * τ + 1)) (max (2 * R₁) (2 * a))),
    fun R hR M' hM' hMB hcore hend Q hQ hQC ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨⟨hR4, hRT⟩, hRT₁, hRT₂⟩, ⟨hRL, hRB⟩, hR1, hRa⟩ := hR
  have hR0 : 0 < R := by linarith
  have hβ := abs_deriv_slowCutoff_le_one hR0 hL hRL
  have hMB' := hMB.mono fun z hz ↦ hz.trans (hB' ▸ le_max_left B 0)
  have hBdM : ∀ᵐ z ∂(volume.restrict U), ‖M' z - M z‖ ≤ Bd := by
    filter_upwards [hMB', ae_le_lpNorm_exponent_top hM] with z h₁ h₂
    exact (norm_sub_le _ _).trans (hBd ▸ add_le_add h₁ (h₂.trans (le_max_left _ _)))
  have hGN := Φ.ae_norm_comp_sub_le Φ.quasiMeasurePreserving_chart hβ1 hτ
    (M := M) hR0 hRa hRT₁
    hRT₂ hδ0.le hT₁ hT₂ hcore hend
  have hsmall := endGluingKer_arith (norm_nonneg Q) (hQC.trans (hC' ▸ le_max_left C 0)) hBd0 hτ0
    hR0 hθ hδ hε₀ hRB
  refine (injective_iff_map_eq_zero _).2 fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ hk ↦ ?_
  have h' := congrArg Subtype.val hk
  rw [coe_endGluingKerMap_apply, ZeroMemClass.coe_zero, sub_eq_zero] at h'
  obtain ⟨rfl, rfl⟩ := Φ.eq_zero_of_endPreglue_eq hTr hβN hτ hβ1 hρ (by linarith) (by linarith)
    hRT hL hβ hδ0.le (by positivity) hM hM' hN hMB' hBdM hι₂ hcore hGN hθ0.le
    (fun a' ha' ↦ (hR₁ a' (by linarith)).1) (hR₁ R (by linarith)).2 hsmall hk₁ hk₂ h'
  rfl

variable [CompleteSpace W] in
/-- **The kernel of the glued operator contains a copy of the kernels of the pieces.** Under the
hypotheses of `exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`, suppose that
`r √ρ ≥ 1` beyond the height `a` and that the kernels `E₁` and `E₂` of the stabilized operators on
`U` and on the cylinder are finite-dimensional. Then for every bound `B` there are `δ > 0` and `R₀`
such that for every `R ≥ R₀` and every `D'` as there whose stabilized operator
`(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` has a finite-dimensional kernel `E'`,
`dim E₁ + dim E₂ ≤ dim E'`: the gluing map along a right inverse bounded independently of `R` is
injective (`exists_forall_ge_forall_endGluingKerMap_injective`). -/
theorem exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    (hρ : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker →
      Module.finrank ℝ (((jetOperator 2 (volume.restrict U) M).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker +
        Module.finrank ℝ (((jetOperator 2 stripMeasure N).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker ≤
      Module.finrank ℝ (((jetOperator 2 (volume.restrict U) M').comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)).ker := by
  obtain ⟨δ₁, hδ₁, R₁, C, hR₁⟩ :=
    Φ.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing hTr hβN hβ1 hM hN hMG
      hNG hι₂ hQ₁ hQ₂ B
  obtain ⟨δ₂, hδ₂, R₂, hR₂⟩ := Φ.exists_forall_ge_forall_endGluingKerMap_injective hTr hβN hβ1
    hρ hM hN hMG hNG (ι₁ := ι₁) hι₂ B C
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max R₁ R₂, fun R hR M' hM' hMB hcore hend _ ↦ ?_⟩
  have hcore₁ := hcore.mono fun z h hz ↦ (h hz).trans (min_le_left δ₁ δ₂)
  have hcore₂ := hcore.mono fun z h hz ↦ (h hz).trans (min_le_right δ₁ δ₂)
  have hend₁ := hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_left δ₁ δ₂)
  have hend₂ := hend.mono fun ζ h hζ ↦ (h hζ).trans (min_le_right δ₁ δ₂)
  obtain ⟨Q, hQ, hQn⟩ := hR₁ R (le_of_max_le_left hR) M' hM' hMB hcore₁ hend₁
  have hQ' : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (Φ.endGluedStabilizer ι₁ ι₂ R)) := fun y ↦ by
    simpa using DFunLike.congr_fun hQ y
  have hinj := hR₂ R (le_of_max_le_right hR) M' hM' hMB hcore₂ hend₂ Q hQ' hQn
  have := Module.Free.of_divisionRing ℝ (((jetOperator 2 (volume.restrict U) M).comp
    (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).ker
  have := Module.Free.of_divisionRing ℝ (((jetOperator 2 stripMeasure N).comp
    (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (Φ.endGluingKerMap Tr M N hQ' : _ →ₗ[ℝ] _)) hinj

end Injective

end ConformalBandChart

end TauCeti
