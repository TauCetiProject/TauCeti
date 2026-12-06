/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Gluing
public import TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel

/-!
# The determinant line of glued operators over the strip

Let `D₁` and `D₂` be first-order operators over the strip `ℝ × [0, 1]`, from a Sobolev space
`jetClosure p S` (`1 ≤ p < ∞`) to `Lᵖ`, such as `W^{1,p}_F` with boundary values in two subspaces
`F₀` and `F₁`, or `W^{1,p}` of the cylinder `ℝ × S¹`, with essentially bounded coefficient
fields `M₁` and `M₂` whose ends match, and let `D_R` be the operator of the glued coefficient field
along a neck of length `2 R`. Stabilize the pieces by
`ιᵢ : Sᵢ → Lᵖ`, so that `Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` is onto with kernel `Eᵢ`, and the glued operator
by the translated stabilizers `j_R`, so that `A_R (ξ, σ₁, σ₂) = D_R ξ + j_R (σ₁, σ₂)` has kernel
`E_R`. For a right inverse `Q` of `A_R`, the corrected pregluing
`TauCeti.StripSobolev.gluingKerMap` is a linear isomorphism `E₁ × E₂ ≃ E_R` for long necks
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). This file turns it
into the ordered isomorphism of determinant lines

`det D₁ ⊗ det D₂ ≃ det D_R`

(`TauCeti.StripSobolev.gluingDetLineEquiv`), an instance of the general stabilized gluing
isomorphism `ContinuousLinearMap.detLineGluingEquiv`. Over `ℝ` it carries orientations of the
determinant lines of the pieces to an orientation of that of the glued operator, which is how
coherent orientations of moduli spaces of Floer trajectories and of holomorphic strips are glued.

**The exact sequence of linear gluing.** The obstruction map `b_R : E₁ × E₂ → S₁ × S₂` is the
middle map of the exact sequence

`0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`

(`TauCeti.StripSobolev.exact_gluingKerInclusion_gluingObstruction`). Its four-term isomorphism
`det (E₁ × E₂) ⊗ (det (S₁ × S₂))^* ≃ det D_R` (`TauCeti.detLineFourTermEquiv`) is the gluing
isomorphism read through the stabilizations of the pieces, up to an explicit sign
(`gluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`). So up to sign the
gluing isomorphism is the four-term isomorphism of this sequence, whose middle map is the
obstruction map `b_R` and whose first map sends `ξ ∈ ker D_R` to the preimage of `(ξ, 0)` under
the gluing map.

**Independence of the right inverse.** The gluing map depends on the right inverse `Q`. If for a
bound `C` every right inverse of norm at most `C` gives a bijective gluing map, as it does for long
necks, then any two such right inverses `Q` and `Q'` give gluing isomorphisms differing by a
positive factor (`TauCeti.StripSobolev.exists_pos_gluingDetLineEquiv_apply_eq_smul`), so they
induce the same orientation transport. The right inverses `Q + s (Q' - Q)`, `s ∈ [0, 1]`, all
have norm at most `C`, the gluing maps along them are invertible and affine in `s`, and so the
determinant of the change between the two gluing maps cannot change sign. Hence for fixed
stabilizers, a bound `C` and every sufficiently long neck, the orientation of `det D_R` glued
from orientations of `det D₁` and `det D₂` does not depend on the choice of right inverse of norm
at most `C`
(`TauCeti.StripSobolev.exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul`).

**Independence of the stabilizers.** If the stabilizers factor as `ιᵢ = ιᵢ' ∘ κᵢ` through
injective maps `κᵢ : Sᵢ → Sᵢ'`, a right inverse `Q` of `A_R` gives the right inverse
`(id × (κ₁ × κ₂)) ∘ Q` of the glued operator stabilized by `ι₁'` and `ι₂'`, whose gluing map
extends that of `Q` (`TauCeti.StripSobolev.gluingKerMap_kerCoprodMap`). By the stabilizer
independence of the general gluing isomorphism
(`ContinuousLinearMap.detLineGluingEquiv_eq_of_kerCoprodMap`), both right inverses induce the
same gluing isomorphism (`TauCeti.StripSobolev.gluingDetLineEquiv_rightInverse_prodMap_comp`).
Comparing two choices of stabilizers with a common enlargement, and using the independence of
the right inverse there, for long necks the gluing isomorphisms of the two choices differ by a
positive factor (`exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_enlargement`,
in the namespace `TauCeti.StripSobolev`). Any two choices `(ι₁, ι₂)` and `(ι₁', ι₂')` have the
common enlargement `(ι₁ + ι₁', ι₂ + ι₂')` on `(S₁ × S₁', S₂ × S₂')`, so this holds for all of them
(`exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_stabilizers`). So the glued
orientation of `det D_R` depends neither on the right inverse nor on the stabilizers.

## Main definitions

* `TauCeti.StripSobolev.gluingDetLineEquiv`: the ordered isomorphism `det D₁ ⊗ det D₂ ≃ det D_R`
  induced by a bijective gluing map.

## Main results

* `gluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv`: the gluing
  isomorphism is the four-term isomorphism of the exact sequence of linear gluing, up to sign.
* `TauCeti.StripSobolev.exists_pos_gluingDetLineEquiv_apply_eq_smul`: right inverses of
  bounded norm give gluing isomorphisms differing by positive factors.
* `TauCeti.StripSobolev.exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul`: for long
  necks, this holds for any two right inverses of norm at most a given bound.
* `TauCeti.StripSobolev.gluingDetLineEquiv_rightInverse_prodMap_comp`: enlarging the
  stabilizers, together with the right inverse, does not change the gluing isomorphism.
* `exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_enlargement`,
  `exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_stabilizers`: for long necks,
  the gluing isomorphisms of two choices of stabilizers differ by a positive factor.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Sections 3.3 and A.2 (linear gluing, stabilization and
  determinant line bundles).
* A. Floer, H. Hofer, *Coherent orientations for periodic orbit problems in symplectic geometry*,
  Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open MeasureTheory Module TensorProduct
open scoped ENNReal

namespace TauCeti.StripSobolev

open ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂]
  {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W} {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure}
  {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
  [FiniteDimensional ℝ ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).ker]
  [FiniteDimensional ℝ ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).ker]

section Definition

variable {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
  (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))

/-- **The determinant-line isomorphism of gluing over the strip.** Let the stabilized pieces
`Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` be onto, and let the gluing map `E₁ × E₂ → E_R` along the right inverse
`Q` of the stabilized glued operator `A_R` be bijective
(`TauCeti.StripSobolev.gluingKerMap`), as it is for long necks. The ordered isomorphism

`det D₁ ⊗ det D₂ ≃ det D_R`

of determinant lines induced by the gluing map through the stabilizations
(`ContinuousLinearMap.detLineGluingEquiv`, which carries the Koszul sign of its ordering). -/
noncomputable def gluingDetLineEquiv
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (gluingKerMap hQ)) :
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL :
        jetClosure p S →L[ℝ] Lp W p stripMeasure) :
          jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine ⊗[ℝ]
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL :
        jetClosure p S →L[ℝ] Lp W p stripMeasure) :
          jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL : jetClosure p S →L[ℝ] Lp W p stripMeasure) :
            jetClosure p S →ₗ[ℝ] Lp W p stripMeasure).detLine :=
  detLineGluingEquiv h₁ h₂ hQ.surjective (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h)

/-- `TauCeti.StripSobolev.gluingDetLineEquiv` is the general stabilized gluing isomorphism
`ContinuousLinearMap.detLineGluingEquiv` of the gluing map. -/
theorem gluingDetLineEquiv_def
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (gluingKerMap hQ)) :
    gluingDetLineEquiv hQ h₁ h₂ h = detLineGluingEquiv h₁ h₂ hQ.surjective
      (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h) :=
  (rfl)

/-- **The gluing isomorphism and the exact sequence of linear gluing.** For `x₁` in
`det E₁ ⊗ (det S₁)^*` and `x₂` in `det E₂ ⊗ (det S₂)^*`, the gluing isomorphism sends the tensor
product of their images in `det D₁` and `det D₂` to the image of their product in
`det (E₁ × E₂) ⊗ (det (S₁ × S₂))^*` (`TauCeti.detLineTensorDualProdEquiv`) under the four-term
isomorphism (`TauCeti.detLineFourTermEquiv`) of the exact sequence of linear gluing

`0 → ker D_R → E₁ × E₂ → S₁ × S₂ → coker D_R → 0`,

whose middle map is the obstruction map `b_R`, times the sign
`(-1) ^ (dim S₁ * (dim E₂ + dim S₂) + dim coker D_R * dim (S₁ × S₂))`. -/
theorem gluingDetLineEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv
    [FiniteDimensional ℝ ((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).ker]
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (gluingKerMap hQ))
    (x₁ : TauCeti.detLine ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod
      ι₁).ker ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ S₁))
    (x₂ : TauCeti.detLine ℝ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
      ι₂).ker ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ S₂)) :
    gluingDetLineEquiv hQ h₁ h₂ h (detLineStabilizationEquiv _ _ h₁ x₁ ⊗ₜ
        detLineStabilizationEquiv _ _ h₂ x₂) =
      (-1 : ℝ) ^ (finrank ℝ S₁ * (finrank ℝ
          (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker +
            finrank ℝ S₂) +
        finrank ℝ (Lp W p stripMeasure ⧸ ((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).range) * finrank ℝ (S₁ × S₂)) •
        TauCeti.detLineFourTermEquiv (gluingKerInclusion_injective hQ h)
          (exact_gluingKerInclusion_gluingObstruction hQ h)
          (exact_gluingObstruction_parameterToCoker hQ h.2)
          ((parameterToCoker_surjective_iff_coprod_surjective _ _).2 hQ.surjective)
          (TauCeti.detLineTensorDualProdEquiv ℝ _ _ _ _ (x₁ ⊗ₜ x₂)) := by
  -- The obstruction map is the stabilizer component of the gluing map.
  have hb : ∀ k, gluingObstruction hQ k = parameterProj _ (gluedStabilizer ι₁ ι₂ R)
      (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h k) := fun k ↦ by
    simp [gluingObstruction_apply]
  exact detLineGluingEquiv_detLineStabilizationEquiv_tmul_eq_detLineFourTermEquiv h₁ h₂
    hQ.surjective (LinearEquiv.ofBijective (gluingKerMap hQ).toLinearMap h)
    (fK := gluingKerInclusion hQ h) (b := (gluingObstruction hQ : _ →ₗ[ℝ] S₁ × S₂))
    (gluingKerMap_gluingKerInclusion hQ h) hb (gluingKerInclusion_injective hQ h)
    (exact_gluingKerInclusion_gluingObstruction hQ h)
    (exact_gluingObstruction_parameterToCoker hQ h.2) x₁ x₂

end Definition

section RightInverse

/-- **The gluing isomorphism does not depend on the right inverse, up to a positive factor.**
Suppose that for some bound `C` the gluing map along every right inverse of `A_R` of norm at most
`C` is bijective; for long necks this holds for every `C`
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). Then the gluing
isomorphisms along two right inverses `Q` and `Q'` of norm at most `C` differ by a positive
factor, so over `ℝ` they transport orientations of `det D₁ ⊗ det D₂` to the same orientation of
`det D_R`. -/
theorem exists_pos_gluingDetLineEquiv_apply_eq_smul
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    {C : ℝ} (hC : ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (gluingKerMap hQ))
    {Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQ' : Function.RightInverse Q' (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (hQC : ‖Q‖ ≤ C) (hQ'C : ‖Q'‖ ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, gluingDetLineEquiv hQ' h₁ h₂ (hC Q' hQ' hQ'C) t =
      c • gluingDetLineEquiv hQ h₁ h₂ (hC Q hQ hQC) t := by
  refine exists_pos_detLineGluingEquiv_apply_eq_smul h₁ h₂ hQ.surjective _ _ fun s hs ↦ ?_
  -- The right inverse `(1 - s) Q + s Q'` has norm at most `C`, and its gluing map is `(1 - s)`
  -- times the gluing map along `Q` plus `s` times that along `Q'`.
  have hQsC : ‖(1 - s) • Q + s • Q'‖ ≤ C := by
    calc ‖(1 - s) • Q + s • Q'‖ ≤ ‖(1 - s) • Q‖ + ‖s • Q'‖ :=
          norm_add_le ((1 - s) • Q) (s • Q')
      _ ≤ ‖1 - s‖ * ‖Q‖ + ‖s‖ * ‖Q'‖ := add_le_add (opNorm_smul_le _ _) (opNorm_smul_le _ _)
      _ = (1 - s) * ‖Q‖ + s * ‖Q'‖ := by
          rw [Real.norm_of_nonneg (sub_nonneg.2 hs.2), Real.norm_of_nonneg hs.1]
      _ ≤ (1 - s) * C + s * C := by
          gcongr
          · exact sub_nonneg.2 hs.2
          · exact hs.1
      _ = C := by ring
  convert hC _ (rightInverse_smul_add_smul hQ hQ' (sub_add_cancel 1 s)) hQsC using 1
  funext k
  simp [gluingKerMap_smul_add_smul hQ hQ' (sub_add_cancel 1 s) k]

variable [CompleteSpace W] in
/-- **For long necks the glued orientation does not depend on the right inverse.** Let `D₁` and
`D₂` be first-order operators over the strip whose coefficient fields are essentially bounded with
matching ends, and let `ιᵢ : Sᵢ → Lᵖ` be finite-dimensional stabilizers supported away from the
glued ends, such that the stabilized operators `Aᵢ (ξ, σ) = Dᵢ ξ + ιᵢ σ` have bounded right
inverses `Qᵢ`. Fix a bound `C`. Then for every sufficiently long neck and any two right inverses
`Q`, `Q'` of the stabilized glued operator `A_R` of norm at most `C`, the gluing maps along `Q` and
`Q'` are isomorphisms `E₁ × E₂ ≃ E_R`, and the gluing isomorphisms
`det D₁ ⊗ det D₂ ≃ det D_R` that they induce differ by a positive factor. -/
theorem exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul
    (hp : p ≠ ∞) {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure)
    (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M Filter.atTop (Set.Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M Filter.atBot (Set.Icc 0 1)) {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _) (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (Q Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        ∃ (h : Function.Bijective (gluingKerMap hQ)) (h' : Function.Bijective (gluingKerMap hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective
              (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
            (hA₂ : Function.Surjective
              (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)) t,
            gluingDetLineEquiv hQ' hA₁ hA₂ h' t = c • gluingDetLineEquiv hQ hA₁ hA₂ h t := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_gluingKerMap_bijective hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁
    hQ₂ C
  -- The right inverses `Qᵢ` make the stabilized pieces onto.
  have hA₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁) := fun y ↦
    ⟨Q₁ y, DFunLike.congr_fun hQ₁ y⟩
  have hA₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂) := fun y ↦
    ⟨Q₂ y, DFunLike.congr_fun hQ₂ y⟩
  refine ⟨R₀, fun R hR Q Q' hQ hQ' hQC hQ'C ↦ ?_⟩
  obtain ⟨c, hc, hct⟩ :=
    exists_pos_gluingDetLineEquiv_apply_eq_smul hA₁ hA₂ (hR₀ R hR).2 hQ hQ' hQC hQ'C
  exact ⟨_, _, c, hc, fun _ _ ↦ hct⟩

end RightInverse

section Stabilizer

variable {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁']
  [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₁'] [FiniteDimensional ℝ S₂']
  {ι₁' : S₁' →L[ℝ] Lp W p stripMeasure} {ι₂' : S₂' →L[ℝ] Lp W p stripMeasure}

/-- **The gluing isomorphism does not change when the stabilizers are enlarged.** Let the
stabilizers factor as `ιᵢ = ιᵢ' ∘ κᵢ` through injective maps `κᵢ : Sᵢ → Sᵢ'`, and let `Q` be a
right inverse of the stabilized glued operator `A_R`, so that `(id × (κ₁ × κ₂)) ∘ Q` is a right
inverse of the glued operator stabilized by `ι₁'` and `ι₂'`
(`TauCeti.StripSobolev.rightInverse_prodMap_comp`). If the gluing maps along both right
inverses are bijective, they induce the same isomorphism `det D₁ ⊗ det D₂ ≃ det D_R`. -/
theorem gluingDetLineEquiv_rightInverse_prodMap_comp {κ₁ : S₁ →L[ℝ] S₁'} {κ₂ : S₂ →L[ℝ] S₂'}
    (hκ₁ : ∀ l, ι₁' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂' (κ₂ l) = ι₂ l)
    (hκ₁' : Function.Injective κ₁) (hκ₂' : Function.Injective κ₂)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
    (h : Function.Bijective (gluingKerMap hQ))
    (h' : Function.Bijective (gluingKerMap (rightInverse_prodMap_comp hκ₁ hκ₂ hQ))) :
    gluingDetLineEquiv (rightInverse_prodMap_comp hκ₁ hκ₂ hQ)
        (surjective_coprod_of_comp (ι := (κ₁ : S₁ →ₗ[ℝ] S₁')) hκ₁ h₁)
        (surjective_coprod_of_comp (ι := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₂ h₂) h' =
      gluingDetLineEquiv hQ h₁ h₂ h :=
  detLineGluingEquiv_eq_of_kerCoprodMap h₁ h₂ hQ.surjective
    (κ₁ := (κ₁ : S₁ →ₗ[ℝ] S₁')) (κ₂ := (κ₂ : S₂ →ₗ[ℝ] S₂')) hκ₁ hκ₂ (fun σ ↦ by simp [hκ₁, hκ₂])
    hκ₁' hκ₂' _ _ (gluingKerMap_kerCoprodMap hκ₁ hκ₂ hQ)
    (fun k ↦ by simpa using (gluingKerMap_snd_sub_mem_range hκ₁ hκ₂ hQ k).1)
    (fun k ↦ by simpa using (gluingKerMap_snd_sub_mem_range hκ₁ hκ₂ hQ k).2)

variable [CompleteSpace W] in
/-- **Comparing two stabilizations through a common enlargement.** Let `D₁` and `D₂` be
first-order operators over the strip whose coefficient fields are essentially bounded with
matching ends, and let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers
which both factor through a third choice `(ι₁'', ι₂'')`, as `ιᵢ = ιᵢ'' ∘ κᵢ` and `ιᵢ' = ιᵢ'' ∘ κᵢ'`
for injective `κᵢ` and `κᵢ'`. Suppose that all three are supported away from the glued ends and
that the first two make the stabilized pieces onto with bounded right inverses. Fix a bound `C`.
Then for every sufficiently long neck, and any right inverses `Q` and `Q'` of norm at most `C` of
the glued operator stabilized by the first and by the second choice, the gluing maps along `Q` and
`Q'` are isomorphisms, and the gluing isomorphisms `det D₁ ⊗ det D₂ ≃ det D_R` that they induce
differ by a positive factor. -/
theorem exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_enlargement
    {S₁'' S₂'' : Type*} [NormedAddCommGroup S₁''] [NormedSpace ℝ S₁''] [NormedAddCommGroup S₂'']
    [NormedSpace ℝ S₂''] [FiniteDimensional ℝ S₁''] [FiniteDimensional ℝ S₂'']
    {ι₁'' : S₁'' →L[ℝ] Lp W p stripMeasure} {ι₂'' : S₂'' →L[ℝ] Lp W p stripMeasure}
    {κ₁ : S₁ →L[ℝ] S₁''} {κ₂ : S₂ →L[ℝ] S₂''} {κ₁' : S₁' →L[ℝ] S₁''} {κ₂' : S₂' →L[ℝ] S₂''}
    (hκ₁ : ∀ l, ι₁'' (κ₁ l) = ι₁ l) (hκ₂ : ∀ l, ι₂'' (κ₂ l) = ι₂ l)
    (hκ₁' : ∀ l, ι₁'' (κ₁' l) = ι₁' l) (hκ₂' : ∀ l, ι₂'' (κ₂' l) = ι₂' l)
    (hκ₁i : Function.Injective κ₁) (hκ₂i : Function.Injective κ₂)
    (hκ₁i' : Function.Injective κ₁') (hκ₂i' : Function.Injective κ₂')
    (hp : p ≠ ∞) {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure)
    (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M Filter.atTop (Set.Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M Filter.atBot (Set.Icc 0 1)) {T T' T'' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂stripMeasure, T' < z.1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T' → ι₂' σ z = 0)
    (hι₁'' : ∀ σ, ∀ᵐ z ∂stripMeasure, T'' < z.1 → ι₁'' σ z = 0)
    (hι₂'' : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T'' → ι₂'' σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    {Q₁' : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁'}
    {Q₂' : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂'}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁').comp Q₁' =
      ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂').comp Q₂' =
      ContinuousLinearMap.id ℝ _) (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        ∃ (h : Function.Bijective (gluingKerMap hQ)) (h' : Function.Bijective (gluingKerMap hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective
              (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
            (hA₂ : Function.Surjective
              (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective
              (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁'))
            (hA₂' : Function.Surjective
              (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂')) t,
            gluingDetLineEquiv hQ' hA₁' hA₂' h' t = c • gluingDetLineEquiv hQ hA₁ hA₂ h t := by
  -- Each gluing isomorphism equals that of the third choice along the enlarged right inverse,
  -- and the two enlarged right inverses give gluing isomorphisms differing by a positive factor.
  -- The right inverses `(id × κᵢ) ∘ Qᵢ` of the pieces stabilized by the third choice:
  have hQ₁'' : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁'').comp
      (((ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap κ₁).comp Q₁) =
        ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun y ↦ by simpa [hκ₁] using DFunLike.congr_fun hQ₁ y
  have hQ₂'' : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂'').comp
      (((ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap κ₂).comp Q₂) =
        ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun y ↦ by simpa [hκ₂] using DFunLike.congr_fun hQ₂ y
  -- Long necks for the two choices with the bound `C`, and for the enlargement with the bound
  -- `C''` of the enlarged right inverses `Φ ∘ Q` and `Φ' ∘ Q'`.
  set Φ := (ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁.prodMap κ₂)
  set Φ' := (ContinuousLinearMap.id ℝ (jetClosure p S)).prodMap (κ₁'.prodMap κ₂')
  set C'' := max (‖Φ‖ * C) (‖Φ'‖ * C)
  obtain ⟨R₀, hR₀⟩ :=
    exists_forall_ge_forall_gluingKerMap_bijective hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂ C
  obtain ⟨R₀', hR₀'⟩ :=
    exists_forall_ge_forall_gluingKerMap_bijective hp hM₁ hM₂ h₁ h₂ hι₁' hι₂' hQ₁' hQ₂' C
  obtain ⟨R₀'', hR₀''⟩ :=
    exists_forall_ge_forall_gluingKerMap_bijective hp hM₁ hM₂ h₁ h₂ hι₁'' hι₂'' hQ₁'' hQ₂'' C''
  refine ⟨max R₀ (max R₀' R₀''), fun R hR Q Q' hQ hQ' hQC hQ'C ↦ ?_⟩
  obtain ⟨hR₀R, hR'⟩ := max_le_iff.1 hR
  obtain ⟨hR₀'R, hR₀''R⟩ := max_le_iff.1 hR'
  have hΦQ : ‖Φ.comp Q‖ ≤ C'' := (opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left hQC (norm_nonneg _)).trans (le_max_left _ _)
  have hΦQ' : ‖Φ'.comp Q'‖ ≤ C'' := (opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left hQ'C (norm_nonneg _)).trans (le_max_right _ _)
  have hE := (hR₀'' R hR₀''R).2 _ (rightInverse_prodMap_comp hκ₁ hκ₂ hQ) hΦQ
  have hE' := (hR₀'' R hR₀''R).2 _ (rightInverse_prodMap_comp hκ₁' hκ₂' hQ') hΦQ'
  -- Both choices glue as the enlargement does, where the right inverse only changes the gluing
  -- isomorphism by a positive factor.
  have hA₁'' : Function.Surjective
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁'') :=
    fun y ↦ ⟨_, DFunLike.congr_fun hQ₁'' y⟩
  have hA₂'' : Function.Surjective
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂'') :=
    fun y ↦ ⟨_, DFunLike.congr_fun hQ₂'' y⟩
  obtain ⟨c, hc, hct⟩ := exists_pos_gluingDetLineEquiv_apply_eq_smul hA₁'' hA₂''
    (hR₀'' R hR₀''R).2 (rightInverse_prodMap_comp hκ₁ hκ₂ hQ)
    (rightInverse_prodMap_comp hκ₁' hκ₂' hQ') hΦQ hΦQ'
  have h := (hR₀ R hR₀R).2 Q hQ hQC
  have h' := (hR₀' R hR₀'R).2 Q' hQ' hQ'C
  refine ⟨h, h', c, hc, fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [← gluingDetLineEquiv_rightInverse_prodMap_comp hκ₁' hκ₂' hκ₁i' hκ₂i' hQ' hA₁' hA₂' h' hE',
    ← gluingDetLineEquiv_rightInverse_prodMap_comp hκ₁ hκ₂ hκ₁i hκ₂i hQ hA₁ hA₂ h hE]
  exact hct t

variable [CompleteSpace W] in
/-- **For long necks the glued orientation does not depend on the stabilizers.** Let `D₁` and
`D₂` be first-order operators over the strip whose coefficient fields are essentially bounded with
matching ends, and let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers
supported away from the glued ends, each making the stabilized pieces onto with bounded right
inverses. Fix a bound `C`. Then for every sufficiently long neck, and any right inverses `Q` and
`Q'` of norm at most `C` of the glued operator stabilized by the first and by the second choice,
the gluing maps along `Q` and `Q'` are isomorphisms, and the gluing isomorphisms
`det D₁ ⊗ det D₂ ≃ det D_R` that they induce differ by a positive factor. So the orientation of
`det D_R` glued from orientations of `det D₁` and `det D₂` depends neither on the stabilizers nor
on the right inverses. -/
theorem exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_stabilizers
    (hp : p ≠ ∞) {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure)
    (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M Filter.atTop (Set.Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M Filter.atBot (Set.Icc 0 1)) {T T' : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    (hι₁' : ∀ σ, ∀ᵐ z ∂stripMeasure, T' < z.1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T' → ι₂' σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    {Q₁' : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁'}
    {Q₂' : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂'}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hQ₁' : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁').comp Q₁' =
      ContinuousLinearMap.id ℝ _)
    (hQ₂' : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂').comp Q₂' =
      ContinuousLinearMap.id ℝ _) (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
      (Q' : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        ∃ (h : Function.Bijective (gluingKerMap hQ)) (h' : Function.Bijective (gluingKerMap hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective
              (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁))
            (hA₂ : Function.Surjective
              (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective
              (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁'))
            (hA₂' : Function.Surjective
              (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂')) t,
            gluingDetLineEquiv hQ' hA₁' hA₂' h' t = c • gluingDetLineEquiv hQ hA₁ hA₂ h t := by
  -- Both choices factor through their common enlargement, stabilized by `ι₁ + ι₁'` on `S₁ × S₁'`
  -- and by `ι₂ + ι₂'` on `S₂ × S₂'`, which is supported away from the glued ends.
  have hι₁'' : ∀ σ, ∀ᵐ z ∂stripMeasure, max T T' < z.1 → ι₁.coprod ι₁' σ z = 0 :=
    ae_coprod_apply_eq_zero_of_max_lt hι₁ hι₁'
  have hι₂'' : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -max T T' → ι₂.coprod ι₂' σ z = 0 :=
    ae_coprod_apply_eq_zero_of_lt_neg_max hι₂ hι₂'
  exact exists_forall_ge_exists_pos_gluingDetLineEquiv_apply_eq_smul_of_enlargement
    (κ₁ := ContinuousLinearMap.inl ℝ S₁ S₁') (κ₂ := ContinuousLinearMap.inl ℝ S₂ S₂')
    (κ₁' := ContinuousLinearMap.inr ℝ S₁ S₁') (κ₂' := ContinuousLinearMap.inr ℝ S₂ S₂')
    (by simp) (by simp) (by simp) (by simp) LinearMap.inl_injective LinearMap.inl_injective
    LinearMap.inr_injective LinearMap.inr_injective hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hι₁' hι₂' hι₁'' hι₂''
    hQ₁ hQ₂ hQ₁' hQ₂' C

end Stabilizer

end TauCeti.StripSobolev
