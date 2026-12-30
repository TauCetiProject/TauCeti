/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Reflection
public import TauCeti.Analysis.Sobolev.Cylinder.Reflection
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Calculus.FDeriv.Add

/-!
# The linearized Floer operator under a point reflection of the domain

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ`, and let the point reflection `r(z) = c - z`
map `U` onto itself and preserve `ρ`. Since `r` is the holomorphic map `w ↦ c - w`, with
derivative `-1`, it pulls Floer data `(J, K_s, K_t)` back to `(J ∘ r, -K_s ∘ r, -K_t ∘ r)`: a
perturbation one-form `K` pulls back to `-K ∘ r`. If `u` solves the Floer equation for the data,
then `u ∘ r` solves it for the pulled-back data
(`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff`). This file shows
that the linearized operators correspond as well.

* The zeroth-order part of the linearized operator of the pulled-back data along `u ∘ r` is minus
  the reflected zeroth-order part, `C'(z) = -C(c - z)`
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_const_sub`), so the coefficient fields on
  conformal jets satisfy `M'(z) ∘ jetReflection = -M(c - z)`
  (`TauCeti.SymplecticForm.floerConformalJetCoeff_comp_const_sub_jetReflection`).
* Hence the realizations `D_u, D_{u ∘ r} : W^{1,2}_0(U, V) → L²(U, V)` of the linearized operators
  (`TauCeti.SymplecticForm.floerConformalSobolevOperator`) are conjugate up to sign by the point
  reflections of the Sobolev space (`TauCeti.ConformalSobolev.reflection`) and of `L²(U, V)`
  (`MeasureTheory.Measure.reflectLp`):
  `D_{u ∘ r} = -R ∘ D_u ∘ R⁻¹`
  (`TauCeti.SymplecticForm.floerConformalSobolevOperator_comp_const_sub`).
* Consequently `D_{u ∘ r}` is Fredholm exactly when `D_u` is
  (`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_comp_const_sub_iff`), the two
  have the same index (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_comp_const_sub`)
  and one is onto exactly when the other is
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_comp_const_sub_iff`): a
  solution `u` is regular exactly when its reflection `u ∘ r` is.

For the pair of pants `ℂ ∖ {0, 1}` and `c = (1, 0)`, `r` is the exchange `w ↦ 1 - w` of the two
input punctures, which identifies the pair-of-pants product with exchanged inputs with the end of
the input-exchange family.

**The cylinder.** For `r(s, t) = (a - s, 1 - t)`, which maps the strip `ℝ × [0, 1]` onto itself, the
same holds for the realizations `D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)`
(`TauCeti.SymplecticForm.floerSobolevOperator`): `D_{u ∘ r} = -R ∘ D_u ∘ R⁻¹`
(`TauCeti.SymplecticForm.floerSobolevOperator_comp_const_sub`). So one is onto, or bijective,
exactly when the other is
(`TauCeti.SymplecticForm.surjective_floerSobolevOperator_comp_const_sub_iff`,
`TauCeti.SymplecticForm.bijective_floerSobolevOperator_comp_const_sub_iff`), and their kernels have
the same dimension (`TauCeti.SymplecticForm.finrank_ker_floerSobolevOperator_comp_const_sub`). For
data and maps of period one in `t`, the point reflection `z ↦ -z` acts as `r` with `a = 0`
(`TauCeti.SymplecticForm.floerSobolevOperator_comp_neg_eq`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1,
  on the linearized operator and its behaviour under reparametrizations of the domain.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open MeasureTheory Set Function ContinuousLinearMap TauCeti.ConformalSobolev

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (ω : SymplecticForm V) (c : ℝ × ℝ)

/-! ### The coefficients of the reflected operator -/

/-- **The zeroth-order part of the reflected linearized operator.** The zeroth-order part of the
linearized operator of the data `(J ∘ r, -K_s ∘ r, -K_t ∘ r)` pulled back along the point reflection
`r(z) = c - z`, along `u ∘ r`, is minus the zeroth-order part of the original operator at
`c - z`. -/
theorem floerLinearizationCoeff_comp_const_sub (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerLinearizationCoeff (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z)) (fun z ↦ -Kt (c - z))
        (fun z ↦ u (c - z)) z = -ω.floerLinearizationCoeff J Ks Kt u (c - z) := by
  have hX (K : V → ℝ) : ω.hamiltonianVectorField (-K) = -ω.hamiltonianVectorField K :=
    funext (ω.hamiltonianVectorField_neg K)
  ext v
  simp only [floerLinearizationCoeff_apply, hX, fderiv_neg, fderiv_comp_const_sub, Pi.neg_apply,
    neg_apply, map_neg, map_sub]
  abel

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **The coefficients of the reflected operator on conformal jets.** For a weight invariant under
the point reflection `r(z) = c - z`, the coefficient field on conformal jets of the linearized
operator of the pulled-back data along `u ∘ r`, applied to a reflected jet, is minus the original
coefficient field at `c - z`. -/
theorem floerConformalJetCoeff_comp_const_sub_jetReflection (hρc : ∀ z, ρ (c - z) = ρ z)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ)
    (x : V × V × V) :
    ω.floerConformalJetCoeff ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z)) (fun z ↦ -Kt (c - z))
        (fun z ↦ u (c - z)) z (jetReflection V x) =
      -ω.floerConformalJetCoeff ρ J Ks Kt u (c - z) x := by
  rw [floerConformalJetCoeff_apply, floerConformalJetCoeff_apply,
    floerLinearizationCoeff_comp_const_sub, hρc]
  simp only [jetReflection_apply, map_neg, neg_apply, smul_neg]
  abel

/-! ### The reflected operator -/

/-- **The linearized operator intertwines the point reflections.** For a weight invariant under the
point reflection `r(z) = c - z` of a set `U` that `r` maps onto itself, the realization on
`W^{1,2}_0(U, V)` of the linearized operator of the pulled-back data `(J ∘ r, -K_s ∘ r, -K_t ∘ r)`
along `u ∘ r`, applied to the reflection of `x`, is minus the reflection of the original operator
applied to `x`. -/
theorem floerConformalSobolevOperator_comp_const_sub_reflection (hρ : IsWeight U ρ)
    (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (x : H1 V U ρ) :
    ω.floerConformalSobolevOperator U ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
        (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z)) (reflection V c hρ hU hρc x) =
      -volume.reflectLp 2 c hU (ω.floerConformalSobolevOperator U ρ J Ks Kt u x) := by
  set M' := ω.floerConformalJetCoeff ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
    (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z))
  have h := jetOperator_reflectionJetLp c (p := 2) hU (M := ω.floerConformalJetCoeff ρ J Ks Kt u)
    (M' := -M') (fun z x ↦ by
      rw [Pi.neg_apply, neg_apply, floerConformalJetCoeff_comp_const_sub_jetReflection ω c hρc,
        neg_neg]) x
  rw [jetOperator_neg, neg_apply] at h
  simp only [floerConformalSobolevOperator_def, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, coe_reflection]
  rw [← h, neg_neg]

/-- **The reflected linearized operator is conjugate to the original one.** Under the hypotheses of
`floerConformalSobolevOperator_comp_const_sub_reflection`, `D_{u ∘ r} = (-R) ∘ D_u ∘ R⁻¹`, where `R`
are the point reflections of `L²(U, V)` and of `W^{1,2}_0(U, V)`. -/
theorem floerConformalSobolevOperator_comp_const_sub (hρ : IsWeight U ρ)
    (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerConformalSobolevOperator U ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
        (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z)) =
      (((volume.reflectLp (F := V) 2 c hU).toContinuousLinearEquiv.trans (.neg ℝ) : _ →L[ℝ] _).comp
        ((ω.floerConformalSobolevOperator U ρ J Ks Kt u).comp
          ((reflection V c hρ hU hρc).symm.toContinuousLinearEquiv : _ →L[ℝ] _))) := by
  ext1 x
  rw [← (reflection V c hρ hU hρc).apply_symm_apply x,
    floerConformalSobolevOperator_comp_const_sub_reflection ω c hρ hU hρc]
  simp

/-- **Fredholmness is invariant under the point reflection.** Under the hypotheses of
`floerConformalSobolevOperator_comp_const_sub_reflection`, the linearized operator of the
pulled-back data along `u ∘ r` is Fredholm exactly when the original operator along `u` is. -/
theorem isFredholm_floerConformalSobolevOperator_comp_const_sub_iff (hρ : IsWeight U ρ)
    (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    (ω.floerConformalSobolevOperator U ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
        (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z))).IsFredholm ↔
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).IsFredholm := by
  rw [floerConformalSobolevOperator_comp_const_sub ω c hρ hU hρc, isFredholm_equiv_comp,
    isFredholm_comp_equiv]

/-- **The index is invariant under the point reflection.** Under the hypotheses of
`floerConformalSobolevOperator_comp_const_sub_reflection`, the linearized operator of the
pulled-back data along `u ∘ r` has the index of the original operator along `u`. -/
theorem index_floerConformalSobolevOperator_comp_const_sub (hρ : IsWeight U ρ)
    (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    (ω.floerConformalSobolevOperator U ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
        (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z))).index =
      (ω.floerConformalSobolevOperator U ρ J Ks Kt u).index := by
  rw [floerConformalSobolevOperator_comp_const_sub ω c hρ hU hρc, index_equiv_comp,
    index_comp_equiv]

/-- **Regularity is invariant under the point reflection.** Under the hypotheses of
`floerConformalSobolevOperator_comp_const_sub_reflection`, the linearized operator of the
pulled-back data along `u ∘ r` is onto exactly when the original operator along `u` is. -/
theorem surjective_floerConformalSobolevOperator_comp_const_sub_iff (hρ : IsWeight U ρ)
    (hU : ∀ z, c - z ∈ U ↔ z ∈ U) (hρc : ∀ z, ρ (c - z) = ρ z) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    Surjective (ω.floerConformalSobolevOperator U ρ (fun z ↦ J (c - z)) (fun z ↦ -Ks (c - z))
        (fun z ↦ -Kt (c - z)) (fun z ↦ u (c - z))) ↔
      Surjective (ω.floerConformalSobolevOperator U ρ J Ks Kt u) := by
  rw [floerConformalSobolevOperator_comp_const_sub ω c hρ hU hρc]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective,
    EquivLike.surjective_comp]

/-! ### The reflected operator on the cylinder -/

section Cylinder

open CylinderSobolev (W1p const_sub_mem_univ_prod_Icc_iff)

variable (p : ENNReal) [Fact (1 ≤ p)] (a : ℝ)

/-- **The linearized operator on the cylinder intertwines the point reflections.** For
`r(s, t) = (a - s, 1 - t)`, the realization on `W^{1,p}(ℝ × S¹, V)` of the linearized operator of
the pulled-back data `(J ∘ r, -K_s ∘ r, -K_t ∘ r)` along `u ∘ r`, applied to the reflection of `x`,
is minus the reflection of the original operator applied to `x`. -/
theorem floerSobolevOperator_comp_const_sub_reflection (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (x : W1p V p) :
    ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
        (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z)) (CylinderSobolev.reflection V p a x) =
      -volume.reflectLp p (a, 1) (const_sub_mem_univ_prod_Icc_iff a)
        (ω.floerSobolevOperator p J Ks Kt u x) := by
  set M' := ω.floerJetCoeff (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
    (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z))
  have h := jetOperator_reflectionJetLp (a, 1) (p := p) (const_sub_mem_univ_prod_Icc_iff a)
    (M := ω.floerJetCoeff J Ks Kt u) (M' := -M') (fun z x ↦ by
      rw [Pi.neg_apply, neg_apply, floerJetCoeff_apply, floerJetCoeff_apply,
        floerLinearizationCoeff_comp_const_sub]
      simp only [jetReflection_apply, map_neg, neg_apply]
      abel) x
  rw [jetOperator_neg, neg_apply] at h
  simp only [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    CylinderSobolev.coe_reflection]
  rw [← h, neg_neg]

/-- **The reflected linearized operator on the cylinder is conjugate to the original one**:
`D_{u ∘ r} = (-R) ∘ D_u ∘ R⁻¹` for `r(s, t) = (a - s, 1 - t)`, where `R` are the point reflections
of `Lᵖ(ℝ × S¹, V)` and of `W^{1,p}(ℝ × S¹, V)`. -/
theorem floerSobolevOperator_comp_const_sub (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
        (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z)) =
      (((volume.reflectLp (F := V) p (a, 1)
          (const_sub_mem_univ_prod_Icc_iff a)).toContinuousLinearEquiv.trans (.neg ℝ) :
            _ →L[ℝ] _).comp
        ((ω.floerSobolevOperator p J Ks Kt u).comp
          ((CylinderSobolev.reflection V p a).symm.toContinuousLinearEquiv : _ →L[ℝ] _))) := by
  ext1 x
  rw [← (CylinderSobolev.reflection V p a).apply_symm_apply x,
    floerSobolevOperator_comp_const_sub_reflection]
  simp

/-- **Regularity on the cylinder is invariant under the point reflection.** For
`r(s, t) = (a - s, 1 - t)`, the linearized operator of the pulled-back data
`(J ∘ r, -K_s ∘ r, -K_t ∘ r)` along `u ∘ r` is onto exactly when the original operator along `u`
is. -/
theorem surjective_floerSobolevOperator_comp_const_sub_iff (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    Surjective (ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
        (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z))) ↔
      Surjective (ω.floerSobolevOperator p J Ks Kt u) := by
  rw [floerSobolevOperator_comp_const_sub]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective,
    EquivLike.surjective_comp]

/-- **Bijectivity on the cylinder is invariant under the point reflection.** For
`r(s, t) = (a - s, 1 - t)`, the linearized operator of the pulled-back data
`(J ∘ r, -K_s ∘ r, -K_t ∘ r)` along `u ∘ r` is bijective exactly when the original operator along
`u` is. -/
theorem bijective_floerSobolevOperator_comp_const_sub_iff (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    Bijective (ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
        (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z))) ↔
      Bijective (ω.floerSobolevOperator p J Ks Kt u) := by
  rw [floerSobolevOperator_comp_const_sub]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, EquivLike.comp_bijective,
    EquivLike.bijective_comp]

/-- **The kernel on the cylinder has the same dimension after a point reflection.** For
`r(s, t) = (a - s, 1 - t)`, the kernel of the linearized operator of the pulled-back data
`(J ∘ r, -K_s ∘ r, -K_t ∘ r)` along `u ∘ r` has the same dimension as that of the original operator
along `u`. -/
theorem finrank_ker_floerSobolevOperator_comp_const_sub (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) :
    Module.finrank ℝ (ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z))
        (fun z ↦ -Ks ((a, 1) - z)) (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z))).ker =
      Module.finrank ℝ (ω.floerSobolevOperator p J Ks Kt u).ker := by
  have h : (ω.floerSobolevOperator p (fun z ↦ J ((a, 1) - z)) (fun z ↦ -Ks ((a, 1) - z))
      (fun z ↦ -Kt ((a, 1) - z)) (fun z ↦ u ((a, 1) - z))).ker =
        (ω.floerSobolevOperator p J Ks Kt u).ker.comap
          ((CylinderSobolev.reflection V p a).symm.toLinearEquiv : W1p V p →ₗ[ℝ] W1p V p) := by
    ext x
    simp [floerSobolevOperator_comp_const_sub]
  rw [h]
  exact ((CylinderSobolev.reflection V p a).symm.toLinearEquiv.ofSubmodule' _).finrank_eq

/-- **The point reflection `z ↦ -z` of the cylinder.** For data `(J, K_s, K_t)` and a map `u`, all
of period one in `t`, the linearized operator of the reflected data `(J(-z), -K_s(-z), -K_t(-z))`
along `z ↦ u(-z)` is that of the data pulled back by `r(s, t) = (-s, 1 - t)`, to which the
statements above about `r` apply. -/
theorem floerSobolevOperator_comp_neg_eq {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u : ℝ × ℝ → V} (hJ : ∀ s t, J (s, t + 1) = J (s, t)) (hKs : ∀ s t, Ks (s, t + 1) = Ks (s, t))
    (hKt : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hu : ∀ s t, u (s, t + 1) = u (s, t)) :
    ω.floerSobolevOperator p (fun z ↦ J (-z)) (fun z ↦ -Ks (-z)) (fun z ↦ -Kt (-z))
        (fun z ↦ u (-z)) =
      ω.floerSobolevOperator p (fun z ↦ J ((0, 1) - z)) (fun z ↦ -Ks ((0, 1) - z))
        (fun z ↦ -Kt ((0, 1) - z)) (fun z ↦ u ((0, 1) - z)) := by
  -- `(0, 1) - z` is `-z` translated by one period in `t`.
  have hz (z : ℝ × ℝ) : (0, 1) - z = ((-z).1, (-z).2 + 1) := by ext <;> simp [sub_eq_neg_add]
  simp only [hz, hJ, hKs, hKt, hu, Prod.mk.eta]

end Cylinder

end TauCeti.SymplecticForm
