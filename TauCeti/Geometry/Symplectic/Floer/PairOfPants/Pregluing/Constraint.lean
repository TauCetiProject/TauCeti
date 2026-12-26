/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Coefficient
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator along the pre-glued pair of pants, with one constraint

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` and `v` a Floer cylinder breaking off its end
`q` at a one-periodic orbit `x`, and let `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`) be the pre-glued pair of pants. Suppose that `u` is regular and rigid,
so that `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` is invertible, and that `v` is regular of index one,
so that `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` is onto and its kernel is a line, spanned by the infinitesimal
translation `∂s v` when `v` is not stationary. Along `w_R` the linearized operator is then onto with
a nontrivial kernel. This file completes it to an isomorphism by one scalar condition.

For a point `z₀` of the cylinder and a functional `l` on `V`, the end constraint of a section `ξ`
is the number `l (ξ (φ'_q(z₀ + (2R, 0))))` (`TauCeti.Floer.endConstraint`), where `φ'_q` is the
positive end chart. It vanishes exactly when `w_R + ξ` meets the hyperplane `l = l (v z₀)` where
`w_R` does (`TauCeti.Floer.endConstraint_eq_zero_iff`). If `l (ζ z₀) ≠ 0` for some `ζ` in the
kernel of `D_v`, then for `2 < p < ∞` and every large `R` the operator `(D_{w_R}, end constraint)`
onto `Lᵖ(S, ρ ds dt) × ℝ` has an inverse bounded independently of `R`
(`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint`, in the
namespace `TauCeti.SymplecticForm`). This is
`TauCeti.Floer.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint` for the coefficient
fields of these operators. It is the counterpart, at an end of the pair of pants, of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_inverse_floerSobolevOperator_preglue_prod_neckConstraint` for a trajectory
broken once.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti

namespace Floer

/-- **The geometric meaning of the end constraint.** Along the pre-glued pair of pants
`w_R = TauCeti.Floer.preglueEnd q x u v R`, with `R` so large that `z₀ + (2R, 0)` lies beyond its
interpolation region, the section `ξ` satisfies the end constraint exactly when `w_R + ξ` passes
through the hyperplane `l = l (v z₀)` at `φ'_q(z₀ + (2R, 0))`, as the pre-glued map itself does. -/
theorem endConstraint_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : Puncture} {x : ℝ → V} (hx : Periodic x 1)
    {u v : ℝ × ℝ → V} (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz₀ : 1 ≤ z₀.1 + R)
    (ξ : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p) :
    endConstraint q p z₀ l R ξ = 0 ↔
      l (preglueEnd q x u v R (positiveEndChart q (z₀ + (2 * R, 0))) +
        ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight ξ
          (positiveEndChart q (z₀ + (2 * R, 0)))) = l (v z₀) := by
  rw [endConstraint_apply, preglueEnd_positiveEndChart_add_of_one_le hx hv hR hz₀, map_add,
    add_eq_left]

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Read in the end chart, the operator of the cylinder piece on `W^{1,p}` is `D_v` followed by the
invertible multiplication by `k ≠ 0` times the rotation `a' + b' J_t(v)` of the end chart, so it has
the kernel of `D_v`. -/
private theorem ker_jetOperator_smul_endModelRotation_comp_floerJetCoeff (ω : SymplecticForm V)
    (q : Puncture) {p : ℝ≥0∞} [Fact (1 ≤ p)] {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) {k : ℝ} (hk : k ≠ 0) :
    ((jetOperator p StripSobolev.stripMeasure fun ζ ↦
      (k • endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).ker =
      (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  rw [floerSobolevOperator_def]
  refine ker_jetOperator_comp_comp (hRot.const_smul k) hFv (.of_forall fun ζ ↦ ?_) _
  have hinv := endModelRotation_neg_comp_endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ
  exact (smul_right_injective V hk).comp
    (LeftInverse.injective fun w ↦ DFunLike.congr_fun hinv w)

/-- **The linearized operator along the pre-glued pair of pants, with the end constraint, is
uniformly invertible.** Let `2 < p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, in the namespace
`TauCeti.SymplecticForm`, suppose that `D_u` has zero kernel, so that `u` is a rigid regular pair of
pants, and that `D_v` has a one-dimensional kernel, as for a regular Floer cylinder of index one,
containing an element `ζ` with `l (ζ z₀) ≠ 0`. Then for every large gluing parameter `R` the
operator `(D_{w_R}, ℓ_R) : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt) × ℝ`, where `ℓ_R` is the end constraint
`TauCeti.Floer.endConstraint` of `l` at `z₀`, is invertible, with an inverse of norm at most a
constant independent of `R`. -/
theorem exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
    {ζ : CylinderSobolev.W1p V p}
    (hζ : ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p ζ z₀) ≠ 0) :
    ∃ A, ∀ᶠ R in atTop, ∃ S : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) × ℝ →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).prod (endConstraint q p z₀ l R)).comp S =
            ContinuousLinearMap.id ℝ _ ∧
      S.comp ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).prod (endConstraint q p z₀ l R)) =
            ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A := by
  have hHv := contDiff_uncurry_positiveEndHamiltonian_snd hHs
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  obtain ⟨k, hk, G', hMG', hNG', hglued'⟩ := exists_pos_smul_glued_areaTransferCoeff q p
    (norm_endModelRotation_comp_floerJetCoeff_le ω (q := q) hvB) hMG hNG hglued
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω q
    hHv hJq hv hvB hk.ne' hQv
  -- The cylinder piece has the kernel of `D_v`.
  have hker := ker_jetOperator_smul_endModelRotation_comp_floerJetCoeff ω q (p := p) hHv hJq hv hvB
    hk.ne'
  simp only [smul_comp] at hQ₂ hker
  have hζ' := hker.ge (LinearMap.mem_ker.2 hζ)
  rw [floerConformalW1pOperator_def] at hQu hDu
  obtain ⟨δ, hδ, R₀, A, h⟩ :=
    Floer.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint q hp hpt
      (hM.mono_ac_top ConformalSobolev.areaMeasure_absolutelyContinuous)
      ((hRot.clm_comp ∞ hFv).const_smul k) hMG' hNG' hQu hDu hQ₂
      (hker ▸ hdim) (LinearMap.mem_ker.1 hζ') hl B
  refine ⟨A, ?_⟩
  filter_upwards [hglued' δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalW1pOperator_def]
  exact h R hR _ hM' hM'B hcore hend

end SymplecticForm

end TauCeti
