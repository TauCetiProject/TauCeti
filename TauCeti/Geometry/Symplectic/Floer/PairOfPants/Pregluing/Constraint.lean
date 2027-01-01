/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Coefficient
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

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

If `u` is regular in a family of data only, then `D_u` is not onto, but the operator
`(ξ, σ) ↦ D_u ξ + ι σ` is invertible for the derivative `ι : P → Lᵖ(S, ρ ds dt)` of the Floer
operator in the parameters. When the values of `ι` vanish far out on the end `q`, the same holds for
the operators `(ξ, σ) ↦ (D_{w_R} ξ + ι σ, end constraint of ξ)`
(`exists_eventually_exists_inverse_coprod_floerConformalW1pOperator_preglueEnd_prod`, in the
namespace `TauCeti.SymplecticForm`). The statement for `D_u` is the case of the zero space `P`.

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

/-- **The linearized operator along the pre-glued pair of pants, stabilized and with the end
constraint, is uniformly invertible.** Let `2 < p < ∞`, and let `u`, `v` and the data be as in
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, in the namespace
`TauCeti.SymplecticForm`, with the coefficient field of `D_u` essentially bounded. Let
`ι : P → Lᵖ(S, ρ ds dt)` be a bounded linear map whose values vanish beyond some height `T` of the
end `q`, and suppose that `(ξ, σ) ↦ D_u ξ + ι σ` is injective with a bounded right inverse. Suppose
that `D_v` has a bounded right inverse and a one-dimensional kernel, as for a regular Floer
cylinder of index one, containing an element `ζ` with `l (ζ z₀) ≠ 0`. Then for every large gluing
parameter `R` the operator
`(ξ, σ) ↦ (D_{w_R} ξ + ι σ, ℓ_R ξ) : W^{1,p}_0(S) × P → Lᵖ(S, ρ ds dt) × ℝ`, where `ℓ_R` is the end
constraint `TauCeti.Floer.endConstraint` of `l` at `z₀`, is invertible, with an inverse of norm at
most a constant independent of `R`. For a family of data, with `ι` the derivative of the Floer
operator in the parameters, the hypothesis on `u` says that it is an isolated regular solution of
the family. -/
theorem exists_eventually_exists_inverse_coprod_floerConformalW1pOperator_preglueEnd_prod
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {ι : P →L[ℝ] Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)}
    {T : ℝ}
    (hι : ∀ σ, ∀ᵐ z ∂ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight,
      T ≤ (positiveEndCoord q z).1 → ι σ z = 0)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p × P}
    (hQu : ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).coprod ι).comp Qu =
        ContinuousLinearMap.id ℝ _)
    (hDu : ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).coprod ι).ker = ⊥)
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
    ∃ A, ∀ᶠ R in atTop, ∃ I : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) × ℝ →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p × P,
      (((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).coprod ι).prod
            ((endConstraint q p z₀ l R).comp (fst ℝ _ P))).comp I = ContinuousLinearMap.id ℝ _ ∧
      I.comp (((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).coprod ι).prod
            ((endConstraint q p z₀ l R).comp (fst ℝ _ P))) = ContinuousLinearMap.id ℝ _ ∧
      ‖I‖ ≤ A := by
  rw [floerConformalW1pOperator_def] at hQu hDu
  have hHv := contDiff_uncurry_positiveEndHamiltonian_snd hHs
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx'
      (hM.mono_ac_top isWeight_cylindricalWeight.volume_restrict_absolutelyContinuous)
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  obtain ⟨k, hk, G', hMG', hNG', hglued'⟩ := exists_pos_smul_glued_areaTransferCoeff q p
    (norm_endModelRotation_comp_floerJetCoeff_le ω (q := q) hvB) hMG hNG hglued
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω q
    hHv hJq hv hvB hk.ne' hQv
  -- The cylinder piece has the kernel of `D_v`: the factor `k` and the rotation are injective.
  have hker := (ker_jetOperator_comp_comp (p := p)
    (memLp_top_const (k • ContinuousLinearMap.id ℝ V)) (hRot.clm_comp ∞ hFv)
    (.of_forall fun _ ↦ smul_right_injective V hk.ne') (CylinderSobolev.W1p V p).subtypeL).trans
      (ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q p hHv hJq hv hvB)
  simp only [smul_comp] at hQ₂ hker
  have hζ' := hker.ge (LinearMap.mem_ker.2 hζ)
  obtain ⟨δ, hδ, R₀, A, h⟩ :=
    Floer.exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint q hp hpt
      hMG' hNG' hM hι hQu hDu hQ₂ (hker ▸ hdim) (LinearMap.mem_ker.1 hζ') hl B
  refine ⟨A, ?_⟩
  filter_upwards [hglued' δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalW1pOperator_def]
  exact h R hR _ hM' hM'B hcore hend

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
  have : Nontrivial V := ⟨_, 0, fun h ↦ hl ((congrArg l h).trans (map_zero l))⟩
  have := (positiveEndBandChart q).nontrivial_Lp_areaMeasure (W := V) isWeight_cylindricalWeight hpt
  -- The coefficient field along `u` is essentially bounded, since `D_u` has a right inverse.
  have hQu' := hQu
  rw [floerConformalW1pOperator_def] at hQu'
  have hM := memLp_of_jetOperator_comp_comp_eq_id hQu'
  -- The zero stabilizer on the zero space.
  obtain ⟨A, hA⟩ :=
    exists_eventually_exists_inverse_coprod_floerConformalW1pOperator_preglueEnd_prod
      ω hH q hHs hJq hJqp hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hp hpt hM (ι := (0 : Unit →L[ℝ] _)) (T := 0)
      (fun _ ↦ (Lp.coeFn_zero V p _).mono fun _ hz _ ↦ hz) (Qu := Qu.prod 0)
      (by rw [coprod_zero_comp_prod_zero, hQu])
      (LinearMap.ker_eq_bot'.2 fun x hx ↦ Prod.ext
        (LinearMap.ker_eq_bot'.1 hDu x.1 (by simpa using hx)) rfl) hQv hdim hζ hl
  refine ⟨A, hA.mono fun R ⟨I, hI₁, hI₂, hIA⟩ ↦ ⟨(fst ℝ _ _).comp I, ?_,
    ContinuousLinearMap.ext fun x ↦ ?_, I.opNorm_fst_comp_le.trans hIA⟩⟩
  · rw [← hI₁, coprod_zero_right]
    rfl
  · simpa using congrArg Prod.fst (DFunLike.congr_fun hI₂ (x, ()))

end SymplecticForm

end TauCeti
