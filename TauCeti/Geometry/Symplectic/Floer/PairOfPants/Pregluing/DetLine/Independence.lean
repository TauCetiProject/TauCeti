/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Independence of the glued orientation along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and let `v` be a cylinder breaking off that end at `x`. The gluing
isomorphisms of determinant lines `det D_u ⊗ det D_v ≃ det D_w` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine`, for regular pieces
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) and through stabilizers
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`), depend on a right inverse of the
operator along the glued map and, for pieces that are not regular, on the stabilizers. This file
proves that for long necks the orientation they transport depends on neither, so that the glued
orientation is well defined, in the namespace `TauCeti.SymplecticForm`.

Each statement is proved once for a glued coefficient field
(`eventually_forall_endGluingKerMap_bijective_of_glued`,
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued`,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued`): a cylinder `v` of
any jointly `C²` Hamiltonian `H_{(s, t)}`, and a family of maps `w_R` with Floer data
`(J, K'_s(R), K'_t(R))` whose coefficient field is glued from those of `D_u` and of `D_v` read in
the end chart, as `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued` proves
along the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`). This
is the form taken by
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_of_glued` for right inverses
and `eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued` for kernels. The
statements are then derived for a Floer cylinder `v` glued with the data of `u`:

* for every bound `C₁` and every large `R`, the stabilized gluing map along every right inverse of
  norm at most `C₁` is bijective
  (`TauCeti.SymplecticForm.eventually_forall_endGluingKerMap_bijective_preglueEnd`);
* the stabilized gluing isomorphisms of any two choices of stabilizers and of right inverses of
  norm at most `C₁` differ by a positive factor
  (`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_apply_eq_smul`);
* for regular pieces, the gluing isomorphisms of any two right inverses of norm at most `C₁` differ
  by a positive factor
  (`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`).
  Right inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`), so the glued
  orientation is well defined for long necks.

The last statement goes through the zero stabilizers on `Unit`. For any domain, band chart `Φ` and
transfer,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv` turns
the independence of the right inverse of the gluing isomorphisms at the end of `Φ` into that of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, so it also serves the input end of the capped
surface.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal TensorProduct

namespace TauCeti

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

section Stabilizer

open StripSobolev

attribute [local instance] finiteDimensional_ker_coprod

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]

/-- **For long necks the stabilized gluing map is bijective, for a glued coefficient field.** Let
`v` be a `C¹` map of the cylinder along which the coefficient field `D_v` on jets of the Floer data
`(J_t, 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`, and let `N` be its
rotation by the end chart. Suppose that the coefficient field of `D_u` is essentially bounded, that
it and `N` converge to the same limit along the end `q` and at `s = -∞`, and that for a family of
data `(J, K'_s(R), K'_t(R))` and of maps `w_R` the coefficient field of `D_{w_R}` is glued from
those of `D_u` and `N` at the end `q`. Let `ι₁` and `ι₂` be finite-dimensional stabilizers of `D_u`
and of `N`, supported away from the glued ends, such that the stabilized operators have bounded
right inverses. Then for every bound `C₁` and every large gluing parameter `R`, the gluing map
`E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) of the stabilized kernels along every
right inverse `Q` of norm at most `C₁` of `D_{w_R}` stabilized by the glued stabilizer is a
bijection, so that `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is defined along `Q`.
-/
theorem eventually_forall_endGluingKerMap_bijective_of_glued
    (ω : SymplecticForm V) (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C₁ → Function.Bijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ) := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, -, hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  obtain ⟨δ, hδ, R₀, hbij⟩ :=
    exists_forall_ge_forall_endGluingKerMap_bijective q hM (hRot.clm_comp ∞ hFv) hMG hNG hι₁ hι₂
      hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  exact hbij R hR _ hM' hM'B hcore hend

/-- **For long necks the gluing map along the pre-glued pair of pants is bijective.** Under the
hypotheses of `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, let
`ι₁` and `ι₂` be finite-dimensional stabilizers of `D_u` and of the reading `N = G ∘ D_v` of `D_v`
in the end chart, supported away from the glued ends, such that the stabilized operators have
bounded right inverses. Then for every bound `C₁` and every large gluing parameter `R`, the gluing
map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) of the stabilized kernels along
every right inverse `Q` of norm at most `C₁` of `D_{w_R}` stabilized by the glued stabilizer is a
bijection, so that `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is defined along
`Q`. -/
theorem eventually_forall_endGluingKerMap_bijective_preglueEnd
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
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C₁ → Function.Bijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ) := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_forall_endGluingKerMap_bijective_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hι₁ hι₂ hQ₁ hQ₂ C₁

/-- **For long necks the glued orientation does not depend on the choices, for a glued coefficient
field.** Under the hypotheses of `eventually_forall_endGluingKerMap_bijective_of_glued`, let
`(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of the
reading `N` of `D_v` in the end chart, supported away from the glued ends and making the stabilized
operators onto with bounded right inverses. Then for every bound `C₁` and every large gluing
parameter `R`, and any right inverses `Q` and `Q'` of norm at most `C₁` of `D_{w_R}` stabilized by
the glued stabilizers of the first and of the second choice, the gluing maps along `Q` and `Q'` are
bijective, and the isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` that they induce
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`) differ by a positive factor. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
    (ω : SymplecticForm V) (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ))
          (h' : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            ω.floerCylinderEndGluingDetLineEquiv q hHv hJq hv hvB hQ' hA₁' hA₂' h' t =
              c • ω.floerCylinderEndGluingDetLineEquiv q hHv hJq hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, -, hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  obtain ⟨δ, hδ, R₀, hpos⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers q hM
      (hRot.clm_comp ∞ hFv) hMG hNG hι₁ hι₂ hι₁' hι₂' hQ₁ hQ₂ hQ₁' hQ₂' B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQC hQ'C
  obtain ⟨h, h', c, hc, hct⟩ := hpos R hR _ hM' hM'B hcore hend Q Q' hQ hQ' hQC hQ'C
  -- Both isomorphisms are the gluing isomorphisms at the end after the same isomorphism
  -- `det D_v ≃ det N` on the second factor.
  refine ⟨h, h', c, hc, fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact hct hA₁ hA₂ hA₁' hA₂' _

/-- **For long necks the glued orientation along the pre-glued pair of pants does not depend on
the choices.** Under the hypotheses of `eventually_forall_endGluingKerMap_bijective_preglueEnd`,
let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of
the reading `N` of `D_v` in the end chart, supported away from the glued ends and making the
stabilized operators onto with bounded right inverses. Then for every bound `C₁` and every large
gluing parameter `R`, and any right inverses `Q` and `Q'` of norm at most `C₁` of `D_{w_R}`
stabilized by the glued stabilizers of the first and of the second choice, the gluing maps along
`Q` and `Q'` are bijective, and the isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` that they
induce (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`) differ by a positive factor.
So over `ℝ` they transport an orientation of `det D_u ⊗ det D_v` to the same orientation of
`det D_{w_R}`. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_apply_eq_smul
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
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
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ))
          (h' : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            ω.floerCylinderEndGluingDetLineEquiv q (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB hQ' hA₁' hA₂' h' t =
              c • ω.floerCylinderEndGluingDetLineEquiv q
                (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hι₁ hι₂ hQ₁ hQ₂ hι₁' hι₂' hQ₁' hQ₂' C₁

end Stabilizer

/-- **The glued orientation of regular pieces does not depend on the right inverse once the
band-chart gluing isomorphisms do not.** Let `D_u` on a domain `U` with weight `ρ` and `D_v` have
bounded right inverses `Q_u` and `Q_v`, let `Φ` be a band chart of an end of `U` with transfer
`Tr`, and fix a bound `C₁`. Suppose that, for any right inverses `Q₁` and `Q₂` of the operators of
the coefficient fields of `D_u` and of `D_v` read in the end chart, each stabilized by the zero
map on `Unit`, for every large `R` the gluing isomorphisms at the end of `Φ`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) built from any two right inverses of norm at
most `C₁` of the operator of `D_{w_R}` stabilized by the glued zero stabilizer differ by a positive
factor. For coefficient fields glued along the neck this is
`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`. Then
for every large `R` the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from any two
right inverses `Q` and `Q'` of `D_{w_R}` of norm at most `C₁`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive factor: they are the
band-chart isomorphisms along `Q × 0` and `Q' × 0`, between the same identifications. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} (ω : SymplecticForm V) (Φ : ConformalBandChart U)
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ) (q : Puncture)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {u v : ℝ × ℝ → V} {w : ℝ → ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {Qu : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQu : (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ)
    (hind : ∀ {Q₁ : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × Unit}
      {Q₂ : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.H1 V × Unit},
      (((jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))).comp Q₁ = ContinuousLinearMap.id ℝ _ →
      (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
              (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)).comp Q₂ =
          ContinuousLinearMap.id ℝ _ →
      ∀ᶠ R in atTop, ∀ (P P' : Lp V 2 (volume.restrict U) →L[ℝ]
          ConformalSobolev.H1 V U ρ × (Unit × Unit))
        (hP : Function.RightInverse P (((jetOperator 2 (volume.restrict U)
          (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (Ks' R) (Kt' R) (w R))).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
              (Φ.endGluedStabilizer (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))
                (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)))
        (hP' : Function.RightInverse P' (((jetOperator 2 (volume.restrict U)
          (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (Ks' R) (Kt' R) (w R))).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
              (Φ.endGluedStabilizer (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))
                (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R))),
        ‖P‖ ≤ C₁ → ‖P'‖ ≤ C₁ →
          ∃ (hb : Function.Bijective (Φ.endGluingKerMap Tr
              (ω.floerConformalJetCoeff ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hP))
            (hb' : Function.Bijective (Φ.endGluingKerMap Tr
              (ω.floerConformalJetCoeff ρ
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hP'))
            (c : ℝ), 0 < c ∧ ∀ hA₁ hA₂ t,
              Φ.endGluingDetLineEquiv hP' hA₁ hA₂ hb' t =
                c • Φ.endGluingDetLineEquiv hP hA₁ hA₂ hb t) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator U ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω Φ Tr q hHv hJq hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              c • preglueEndDetLineEquiv ω Φ Tr q hHv hJq hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ h
                t := by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq
    hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ) hQv')
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  filter_upwards [hind hQ₁ hQ₂] with R hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', c, hc, hct⟩ := hR _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω Φ R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω Φ R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  refine ⟨c, hc, fun t ↦ ?_⟩
  -- Both isomorphisms are the band-chart gluing isomorphisms along `Q × 0` and `Q' × 0` between
  -- the same identifications of the determinant lines.
  rw [preglueEndDetLineEquiv_apply (hb := hb') (hA₁ := hA₁) (hA₂ := hA₂),
    preglueEndDetLineEquiv_apply (hb := hb) (hA₁ := hA₁) (hA₂ := hA₂),
    floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply,
    hct hA₁ hA₂, LinearEquiv.map_smul]

/-- **For long necks the glued orientation of regular pieces does not depend on the right inverse,
for a glued coefficient field.** Under the hypotheses of
`eventually_forall_endGluingKerMap_bijective_of_glued` on the coefficient fields, let `D_u` and
`D_v` have bounded right inverses `Q_u` and `Q_v`, and fix a bound `C₁`. For every large gluing
parameter `R` and any two right inverses `Q` and `Q'` of `D_{w_R}` with `‖Q‖ ≤ C₁` and
`‖Q'‖ ≤ C₁`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from
`Q'` (`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive factor. Here `h` and
`h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which hold for every large
`R` (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_of_glued`). This is
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv` for
the band chart of the end `q`, applied to the independence of the right inverse at that end
(`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul`) for the zero
stabilizers on `Unit`. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued
    (ω : SymplecticForm V) (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart q (s, t))).comp
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
            (w R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω (positiveEndBandChart q) (farEndTransfer q) q hHv hJq
                (J := J) (Ks := Ks) (Kt := Kt) (u := u) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ' h'
                t =
              c • preglueEndDetLineEquiv ω (positiveEndBandChart q) (farEndTransfer q) q hHv hJq
                (J := J) (Ks := Ks) (Kt := Kt) (u := u) hv
                hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq
    hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq
      hv hvB
  have hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), (0 : ℝ) <
      (positiveEndCoord q z).1 →
        (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)) σ z = 0 :=
    fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ
  have hι₂ : ∀ σ, ∀ᵐ ζ ∂StripSobolev.stripMeasure, ζ.1 < -(0 : ℝ) →
      (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) σ ζ = 0 :=
    fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ
  refine eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv
    ω (positiveEndBandChart q) (farEndTransfer q) q hHv hJq hv hvB hQu hQv C₁ fun hQ₁ hQ₂ ↦ ?_
  -- The independence of the right inverse at the end `q`, for the zero stabilizers on `Unit`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ := Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul q
    hM (hRot.clm_comp ∞ hFv) hMG hNG hι₁ hι₂ hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  exact hR₀ R hR _ hM' hM'B hcore hend

/-- **For long necks the glued orientation along the pre-glued pair of pants does not depend on the
right inverse.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`, where `D_u` and `D_v`
have bounded right inverses `Q_u` and `Q_v`, fix a bound `C₁`. For every large gluing parameter `R`
and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along the pre-glued
pair of pants `w_R = preglueEnd q x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive factor, so they carry an
orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are
the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`). This is the case
of the zero stabilizers on `Unit` of
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_apply_eq_smul`. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul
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
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω (positiveEndBandChart q) (farEndTransfer q) q
                (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq (J := J) (Ks := Ks)
                (Kt := Kt) (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              c • preglueEndDetLineEquiv ω (positiveEndBandChart q) (farEndTransfer q) q
                (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
                (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hJq (J := J) (Ks := Ks)
                (Kt := Kt) (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued ω q hJq
    (Hv := fun p ↦ positiveEndHamiltonian H q p.2)
    (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
    hv hvB hM hMG hNG (Ks' := fun _ ↦ Ks) (Kt' := fun _ ↦ Kt) (w := preglueEnd q x u v) hglued
    hQu hQv C₁

end SymplecticForm

end TauCeti
