/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Independence

/-!
# The determinant line along a pair of pants glued to a continuation cylinder

Pair-of-pants products for two choices of end Hamiltonians are compared through the family of
pairs of pants with continuation necks (`TauCeti.Floer.pairOfPantsContinuationPerturbation`). As
the neck on the end `q` moves out to `2R`, `R → ∞`, its members break into a pair of pants `u`,
whose end `q` carries the Hamiltonian `G_q`, and a continuation cylinder `v` from `G_q` to `H_q`,
both converging to the same orbit `x`. Counting the moduli spaces of this family with signs needs
the orientation of the glued solutions near the broken configuration `(u, v)` to be the product of
the orientations of the pieces, through an isomorphism of determinant lines

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_{w_R}` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), for the datum with its neck on `q` at
`2R`.

The isomorphism is the gluing isomorphism of a cylinder into the end `q`, for any stabilizers
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`), and for regular pieces
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`); both are stated for any cylinder Hamiltonian
`H_{(s, t)}`, here the continuation homotopy from `G_q` to `H_q`, and for any glued map, here
`w_R`. Read through the kernels, it is the exterior product transported along the gluing of the
kernels, with no sign (`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`).
This file proves, in the namespace `TauCeti.SymplecticForm`, that for regular pieces the glued
orientation is well defined for long necks: for every bound `C₁` and every large `R`, the
isomorphisms built from two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive
factor (`eventually_forall_exists_pos_preglueEndDetLineEquiv_continuationNecks_apply_eq_smul`).
This is the statement for glued coefficient fields
(`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued`), whose hypotheses
the coefficient fields of `D_u`, of `D_v` read in the end chart and of `D_{w_R}` satisfy by
`exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued`. With the
same coefficient fields, `eventually_forall_endGluingKerMap_bijective_of_glued` and
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued` give the
glued orientation of pieces that are not regular, through finite-dimensional stabilizers.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of the pair of pants and the
  compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **For long necks the glued orientation along a pair of pants glued to a continuation cylinder
does not depend on the right inverse.** Let `u` be a pair of pants whose end `q` carries the
Hamiltonian `G_q` and `v` a continuation cylinder from `G_q` to `H_q`, both converging to the orbit
`x`, and let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v`, as for regular pieces.
Fix a bound `C₁`. For every large gluing parameter `R` and any two right inverses `Q` and `Q'` of
norm at most `C₁` of the linearized operator `D_{w_R}` of the datum with its neck on `q` at `2R`
along `w_R = preglueEnd q x u v R`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}`
built from `Q` and from `Q'` (`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive
factor, so they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of
`det D_{w_R}`. Here `h` and `h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`;
it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuationNecks_preglueEnd`), and
such right inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_continuationNecks_preglueEnd`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_continuationNecks_apply_eq_smul
    (ω : SymplecticForm V) {G H : Puncture → ℝ → V → ℝ} (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContDiff ℝ 2 (uncurry (G q)))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (L : Puncture → ℝ) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u (positiveEndChart q ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian G q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q)
        (positiveEndHamiltonian H q)) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ pairOfPantsContinuationPerturbation G (update H q (G q)) L
          (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd q x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueEnd q x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω q (positiveEndBandChart q) (farEndTransfer q)
                (contDiff_uncurry_continuationHomotopy
                  (contDiff_uncurry_positiveEndHamiltonian (hGs q))
                  (contDiff_uncurry_positiveEndHamiltonian (hHs q))) hJq (J := J) (u := u) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ' h'
                t =
              c • preglueEndDetLineEquiv ω q (positiveEndBandChart q) (farEndTransfer q)
                  (contDiff_uncurry_continuationHomotopy
                    (contDiff_uncurry_positiveEndHamiltonian (hGs q))
                    (contDiff_uncurry_positiveEndHamiltonian (hHs q))) hJq (J := J) (u := u) hv
                hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_continuationNecks_preglueEnd_glued
      ω hG hH hGs hHs L q hJq hJqp hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx'
      hdvx' hM
  exact eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued ω q hJq
    (contDiff_uncurry_continuationHomotopy (contDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contDiff_uncurry_positiveEndHamiltonian (hHs q)))
    hv hvB hM hMG hNG
    (Ks' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y 1)
    (Kt' := fun R z y ↦ pairOfPantsContinuationPerturbation G H (update L q (2 * R))
      (Complex.equivRealProdCLM.symm z) y Complex.I) (w := preglueEnd q x u v)
    hglued hQu hQv C₁

end TauCeti.SymplecticForm
