/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Sobolev.Cylinder.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Sobolev.W1pFredholm

/-!
# The extended operator of a family of continuation data at every exponent

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, and let `(J_p, H_p)` be Floer data on the cylinder that depend smoothly on a
parameter `p` in an open subset of a finite-dimensional space, with `J_p` compatible with `ω`, of
period one in `t` and cylindrical near the ends. Let `u` be a Floer cylinder for the data at `p₀`,
in a compact set, between nondegenerate orbits of the two end Hamiltonians.

Regularity of the family at `(p₀, u)` is the surjectivity of the extended operator
`(ξ, μ) ↦ D_u ξ + S μ` from `W^{1,2}(ℝ × S¹, F) × P` to `L²(ℝ × S¹, F)`
(`TauCeti.SymplecticForm.floerCylinderExtendedOperator`), where `S` is the derivative of the Floer
operator in the parameter. The nonlinear section whose zeros are the solutions near `(p₀, u)` lives
on `W^{1,q}` for `q > 2`, whose elements are continuous. This file shows that regularity implies the
surjectivity of `(μ, ξ) ↦ S μ + D_u ξ` from `P × W^{1,q}` to `L^q` for every `2 ≤ q < ∞`
(`TauCeti.SymplecticForm.`
`surjective_coprod_floerSobolevOperator_of_surjective_floerCylinderExtendedOperator`). For data that
do not depend on the parameter this is a part of
`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ExponentIndependence`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory on `W^{1,p}`, and Section 3.4, on
  one-parameter families of data.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer
open StripSobolev (stripMeasure)

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {H : P → ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {B : Set F}
  {O : Set P} {p₀ : P} {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Regularity of a family of data passes from `W^{1,2}` to `W^{1,q}`**, `2 ≤ q < ∞`. Let
`ω = Im ⟪·, ·⟫`, let `H_p` be homotopies from `H₋` to `H₊` and `J_p` almost complex structures
compatible with `ω`, smooth in `(p, z, x)` for `p` in an open subset `O` of a finite-dimensional
space, of period one in `t` and cylindrical near the ends, with radius and end data independent of
`p`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz. Let `u` be a Floer
cylinder for the data at `p₀ ∈ O`, in the compact set `B`, from a nondegenerate orbit `x₋` of `H₋`
to a nondegenerate orbit `x₊` of `H₊`. If the extended operator at `(p₀, u)` is onto, so is
`(μ, ξ) ↦ S μ + D_u ξ` from `P × W^{1,q}(ℝ × S¹, F)` to `L^q(ℝ × S¹, F)`, where `S μ` is the class
of the derivative of the Floer operator along `u` in the direction `μ` of the parameter. -/
theorem surjective_coprod_floerSobolevOperator_of_surjective_floerCylinderExtendedOperator
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : (P × (ℝ × ℝ)) × F ↦
      (J r.1.1 r.1.2 r.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hHper : ∀ s t, H p₀ (s, t + 1) = H p₀ (s, t)) (hJper : ∀ s t, J p₀ (s, t + 1) = J p₀ (s, t))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J p₀ z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) {u : ℝ × ℝ → F}
    (hu : u ∈ ω.connectingCylinderSet (J p₀) (fun _ _ ↦ 0) (H p₀) B xm xp)
    (hs : Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p₀ u)) :
    Surjective ((applyToLpL (ω.floerParameterDeriv
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H u p₀) q
        stripMeasure).coprod (ω.floerSobolevOperator q
      (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p₀) u)) := by
  have hH₀ := hH.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  have hcyl₀ := hcyl p₀ hp₀
  obtain ⟨hJm, hHm⟩ := hcyl₀.contDiff_endData_neg (n := 1) (m := 3) (hJ₀.of_le (by simp))
    (hH₀.of_le (by simp))
  obtain ⟨hJp, hHp⟩ := hcyl₀.contDiff_endData_pos (n := 1) (m := 3) (hJ₀.of_le (by simp))
    (hH₀.of_le (by simp))
  have hF := (isFredholm_and_index_eq_and_surjective_iff_of_mem_connectingCylinderSet hω hcyl₀ hH₀
    hHper hJ₀ hJper hB hJc hLm hLp hxm hxp hndm hndp hHm hHp hq hqt hu).1
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hcu, hδm, hδp, hxmper, hxpper, hHmper, -⟩ :=
    isCylindricalNearEnds_and_tendstoUniformlyOn_and_periodic_of_mem_floerCylinderSet hcyl₀
      contDiff_const hH₀ hJ₀ (fun _ _ ↦ rfl) hHper hB (fun z x _ ↦ (hJc z x).tames) hu hxm hxp hum
      hup
  have hu₁ := contDiff_of_mem_floerCylinderSet (n := 1) hu
  obtain ⟨G, -, hGu, hG₂, hGq⟩ := ω.exists_isInvertible_jetOperator_of_cylindrical_of_compatible
    hω hcu (hJ₀.of_le (by simp)) hJper hJc (contDiff_of_mem_floerCylinderSet hu)
    (periodic_of_mem_floerCylinderSet hu) hLm hHm hHmper hxm hxmper hndm hum.tendstoUniformlyOn
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHp.of_le (by norm_num)) hxp) hxpper
    hup.tendstoUniformlyOn le_rfl ENNReal.ofNat_ne_top hq hqt
  have hM := ω.memLp_floerJetCoeff_of_cylindrical hcu hu₁ (hHm.of_le (by norm_num)) hJm
    hum.tendstoUniformlyOn hδm (hHp.of_le (by norm_num)) hJp hup.tendstoUniformlyOn hδp
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry fun (_ : P) (_ : ℝ × ℝ) (_ : F) ↦ (0 : ℝ)))
      ((O ×ˢ univ) ×ˢ univ) := contDiffOn_const
  have hS (r : ℝ≥0∞) := memLp_floerParameterDeriv_of_isCylindricalNearEnds (ω := ω) hO hcyl hK hH hJ
    hp₀ hu₁ r
  have hcl := (hF.coprod_of_finiteDimensional (applyToLpL (ω.floerParameterDeriv
    (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H u p₀) q
      stripMeasure)).isClosed_range
  rw [floerCylinderExtendedOperator_def, ← ContinuousLinearMap.coprod_comp_prodComm,
    ContinuousLinearMap.coe_comp] at hs
  rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.coprod_comp_prodComm,
    ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    (ContinuousLinearEquiv.surjective _).range_comp] at hcl
  rw [floerSobolevOperator_def] at hs hcl ⊢
  exact CylinderSobolev.surjective_coprod_jetOperator_of_isInvertible hq hqt
    (ENNReal.inv_le_inv.2 le_rfl |>.trans le_add_self) hM hG₂ hGq.surjective (.of_forall hGu)
    (fun μ ↦ (ω.coeFn_floerParameterOperator (hS 2) μ).trans (coeFn_applyToLpL (hS q) μ).symm)
    hs.of_comp hcl

end TauCeti.SymplecticForm
