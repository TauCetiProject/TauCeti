/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Refl
public import TauCeti.Geometry.Symplectic.Manifold.Torus.AlmostComplex
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.NormalizedDeterminant
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
import TauCeti.Topology.Homotopy.Cube.Basic
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# The first Chern number of the standard symplectic torus vanishes on tori

Let `T = ∀ i : ι ⊕ ι, AddCircle (p i)` be a torus with its standard symplectic form `ω_T`
(`TauCeti.torusSymplecticForm`) and its standard almost complex structure `J_T`
(`TauCeti.torusAlmostComplexStructure`), the descent of multiplication by `i` along the covering
map `π : (ι → ℂ) → T`. This file proves that the first Chern number of `ω_T` vanishes on every map
of the torus into `T` (`TauCeti.torusChernNumber_torusSymplecticForm_eq_zero`), as expected from
the triviality of the tangent bundle of a torus.

The tangent spaces of `T` are all the model space `ι ⊕ ι → ℝ`, and the differential of `π` is the
same isomorphism `(ι → ℂ) ≃ (ι ⊕ ι → ℝ)` at every point (`TauCeti.mfderiv_complexPiTorusCover`),
complex linear for `J_T`. So along a map `u` of the square into `T` this isomorphism is a complex
frame of `(TT, J_T)` taking the same values on opposite edges. It is continuous into the tangent
bundle because it is the differential of `π` along a lift of `u` to `ι → ℂ`, which exists since
the square is simply connected. A frame over the square with no monodromy across its edges gives
torus clutching number `0` (`TauCeti.torusClutchingNumber_mul_two_pi_eq_of_frame`).

Together with the nonvanishing of the symplectic area of the coordinate tori
(`TauCeti.not_vanishesOnTori_torusSymplecticForm`), this says that the standard torus fails
symplectic atoroidality through its area alone, not through its first Chern class.

For the identity of `T`, whose seamed paths are the free loops of `T`, the Chern transgression of
every loop of free loops vanishes
(`TauCeti.SmoothMappingTorus.chernTransgression_refl_torusSymplecticForm`): it is the first
Chern number of `T` on the torus that the loop sweeps out
(`TauCeti.SmoothMappingTorus.chernTransgression_refl_ofMul_mk`). In particular the Chern half
`ψ_c(A)` of the index shift of the class `A` of the degree-one sweep of `T²` in `T² × S¹` is `0`,
whereas it is `⟨c₁(TS²), [S²]⟩ = 2` for `S²`.

## Main results

* `TauCeti.torusChernNumber_torusSymplecticForm_eq_zero`: the first Chern number of the standard
  symplectic torus vanishes on every map of the torus.
* `TauCeti.SmoothMappingTorus.chernTransgression_refl_torusSymplecticForm`: the Chern
  transgression of the identity of the torus vanishes.
* `TauCeti.finrank_sum_eq_two_mul_finrank_complex`: the real dimension of the torus is twice the
  complex dimension of `ι → ℂ`, with `Fact` instances for the dimension conditions of the Chern
  number API with model fibre `ι → ℂ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a closed surface by clutching).
* M. Hutchings and M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic &
  Geometric Topology 5 (2005), 301–354, Section 2 (the vertical tangent bundle of a mapping torus).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology.Homotopy

namespace TauCeti

variable {ι : Type*} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

omit [Fintype ι] in
/-- The real dimension of the torus `∀ i : ι ⊕ ι, AddCircle (p i)` is twice the complex dimension
of `ι → ℂ`. -/
theorem finrank_sum_eq_two_mul_finrank_complex [Finite ι] :
    finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ) := by
  cases nonempty_fintype ι
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum]
  ring

omit [Fintype ι] in
/-- The dimension condition of `TauCeti.torusClutchingNumber` for the standard torus with model
fibre `ι → ℂ`. -/
instance fact_finrank_sum_eq_two_mul_finrank_complex [Finite ι] :
    Fact (finrank ℝ (ι ⊕ ι → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨finrank_sum_eq_two_mul_finrank_complex⟩

omit [Fintype ι] in
/-- The dimension condition of the vertical bundle of a mapping torus of the standard torus, with
model fibre `ι → ℂ`, as required by
`TauCeti.SmoothMappingTorus.chernTransgression_refl_torusSymplecticForm`. -/
instance fact_finrank_fin_finrank_sum_eq_two_mul_finrank_complex [Finite ι] :
    Fact (finrank ℝ (Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ) = 2 * finrank ℂ (ι → ℂ)) :=
  ⟨by rw [finrank_fin_fun]; exact finrank_sum_eq_two_mul_finrank_complex⟩

/-- **The tangent bundle of the standard torus has torus clutching number `0`.** For the standard
almost complex structure `J_T`, with model fibre `ι → ℂ`, the isomorphism `(ι → ℂ) ≃ T_x T` given
by the differential of the covering map is a frame along every map `u` of the torus, without
monodromy across the edges of the square. -/
private theorem torusClutchingNumber_torusAlmostComplexStructure_eq_zero
    (u : C(Fin 2 → unitInterval, ∀ i, AddCircle (p i))) (hR : ∀ t, u ![1, t] = u ![0, t])
    (hT : ∀ s, u ![s, 1] = u ![s, 0]) :
    torusClutchingNumber (ι → ℂ)
      ((torusAlmostComplexStructure p).toContMDiff ⊤).toContinuousComplexStructure.Fiber u = 0 := by
  -- The constant real frame `complexToRealPi`, which is complex linear for `J_T` everywhere.
  let χ : ∀ y, (ι → ℂ) ≃L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (u y) := fun _ ↦ complexToRealPi ι
  have hχJ (y : Fin 2 → unitInterval) (v : ι → ℂ) :
      χ y (Complex.I • v) = (torusAlmostComplexStructure p).toContMDiff ⊤ (u y) (χ y v) := by
    obtain ⟨z, hz⟩ := complexPiTorusCover_surjective p (u y)
    have h := torusAlmostComplexStructure_apply_mfderiv p z v
    rw [mfderiv_complexPiTorusCover, hz] at h
    exact h.symm.trans (SmoothAlmostComplexStructure.toContMDiff_apply _ _ _ _).symm
  -- The frame is the differential of the covering map along a lift of `u`, hence continuous.
  obtain ⟨z₀, hz₀⟩ := complexPiTorusCover_surjective p (u 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (isCoveringMap_complexPiTorusCover p).existsUnique_continuousMap_lifts u 0 z₀ hz₀
  have hχ : Continuous fun q : (Fin 2 → unitInterval) × (ι → ℂ) ↦
      (⟨u q.1, χ q.1 q.2⟩ : TangentBundle (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
        (∀ i, AddCircle (p i))) := by
    refine (((contMDiff_complexPiTorusCover p (n := 1)).continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ι → ℂ)).symm.continuous.comp
        ((F.continuous.comp continuous_fst).prodMk continuous_snd))).congr fun q ↦ ?_
    refine TotalSpace.ext (congrFun hF q.1) ?_
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm, Function.comp_apply, tangentMap,
      mfderiv_complexPiTorusCover, χ]
    -- Both sides are the vector `complexToRealPi ι q.2`: the tangent spaces at `π (F q.1)` and at
    -- `u q.1` are both, by definition of `TangentSpace`, the model space `ι ⊕ ι → ℝ`.
    exact HEq.rfl
  -- Across opposite edges the frame does not change, so the torus clutching number is `0`.
  have hframe (y y' : Fin 2 → unitInterval) (hy : u y = u y') (v : ι → ℂ) :
      TotalSpace.mk' (ι → ℂ) (u y)
          (((torusAlmostComplexStructure p).toContMDiff ⊤).complexFrame (χ y) (hχJ y) v) =
        TotalSpace.mk' (ι → ℂ) (u y')
          (((torusAlmostComplexStructure p).toContMDiff ⊤).complexFrame (χ y') (hχJ y') v) :=
    ((torusAlmostComplexStructure p).toContMDiff ⊤).mk_complexFrame_eq_mk_complexFrame _ _
      (TotalSpace.ext hy HEq.rfl)
  have h := torusClutchingNumber_mul_two_pi_eq_of_frame (w := u)
    (Ψ := fun y ↦ ((torusAlmostComplexStructure p).toContMDiff ⊤).complexFrame (χ y) (hχJ y))
    (((torusAlmostComplexStructure p).toContMDiff ⊤).continuous_complexFrame hχ hχJ)
    (k := fun _ ↦ ContinuousLinearEquiv.refl ℂ (ι → ℂ)) (fun t ↦ hframe _ _ (hR t))
    (fun s ↦ hframe _ _ (hT s)) continuous_const
    (θ := fun _ ↦ 0) fun _ ↦ by rw [ContinuousLinearEquiv.normalizedDet_refl, Circle.exp_zero]
  simpa [Real.pi_ne_zero] using h

/-- **The first Chern number of the standard symplectic torus vanishes on tori.** For the standard
symplectic form `ω_T` of `T = ∀ i : ι ⊕ ι, AddCircle (p i)`, the first Chern number
`c₁(u^* TT)[T²]` is `0` on every map `u` of the square into `T` agreeing on opposite edges, and
is `0` by convention on every other map of the square. -/
theorem torusChernNumber_torusSymplecticForm_eq_zero
    (u : C(Fin 2 → unitInterval, ∀ i, AddCircle (p i))) :
    (isSymplectic_torusSymplecticForm p).isNondegenerate.torusChernNumber u = 0 := by
  by_cases hu : (∀ t, u ![1, t] = u ![0, t]) ∧ ∀ s, u ![s, 1] = u ![s, 0]
  · rw [(isSymplectic_torusSymplecticForm p).isNondegenerate
      |>.torusChernNumber_eq_torusClutchingNumber (ι → ℂ)
        (compatible_torusAlmostComplexStructure p).tames ⊤ u]
    exact torusClutchingNumber_torusAlmostComplexStructure_eq_zero p u hu.1 hu.2
  · exact (isSymplectic_torusSymplecticForm p).isNondegenerate
      |>.torusChernNumber_eq_zero_of_not_periodic hu

namespace SmoothMappingTorus

/-- **The Chern transgression of the identity of the torus vanishes.** For the identity of the
standard symplectic torus `T`, whose seamed paths are the free loops of `T`, the Chern
transgression `π₁(𝓛T, γ) → ℤ` is zero at every free loop `γ`: on a loop of free loops it is the
first Chern number of `T` on the torus it sweeps out, which vanishes. -/
theorem chernTransgression_refl_torusSymplecticForm (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ (ι ⊕ ι → ℝ)) → ℝ) = 2 * finrank ℂ G)]
    (γ : SeamedPath (Diffeomorph.refl (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (∀ i, AddCircle (p i)) ∞).toHomeomorph.symm) :
    chernTransgression (SmoothForm.mpullback_refl (torusSymplecticForm p))
      (isSymplectic_torusSymplecticForm p).isNondegenerate G γ = 0 := by
  refine AddMonoidHom.ext fun a ↦ ?_
  obtain ⟨q, hq⟩ := Quotient.exists_rep a.toMul
  -- The torus swept out by the loop of free loops `q`.
  let w : C(Fin 2 → unitInterval, ∀ i, AddCircle (p i)) :=
    ⟨fun z ↦ (q fun _ ↦ z 1).val (z 0), by fun_prop⟩
  rw [AddMonoidHom.zero_apply, ← ofMul_toMul a, ← hq,
    chernTransgression_refl_ofMul_mk _ _ G (compatible_torusAlmostComplexStructure p).tames
      (ι → ℂ) q w fun _ ↦ rfl,
    ← (isSymplectic_torusSymplecticForm p).isNondegenerate.torusChernNumber_eq_torusClutchingNumber
      (ι → ℂ) (compatible_torusAlmostComplexStructure p).tames 0 w]
  exact torusChernNumber_torusSymplecticForm_eq_zero p w

end SmoothMappingTorus

end TauCeti
