/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.ChamberExpansion
public import TauCeti.RepresentationTheory.Automorphic.PartialRegularization
import TauCeti.RepresentationTheory.Automorphic.FaceCoefficient
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Summing the parabolic coefficients for a fixed Levi

In the passage from Arthur's parabolic splitting formula to the Levi sum, the
coefficients `d'_Q` for parabolics with Levi `L` have to sum to `d_L`. On the
chambers of the relative space for `(G,L)`, these are the coefficients of the full
chambers in (17.9).

`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_eq_sum_of_isCorootExpansion`
proves this identity at every parameter, with the mass of the zero space explicit.
Expand each chamber and group the terms by closed face. On a proper face the
coefficients agree across each incident wall. Freezing them gives a constant family
on the normal space, whose inverse denominators cancel by homogeneity. This argument
does not require a gallery connecting every two chambers incident to the face.

`TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_eq_sum_of_comp_faceProjection`
uses face coefficients from the larger chambers for `(G,M)` directly. The free
coroots project to the given simple coroots for `(G,L)`. The formula keeps the
change of normalization explicit, so one need only compare the covolumes at
the two ends of each interval.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemmas 17.4–17.6, (17.8)–(17.9), pp. 97–101.
-/

public section

open Finset MeasureTheory Module Submodule TauCeti.ArthurFamily
open scoped RealInnerProductSpace

attribute [local instance] Module.Finite.span_range

variable {E F P : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {ι : P → Type*} [∀ p, Fintype (ι p)] [InnerProductSpace ℝ E] {V : Submodule ℝ E}

namespace TauCeti.ArthurFamily.IsCorootFamily

variable {b : ∀ p, Basis (ι p) ℝ V}
  {τ : Equiv.Perm (Σ p, ι p)} {c : P → StrongDual ℝ E → F}

section Coefficients

variable [MeasurableSpace E] [BorelSpace E] (μ : ∀ U : Submodule ℝ E, Measure U)
  [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]
  [∀ p, DecidableEq (ι p)] {q : ∀ p, Finset (ι p) → E → F}
  (h : IsCorootFamily b τ c)
  (hq : ∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
    (fun x ↦ c p (innerSL ℝ x)) (q p))

include h hq

-- Fix the parameter in the coefficients. Each flag in the normal space crosses
-- a wall containing the face, so its two coefficients agree at this parameter.
private theorem isCorootFamily_const_of_dualFace (D : Set (Dual ℝ V)) (x : E) :
    IsCorootFamily
      (fun u : Basis.DualFaceFiber b D ↦ (b u.val.1).dualFaceNormalBasis u.property)
      (Basis.dualFacePerm b D τ h.facet) (fun u _ ↦ q u.val.1 u.val.2 x) := by
  have hd := h.restrict_dualFace D
  refine ⟨hd.facet, hd.neg, fun _ ↦ contDiff_const, ?_⟩
  intro v _ _
  let u := v.1
  let z := (Basis.dualFacePerm b D τ h.facet v).1
  refine (congrFun (Basis.eq_of_dualFace_eq_of_isCorootExpansion μ (hμ := hμ) _ _
    (u.property.trans z.property.symm) ?_ (hq u.val.1) (hq z.val.1)) x).symm
  intro y hy
  have hw := h.wall ⟨u.val.1, v.2.val⟩ (innerSL ℝ y) (by
    rw [innerSL_apply_apply, real_inner_comm]
    exact hy _ (mem_compl.mp v.2.property))
  rw [← Basis.dualFacePerm_apply b D τ h.facet v] at hw
  exact hw.symm

private theorem sum_fiber_eq (D : Set (Dual ℝ V)) [Fintype (Basis.DualFaceFiber b D)]
    {x : E} (hx : ∀ u : Basis.DualFaceFiber b D, ∀ i ∈ u.val.2ᶜ,
      ⟪(b u.val.1 i : E), x⟫ ≠ 0) :
    ∑ u : Basis.DualFaceFiber b D, (theta (fun i ↦ innerSL ℝ (b u.val.1 i : E)) u.val.2ᶜ
        (((b u.val.1).linearIndependent_coe_basis.comp (Subtype.val : ↥(u.val.2ᶜ) → ι u.val.1)
          Subtype.val_injective).arthurNormalization (μ _)) x)⁻¹ • q u.val.1 u.val.2 x =
      ∑ u : Basis.DualFaceFiber b D, if u.val.2 = univ then
        ((μ ⊥).real Set.univ : ℂ) • q u.val.1 u.val.2 x else 0 := by
  cases isEmpty_or_nonempty (Basis.DualFaceFiber b D) with
  | inl => simp
  | inr hn =>
    obtain ⟨v⟩ := hn
    let W := (span ℝ D).dualCoannihilator.map V.subtype
    let B := fun u : Basis.DualFaceFiber b D ↦ (b u.val.1).dualFaceNormalBasis u.property
    have : FiniteDimensional ℝ W := (B v).finiteDimensional_of_finite
    have htop (u : Basis.DualFaceFiber b D) : u.val.2 = univ ↔ W = ⊥ := by
      have hcard : finrank ℝ W = #(u.val.2ᶜ) :=
        (finrank_eq_card_basis (B u)).trans (Fintype.card_coe _)
      rw [← Submodule.finrank_eq_zero, hcard, card_eq_zero, compl_eq_empty_iff]
    trans ∑ u : Basis.DualFaceFiber b D,
      ((B u).arthurTheta (μ W) (W.imaginaryRestriction (innerSL ℝ x)))⁻¹ • q u.val.1 u.val.2 x
    · refine sum_congr rfl fun u _ ↦ ?_
      rw [(b u.val.1).arthurTheta_dualFaceNormalBasis u.property μ]
      simp only [theta_def, ContinuousLinearMap.apply_apply, innerSL_apply_apply, real_inner_comm x]
    by_cases hW : W = ⊥
    · refine sum_congr rfl fun u _ ↦ ?_
      have ht := (htop u).mpr hW
      have : IsEmpty ↥(u.val.2ᶜ) := by rw [ht, compl_univ]; infer_instance
      have hm : (μ W).real Set.univ = (μ ⊥).real Set.univ :=
        congrArg (fun U ↦ (μ U).real Set.univ) hW
      rw [ite_eq_left ht, Basis.arthurTheta_of_isEmpty, inv_inv, hm]
      simp
    · have ht (u : Basis.DualFaceFiber b D) := mt (htop u).mp hW
      simp only [ite_eq_right (ht _), sum_const_zero]
      have hd := h.isCorootFamily_const_of_dualFace μ (hμ := hμ) hq D x
      apply hd.sum_inv_arthurTheta_smul_apply_zero (μ W) hW (y := innerSL ℝ x)
      intro u i
      rw [innerSL_apply_apply, Basis.coe_dualFaceNormalBasis, real_inner_comm]
      exact hx u i i.property

/-- **Levi coefficient sum.** In a coroot family for `(G,L)`, summing the full
chamber coefficients `d'_Q` over the parabolics with Levi `L` recovers the
regularized family `d_L` when the zero space has mass one. This holds on all
walls and in particular at zero. The coefficients are those of the unique
chamber expansions supplied by `LinearIndependent.exists_contDiff_isCorootExpansion`. -/
theorem regularizedSum_eq_sum_of_isCorootExpansion [Fintype P] [FiniteDimensional ℝ V]
    (x : E) :
    h.regularizedSum (μ V) (innerSL ℝ x) =
      ((μ ⊥).real Set.univ : ℂ) • ∑ p, q p univ x := by
  classical
  let L := fun u : Σ p, ι p ↦ innerSL ℝ (b u.1 u.2 : E)
  have hd : Dense {y | ∀ u, L u y ≠ 0} := by
    refine ContinuousLinearMap.dense_setOf_forall_apply_ne_zero fun u hu ↦ ?_
    have hz := DFunLike.congr_fun hu (b u.1 u.2 : E)
    exact (b u.1).ne_zero u.2 (Subtype.ext (inner_self_eq_zero.mp hz))
  refine congrFun (Continuous.ext_on hd
    ((h.contDiff_regularizedSum (μ V)).continuous.comp (innerSL ℝ).continuous)
    (continuous_const.smul (continuous_finsetSum _ fun p _ ↦ (hq p).continuous univ)) ?_) x
  intro y hy
  have hr (p) (i) : ⟪(b p i : E), y⟫ ≠ 0 := hy ⟨p, i⟩
  have hr' (p) (i) : innerSL ℝ y (b p i : E) ≠ 0 := by
    rw [innerSL_apply_apply, real_inner_comm]
    exact hr p i
  rw [Function.comp_apply, h.regularizedSum_eq _ _ hr']
  -- Use the ambient chamber basis to compute the full normalization on its span.
  let A := fun p (s : Finset (ι p)) ↦
    ((b p).linearIndependent_coe_basis.comp (Subtype.val : ↥s → ι p)
      Subtype.val_injective).arthurNormalization (μ _)
  have he (p) : ((b p).arthurTheta (μ V) (V.imaginaryRestriction (innerSL ℝ y)))⁻¹ •
      c p (innerSL ℝ y) =
      ∑ t, (theta (fun i ↦ innerSL ℝ (b p i : E)) tᶜ (A p tᶜ) y)⁻¹ • q p t y := by
    refine Eq.trans ?_ ((hq p).inv_theta_smul_eq_sum (a := fun t ↦ A p tᶜ) (x := y) (hr p))
    congr 2
    rw [theta_def, compl_empty, (b p).arthurNormalization_univ μ,
      Basis.arthurTheta_eq_prod_div_covolume]
    simp [finrank_eq_card_basis (b p), real_inner_comm y, prod_mul_distrib, div_mul_eq_mul_div]
  simp_rw [he]
  -- Group presentations by face on both sides, keeping only full chambers on the right.
  let face := fun u : Σ p, Finset (ι p) ↦ (b u.1).dualFace ↑(u.2ᶜ)
  have hm := fun u (hu : u ∈ univ) ↦ mem_image_of_mem face hu
  trans ∑ p, ∑ t : Finset (ι p), if t = univ then
    ((μ ⊥).real Set.univ : ℂ) • q p t y else 0
  · rw [← Fintype.sum_sigma', ← Fintype.sum_sigma',
      ← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun D _ ↦ ?_
    rw [sum_subtype _ (p := fun u ↦ face u = D) (by simp),
      sum_subtype _ (p := fun u ↦ face u = D) (by simp)]
    exact h.sum_fiber_eq μ (hμ := hμ) hq D (x := y) (fun u i _ ↦ hr u.val.1 i)
  · simp [smul_sum]

end Coefficients

open ZLattice

/-- **Levi descent from faces of larger chambers.** For each chamber in the
relative space choose an ambient chamber and a face, with free indices given
by `e p`. Suppose the simple coroots are the projected free coroots and the
members are the restrictions of the ambient members. The regularized sum is
then computed by the corresponding ambient face coefficients. Each is weighted
by the ratio of the ambient cleared multiplier to the projected coroot
normalization. With compatible volume conventions this ratio is one. -/
theorem regularizedSum_eq_sum_of_comp_faceProjection [Fintype P]
    [mV : MeasurableSpace V] [hV : BorelSpace V]
    (h : IsCorootFamily b τ c) (ν : Measure V) [ν.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts ν]
    {J : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
    {v : ∀ p, J p → E} (e : ∀ p, ι p ↪ J p)
    (hb : ∀ p i, (b p i : E) = faceProjection ℝ (v p) (univ.map (e p)) (v p (e p i)))
    {a : ∀ p, Finset (J p) → ℂˣ} {d : P → E → F} {q : ∀ p, Finset (J p) → E → F}
    (hc : ∀ p x, c p (innerSL ℝ x) = d p (faceProjection ℝ (v p) (univ.map (e p)) x))
    (hq : ∀ p, IsChamberExpansion (fun j ↦ innerSL ℝ (v p j)) (a p)
      (faceProjection ℝ (v p)) (d p) (q p)) (x : E) :
    h.regularizedSum ν (innerSL ℝ x) =
      ∑ p, (((a p ∅ : ℂ) / a p (univ.map (e p))) /
        (Complex.I ^ finrank ℝ V / (covolume (span ℤ (Set.range (b p))) ν : ℂ))) •
          q p (univ.map (e p)) x := by
  classical
  rcases isEmpty_or_nonempty P with hP | hn
  · rw [h.regularizedSum_eq ν _ (fun p ↦ isEmptyElim p)]
    simp
  obtain ⟨p₀⟩ := hn
  have := (b p₀).finiteDimensional_of_finite
  -- Extend the Borel structure to E for the auxiliary span measures.
  borelize E
  have hm : mV = @Subtype.instMeasurableSpace E (· ∈ V) (borel E) :=
    hV.measurable_eq.trans BorelSpace.measurable_eq.symm
  subst mV
  let μ := fun U : Submodule ℝ E ↦ if _ : FiniteDimensional ℝ U then
      (Measure.addHaar : Measure U) else 0
  have hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure := by
    intro U hU
    simp only [μ, dite_eq_left hU]
    infer_instance
  let A := fun p (s : Finset (ι p)) ↦
    ((b p).linearIndependent_coe_basis.comp (Subtype.val : ↥s → ι p)
      Subtype.val_injective).arthurNormalization (μ _)
  let r := fun p (s : Finset (ι p)) x ↦
    (((a p ∅ : ℂ) / a p (s.map (e p))) / ((A p ∅ᶜ : ℂ) / A p sᶜ)) • q p (s.map (e p)) x
  have hr (p) : (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
      (fun y ↦ c p (innerSL ℝ y)) (r p) := by
    rw [funext (hc p)]
    exact (hq p).comp_faceProjection (e p) (w := fun i ↦ (b p i : E)) (hb p) (fun s ↦ A p sᶜ)
  rw [h.regularizedSum_eq_addHaarScalarFactor_smul ν (μ V),
    h.regularizedSum_eq_sum_of_isCorootExpansion μ (hμ := hμ) hr, smul_sum, smul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  -- The two extreme normalizations account for the full lattice and the zero space.
  have hempty : (A p ∅ : ℂ)⁻¹ = ((μ ⊥).real Set.univ : ℂ) := by
    dsimp only [A]
    rw [LinearIndependent.coe_arthurNormalization_empty, inv_inv]
    exact congrArg (fun U ↦ ((μ U).real Set.univ : ℂ)) (by simp)
  have hvol : covolume (span ℤ (Set.range (b p))) ν = (ν.addHaarScalarFactor (μ V) : ℝ) *
      covolume (span ℤ (Set.range (b p))) (μ V) := by
    simp only [covolume_span_eq_addHaarScalarFactor, Measure.addHaarScalarFactor_eq_mul ν (μ V)
      (b p).addHaar, NNReal.coe_mul]
  dsimp only [r]
  rw [compl_empty, compl_univ, ← hempty, smul_smul, smul_smul, hvol, Complex.ofReal_mul]
  congr 1
  rw [(b p).arthurNormalization_univ μ]
  field_simp [Complex.I_ne_zero, covolume_ne_zero]

end TauCeti.ArthurFamily.IsCorootFamily
