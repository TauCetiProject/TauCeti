/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.FaceCoefficient
import TauCeti.Analysis.InnerProductSpace.Gallery

/-!
# Simultaneous expansion of an Arthur family by closed faces

For a fixed Levi, each chamber gives its own expansion (17.9). To split a product
as in (17.8), one needs a *single* function `d'_Q` for every parabolic `Q`, valid for
all chambers inside `Q`. We prove the geometric step towards this formula, obtaining
one coefficient for each distinct closed face of the dual chambers of the simple
coroot bases. Identifying those faces with parabolics is a separate step.

For a finite family of chambers with disjoint interiors, suppose each facet lies
in a facet of an opposite neighbour. For smooth members agreeing on adjacent walls,
`TauCeti.eqOn_of_dualFace_subset` extends agreement to the linear space of each face,
including the central directions. The comparison of coroot covolumes on a shared
face then identifies the coefficients as functions on the ambient parameter space.
The construction combines `LinearIndependent.exists_contDiff_isCorootExpansion`
with `Module.Basis.eq_of_dualFace_eq_of_isCorootExpansion`.

The closed-face map provides the labels for grouping a weighted sum by
`TauCeti.ArthurFamily.IsChamberExpansion.sum_inv_theta_smul_eq_sum_fiberwise`.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public section

open Finset MeasureTheory Module Submodule
open scoped RealInnerProductSpace ContDiff

attribute [local instance] Module.Finite.span_range

namespace TauCeti

variable {E F P : Type*} {ι : P → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Submodule ℝ E} (b : ∀ p, Basis (ι p) ℝ W) (cross : ∀ p, ι p → P) [Finite P]
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i ⊆ (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)
  (hdisj : ∀ p q (z : Dual ℝ W), (∀ i, 0 < z (b p i)) → (∀ i, 0 < z (b q i)) → p = q)
  {d : P → E → F} (hwall : ∀ p i x, ⟪(b p i : E), x⟫ = 0 → d (cross p i) x = d p x)

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]

include hadj hwall hdisj in
/-- **Simultaneous expansion (17.9).** For given Haar measures on the coroot
subspaces, a smooth wall-compatible family admits one smooth coefficient per
geometric face. These functions are unique even among continuous coefficients
satisfying the projection and cleared expansion identities in every chamber. -/
theorem exists_contDiff_isCorootExpansion_of_wall
    (μ : ∀ U : Submodule ℝ E, Measure U)
    [hμ : ∀ (U : Submodule ℝ E) [FiniteDimensional ℝ U], (μ U).IsAddHaarMeasure]
    (hd : ∀ p, ContDiff ℝ ∞ (d p)) :
    let face := fun u : Σ p, Finset (ι p) ↦ (b u.1).dualFace ↑(u.2ᶜ)
    let Q := Set.rangeFactorization face
    ∃ q : Set.range face → E → F, (∀ a, ContDiff ℝ ∞ (q a)) ∧
      (∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (d p) (fun t ↦ q (Q ⟨p, t⟩))) ∧
      ∀ r, (∀ p, (b p).linearIndependent_coe_basis.IsCorootExpansion (fun _ ↦ μ _)
        (d p) (fun t ↦ r (Q ⟨p, t⟩))) → r = q := by
  intro face Q
  choose f hf hex hu using fun p ↦
    (b p).linearIndependent_coe_basis.exists_contDiff_isCorootExpansion (fun _ ↦ μ _) (hd p)
  let g := fun u : Σ p, Finset (ι p) ↦ f u.1 u.2
  have hfac : Function.FactorsThrough g Q := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ he
    have h : (b p).dualFace ↑(tᶜ) = (b p').dualFace ↑(t'ᶜ) := congrArg Subtype.val he
    apply (b p).eq_of_dualFace_eq_of_isCorootExpansion μ (hμ := hμ) (b p') h _ (hex p) (hex p')
    have hsub := eqOn_of_dualFace_subset b cross hadj hwall
      (p := p) (q := p') (s := ↑(tᶜ)) (fun r ↦ hdisj r p') fun _ hz ↦
        ((b p').mem_dualFace_iff.mp (h.subset hz)).2
    simpa only [mem_coe, mem_compl] using hsub
  let q := Function.extend Q g 0
  have he (p) (t : Finset (ι p)) : q (Q ⟨p, t⟩) = f p t := hfac.extend_apply _ _
  have hQ : Function.Surjective Q := Set.rangeFactorization_surjective
  refine ⟨q, fun a ↦ ?_, fun p ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨⟨p, t⟩, rfl⟩ := hQ a
    rw [he]
    exact hf p t
  · simp_rw [he]
    exact hex p
  funext a
  obtain ⟨⟨p, t⟩, rfl⟩ := hQ a
  rw [he]
  exact congrFun (hu p _ (hr p)) t

end TauCeti
