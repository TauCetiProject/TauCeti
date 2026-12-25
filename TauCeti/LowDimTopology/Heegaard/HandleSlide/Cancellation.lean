/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator
public import TauCeti.LowDimTopology.Heegaard.InlPrecedes
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# Cancelling the new generators of a handle slide

A handle slide (`TauCeti.HeegaardRegionSystem.handleSlide`) of the `α`-curve `α₁` through `a` over
the `α`-curve `α₂` through `c` creates the generators using a copy of a point of `α₂` on the new
curve `α₁'`. They form two families, paired with each other and joined in pairs by rectangles made
of the strips along `α₂` (`TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator`). This file
cancels all these pairs at once in the hat complex of the new diagram, by block Gaussian elimination
(`LinearMap.blockEliminationContraction`). What is left is a complex on the old generators, with the
same homology.

**The pivot block is unitriangular.** Write `K` for the source family
(`TauCeti.HeegaardRegionSystem.handleSlideSourceGenerators`) and `L` for the target family
(`TauCeti.HeegaardRegionSystem.handleSlideTargetGenerators`). When the original diagram is weakly
admissible, the hat differential has coefficient one from each generator of `K` to its partner in
`L` (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatCoefficient_handleSlideSwapGenerator`). Order
`K` by declaring `g < g'` when some domain from `g` to `g'` avoiding the basepoints is nonnegative
and nonzero on the old regions (`TauCeti.HeegaardRegionSystem.InlPrecedes`). This is transitive,
since such domains add, and irreflexive, since a domain from `g` to itself avoiding the basepoints
is periodic and restricts to a periodic domain of the original diagram, which weak admissibility
forces to vanish when it is nonnegative. A domain counted by the hat differential from `g` to the
partner of `g' ≠ g`, minus the rectangle joining `g'` to its partner, is a domain from `g` to `g'`
with the same coefficients on the old regions. Those coefficients are nonnegative, and they are not
all zero: a domain which vanishes on the old regions vanishes on the bigon cut off by the slide
too, so it is supported on the strips, and the pairs of points of `α₂` used by its two generators,
through a copy or on `α₂` itself, agree; within `K` this determines which of the two is used
through its copy. So the coefficient vanishes unless
`g < g'`, and the pivot block of the hat differential from the chains on `K` to the coefficients on
`L` is bijective
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_handleSlide`).

**The cancellation.** Block Gaussian elimination then contracts the hat complex of the new diagram
onto a reduced differential on the free module on the old generators, whose coefficients are the
Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`)
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideContraction`), and its inclusion
identifies the homology of the reduced complex with the hat homology of the new diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideContractionHomologyEquiv`). For a slide
through a region containing a basepoint, the reduced differential is compared with the hat
differential of the original diagram in `TauCeti.LowDimTopology.Heegaard.HandleSlide.Invariance`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideContraction`: the contraction of the hat
  complex of the new diagram cancelling the pairs of new generators.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.handleSlideContractionHomologyEquiv`: the induced
  isomorphism of homologies.

## Main results

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.exists_isStrictOrder_handleSlideSourceGenerators`:
  the counted domains between the pairs of new generators are triangular for a strict order.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_handleSlide`: the
  pivot block of the hat differential at the pairs of new generators is bijective.

## Implementation notes

This follows the cancellation for finger moves in
`TauCeti.LowDimTopology.Heegaard.FingerMove.Cancellation`
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.fingerMoveTipContraction`), with the same order on
generators and the same block Gaussian elimination, and with the rectangles along `α₂` in place of
the tip of the finger.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3–7.5 and Proposition 7.6: cancelling a unitriangular block).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (handle slide invariance).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [DecidableEq Point] {a c : Point} {h : H.IsHandleSlideArc a c}

section Order

/-- A domain supported on the strips has opposite corners at a point of `α₂` and at its copy: both
are read off from the same two strips. -/
private theorem alphaArcBoundary_inl_add_inr {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : D ∘ Sum.inl = 0) (hc : D (Sum.inr ⟨c, rfl⟩) = 0) (x : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inl x.val) +
      (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr x) = 0 := by
  have hl (r : Region) : D (Sum.inl r) = 0 := congrFun hD r
  rw [alphaArcBoundary_alphaBoundary_handleSlide_inl_of_alpha_eq h D x.property,
    alphaArcBoundary_alphaBoundary_handleSlide_inr h D x,
    H.apply_handleSlideAlphaLeft_inr_eq_zero hD hc x, hl, hl, hl]
  ring

/-- The corners at the points of `α₂` and at their copies of a domain from `g` to `g'` which
vanishes on the old regions cancel: when `g` uses the copy of `p` and the point `q` of `α₂`, and
`g'` the copy of `p'` and the point `q'`, the pairs `{p, q}` and `{p', q'}` agree. -/
private theorem ite_add_ite_eq_of_isDomainBetween {g g' : (H.handleSlide h).Generator}
    {p q p' q' : {q // H.alpha q = H.alpha c}}
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p)
    (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val)
    (hp' : (g'.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p')
    (hq' : (g'.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q'.val)
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : (H.handleSlide h).IsDomainBetween g g' D) (h0 : D ∘ Sum.inl = 0)
    (x : {q // H.alpha q = H.alpha c}) :
    ((if p' = x then 1 else 0) + if q' = x then 1 else 0 : ℤ) =
      (if p = x then 1 else 0) + if q = x then 1 else 0 := by
  have hα := (isDomainBetween_iff.mp hD).1
  -- The corner at `alphaNext a` shows that the bigon has multiplicity zero.
  have hc : D (Sum.inr ⟨c, rfl⟩) = 0 := by
    have hl (r : Region) : D (Sum.inl r) = 0 := congrFun h0 r
    have := congrFun hα (Sum.inl (H.alphaNext a))
    rw [alphaArcBoundary_alphaBoundary_handleSlide_inl_alphaNext h, hl, hl, hl, Pi.sub_apply,
      HeegaardIntersectionSystem.generatorChain_apply,
      HeegaardIntersectionSystem.generatorChain_apply, handleSlide_alpha, Sum.elim_inl,
      alpha_alphaNext, HeegaardIntersectionSystem.point_apply,
      HeegaardIntersectionSystem.point_apply, hp, hp'] at this
    simpa using this
  have hchain {g : (H.handleSlide h).Generator} {q : {q // H.alpha q = H.alpha c}}
      (hq : (g.2 (H.alpha c) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inl q.val) :
      (H.handleSlide h).generatorChain g (Sum.inl x.val) = if q = x then 1 else 0 := by
    rw [HeegaardIntersectionSystem.generatorChain_apply, handleSlide_alpha, Sum.elim_inl,
      x.property, HeegaardIntersectionSystem.point_apply, hq]
    simp only [Sum.inl.injEq, Subtype.ext_iff]
  have hsum := alphaArcBoundary_inl_add_inr (h := h) h0 hc x
  rw [congrFun hα (Sum.inr x), congrFun hα (Sum.inl x.val), Pi.sub_apply, Pi.sub_apply, hchain hq,
    hchain hq'] at hsum
  simp only [HeegaardIntersectionSystem.generatorChain_apply, handleSlide_alpha, Sum.elim_inr,
    HeegaardIntersectionSystem.point_apply, hp, hp', Sum.inr.injEq] at hsum
  linarith

/-- A domain between two generators of the source family which vanishes on the old regions joins a
generator to itself. If the generators used the copies of different points `p` and `p'`, the point
of the first on `α₂` would be `p'` and that of the second `p`, against the order of these
points. -/
private theorem eq_of_isDomainBetween_of_comp_inl_eq_zero {g g' : (H.handleSlide h).Generator}
    (hg : g ∈ handleSlideSourceGenerators h) (hg' : g' ∈ handleSlideSourceGenerators h)
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : (H.handleSlide h).IsDomainBetween g g' D) (h0 : D ∘ Sum.inl = 0) : g = g' := by
  obtain ⟨p, q, hp, hq, hpq⟩ := mem_handleSlideSourceGenerators.mp hg
  obtain ⟨p', q', hp', hq', hpq'⟩ := mem_handleSlideSourceGenerators.mp hg'
  by_cases hpp : p = p'
  · subst hpp
    have hE := eq_handleSlideDomain_of_alphaArcBoundary h (E := D) fun x => by
      rw [(isDomainBetween_iff.mp hD).1]
      simp [hp, hp']
    rw [h0, map_zero] at hE
    subst hE
    exact isDomainBetween_zero_iff.mp hD
  · have hsum := ite_add_ite_eq_of_isDomainBetween hp hq hp' hq' hD h0
    have h₁ := hsum p
    have h₂ := hsum p'
    simp only [hpp, Ne.symm hpp, ↓reduceIte] at h₁ h₂
    have hq'p : q' = p := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h₁
      split_ifs at h₁ <;> omega
    have hqp' : q = p' := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h₂
      split_ifs at h₂ <;> omega
    subst hq'p hqp'
    exact absurd hpq' hpq.not_gt

end Order

section Cancellation

variable [DecidableEq Region] [Fintype Point] [Fintype Region]

/-- Exactly one domain is counted from a generator of the source family to its partner, when the
original diagram is weakly admissible. It is the rectangle of
`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatDomains_handleSlideSwapGenerator`. -/
theorem WeaklyAdmissible.exists_hatDomains_handleSlideSwapEquiv_eq_singleton
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (g : handleSlideSourceGenerators h) :
    ∃ D, (H.handleSlide h).hatDomains (Sum.elim χ 1) g (handleSlideSwapEquiv h g) = {D} := by
  obtain ⟨p, q, hp, hq, hpq⟩ := mem_handleSlideSourceGenerators.mp g.property
  rw [coe_handleSlideSwapEquiv_apply g hp hq]
  exact ⟨_, hW.hatDomains_handleSlideSwapGenerator hp hq χ hpq⟩

/-- The hat differential has coefficient one from a generator of the source family to its partner,
when the original diagram is weakly admissible. -/
private theorem WeaklyAdmissible.hatCoefficient_handleSlideSwapEquiv (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) (g : handleSlideSourceGenerators h) :
    (H.handleSlide h).hatCoefficient (Sum.elim χ 1) g (handleSlideSwapEquiv h g) = 1 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := mem_handleSlideSourceGenerators.mp g.property
  rw [coe_handleSlideSwapEquiv_apply g hp hq]
  exact hW.hatCoefficient_handleSlideSwapGenerator hp hq χ hpq

/-- A domain counted by the hat differential from a generator `g` of the source family to the
partner of another one `g'`, minus the rectangle joining `g'` to its partner, makes `g` precede
`g'`. -/
private theorem inlPrecedes_of_nonempty_hatDomains
    (χ' : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ)
    {g g' : handleSlideSourceGenerators h} (hgg' : g ≠ g')
    (hc : ((H.handleSlide h).hatDomains χ' g (handleSlideSwapEquiv h g')).Nonempty) :
    (H.handleSlide h).InlPrecedes g g' := by
  obtain ⟨D, hD⟩ := hc
  obtain ⟨p, q, hp, hq, hpq⟩ := mem_handleSlideSourceGenerators.mp g'.property
  rw [coe_handleSlideSwapEquiv_apply g' hp hq] at hD
  exact inlPrecedes_of_mem_hatDomains hD (isDomainBetween_handleSlideRectangle hp hq hpq)
    (funext (H.handleSlideRectangle_inl p q)) (fun z => by simp)
    (fun _ hE h0 => eq_of_isDomainBetween_of_comp_inl_eq_zero g.property g'.property hE h0)
    (Subtype.coe_injective.ne hgg')

variable (h) in
/-- **The counted domains between new generators are triangular.** When the original diagram is
weakly admissible, there is a strict order on the source family such that domains are counted from
one of its generators to the partner of another only if the first precedes the second. -/
theorem WeaklyAdmissible.exists_isStrictOrder_handleSlideSourceGenerators
    (hW : H.WeaklyAdmissible) :
    ∃ s : handleSlideSourceGenerators h → handleSlideSourceGenerators h → Prop,
      IsStrictOrder _ s ∧ ∀ (χ' : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ)
        (g g' : handleSlideSourceGenerators h), g ≠ g' →
          ((H.handleSlide h).hatDomains χ' g (handleSlideSwapEquiv h g')).Nonempty → s g g' :=
  have := hW.isStrictOrder_inlPrecedes
    fun _ hQ => ((mem_periodicDomains_handleSlide_iff h).mp hQ).2
  ⟨Subtype.val ⁻¹'o (H.handleSlide h).InlPrecedes, inferInstance,
    fun χ' _ _ => inlPrecedes_of_nonempty_hatDomains χ'⟩

variable (h) in
/-- **The pairs of new generators can be cancelled.** When the original diagram is weakly
admissible, the block of the hat differential of the diagram after a handle slide, from the chains
on the generators of the source family to the coefficients on those of the target family, is
bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_handleSlide (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) :
    Function.Bijective (((H.handleSlide h).hatDifferential
      (Sum.elim χ 1)).blockEliminationPivot (handleSlideSourceGenerators h)
        (handleSlideTargetGenerators h)) :=
  hW.bijective_blockEliminationPivot_of_inlPrecedes
    (fun _ hQ => ((mem_periodicDomains_handleSlide_iff h).mp hQ).2) (handleSlideSwapEquiv h)
    (hW.hatCoefficient_handleSlideSwapEquiv χ) fun _ _ hgg' hc =>
      inlPrecedes_of_nonempty_hatDomains _ hgg' (nonempty_hatDomains_of_hatCoefficient_ne_zero hc)

variable (hW : H.WeaklyAdmissible) (h) (χ : Region → ℤ)
  (hd : (H.handleSlide h).hatDifferential (Sum.elim χ 1) ∘ₗ
    (H.handleSlide h).hatDifferential (Sum.elim χ 1) = 0)

/-- **Cancelling the new generators of a handle slide.** When the original diagram is weakly
admissible and the hat differential of the new diagram squares to zero, block Gaussian
elimination of the pairs of new generators contracts the hat complex of the new diagram onto the
reduced differential on the free module on the generators using no copy, that is, on the
old generators (`TauCeti.HeegaardRegionSystem.handleSlideGeneratorComplEquiv`). Its coefficients
are the Schur complements of the pivot block (`LinearMap.blockElimination_single_apply`). This is
`LinearMap.blockEliminationContraction`. -/
noncomputable def WeaklyAdmissible.handleSlideContraction :
    LinearSpecialContraction ((H.handleSlide h).hatDifferential (Sum.elim χ 1))
      (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_handleSlide h χ)) :=
  LinearMap.blockEliminationContraction _ _ _ _ hd
    (disjoint_handleSlideSourceGenerators_handleSlideTargetGenerators h)

/-- The homotopy of the cancellation is `z ↦ Z⁻¹ (z|_L)`, for the pivot block `Z`. -/
@[simp]
theorem WeaklyAdmissible.handleSlideContraction_homotopy :
    (hW.handleSlideContraction h χ hd).homotopy =
      LinearMap.blockEliminationHomotopy
        (hW.bijective_blockEliminationPivot_handleSlide h χ) := by
  rw [handleSlideContraction, LinearMap.blockEliminationContraction_homotopy]

/-- The inclusion of the cancellation corrects a chain `w` on the old generators by a chain on the
generators of the source family, so that the coefficients of its boundary on those of the target
family vanish. -/
@[simp]
theorem WeaklyAdmissible.handleSlideContraction_incl_apply
    (w : ((handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ :
      Set (H.handleSlide h).Generator) →₀ ZMod 2) :
    (hW.handleSlideContraction h χ hd).incl w =
      w.mapDomain (↑) - ((LinearEquiv.ofBijective _
        (hW.bijective_blockEliminationPivot_handleSlide h χ)).symm
          (((H.handleSlide h).hatDifferential (Sum.elim χ 1)
            (w.mapDomain (↑))).subtypeDomain (· ∈ handleSlideTargetGenerators h))).mapDomain
              (↑) := by
  rw [handleSlideContraction, LinearMap.blockEliminationContraction_incl_apply]

/-- The projection of the cancellation removes from a chain `z` the boundary of the chain on the
generators of the source family that cancels its coefficients on those of the target family, and
restricts to the old generators. -/
@[simp]
theorem WeaklyAdmissible.handleSlideContraction_proj_apply
    (z : (H.handleSlide h).Generator →₀ ZMod 2) :
    (hW.handleSlideContraction h χ hd).proj z =
      z.subtypeDomain (· ∈ ((handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ :
        Set (H.handleSlide h).Generator)) -
        ((H.handleSlide h).hatDifferential (Sum.elim χ 1)
          (((LinearEquiv.ofBijective _ (hW.bijective_blockEliminationPivot_handleSlide h χ)).symm
            (z.subtypeDomain (· ∈ handleSlideTargetGenerators h))).mapDomain (↑))).subtypeDomain
              (· ∈ ((handleSlideSourceGenerators h ∪ handleSlideTargetGenerators h)ᶜ :
                Set (H.handleSlide h).Generator)) := by
  rw [handleSlideContraction, LinearMap.blockEliminationContraction_proj_apply]

/-- **The hat homology after cancelling the new generators.** When the original diagram is weakly
admissible and the hat differential of the diagram after a handle slide squares to zero, the
inclusion of the cancellation of the pairs of new generators identifies the homology of the reduced
differential on the old generators with the hat homology of the new diagram. This is
`TauCeti.LinearContraction.homologyEquiv`. -/
noncomputable def WeaklyAdmissible.handleSlideContractionHomologyEquiv :
    (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_handleSlide h χ)).homology
        ((hW.handleSlideContraction h χ hd).dN_comp_dN_eq_zero hd) ≃ₗ[ZMod 2]
      (H.handleSlide h).hatHomology (Sum.elim χ 1) hd :=
  (hW.handleSlideContraction h χ hd).toLinearContraction.homologyEquiv hd

/-- The isomorphism of homologies sends the class of a cycle `z` of the reduced differential to
the class of its inclusion. -/
@[simp]
theorem WeaklyAdmissible.handleSlideContractionHomologyEquiv_mk
    (z : LinearMap.ker
      (LinearMap.blockElimination (hW.bijective_blockEliminationPivot_handleSlide h χ))) :
    hW.handleSlideContractionHomologyEquiv h χ hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hW.handleSlideContraction h χ hd).incl z,
        LinearMap.map_mem_ker_of_comp_eq _
          (hW.handleSlideContraction h χ hd).dM_comp_incl.symm z.property⟩ := by
  rw [handleSlideContractionHomologyEquiv, LinearContraction.homologyEquiv_mk]

/-- The inverse isomorphism of homologies sends the class of a cycle `z` of the hat differential of
the new diagram to the class of its projection. -/
@[simp]
theorem WeaklyAdmissible.handleSlideContractionHomologyEquiv_symm_mk
    (z : LinearMap.ker ((H.handleSlide h).hatDifferential (Sum.elim χ 1))) :
    (hW.handleSlideContractionHomologyEquiv h χ hd).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(hW.handleSlideContraction h χ hd).proj z,
        LinearMap.map_mem_ker_of_comp_eq _
          (hW.handleSlideContraction h χ hd).proj_comp_dM z.property⟩ := by
  rw [handleSlideContractionHomologyEquiv, LinearContraction.homologyEquiv_symm_mk]

end Cancellation

end HeegaardRegionSystem

end TauCeti
