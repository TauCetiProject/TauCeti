/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.BlockElimination
public import TauCeti.Algebra.Homology.Contraction.Linear.Homology.Equiv
public import TauCeti.LowDimTopology.Heegaard.HandleSlide.NewGenerator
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
and nonzero on the old regions. This is transitive, since such domains add, and irreflexive, since a
domain from `g` to itself avoiding the basepoints is periodic and restricts to a periodic domain of
the original diagram, which weak admissibility forces to vanish when it is nonnegative. A domain
counted by the hat differential from `g` to the partner of `g' ≠ g`, minus the rectangle joining
`g'` to its partner, is a domain from `g` to `g'` with the same coefficients on the old regions.
Those coefficients are nonnegative, and they are not all zero: a domain which vanishes on the old
regions vanishes on the bigon cut off by the slide too, so it is supported on the strips, and the
pairs of points of `α₂` used by its two generators, through a copy or on `α₂` itself, agree; within
`K` this determines which of the two is used through its copy. So the coefficient vanishes unless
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

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.bijective_blockEliminationPivot_handleSlide`: the
  pivot block of the hat differential at the pairs of new generators is bijective.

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

/-- `g` precedes `g'` when some domain from `g` to `g'` avoiding the basepoints is nonnegative and
nonzero on the old regions. -/
private def SlidePrecedes (g g' : (H.handleSlide h).Generator) : Prop :=
  ∃ D, (H.handleSlide h).IsDomainBetween g g' D ∧
    (∀ z, D ((H.handleSlide h).basepoint z) = 0) ∧ 0 ≤ D ∘ Sum.inl ∧ D ∘ Sum.inl ≠ 0

private theorem SlidePrecedes.trans {g g' g'' : (H.handleSlide h).Generator}
    (h₁ : SlidePrecedes g g') (h₂ : SlidePrecedes g' g'') : SlidePrecedes g g'' := by
  obtain ⟨D, hD, hz, h0, hne⟩ := h₁
  obtain ⟨E, hE, hz', h0', -⟩ := h₂
  refine ⟨D + E, hD.add hE, fun z => by rw [Pi.add_apply, hz z, hz' z, add_zero], ?_,
    fun h => hne ?_⟩
  · rw [Pi.add_comp]
    exact add_nonneg h0 h0'
  · rw [Pi.add_comp] at h
    exact ((add_eq_zero_iff_of_nonneg_left h0 h0').mp h).1

private theorem WeaklyAdmissible.not_slidePrecedes_self (hW : H.WeaklyAdmissible)
    (g : (H.handleSlide h).Generator) : ¬SlidePrecedes g g := by
  rintro ⟨D, hD, hz, h0, hne⟩
  exact hne (weaklyAdmissible_iff.mp hW _
    ((mem_periodicDomains_handleSlide_iff h).mp (isDomainBetween_self_iff.mp ⟨hD, hz⟩)).2 h0)

/-- A domain supported on the strips has opposite corners at a point of `α₂` and at its copy: both
are read off from the same two strips. -/
private theorem alphaArcBoundary_inl_add_inr {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : D ∘ Sum.inl = 0) (hc : D (Sum.inr ⟨c, rfl⟩) = 0) (x : {q // H.alpha q = H.alpha c}) :
    (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inl x.val) +
      (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr x) = 0 := by
  have hl (r : Region) : D (Sum.inl r) = 0 := congrFun hD r
  have hleft : D (H.handleSlideAlphaLeft c (Sum.inr x)) = 0 := by
    by_cases hx : x.val = H.alphaNext c
    · obtain ⟨x, hxC⟩ := x
      simp only at hx
      subst hx
      simpa using hc
    · simp [hx, hl]
  simp only [alphaArcBoundary_apply, alphaBoundary_apply, handleSlide_alphaNext,
    handleSlide_alphaLeft, handleSlide_alphaRight,
    h.handleSlideAlphaLeft_handleSlideAlphaNext_symm_inr,
    h.handleSlideAlphaRight_handleSlideAlphaNext_symm_inr, handleSlideAlphaRight_inr,
    H.handleSlideAlphaNext_symm_inl_of_ne (h.ne_alphaNext x.property), handleSlideAlphaLeft_inl,
    handleSlideAlphaRight_inl, hleft, hl]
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
    simpa [hl, h.alpha_ne, hp, hp'] using this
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
private theorem slidePrecedes_of_hatCoefficient_ne_zero
    (χ' : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ)
    {g g' : handleSlideSourceGenerators h} (hgg' : g ≠ g')
    (hc : (H.handleSlide h).hatCoefficient χ' g (handleSlideSwapEquiv h g') ≠ 0) :
    SlidePrecedes (g : (H.handleSlide h).Generator) g' := by
  obtain ⟨D, hD⟩ := nonempty_hatDomains_of_hatCoefficient_ne_zero hc
  obtain ⟨hD, hz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  obtain ⟨p, q, hp, hq, hpq⟩ := mem_handleSlideSourceGenerators.mp g'.property
  rw [coe_handleSlideSwapEquiv_apply g' hp hq] at hD
  have hE := hD.add (isDomainBetween_handleSlideRectangle hp hq hpq).neg
  have hinl : (D + -H.handleSlideRectangle p q) ∘ Sum.inl = D ∘ Sum.inl := by
    ext r
    simp
  exact ⟨_, hE, fun z => by simpa using hz z, by rw [hinl]; exact fun r => hD0 (Sum.inl r),
    fun h0 => hgg' (Subtype.ext
      (eq_of_isDomainBetween_of_comp_inl_eq_zero g.property g'.property hE h0))⟩

variable (h) in
/-- **The pairs of new generators can be cancelled.** When the original diagram is weakly
admissible, the block of the hat differential of the diagram after a handle slide, from the chains
on the generators of the source family to the coefficients on those of the target family, is
bijective. -/
theorem WeaklyAdmissible.bijective_blockEliminationPivot_handleSlide (hW : H.WeaklyAdmissible)
    (χ : Region → ℤ) :
    Function.Bijective (((H.handleSlide h).hatDifferential
      (Sum.elim χ 1)).blockEliminationPivot (handleSlideSourceGenerators h)
        (handleSlideTargetGenerators h)) := by
  let r (g g' : handleSlideSourceGenerators h) : Prop :=
    SlidePrecedes (g : (H.handleSlide h).Generator) g'
  have : IsTrans _ r := ⟨fun _ _ _ => SlidePrecedes.trans⟩
  have : Std.Irrefl r := ⟨fun g => hW.not_slidePrecedes_self (g : (H.handleSlide h).Generator)⟩
  refine LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt (r := r)
    (handleSlideSwapEquiv h) (fun g => ?_) (fun g g' hgg' h => ?_)
  · rw [hatDifferential_single_apply, one_mul, hW.hatCoefficient_handleSlideSwapEquiv χ g]
    exact isUnit_one
  · rw [hatDifferential_single_apply, one_mul] at h
    exact slidePrecedes_of_hatCoefficient_ne_zero _ hgg' h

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
