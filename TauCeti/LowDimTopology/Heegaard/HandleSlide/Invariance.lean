/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.HandleSlide.Cancellation

/-!
# Invariance of the hat homology under a handle slide through a basepoint region

Slide the `α`-curve `α₁` through `a` over the `α`-curve `α₂` through `c` along an arc through the
region `R = H.alphaLeft a` (`TauCeti.HeegaardRegionSystem.handleSlide`), and suppose that `R`
contains a basepoint, which stays in the part of `R` outside the bigon cut off by the slide. This
file shows that the inclusion of the old generators identifies the hat homology of a weakly
admissible diagram with that of the diagram after the slide.

**The old generators span a subcomplex.** Follow the boundary of a domain `D` of the new diagram
along the copies of the points of `α₂` on the new curve `α₁'`. The corners there add up to the
difference between the multiplicities of `D` on what is left of `R` and on the bigon cut off from it
(`TauCeti.HeegaardRegionSystem.sum_alphaArcBoundary_alphaBoundary_handleSlide_inr`). A domain from
an old generator to one using a copy has exactly one such corner, so its multiplicity on the bigon
is one less than that on `R`. If it avoids the basepoints, its multiplicity on `R` is zero and that
on the bigon is `-1`, so it is not counted
(`TauCeti.HeegaardRegionSystem.hatDomains_handleSlideGenerator_eq_empty`). Since the coefficients
between old generators are unchanged
(`TauCeti.HeegaardRegionSystem.hatCoefficient_handleSlide_of_mem_range_basepoint`), the inclusion of
the old generators commutes with the hat differentials
(`TauCeti.HeegaardRegionSystem.hatDifferential_comp_lmapDomain_handleSlideGenerator`).

**Invariance.** The generators using a copy cancel in pairs
(`TauCeti.LowDimTopology.Heegaard.HandleSlide.Cancellation`), and by the above this cancellation has
no correction term: the reduced differential is the hat differential of the original diagram
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.domLCongr_comp_hatDifferential_handleSlide`). So the
inclusion of the old generators induces an isomorphism of hat homologies
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyHandleSlideEquiv`), and the stable hat
invariant is unchanged (`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatStableClass_handleSlide`).
No niceness is assumed; the only hypothesis on the differentials is that the one of the new diagram
squares to zero, which implies the same for the original one
(`TauCeti.HeegaardRegionSystem.hatDifferential_comp_self_eq_zero_of_handleSlide`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyHandleSlideEquiv`: the isomorphism of
  hat homologies induced by the inclusion of the old generators.

## Main results

* `TauCeti.HeegaardRegionSystem.hatDomains_handleSlideGenerator_eq_empty`: no domain is counted from
  an old generator to one using a copy.
* `TauCeti.HeegaardRegionSystem.hatDifferential_comp_lmapDomain_handleSlideGenerator`: the inclusion
  of the old generators is a chain map.
* `TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatStableClass_handleSlide`: the stable hat
  invariant is unchanged.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §7.3 (handle slide invariance).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7 (invariance under nice moves).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}

variable [DecidableEq Point] {a c : Point} (h : H.IsHandleSlideArc a c)

/-- **The corners of a domain at the copies.** The corners along the `α`-curves of a domain `D` of
the new diagram, at the copies of the points of `α₂`, add up to the difference between its
multiplicities on what is left of the region `R = H.alphaLeft a` and on the bigon cut off from
it. -/
theorem sum_alphaArcBoundary_alphaBoundary_handleSlide_inr [Fintype Point]
    (D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) :
    ∑ q : {q // H.alpha q = H.alpha c},
        (H.handleSlide h).alphaArcBoundary ((H.handleSlide h).alphaBoundary D) (Sum.inr q) =
      D (Sum.inl (H.alphaLeft a)) - D (Sum.inr ⟨c, rfl⟩) := by
  simp only [alphaArcBoundary_alphaBoundary_handleSlide_inr h, Finset.sum_sub_distrib]
  rw [sum_handleSlideAlphaLeft_inr h, H.sum_alphaNext_symm fun q =>
    D (H.handleSlideRightRegion a c q)]
  ring

variable {h} {g : (H.handleSlide h).Generator} {p : {q // H.alpha q = H.alpha c}}

/-- A domain from an old generator to a generator using a copy has multiplicity on the bigon cut
off from the region `R = H.alphaLeft a` one less than on what is left of `R`. -/
theorem IsDomainBetween.handleSlide_inr_self_add_one {x : H.Generator}
    {D : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ}
    (hD : (H.handleSlide h).IsDomainBetween (handleSlideGenerator h x) g D)
    (hp : (g.2 (H.alpha a) : Point ⊕ {q // H.alpha q = H.alpha c}) = Sum.inr p) :
    D (Sum.inr ⟨c, rfl⟩) + 1 = D (Sum.inl (H.alphaLeft a)) := by
  have := H.pointFintype
  have hsum := sum_alphaArcBoundary_alphaBoundary_handleSlide_inr h D
  rw [(isDomainBetween_iff.mp hD).1] at hsum
  simp [hp] at hsum
  omega

variable [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- **No domain is counted from an old generator to a new one** when the region `R = H.alphaLeft a`
of the slide contains a basepoint: a domain avoiding the basepoints would have multiplicity `-1`
on the bigon cut off from `R`. -/
theorem hatDomains_handleSlideGenerator_eq_empty
    (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (χ' : Region ⊕ {q // H.alpha q = H.alpha c} → ℤ) (x : H.Generator)
    (hg : g ∉ Set.range (handleSlideGenerator h)) :
    (H.handleSlide h).hatDomains χ' (handleSlideGenerator h x) g = ∅ := by
  rw [← compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators, Set.notMem_compl_iff,
    mem_handleSlideSourceGenerators_union_handleSlideTargetGenerators_iff] at hg
  obtain ⟨p, hp⟩ := hg
  obtain ⟨z, hz⟩ := hR
  refine Set.eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨hD, hDz, hD0, -⟩ := mem_hatDomains_iff.mp hD
  have h₁ := hD.handleSlide_inr_self_add_one hp
  have h₂ := hDz z
  have h₃ := hD0 (Sum.inr ⟨c, rfl⟩)
  rw [handleSlide_basepoint, Function.comp_apply, hz] at h₂
  rw [Pi.zero_apply] at h₃
  linarith

variable (h) {χ : Region → ℤ}

/-- **The old generators span a subcomplex** isomorphic to the original hat complex when the region
`R = H.alphaLeft a` of the slide contains a basepoint: the inclusion of the old generators
intertwines the hat differentials. -/
theorem hatDifferential_comp_lmapDomain_handleSlideGenerator
    (hR : H.alphaLeft a ∈ Set.range H.basepoint) :
    (H.handleSlide h).hatDifferential (Sum.elim χ 1) ∘ₗ
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (handleSlideGenerator h) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (handleSlideGenerator h) ∘ₗ H.hatDifferential χ := by
  refine Finsupp.lhom_ext fun x r => Finsupp.ext fun g => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    hatDifferential_single_apply]
  by_cases hg : g ∈ Set.range (handleSlideGenerator h)
  · obtain ⟨y, rfl⟩ := hg
    rw [Finsupp.mapDomain_apply_of_injective (handleSlideGenerator_injective h),
      hatDifferential_single_apply, hatCoefficient_handleSlide_of_mem_range_basepoint h hR]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hg, hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (hatDomains_handleSlideGenerator_eq_empty hR _ x hg), mul_zero]

/-- The hat differential of the original diagram squares to zero when that of the diagram after a
handle slide through a region containing a basepoint does. -/
theorem hatDifferential_comp_self_eq_zero_of_handleSlide
    (hR : H.alphaLeft a ∈ Set.range H.basepoint)
    (hd : (H.handleSlide h).hatDifferential (Sum.elim χ 1) ∘ₗ
      (H.handleSlide h).hatDifferential (Sum.elim χ 1) = 0) :
    H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  have hc := hatDifferential_comp_lmapDomain_handleSlideGenerator h (χ := χ) hR
  refine LinearMap.ext fun z =>
    Finsupp.mapDomain_injective (handleSlideGenerator_injective h) ?_
  have h₁ (z) := LinearMap.congr_fun hc z
  have h₂ := LinearMap.congr_fun hd (z.mapDomain (handleSlideGenerator h))
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearMap.zero_apply] at h₁ h₂ ⊢
  rw [← h₁, ← h₁, h₂, Finsupp.mapDomain_zero]

/-- **The reduced differential is the original hat differential.** When the original diagram is
weakly admissible and the region `R = H.alphaLeft a` of the slide contains a basepoint, no
correction term appears in the cancellation of the new generators: under the identification of the
remaining generators with the old ones
(`TauCeti.HeegaardRegionSystem.handleSlideGeneratorComplEquiv`), the reduced differential is the
hat differential of the original diagram. -/
theorem WeaklyAdmissible.domLCongr_comp_hatDifferential_handleSlide (hW : H.WeaklyAdmissible)
    (hR : H.alphaLeft a ∈ Set.range H.basepoint) :
    (Finsupp.domLCongr (handleSlideGeneratorComplEquiv h)).toLinearMap ∘ₗ H.hatDifferential χ =
      LinearMap.blockElimination (hW.bijective_blockEliminationPivot_handleSlide h χ) ∘ₗ
        (Finsupp.domLCongr (R := ZMod 2) (handleSlideGeneratorComplEquiv h)).toLinearMap := by
  refine Finsupp.lhom_ext fun x r => Finsupp.ext fun g => ?_
  obtain ⟨y, rfl⟩ := (handleSlideGeneratorComplEquiv h).surjective g
  -- The boundary of an old generator has no coefficients on the new ones.
  have h0 : ((H.handleSlide h).hatDifferential (Sum.elim χ 1)
      (Finsupp.single (handleSlideGenerator h x) r)).subtypeDomain
        (· ∈ handleSlideTargetGenerators h) = 0 := by
    ext ⟨g, hg⟩
    have hg' : g ∉ Set.range (handleSlideGenerator h) := by
      rw [← compl_handleSlideSourceGenerators_union_handleSlideTargetGenerators,
        Set.notMem_compl_iff]
      exact Or.inr hg
    simp [hatCoefficient_eq_zero_of_hatDomains_eq_empty
      (hatDomains_handleSlideGenerator_eq_empty hR (Sum.elim χ 1) x hg')]
  simp [h0, hatCoefficient_handleSlide_of_mem_range_basepoint h hR]

variable (hW : H.WeaklyAdmissible) (hR : H.alphaLeft a ∈ Set.range H.basepoint)
  (hd : (H.handleSlide h).hatDifferential (Sum.elim χ 1) ∘ₗ
    (H.handleSlide h).hatDifferential (Sum.elim χ 1) = 0)

/-- **Invariance of the hat homology under a handle slide through a basepoint region.** When the
original diagram is weakly admissible, the region `R = H.alphaLeft a` of the slide contains a
basepoint and the hat differential of the new diagram squares to zero, the inclusion of the old
generators identifies the hat homology of the original diagram with that of the new one. -/
noncomputable def WeaklyAdmissible.hatHomologyHandleSlideEquiv :
    H.hatHomology χ (hatDifferential_comp_self_eq_zero_of_handleSlide h hR hd) ≃ₗ[ZMod 2]
      (H.handleSlide h).hatHomology (Sum.elim χ 1) hd :=
  ((Finsupp.domLCongr (handleSlideGeneratorComplEquiv h)).homologyEquiv _
      ((hW.handleSlideContraction h χ hd).dN_comp_dN_eq_zero hd)
      (hW.domLCongr_comp_hatDifferential_handleSlide h hR)).trans
    (hW.handleSlideContractionHomologyEquiv h χ hd)

/-- The isomorphism of hat homologies sends the class of a cycle `z` to the class of the same chain
of old generators in the new diagram. -/
@[simp]
theorem WeaklyAdmissible.hatHomologyHandleSlideEquiv_mk
    (z : LinearMap.ker (H.hatDifferential χ)) :
    hW.hatHomologyHandleSlideEquiv h hR hd (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) (handleSlideGenerator h) z,
        LinearMap.map_mem_ker_of_comp_eq _
          (hatDifferential_comp_lmapDomain_handleSlideGenerator h hR).symm z.property⟩ := by
  rw [hatHomologyHandleSlideEquiv, LinearEquiv.trans_apply, LinearEquiv.homologyEquiv_mk,
    handleSlideContractionHomologyEquiv_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  have hz : (Finsupp.domLCongr (R := ZMod 2) (handleSlideGeneratorComplEquiv h)
      (z : H.Generator →₀ ZMod 2)).mapDomain (↑) = z.val.mapDomain (handleSlideGenerator h) := by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · z.val)
      (funext (coe_handleSlideGeneratorComplEquiv_apply (h := h)))
  -- The inclusion needs no correction, since the chain of old generators is already a cycle.
  have hdz := LinearMap.congr_fun
    (hatDifferential_comp_lmapDomain_handleSlideGenerator h (χ := χ) hR) z
  simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp z.property, map_zero,
    Finsupp.lmapDomain_apply] at hdz
  refine (hW.handleSlideContraction_incl_apply h χ hd _).trans ?_
  dsimp only
  rw [hz, hdz]
  simp

/-- The inverse isomorphism of hat homologies sends the class of a cycle `z` of the new diagram to
the class of its projection by the cancellation of the new generators, read on the old
generators. -/
@[simp]
theorem WeaklyAdmissible.hatHomologyHandleSlideEquiv_symm_mk
    (z : LinearMap.ker ((H.handleSlide h).hatDifferential (Sum.elim χ 1))) :
    (hW.hatHomologyHandleSlideEquiv h hR hd).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(Finsupp.domLCongr (R := ZMod 2)
          (handleSlideGeneratorComplEquiv h)).symm ((hW.handleSlideContraction h χ hd).proj z),
        LinearMap.map_mem_ker_of_comp_eq _
          ((Finsupp.domLCongr (handleSlideGeneratorComplEquiv h)).symm_comp_eq_comp_symm_iff.2
            (hW.domLCongr_comp_hatDifferential_handleSlide h hR))
          (LinearMap.map_mem_ker_of_comp_eq _
            (hW.handleSlideContraction h χ hd).proj_comp_dM z.property)⟩ := by
  rw [hatHomologyHandleSlideEquiv, LinearEquiv.symm_trans_apply,
    handleSlideContractionHomologyEquiv_symm_mk, LinearEquiv.homologyEquiv_symm_mk]

include hW in
/-- **The stable hat invariant is unchanged by a handle slide through a basepoint region** of a
weakly admissible diagram. -/
theorem WeaklyAdmissible.hatStableClass_handleSlide [Fintype Basepoint] :
    (H.handleSlide h).hatStableClass (Sum.elim χ 1) hd =
      H.hatStableClass χ (hatDifferential_comp_self_eq_zero_of_handleSlide h hR hd) := by
  rw [hatStableClass_def, hatStableClass_def,
    (hW.hatHomologyHandleSlideEquiv h hR hd).stableClass_eq]

end HeegaardRegionSystem

end TauCeti
