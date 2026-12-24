/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Handlebody.Meridian
public import TauCeti.LowDimTopology.Heegaard.SecondHomology
import TauCeti.LinearAlgebra.Prod.Ker

/-!
# The attaching curves of a Heegaard splitting and the homology of the manifold

Let `M` be a `3`-manifold without boundary with a Heegaard splitting of genus `g` into two
handlebodies `H₁` and `H₂` meeting in the Heegaard surface `Σ = H₁ ∩ H₂`. Choose homeomorphisms `φ`
and `ψ` of `H₁` and `H₂` onto the standard handlebody `TauCeti.handlebody g`. The preimages under
`φ` of the `g` meridians of the standard handlebody (`TauCeti.handlebodyMeridian`), the boundaries
of its meridian discs, are curves `α₁, …, α_g` on `Σ`
(`TauCeti.HeegaardSplitting.leftAttachingCurve`); the preimages under `ψ` are curves `β₁, …, β_g`
(`TauCeti.HeegaardSplitting.rightAttachingCurve`). The curves of each family are simple, closed and
pairwise disjoint, and bound discs in their handlebody: they are the attaching curves of a Heegaard
diagram `(Σ, α, β)` of `M`. No condition is put on the intersections of the `α` curves with the
`β` curves.

This file reads the first and second homology of `M` off the classes `[α_i]` and `[β_j]` in
`H₁(Σ; ℤ)`. By invariance of domain, `φ` identifies `Σ` with the boundary surface of the standard
handlebody (`TauCeti.HeegaardSplitting.coe_mem_right_iff`), so the kernel `K₁` of
`H₁(Σ; ℤ) → H₁(H₁; ℤ)` is spanned by the `[α_i]`
(`TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left_eq_span`), which are
linearly independent, and likewise the kernel `K₂` for `H₂` is freely spanned by the `[β_j]`. Hence

  `H₁(M; ℤ) ≅ H₁(Σ; ℤ) ⧸ ⟨[α_i], [β_j]⟩`

(`TauCeti.HeegaardSplitting.attachingQuotientEquiv`), and `H₂(M; ℤ) ≅ ⟨[α_i]⟩ ⊓ ⟨[β_j]⟩`. Since both
families are linearly independent, the latter is the group of integer relations
`∑ aᵢ [α_i] + ∑ bⱼ [β_j] = 0` between the attaching curves
(`TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_ker_attachingClass`). These are the
relations satisfied by the boundaries of the periodic domains of Ozsváth and Szabó, the integral
two-chains of `Σ` whose boundary is a combination of whole attaching curves; periodic domains
themselves are not treated here.

For a genus-one splitting given by homeomorphisms onto the solid torus `D² × S¹`, the corresponding
statements are in `TauCeti.LowDimTopology.Heegaard.FirstHomology` and
`TauCeti.LowDimTopology.Heegaard.SecondHomology`.

## Main definitions

* `TauCeti.HeegaardSplitting.leftAttachingCurve`, `TauCeti.HeegaardSplitting.rightAttachingCurve`:
  the curves `α_i` and `β_j` on the Heegaard surface.
* `TauCeti.HeegaardSplitting.leftAttachingClass`, `TauCeti.HeegaardSplitting.rightAttachingClass`:
  their classes `[α_i]` and `[β_j]` in the first homology of the Heegaard surface.
* `TauCeti.HeegaardSplitting.attachingQuotientEquiv`: the isomorphism
  `H₁(Σ; ℤ) ⧸ ⟨[α_i], [β_j]⟩ ≃ H₁(M; ℤ)`.

## Main results

* `TauCeti.HeegaardSplitting.linearIndependent_leftAttachingClass`,
  `TauCeti.HeegaardSplitting.linearIndependent_rightAttachingClass`: the classes of either family
  are linearly independent.
* `TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left_eq_span`,
  `TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right_eq_span`: they span the
  kernels of the maps to the first homology of the handlebodies.
* `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_inf_span_attachingClass`:
  `H₂(M; ℤ) ≃ ⟨[α_i]⟩ ⊓ ⟨[β_j]⟩`.
* `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_ker_attachingClass`: `H₂(M; ℤ)` is
  the group of relations between the classes of the attaching curves.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (Heegaard diagrams and attaching
  circles) and §2.4, Proposition 2.15 (periodic domains and `H₂(Y; ℤ)`).
* J. Hempel, *3-Manifolds*, Annals of Mathematics Studies 86, Princeton University Press (1976),
  Chapter 2 (Heegaard splittings and meridian discs).
-/

public section

noncomputable section

open Module Set ContinuousMap
open scoped Real

namespace TauCeti

namespace HeegaardSplitting

/-! ### The attaching curves -/

section Curves

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (s : HeegaardSplitting M) (hE : finrank ℝ E = 3)
  (φ : s.left ≃ₜ handlebody s.genus) (ψ : s.right ≃ₜ handlebody s.genus)

include hE in
private theorem coe_mem_inter_iff_left (p : s.left) :
    (p : M) ∈ s.left ∩ s.right ↔ (φ p : ℂ × ℝ) ∈ frontier (handlebody s.genus) :=
  (and_iff_right p.property).trans (s.coe_mem_right_iff hE φ p)

include hE in
private theorem coe_mem_inter_iff_right (p : s.right) :
    (p : M) ∈ s.left ∩ s.right ↔ (ψ p : ℂ × ℝ) ∈ frontier (handlebody s.genus) :=
  (and_iff_left p.property).trans (s.coe_mem_left_iff hE ψ p)

/-- **The `α` curves of a Heegaard splitting.** For a homeomorphism `φ` of the first handlebody onto
the standard handlebody, the `k`-th attaching curve `θ ↦ φ⁻¹ (m k θ)` on the Heegaard surface
`H₁ ∩ H₂`, where `m k` is the meridian `TauCeti.handlebodyMeridian` of the `k`-th hole. It bounds
the preimage under `φ` of the `k`-th meridian disc. -/
def leftAttachingCurve (k : Fin s.genus) : C(AddCircle (2 * π), ↥(s.left ∩ s.right)) :=
  (handlebodyFrontierHomeomorph inter_subset_left φ
    (s.coe_mem_inter_iff_left hE φ)).toContinuousMap.comp (handlebodyMeridian s.genus k)

/-- **The `β` curves of a Heegaard splitting.** For a homeomorphism `ψ` of the second handlebody
onto the standard handlebody, the `k`-th attaching curve `θ ↦ ψ⁻¹ (m k θ)` on the Heegaard surface
`H₁ ∩ H₂`, where `m k` is the meridian `TauCeti.handlebodyMeridian` of the `k`-th hole. It bounds
the preimage under `ψ` of the `k`-th meridian disc. -/
def rightAttachingCurve (k : Fin s.genus) : C(AddCircle (2 * π), ↥(s.left ∩ s.right)) :=
  (handlebodyFrontierHomeomorph inter_subset_right ψ
    (s.coe_mem_inter_iff_right hE ψ)).toContinuousMap.comp (handlebodyMeridian s.genus k)

@[simp]
theorem coe_leftAttachingCurve_apply (k : Fin s.genus) (θ : AddCircle (2 * π)) :
    (s.leftAttachingCurve hE φ k θ : M) = φ.symm (handlebodyMeridian s.genus k θ) :=
  (rfl)

@[simp]
theorem coe_rightAttachingCurve_apply (k : Fin s.genus) (θ : AddCircle (2 * π)) :
    (s.rightAttachingCurve hE ψ k θ : M) = ψ.symm (handlebodyMeridian s.genus k θ) :=
  (rfl)

/-- The `α` curves are simple closed curves. -/
theorem leftAttachingCurve_injective (k : Fin s.genus) :
    Function.Injective (s.leftAttachingCurve hE φ k) :=
  (Homeomorph.injective _).comp (handlebodyMeridian_injective k)

/-- The `β` curves are simple closed curves. -/
theorem rightAttachingCurve_injective (k : Fin s.genus) :
    Function.Injective (s.rightAttachingCurve hE ψ k) :=
  (Homeomorph.injective _).comp (handlebodyMeridian_injective k)

/-- Distinct `α` curves are disjoint. -/
theorem pairwise_disjoint_range_leftAttachingCurve :
    Pairwise fun j k ↦ Disjoint (range (s.leftAttachingCurve hE φ j))
      (range (s.leftAttachingCurve hE φ k)) := fun j k hjk ↦ by
  simp only [leftAttachingCurve, ContinuousMap.coe_comp, range_comp]
  exact (disjoint_image_iff (Homeomorph.injective _)).2
    (pairwise_disjoint_range_handlebodyMeridian hjk)

/-- Distinct `β` curves are disjoint. -/
theorem pairwise_disjoint_range_rightAttachingCurve :
    Pairwise fun j k ↦ Disjoint (range (s.rightAttachingCurve hE ψ j))
      (range (s.rightAttachingCurve hE ψ k)) := fun j k hjk ↦ by
  simp only [rightAttachingCurve, ContinuousMap.coe_comp, range_comp]
  exact (disjoint_image_iff (Homeomorph.injective _)).2
    (pairwise_disjoint_range_handlebodyMeridian hjk)

end Curves

/-! ### The classes of the attaching curves -/

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (s : HeegaardSplitting M) (hE : finrank ℝ E = 3)
  (φ : s.left ≃ₜ handlebody s.genus) (ψ : s.right ≃ₜ handlebody s.genus)

/-- The class `[α_k]` in `H₁(H₁ ∩ H₂; ℤ)` of the `k`-th `α` curve
`TauCeti.HeegaardSplitting.leftAttachingCurve` of a Heegaard splitting. -/
def leftAttachingClass (k : Fin s.genus) :
    ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1 :=
  singularHomologyMap ℤ 1 (s.leftAttachingCurve hE φ k) (AddCircle.fundamentalClass (2 * π))

/-- The class `[β_k]` in `H₁(H₁ ∩ H₂; ℤ)` of the `k`-th `β` curve
`TauCeti.HeegaardSplitting.rightAttachingCurve` of a Heegaard splitting. -/
def rightAttachingClass (k : Fin s.genus) :
    ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1 :=
  singularHomologyMap ℤ 1 (s.rightAttachingCurve hE ψ k) (AddCircle.fundamentalClass (2 * π))

theorem leftAttachingClass_def (k : Fin s.genus) :
    s.leftAttachingClass hE φ k =
      singularHomologyMap ℤ 1 (s.leftAttachingCurve hE φ k)
        (AddCircle.fundamentalClass (2 * π)) :=
  (rfl)

theorem rightAttachingClass_def (k : Fin s.genus) :
    s.rightAttachingClass hE ψ k =
      singularHomologyMap ℤ 1 (s.rightAttachingCurve hE ψ k)
        (AddCircle.fundamentalClass (2 * π)) :=
  (rfl)

/-- **The classes of the `α` curves are linearly independent** in the first homology of the
Heegaard surface. -/
theorem linearIndependent_leftAttachingClass : LinearIndependent ℤ (s.leftAttachingClass hE φ) :=
  linearIndependent_homeomorph_comp_handlebodyMeridian _

/-- **The classes of the `β` curves are linearly independent** in the first homology of the
Heegaard surface. -/
theorem linearIndependent_rightAttachingClass : LinearIndependent ℤ (s.rightAttachingClass hE ψ) :=
  linearIndependent_homeomorph_comp_handlebodyMeridian _

/-- **The `α` curves span the kernel of the first handlebody.** For a homeomorphism `φ` of the first
handlebody of a Heegaard splitting of a `3`-manifold onto the standard handlebody, the kernel of the
map `H₁(H₁ ∩ H₂; ℤ) → H₁(H₁; ℤ)` is spanned by the classes `[α_k]` of the attaching curves of
`φ`. -/
theorem ker_singularHomologyMap_inclusion_inter_left_eq_span :
    LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_left (s := s.left)))) =
      Submodule.span ℤ (range (s.leftAttachingClass hE φ)) :=
  ker_singularHomologyMap_inclusion_handlebody _ φ _

/-- **The `β` curves span the kernel of the second handlebody.** For a homeomorphism `ψ` of the
second handlebody of a Heegaard splitting of a `3`-manifold onto the standard handlebody, the kernel
of the map `H₁(H₁ ∩ H₂; ℤ) → H₁(H₂; ℤ)` is spanned by the classes `[β_k]` of the attaching curves of
`ψ`. -/
theorem ker_singularHomologyMap_inclusion_inter_right_eq_span :
    LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_right (s := s.left)))) =
      Submodule.span ℤ (range (s.rightAttachingClass hE ψ)) :=
  ker_singularHomologyMap_inclusion_handlebody _ ψ _

/-- The attaching curves of the first handlebody vanish in its first homology. -/
@[simp]
theorem singularHomologyMap_inclusion_leftAttachingClass_eq_zero (k : Fin s.genus) :
    singularHomologyMap ℤ 1 (inclusion (inter_subset_left (s := s.left)))
      (s.leftAttachingClass hE φ k) = 0 := by
  rw [← LinearMap.mem_ker, s.ker_singularHomologyMap_inclusion_inter_left_eq_span hE φ]
  exact Submodule.subset_span (mem_range_self k)

/-- The attaching curves of the second handlebody vanish in its first homology. -/
@[simp]
theorem singularHomologyMap_inclusion_rightAttachingClass_eq_zero (k : Fin s.genus) :
    singularHomologyMap ℤ 1 (inclusion (inter_subset_right (s := s.left)))
      (s.rightAttachingClass hE ψ k) = 0 := by
  rw [← LinearMap.mem_ker, s.ker_singularHomologyMap_inclusion_inter_right_eq_span hE ψ]
  exact Submodule.subset_span (mem_range_self k)

/-! ### The first homology -/

/-- **The first homology of a manifold presented by a Heegaard diagram.** For a Heegaard splitting
of a `3`-manifold `M` of any genus, with homeomorphisms `φ` and `ψ` of the two handlebodies onto the
standard handlebody, the inclusion of the Heegaard surface `Σ = H₁ ∩ H₂` induces an isomorphism
`H₁(Σ; ℤ) ⧸ ⟨[α_i], [β_j]⟩ ≃ H₁(M; ℤ)`, where `[α_i]` and `[β_j]` are the classes of the attaching
curves of `φ` and `ψ`. -/
def attachingQuotientEquiv :
    -- The quotient carries the module structure of a quotient module, as for
    -- `TauCeti.HeegaardSplitting.firstHomologyEquiv`, rather than its structure as an additive
    -- group, which instance search would otherwise find first over `ℤ`.
    letI := Submodule.Quotient.module (Submodule.span ℤ
      (range (s.leftAttachingClass hE φ) ∪ range (s.rightAttachingClass hE ψ)))
    (((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1 ⧸
      Submodule.span ℤ
        (range (s.leftAttachingClass hE φ) ∪ range (s.rightAttachingClass hE ψ))) ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of M)).homology 1 :=
  (Submodule.quotEquivOfEq (Submodule.span ℤ (_ ∪ _)) _ (by
    rw [s.ker_singularHomologyMap_inclusion_inter_left_eq_span hE φ,
      s.ker_singularHomologyMap_inclusion_inter_right_eq_span hE ψ, Submodule.span_union])).trans
    (s.firstHomologyEquiv ℤ hE (RingEquiv.refl ℤ))

/-- The isomorphism `H₁(Σ) ⧸ ⟨[α_i], [β_j]⟩ ≃ H₁(M)` sends the class of a first homology class of
the Heegaard surface to its image in the manifold. -/
@[simp]
theorem attachingQuotientEquiv_mk
    (c : ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1) :
    s.attachingQuotientEquiv hE φ ψ (Submodule.Quotient.mk c) =
      singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right)) c := by
  simp [attachingQuotientEquiv]

/-- The inverse of the isomorphism `H₁(Σ) ⧸ ⟨[α_i], [β_j]⟩ ≃ H₁(M)` sends the image of a first
homology class of the Heegaard surface to its class in the quotient. -/
@[simp]
theorem attachingQuotientEquiv_symm_singularHomologyMap
    (c : ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1) :
    (s.attachingQuotientEquiv hE φ ψ).symm
        (singularHomologyMap ℤ 1 (subtypeVal (s.left ∩ s.right)) c) =
      Submodule.Quotient.mk c := by
  rw [LinearEquiv.symm_apply_eq, attachingQuotientEquiv_mk]

/-! ### The second homology -/

/-- **The second homology of a manifold presented by a Heegaard diagram.** For a Heegaard splitting
of a `3`-manifold `M` of any genus, the second integral homology of `M` is isomorphic to the
intersection `⟨[α_i]⟩ ⊓ ⟨[β_j]⟩` of the subgroups of `H₁(H₁ ∩ H₂; ℤ)` spanned by the classes of the
two families of attaching curves. -/
theorem nonempty_homology_two_linearEquiv_inf_span_attachingClass :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ]
      ↥(Submodule.span ℤ (range (s.leftAttachingClass hE φ)) ⊓
        Submodule.span ℤ (range (s.rightAttachingClass hE ψ)))) := by
  rw [← s.ker_singularHomologyMap_inclusion_inter_left_eq_span hE φ,
    ← s.ker_singularHomologyMap_inclusion_inter_right_eq_span hE ψ]
  exact s.nonempty_homology_two_linearEquiv_ker_inf_ker hE

/-- **The second homology is the group of relations between the attaching curves.** For a Heegaard
splitting of a `3`-manifold `M` of any genus, the second integral homology of `M` is isomorphic to
the group of pairs `(a, b)` of integer vectors with `∑ aᵢ [α_i] + ∑ bⱼ [β_j] = 0` in the first
homology of the Heegaard surface. -/
theorem nonempty_homology_two_linearEquiv_ker_attachingClass :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ]
      LinearMap.ker ((Fintype.linearCombination ℤ (s.leftAttachingClass hE φ)).coprod
        (Fintype.linearCombination ℤ (s.rightAttachingClass hE ψ)))) := by
  have hα := linearIndependent_iff_injective_fintypeLinearCombination.1
    (s.linearIndependent_leftAttachingClass hE φ)
  have hβ := linearIndependent_iff_injective_fintypeLinearCombination.1
    (s.linearIndependent_rightAttachingClass hE ψ)
  obtain ⟨e⟩ := s.nonempty_homology_two_linearEquiv_inf_span_attachingClass hE φ ψ
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination] at e
  have e' := e.toAddEquiv
  set f := Fintype.linearCombination ℤ (s.leftAttachingClass hE φ)
  set h := Fintype.linearCombination ℤ (s.rightAttachingClass hE ψ)
  -- Over `ℤ`, instance search gives the two submodules their module structures as additive groups,
  -- not the submodule structures of `LinearMap.kerCoprodEquivOfInjective`, so compose with the
  -- submodule structures and pass through `≃+`.
  let := (LinearMap.range f ⊓ LinearMap.range h).module
  let := (LinearMap.ker (f.coprod h)).module
  exact ⟨(e'.trans (LinearMap.kerCoprodEquivOfInjective hα hβ).symm.toAddEquiv).toIntLinearEquiv⟩

end HeegaardSplitting

end TauCeti
