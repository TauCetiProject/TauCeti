/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Formal
public import TauCeti.Algebra.Homology.DG.Algebra.Subalgebra
public import TauCeti.Algebra.Homology.SquareZero.DDcLemma

/-!
# Formality from the `ddᶜ`-lemma

Let `(A, d)` be a differential graded algebra with a second differential `dᶜ`, of degree `+1` and
satisfying the Leibniz rule, which anticommutes with `d`, and suppose the pair satisfies the
`ddᶜ`-lemma `LinearMap.HasDDcLemma`: every element closed for both differentials and exact for
either one is `ddᶜ`-exact. Then the `dᶜ`-cycles `ker dᶜ` form a sub-DG algebra of `(A, d)`, and
in the diagram

  `(A, d) ← (ker dᶜ, d) → (H_{dᶜ}(A), 0)`

of Deligne, Griffiths, Morgan and Sullivan both maps are quasi-isomorphisms: the inclusion, and
the projection of a `dᶜ`-cycle to its `dᶜ`-cohomology class. So when `A` is graded-commutative it
is formal, in the strict commutative span sense of `TauCeti.IsDGAlgebra.IsStrictCommFormal`.

The motivating example is the real de Rham algebra of a compact Kähler manifold with
`dᶜ = J⁻¹ d J`, where the `ddᶜ`-lemma follows from Hodge theory and the conclusion is the
formality of compact Kähler manifolds.

Nothing here needs a field or characteristic zero: the two quasi-isomorphisms are proved with
the linear consequences of the `ddᶜ`-lemma in `TauCeti.Algebra.Homology.SquareZero.DDcLemma`.

## Main results

* `TauCeti.IsDGAlgebra.map_mem_cycles_of_add_eq_zero`: `d` preserves the `dᶜ`-cycles.
* `TauCeti.IsDGAlgebra.bijective_cohomologyMap_subalgebraVal_of_hasDDcLemma`: the inclusion
  `(ker dᶜ, d) → (A, d)` is a quasi-isomorphism.
* `TauCeti.DGAlgHom.cohomologyMkOfHasDDcLemma`: the projection `(ker dᶜ, d) → (H_{dᶜ}(A), 0)`,
  a morphism of DG algebras, and
  `TauCeti.DGAlgHom.bijective_cohomologyMap_cohomologyMkOfHasDDcLemma`: it is a
  quasi-isomorphism.
* `TauCeti.IsDGAlgebra.isStrictCommFormal_of_hasDDcLemma`: a graded-commutative DG algebra
  satisfying the `ddᶜ`-lemma is formal.

## References

* P. Deligne, P. Griffiths, J. Morgan and D. Sullivan, *Real homotopy theory of Kähler
  manifolds*, Invent. Math. 29 (1975), §6, proof of the Main Theorem (the `dᶜ`-lemma).
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d dc : A →ₗ[R] A}

namespace IsDGAlgebra

/-- A map anticommuting with the differential `dᶜ` preserves the `dᶜ`-cycles. -/
theorem map_mem_cycles_of_add_eq_zero (hdc : IsDGAlgebra 𝒜 dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) (a : A) (ha : a ∈ hdc.cycles) :
    d a ∈ hdc.cycles := by
  rw [mem_cycles] at ha ⊢
  simpa only [ha, map_zero, zero_add] using hanti a

/-- **The inclusion `(ker dᶜ, d) → (A, d)` is a quasi-isomorphism** under the `ddᶜ`-lemma. Every
`d`-cycle is cohomologous to one killed by `dᶜ`, and a `d`-cycle killed by `dᶜ` which is
`d`-exact has a primitive killed by `dᶜ`. -/
theorem bijective_cohomologyMap_subalgebraVal_of_hasDDcLemma (hA : IsDGAlgebra 𝒜 d)
    (hdc : IsDGAlgebra 𝒜 dc) (hanti : ∀ a, d (dc a) + dc (d a) = 0) (h : d.HasDDcLemma dc) :
    Function.Bijective
      (DGAlgHom.subalgebraVal hA (hdc.map_mem_cycles_of_add_eq_zero hanti)).cohomologyMap := by
  obtain ⟨hd, hdc'⟩ := LinearMap.HasDDcLemma.iff_submodule_le.1 h
  refine DGAlgHom.bijective_cohomologyMap_iff_forall_cycles _ |>.2
    ⟨fun z hz ↦ ?_, fun t ht hex ↦ ?_⟩
  · obtain ⟨w, hw, hcw, hwz⟩ := exists_common_cycle_sub_mem_range_of_range_le hdc' hA.sq_zero
      hdc.sq_zero hanti (hA.mem_cycles.1 hz)
    refine ⟨⟨w, hdc.mem_cycles.2 hcw⟩, (mem_cycles _).2 (Subtype.ext ?_), ?_⟩
    · rw [Subalgebra.coe_linearMapRestrict_apply, ZeroMemClass.coe_zero, hw]
    · rwa [DGAlgHom.coe_subalgebraVal]
  · have hdt : d t = 0 := by
      rw [← Subalgebra.coe_linearMapRestrict_apply _ _ (hdc.map_mem_cycles_of_add_eq_zero hanti),
        (mem_cycles _).1 ht, ZeroMemClass.coe_zero]
    rw [DGAlgHom.coe_subalgebraVal] at hex
    obtain ⟨a, hca, hda⟩ := exists_dc_closed_primitive_of_range_le hd hdc.sq_zero hdt
      (hdc.mem_cycles.1 t.property) hex
    exact ⟨⟨a, hdc.mem_cycles.2 hca⟩, Subtype.ext (by
      rw [Subalgebra.coe_linearMapRestrict_apply, hda])⟩

end IsDGAlgebra

namespace DGAlgHom

/-- The projection `(ker dᶜ, d) → (H_{dᶜ}(A), 0)` of a `dᶜ`-cycle to its `dᶜ`-cohomology class,
as a morphism of differential graded algebras when the `ddᶜ`-lemma holds: the `d`-differential of
a `dᶜ`-cycle is `dᶜ`-exact. -/
noncomputable def cohomologyMkOfHasDDcLemma (hA : IsDGAlgebra 𝒜 d) (hdc : IsDGAlgebra 𝒜 dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) (h : d.HasDDcLemma dc) :
    DGAlgHom (hA.restrict (hdc.map_mem_cycles_of_add_eq_zero hanti))
      (isDGAlgebra_zero hdc.cohomologyGrading) where
  toAlgHom := Ideal.Quotient.mkₐ R hdc.boundaries.asIdeal
  map_mem {p t} ht := hdc.mem_cohomologyGrading.2
    ⟨t, (Subalgebra.mem_grading_iff _ _).1 ht, by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.Quotient.mkₐ_eq_mk]⟩
  map_d' t := by
    -- `d t` is closed for both differentials and `d`-exact, so it is `ddᶜ`-exact, hence
    -- `dᶜ`-exact by anticommutation.
    obtain ⟨e, he⟩ := LinearMap.HasDDcLemma.iff_forall_exists.1 h (d t) (hA.sq_zero t)
      (hdc.mem_cycles.1 (hdc.map_mem_cycles_of_add_eq_zero hanti t t.property)) (Or.inl ⟨t, rfl⟩)
    rw [GradedAlgHom.coe_mk, Ideal.Quotient.mkₐ_eq_mk, LinearMap.zero_apply, eq_comm,
      hdc.quotientMk_eq_zero_iff, hdc.mem_boundaries]
    refine ⟨-d e, ?_⟩
    rw [Subalgebra.coe_linearMapRestrict_apply, ← he, map_neg, neg_eq_iff_add_eq_zero, add_comm]
    exact hanti e

/-- The projection sends a `dᶜ`-cycle to its `dᶜ`-cohomology class. -/
@[simp]
theorem cohomologyMkOfHasDDcLemma_apply (hA : IsDGAlgebra 𝒜 d) (hdc : IsDGAlgebra 𝒜 dc)
    (hanti : ∀ a, d (dc a) + dc (d a) = 0) (h : d.HasDDcLemma dc) (t : hdc.cycles) :
    cohomologyMkOfHasDDcLemma hA hdc hanti h t = Ideal.Quotient.mk hdc.boundaries.asIdeal t :=
  (rfl)

/-- **The projection `(ker dᶜ, d) → (H_{dᶜ}(A), 0)` is a quasi-isomorphism** under the
`ddᶜ`-lemma. Every `dᶜ`-cycle is `dᶜ`-cohomologous to one killed by `d`, and a common cycle which
is `dᶜ`-exact is `ddᶜ`-exact, hence the `d`-differential of a `dᶜ`-cycle. -/
theorem bijective_cohomologyMap_cohomologyMkOfHasDDcLemma (hA : IsDGAlgebra 𝒜 d)
    (hdc : IsDGAlgebra 𝒜 dc) (hanti : ∀ a, d (dc a) + dc (d a) = 0) (h : d.HasDDcLemma dc) :
    Function.Bijective (cohomologyMkOfHasDDcLemma hA hdc hanti h).cohomologyMap := by
  have hanti' (a : A) : dc (d a) + d (dc a) = 0 := (add_comm _ _).trans (hanti a)
  obtain ⟨-, hd'⟩ := LinearMap.HasDDcLemma.iff_submodule_le.1 (h.swap hanti)
  refine bijective_cohomologyMap_iff_forall_cycles _ |>.2 ⟨fun y _ ↦ ?_, fun t ht hex ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, hcw, hw, hwz⟩ := exists_common_cycle_sub_mem_range_of_range_le hd' hdc.sq_zero
      hA.sq_zero hanti' (hdc.mem_cycles.1 z.property)
    refine ⟨⟨w, hdc.mem_cycles.2 hcw⟩, (IsDGAlgebra.mem_cycles _).2 (Subtype.ext ?_), ?_⟩
    · rw [Subalgebra.coe_linearMapRestrict_apply, ZeroMemClass.coe_zero, hw]
    · rw [cohomologyMkOfHasDDcLemma_apply, ← map_sub,
        hdc.quotientMk_eq_zero_iff.2 (hdc.mem_boundaries.2 hwz)]
      exact zero_mem _
  · have hdt : d t = 0 := by
      rw [← Subalgebra.coe_linearMapRestrict_apply _ _ (hdc.map_mem_cycles_of_add_eq_zero hanti),
        (IsDGAlgebra.mem_cycles _).1 ht, ZeroMemClass.coe_zero]
    rw [LinearMap.range_zero, Submodule.mem_bot, cohomologyMkOfHasDDcLemma_apply,
      hdc.quotientMk_eq_zero_iff, hdc.mem_boundaries] at hex
    obtain ⟨e, he⟩ := LinearMap.HasDDcLemma.iff_forall_exists.1 h t hdt
      (hdc.mem_cycles.1 t.property) (Or.inr hex)
    exact ⟨⟨dc e, hdc.map_mem_cycles e⟩, Subtype.ext (by
      rw [Subalgebra.coe_linearMapRestrict_apply, he])⟩

end DGAlgHom

namespace IsDGAlgebra

/-- **A graded-commutative DG algebra satisfying the `ddᶜ`-lemma is formal** (Deligne–Griffiths–
Morgan–Sullivan): if `(A, d)` is graded-commutative and carries a second differential `dᶜ`
anticommuting with `d` such that every element closed for both and exact for either is
`ddᶜ`-exact, then `(A, d)` is strict commutative span formal, through the quasi-isomorphisms
`(A, d) ← (ker dᶜ, d) → (H_{dᶜ}(A), 0)`. -/
theorem isStrictCommFormal_of_hasDDcLemma (hA : IsDGAlgebra 𝒜 d)
    (hcomm : ∀ {p q : ℤ} {a b : A}, a ∈ 𝒜 p → b ∈ 𝒜 q → a * b = (p * q).negOnePow • (b * a))
    (hdc : IsDGAlgebra 𝒜 dc) (hanti : ∀ a, d (dc a) + dc (d a) = 0) (h : d.HasDDcLemma dc) :
    hA.IsStrictCommFormal :=
  isStrictCommFormal_of_bijective_cohomologyMap
    (fun ha hb ↦ Subtype.ext (hcomm ((Subalgebra.mem_grading_iff _ _).1 ha)
      ((Subalgebra.mem_grading_iff _ _).1 hb)))
    _ (bijective_cohomologyMap_subalgebraVal_of_hasDDcLemma hA hdc hanti h)
    _ (DGAlgHom.bijective_cohomologyMap_cohomologyMkOfHasDDcLemma hA hdc hanti h)

end IsDGAlgebra

end TauCeti
