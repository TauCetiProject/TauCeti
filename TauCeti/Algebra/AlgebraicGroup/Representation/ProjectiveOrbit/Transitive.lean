/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ClosedPoints
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ProperDescent
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

/-!
# Projective orbits of transitive actions on lines

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, acting
on a finite-dimensional representation `M`, and let `m` be a unimodular vector of `M`. Suppose the
rational points of `G` carry the line `k ∙ m` onto every line of `M`. Then the projective orbit
of `[m]` is the whole projective space `P(M)`, including its nonclosed points: the orbit contains
every closed point of `P(M)`, so it is dense, and its boundary is a closed set without closed
points, hence empty in the Jacobson space `P(M)`. Consequently the orbit scheme of `[m]` is all
of `P(M)` (`Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq`) and is proper over `k`.

For a reduced group the orbit scheme of `[m]` represents the homogeneous quotient
`G / Stab_G(k ∙ m)` by the stabilizer of the line
(`Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints`). For a transitive action this quotient is
therefore the projective space `P(M)`, and every closed subgroup containing `Stab_G(k ∙ m)` has a
proper homogeneous quotient. For the standard representation of `SL₂` this identifies the flag
variety `SL₂/B` with the projective line.

## Main declarations

* `Comodule.range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq`: for a transitive action
  on lines, the orbit of `[m]` is all of `P(M)`.
* `Comodule.isIso_projectiveOrbitι_of_forall_exists_span_eq`: the orbit scheme is then the whole
  projective space.
* `Comodule.isProper_projectiveOrbitToSpec_of_le_stabilizerHopfIdeal_of_forall_exists_span_eq`:
  every projective orbit representing `G/Q`, for `Q ⊇ Stab_G(k ∙ m)`, is proper over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§7.c–7.f and Theorem 17.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §21.3.
-/

public section

open CategoryTheory AlgebraicGeometry WithConv

namespace TauCeti.Comodule

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H]
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **A transitive action on lines has a single projective orbit.** If the rational points of `G`
carry the line `k ∙ m` onto every line of `M`, the projective orbit of `[m]` is the whole
projective space `P(M)`, including its nonclosed points. -/
theorem range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq (m : M)
    (hm : Module.IsUnimodular k m)
    (htrans : ∀ v : M, v ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ v) :
    Set.range (projectiveOrbitMap (H := H) m hm) = Set.univ := by
  set O := Set.range (projectiveOrbitMap (H := H) m hm)
  -- Every closed point of `P(M)` is a line `k ∙ v`, which the action reaches from `k ∙ m`.
  have hclosed : closedPoints _ ⊆ O := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ :=
      (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq (H := H) x).mp hx
    have hv0 : v ≠ 0 := by
      rintro rfl
      obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hv
      simp at hf
    obtain ⟨g, hg⟩ := htrans v hv0
    refine ⟨AlgHom.kernelPoint g.ofConv, ?_⟩
    have h := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq m hm v hv g 1).mpr
      (by simpa using hg)
    simpa [AlgHom.convOne_def] using h
  -- Hence the orbit is dense, and its boundary is a closed set without closed points.
  have hdense : closure O = Set.univ := by
    have hcl := closure_mono hclosed
    rw [closure_closedPoints] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_contra hx
  have hne : (closure O \ O).Nonempty := ⟨x, by rw [hdense]; exact Set.mem_univ x, hx⟩
  obtain ⟨y, ⟨-, hy⟩, hyc⟩ := nonempty_inter_closedPoints hne
    (isClosed_closure_diff_range_projectiveOrbitMap (H := H) m hm).isLocallyClosed
  exact hy (hclosed hyc)

/-- For a transitive action on lines, the inclusion of the orbit scheme of `[m]` into projective
space is a closed immersion. -/
theorem isClosedImmersion_projectiveOrbitι_of_forall_exists_span_eq (m : M)
    (hm : Module.IsUnimodular k m)
    (htrans : ∀ v : M, v ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ v) :
    IsClosedImmersion (projectiveOrbitι (H := H) m hm) := by
  rw [isClosedImmersion_projectiveOrbitι_iff_isClosed,
    range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq m hm htrans]
  exact isClosed_univ

/-- **For a transitive action on lines the orbit scheme is the projective space.** If the rational
points of `G` carry the line `k ∙ m` onto every line of `M`, the inclusion of the orbit scheme of
`[m]` into `P(M)` is an isomorphism of schemes. -/
theorem isIso_projectiveOrbitι_of_forall_exists_span_eq (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ v : M, v ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ v) :
    IsIso (projectiveOrbitι (H := H) m hm) := by
  have := isClosedImmersion_projectiveOrbitι_of_forall_exists_span_eq m hm htrans
  have : Surjective (projectiveOrbitι (H := H) m hm) := ⟨by
    rw [← Set.range_eq_univ, range_projectiveOrbitι,
      range_projectiveOrbitMap_eq_univ_of_forall_exists_span_eq m hm htrans]⟩
  -- `P(M)` is integral because `M`, which contains the unimodular `m`, is nonzero.
  obtain ⟨f, hf⟩ := Module.isUnimodular_iff.mp hm
  have : Nontrivial (Module.Dual k M) := ⟨⟨f, 0, fun h ↦ by simp [h] at hf⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective _

/-- For a transitive action on lines, the orbit scheme of `[m]` is proper over `k`. -/
theorem isProper_projectiveOrbitToSpec_of_forall_exists_span_eq (m : M)
    (hm : Module.IsUnimodular k m)
    (htrans : ∀ v : M, v ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ v) :
    IsProper (projectiveOrbitToSpec (H := H) m hm) := by
  have := isClosedImmersion_projectiveOrbitι_of_forall_exists_span_eq m hm htrans
  exact (isProper_projectiveOrbitToSpec_iff_isClosedImmersion m hm).mpr this

/-- **Quotients by overgroups of a line stabilizer of a transitive action are proper.** Let the
rational points of a reduced group `G` carry the line `k ∙ m` onto every line of `M`. If `Q` is a
closed subgroup containing the stabilizer of `k ∙ m`, then every projective orbit representing
`G/Q` is proper over the base field. -/
theorem isProper_projectiveOrbitToSpec_of_le_stabilizerHopfIdeal_of_forall_exists_span_eq
    [_root_.IsReduced H] (m : M) (hm : Module.IsUnimodular k m)
    (htrans : ∀ v : M, v ≠ 0 →
      ∃ g : WithConv (H →ₐ[k] k), k ∙ basePointsRepresentation M g m = k ∙ v)
    {J : HopfIdeal k H} (hJ : J ≤ (k ∙ m).stabilizerHopfIdeal H)
    {M' : Type u} [AddCommGroup M'] [Module k M'] [Comodule k H M'] [Module.Finite k M']
    {m' : M'} {hm' : Module.IsUnimodular k m'}
    (e : CommHopfAlgCat.fppfHomogeneousQuotient H J ≅
      projectiveOrbitPointsSheaf (H := H) m' hm') :
    IsProper (projectiveOrbitToSpec (H := H) m' hm') := by
  have := isProper_projectiveOrbitToSpec_of_forall_exists_span_eq m hm htrans
  exact isProper_projectiveOrbitToSpec_of_le hJ (fppfHomogeneousQuotientIsoLineOrbitPoints m hm) e

end TauCeti.Comodule
