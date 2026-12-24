/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Basic

/-!
# The Nash blowup satisfies the standing hypotheses

The theorems on Nash blowups concern reduced schemes `X`, separated and of finite type over a field
`k`, pure of dimension `d` and with dense smooth locus. This file shows that the Nash blowup `X*`
of `X` in dimension `d` satisfies the same hypotheses, so that the construction can be iterated.

The Nash blowup is proper over `X`, so it is separated and of finite type when `X` is, and it is
reduced when `X` is. The other two properties need no hypothesis on `X` beyond being locally of
finite type over `k`. Indeed `X*` is the closure of a copy of the smooth locus of dimension `d`,
`X_sm^{(d)}`, so its own smooth locus of dimension `d` is dense. By
`TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_iff` this density is equivalent to `X*` being pure
of dimension `d` with dense smooth locus. For the disjoint union `X` of a plane and a line and
`d = 2`, for instance, `X*` is the plane.

The results hold over any Noetherian ring in place of `k`, apart from the statement on pure
dimension.

## Main results

* `TauCeti.AlgebraicGeometry.locallyOfFiniteType_nashBlowup`,
  `TauCeti.AlgebraicGeometry.quasiCompact_nashBlowup` and
  `TauCeti.AlgebraicGeometry.isSeparated_nashBlowup`: finiteness and separatedness pass to the Nash
  blowup.
* `TauCeti.AlgebraicGeometry.isReduced_nashBlowup`: the Nash blowup of a reduced scheme is reduced.
* `TauCeti.AlgebraicGeometry.dense_smoothLocusOfDim_nashBlowup`: the smooth locus of dimension `d`
  of the Nash blowup in dimension `d` is dense.
* `TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_nashBlowup`: the Nash blowup in dimension `d`
  of a smooth scheme is smooth of relative dimension `d`.
* `TauCeti.AlgebraicGeometry.isPureDimensional_nashBlowup` and
  `TauCeti.AlgebraicGeometry.dense_smoothLocus_nashBlowup`: over a field, the Nash blowup in
  dimension `d` is pure of dimension `d`, with dense smooth locus.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 1.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

section Ring

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)

/-- The Nash blowup is locally of finite type over the base, being proper over `X`. -/
instance locallyOfFiniteType_nashBlowup :
    LocallyOfFiniteType (nashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

/-- The Nash blowup of a scheme quasi-compact over the base is quasi-compact over the base. -/
instance quasiCompact_nashBlowup [QuasiCompact (X ↘ Spec (.of R))] :
    QuasiCompact (nashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

/-- The Nash blowup of a scheme separated over the base is separated over the base. -/
instance isSeparated_nashBlowup [IsSeparated (X ↘ Spec (.of R))] :
    IsSeparated (nashBlowup R X d ↘ Spec (.of R)) := by
  rw [← HomIsOver.comp_over (f := nashBlowupHom R X d) (S := Spec (.of R))]
  infer_instance

/-- The Nash blowup of a reduced scheme is reduced. -/
instance isReduced_nashBlowup [IsReduced X] : IsReduced (nashBlowup R X d) :=
  have : IsReduced (smoothLocusOfDim R X d) :=
    isReduced_of_isOpenImmersion (smoothLocusOfDim R X d).ι
  inferInstance

variable [IsNoetherianRing R]

/-- The smooth locus of dimension `d` of `X` maps dominantly to the Nash blowup, which is its
closure. The base ring need not be reduced. -/
instance isDominant_toNashModification_smoothLocusOfDim :
    IsDominant (Scheme.Modules.toNashModification (X.relativeDifferentials R) d
      (smoothLocusOfDim R X d) (isFiniteLocallyFree_pullback_relativeDifferentials R _)
      (rank_mk_pullback_relativeDifferentials_smoothLocusOfDim R X d _)) :=
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  inferInstance

variable {R X d} in
/-- If the smooth locus of dimension `d` is dense in `X`, the Nash blowup in dimension `d` is a
modification of `X`. -/
theorem isModification_nashBlowupHom_of_dense (h : Dense (smoothLocusOfDim R X d : Set X)) :
    IsModification (nashBlowupHom R X d) :=
  Scheme.Modules.isModification_nashModificationToBase _ _ _ _ _ h

/-- The Nash blowup in dimension `d` is smooth of relative dimension `d` over the smooth locus of
dimension `d` of `X`, to which it is isomorphic there. -/
theorem preimage_smoothLocusOfDim_le_nashBlowup :
    nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d ≤
      smoothLocusOfDim R (nashBlowup R X d) d := by
  let V := smoothLocusOfDim R X d
  have h : (nashBlowupHom R X d ∣_ V) ≫ (V.toScheme ↘ Spec (.of R)) =
      (nashBlowupHom R X d ⁻¹ᵁ V).toScheme ↘ Spec (.of R) := by
    rw [← Scheme.Opens.ι_comp_over, ← Scheme.Opens.ι_comp_over, morphismRestrict_ι_assoc,
      HomIsOver.comp_over]
  rw [← smoothOfRelativeDimension_iff_le_smoothLocusOfDim, ← h,
    MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension d)]
  infer_instance

/-- **The Nash blowup in dimension `d` has dense smooth locus of dimension `d`.** Nothing is assumed
on the smooth locus of `X`: if it has no point of dimension `d`, then the Nash blowup is empty. -/
theorem dense_smoothLocusOfDim_nashBlowup :
    Dense (smoothLocusOfDim R (nashBlowup R X d) d : Set (nashBlowup R X d)) :=
  (Scheme.Modules.dense_preimage_nashModificationToBase _ _ _ _ _).mono
    (preimage_smoothLocusOfDim_le_nashBlowup R X d)

/-- **The Nash blowup in dimension `d` of a smooth scheme is smooth of relative dimension `d`.** The
scheme may have components of other dimensions, which the Nash blowup discards. -/
theorem smoothOfRelativeDimension_nashBlowup [Smooth (X ↘ Spec (.of R))] :
    SmoothOfRelativeDimension d (nashBlowup R X d ↘ Spec (.of R)) := by
  -- The preimage of the smooth locus of dimension `d` of `X` is closed and dense, so it is `X*`.
  have h : (nashBlowupHom R X d ⁻¹ᵁ smoothLocusOfDim R X d : Set (nashBlowup R X d)) = Set.univ :=
    ((isClosed_smoothLocusOfDim R X d).preimage (nashBlowupHom R X d).continuous).closure_eq.symm
      |>.trans (Scheme.Modules.dense_preimage_nashModificationToBase _ _ _ _ _).closure_eq
  exact smoothLocusOfDim_eq_top_iff.mp <| top_le_iff.mp <|
    (SetLike.coe_injective h).ge.trans (preimage_smoothLocusOfDim_le_nashBlowup R X d)

end Ring

section Field

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (d : ℕ)

/-- **The Nash blowup in dimension `d` is pure of dimension `d`**, whether or not `X` is: the
components of `X` of other dimensions are discarded. -/
theorem isPureDimensional_nashBlowup : IsPureDimensional d (nashBlowup k X d) :=
  isPureDimensional_of_dense_smoothLocusOfDim (dense_smoothLocusOfDim_nashBlowup k X d)

/-- **The Nash blowup has dense smooth locus** over a field. -/
theorem dense_smoothLocus_nashBlowup :
    Dense ((nashBlowup k X d ↘ Spec (.of k)).smoothLocus : Set (nashBlowup k X d)) :=
  (dense_smoothLocusOfDim_iff.mp (dense_smoothLocusOfDim_nashBlowup k X d)).2

end Field

end TauCeti.AlgebraicGeometry
