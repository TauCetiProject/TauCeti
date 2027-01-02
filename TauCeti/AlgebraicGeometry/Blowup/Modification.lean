/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Morphisms.Small
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.Polynomial.Nilpotent
import TauCeti.Topology.Sober

/-!
# Blowups are modifications

Let `I` be an ideal sheaf on a scheme `X` whose support `V(I)` has empty interior. The open
complement `X ∖ V(I)` is then dense in `X`, the blowup `Bl_I X ⟶ X` is an isomorphism over it
(`AlgebraicGeometry.Scheme.IdealSheafData.isIso_blowupToBase_restrict_compl_support`), and its
preimage is the complement of the exceptional divisor, an effective Cartier divisor
(`AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase`). The complement
of an effective Cartier divisor is dense
(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.dense_support_compl`). So `X ∖ V(I)`
is a modification witness for the blowup (`IdealSheafData.witness_blowupToBase`), and when `I` is
of finite type on affines, so that the blowup is proper, the blowup is a modification
(`IdealSheafData.isModification_blowupToBase`). Its centre lies in `V(I)`.

On an irreducible scheme the interior condition says only that `V(I)` is not everything
(`IdealSheafData.isModification_blowupToBase_of_irreducibleSpace`).

Without any condition on the support, a proper blowup, its centre `V(I)` and its exceptional
divisor form an abstract blowup square
(`IdealSheafData.isAbstractBlowupSquare_blowupToBase`).

If `X` is locally Noetherian and `V(I)` has codimension at least two at one of its points, the
blowup is divisorial: a component of the exceptional divisor through a point over the given one has
codimension one, and its generic point lies over a point of codimension at least two
(`IdealSheafData.isDivisorial_blowupToBase`).

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.witness_blowupToBase`: the complement of `V(I)` is a
  modification witness for the blowup.
* `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase`: the blowup along an ideal
  sheaf of finite type whose support has empty interior is a modification.
* `AlgebraicGeometry.Scheme.IdealSheafData.centre_blowupToBase_subset`: its centre lies in the
  support of `I`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isAbstractBlowupSquare_blowupToBase`: a proper blowup,
  its centre and its exceptional divisor form an abstract blowup square.
* `AlgebraicGeometry.Scheme.IdealSheafData.isDivisorial_blowupToBase`: the blowup of a locally
  Noetherian scheme along a closed subscheme which has codimension at least two at one of its points
  is divisorial.
* `AlgebraicGeometry.Scheme.IdealSheafData.isDivisorial_blowupToBase_ker_fromSpecResidueField`: in
  particular, so is the blowup along the reduced closure of a point of codimension at least two, for
  example at a closed point of a surface.
* `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup`: the blowup of an integral scheme
  along an ideal sheaf whose support is not everything is integral.
* `AlgebraicGeometry.Scheme.isIntegral_blowup_ker_fromSpecResidueField`: in particular, so is the
  blowup of an integral scheme at a point other than its generic point.

## References

* [Stacks Project, Definition 29.52.11](https://stacks.math.columbia.edu/tag/0AAZ).
* `AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup` adapts
  `QPainleve/AlgebraicGeometry/Blowup/Integral.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

namespace Scheme.IdealSheafData

variable {I : X.IdealSheafData}

/-- **The complement of the support of `I` is a modification witness for the blowup.** If the
support of `I` has empty interior, then its open complement is dense, the blowup is an isomorphism
over it, and its preimage, the complement of the exceptional divisor, is dense in the blowup. -/
theorem witness_blowupToBase (hI : interior (I.support : Set X) = ∅) :
    IsModification.Witness I.blowupToBase I.support.compl where
  dense := by
    rw [interior_eq_empty_iff_dense_compl] at hI
    simpa using hI
  dense_preimage := by
    rw [← compl_support_comap]
    exact I.isEffectiveCartier_comap_blowupToBase.dense_support_compl
  isIso := inferInstance

/-- **Blowups are modifications.** The blowup of `X` along an ideal sheaf `I` that is finitely
generated on every affine open, and whose support has empty interior, is a modification of `X`. -/
theorem isModification_blowupToBase (hI : ∀ U : X.affineOpens, (I.ideal U).FG)
    (hint : interior (I.support : Set X) = ∅) : IsModification I.blowupToBase :=
  have := I.isProper_blowupToBase hI
  IsModification.of_witness _ (witness_blowupToBase hint)

/-- The centre of the blowup lies in the support of `I`. -/
theorem centre_blowupToBase_subset : I.blowupToBase.centre ⊆ I.support := by
  intro x hx
  by_contra hxI
  exact (I.blowupToBase.mem_centre_iff.1 hx) I.support.compl hxI inferInstance

/-- **The blowup square is an abstract blowup square.** For an ideal sheaf `I` whose blowup
`Bl_I X ⟶ X` is proper, the blowup, the closed immersion `V(I) ⟶ X` and the exceptional divisor
`V(I 𝒪_{Bl_I X})` form an abstract blowup square. The blowup is proper when `I` is finitely
generated on every affine open (`isProper_blowupToBase`), in particular for every ideal sheaf on a
locally Noetherian scheme. By `IsAbstractBlowupSquare.of_range_subset`, the centre may be replaced
by any closed immersion whose image contains the support of `I`. -/
theorem isAbstractBlowupSquare_blowupToBase [IsProper I.blowupToBase] :
    IsAbstractBlowupSquare (I.comap I.blowupToBase).subschemeι
      (subschemeMap (I.comap I.blowupToBase) I I.blowupToBase (I.le_map_comap I.blowupToBase))
      I.blowupToBase I.subschemeι where
  isPullback := I.isPullback_comap_subschemeι I.blowupToBase
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := I.range_subschemeι ▸ centre_blowupToBase_subset

/-- On an irreducible locally Noetherian scheme, the blowup along an ideal sheaf whose support is
not everything is a modification. -/
theorem isModification_blowupToBase_of_irreducibleSpace [IrreducibleSpace X]
    [IsLocallyNoetherian X] (hI : I.support ≠ ⊤) : IsModification I.blowupToBase := by
  refine IsModification.of_witness _ (witness_blowupToBase ?_)
  -- In an irreducible space a nonempty open set is dense, and a dense closed set is everything.
  refine Set.not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ ↦ hI (SetLike.coe_injective ?_)
  simpa using I.support.isClosed.dense_iff.1
    ((isOpen_interior.dense ⟨x, hx⟩).mono interior_subset)

/-- **Blowups in codimension at least two are divisorial.** Let `I` be an ideal sheaf on a locally
Noetherian scheme whose support has codimension at least two at one of its points `x`: every point
of the support that specializes to `x` has codimension at least two. Then the exceptional locus of
the blowup contains a point of codimension one, the generic point of a component of the exceptional
divisor. In particular the blowup is not small. This applies to every nonempty support consisting of
points of codimension at least two. -/
theorem isDivisorial_blowupToBase [IsLocallyNoetherian X] {x : X} (hx : x ∈ I.support)
    (hI : ∀ y ∈ I.support, y ⤳ x → 2 ≤ Order.coheight y) : IsDivisorial I.blowupToBase := by
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  -- A generic point `ξ` of `X` specializing to `x` is not in the support, so it lies in the range
  -- of the blowup morphism. The range is closed, so it contains `x`.
  obtain ⟨ξ, -, hξx, hξ⟩ := isClosed_univ.exists_maximal_specializes (Set.mem_univ x)
  have hξI : ξ ∉ I.support := fun h ↦ by
    have hξ0 : Order.coheight ξ = 0 := Order.coheight_eq_zero.mpr fun y hy ↦
      (hξ y trivial (Scheme.le_iff_specializes.mp hy)).le
    simpa [hξ0] using hI ξ h hξx
  obtain ⟨y, rfl⟩ : x ∈ Set.range I.blowupToBase :=
    hξx.mem_closed I.blowupToBase.isClosedMap.isClosed_range
      (I.blowupToBase.existsUnique_apply_eq_of_isIso_morphismRestrict I.support.compl hξI).exists
  -- Take the generic point `w` of a component of the exceptional divisor through `y`.
  obtain ⟨w, hwy, hw⟩ :=
    I.isEffectiveCartier_comap_blowupToBase.exists_codimensionOnePoint_specializes_of_comap hx
  refine ⟨w, ?_, w.property⟩
  by_contra h
  simpa [I.blowupToBase.coheight_apply_eq_one_of_notMem_exceptionalLocus h] using
    hI _ hw (hwy.map I.blowupToBase.continuous)

/-- **Point blowups are divisorial.** The blowup of a locally Noetherian scheme along the reduced
closure of a point `p` of codimension at least two is divisorial. In particular it is not small,
although `p` has codimension at least two in `X`. For a closed point `p` this is the blowup at
`p`. -/
theorem isDivisorial_blowupToBase_ker_fromSpecResidueField [IsLocallyNoetherian X] {p : X}
    (hp : 2 ≤ Order.coheight p) : IsDivisorial (X.fromSpecResidueField p).ker.blowupToBase := by
  have hmem (x : X) : x ∈ (X.fromSpecResidueField p).ker.support ↔ p ⤳ x := by
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal, ← SetLike.mem_coe,
      coe_support_vanishingIdeal, Closeds.coe_mk, specializes_iff_mem_closure]
  refine isDivisorial_blowupToBase ((hmem p).mpr specializes_rfl) fun x hx _ ↦ ?_
  exact hp.trans (Order.coheight_anti (Scheme.le_iff_specializes.mpr ((hmem x).mp hx)))

/-- **Blowups of integral schemes are integral.** The blowup of an integral scheme along an ideal
sheaf whose support is not everything is integral. -/
theorem isIntegral_blowup [IsIntegral X] (hI : I.support ≠ ⊤) : IsIntegral I.blowup := by
  have hU : Nonempty I.support.compl := by
    by_contra h
    refine hI (eq_top_iff.mpr fun x _ ↦ ?_)
    by_contra hx
    exact h ⟨⟨x, hx⟩⟩
  let U : X.Opens := I.support.compl
  let j := (I.blowupToBase ⁻¹ᵁ U).ι
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (I.blowupToBase ⁻¹ᵁ U).toScheme :=
    IsIntegral.of_isIso (asIso (I.blowupToBase ∣_ U)).inv
  have : IsReduced I.blowup := by
    let A := I.reesAlgebra.obj
    refine @IsReduced.of_openCover _ A.relativeProjCover fun V ↦ ?_
    let W : X.AffineZariskiSite := V
    rw [A.relativeProjCover_X W]
    let B := _root_.reesAlgebra (I.ideal ⟨W.toOpens, W.property⟩)
    have : _root_.IsReduced B := isReduced_of_injective B.val Subtype.val_injective
    let e := I.reesAlgebraSectionsEquiv W.property
    have := isReduced_of_injective e.toRingHom e.injective
    infer_instance
  have : IsDominant j := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι, ← compl_support_comap]
    exact I.isEffectiveCartier_comap_blowupToBase.dense_support_compl
  have : IrreducibleSpace I.blowup := j.irreducibleSpace_of_isDominant
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Scheme.IdealSheafData

/-- **Point blowups of integral schemes are integral.** The blowup of an integral scheme at a point
`p` other than its generic point, along the ideal sheaf of the closure of `p`, is integral. -/
theorem Scheme.isIntegral_blowup_ker_fromSpecResidueField [IsIntegral X] {p : X}
    (hp : p ≠ genericPoint X) : IsIntegral (X.fromSpecResidueField p).ker.blowup := by
  refine (X.fromSpecResidueField p).ker.isIntegral_blowup fun h ↦ hp ?_
  -- The support is the closure of `p`; if it is everything, `p` is a generic point.
  have hg := TopologicalSpace.Closeds.coe_eq_univ.mpr h
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, IdealSheafData.coe_support_vanishingIdeal] at hg
  exact IsGenericPoint.eq hg (genericPoint_spec X)

end AlgebraicGeometry
