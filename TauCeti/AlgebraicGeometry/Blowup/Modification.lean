/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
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

If `X` is locally Noetherian and `V(I)` is nonempty of codimension at least two, the blowup is
divisorial: the components of the exceptional divisor have codimension one, and they lie over
points of codimension at least two (`IdealSheafData.isDivisorial_blowupToBase`).

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.witness_blowupToBase`: the complement of `V(I)` is a
  modification witness for the blowup.
* `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase`: the blowup along an ideal
  sheaf of finite type whose support has empty interior is a modification.
* `AlgebraicGeometry.Scheme.IdealSheafData.centre_blowupToBase_subset`: its centre lies in the
  support of `I`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isDivisorial_blowupToBase`: the blowup of a locally
  Noetherian scheme along a nonempty closed subscheme of codimension at least two is divisorial.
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

/-- On an irreducible locally Noetherian scheme, the blowup along an ideal sheaf whose support is
not everything is a modification. -/
theorem isModification_blowupToBase_of_irreducibleSpace [IrreducibleSpace X]
    [IsLocallyNoetherian X] (hI : I.support ≠ ⊤) : IsModification I.blowupToBase := by
  refine IsModification.of_witness _ (witness_blowupToBase ?_)
  -- In an irreducible space a nonempty open set is dense, and a dense closed set is everything.
  refine Set.not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ ↦ hI (SetLike.coe_injective ?_)
  simpa using I.support.isClosed.dense_iff.1
    ((isOpen_interior.dense ⟨x, hx⟩).mono interior_subset)

/-- **Blowups in codimension at least two are divisorial.** The exceptional locus of the blowup of a
locally Noetherian scheme along an ideal sheaf whose support is nonempty and consists of points of
codimension at least two contains a point of codimension one, the generic point of a component of
the exceptional divisor. In particular the blowup is not small. -/
theorem isDivisorial_blowupToBase [IsLocallyNoetherian X] (hne : (I.support : Set X).Nonempty)
    (hI : ∀ x ∈ I.support, 2 ≤ Order.coheight x) : IsDivisorial I.blowupToBase := by
  -- The support contains no generic point of `X`, so its interior is empty.
  have hint : interior (I.support : Set X) = ∅ := by
    rw [interior_eq_empty_iff_dense_compl]
    refine (dense_iff_closure_eq.mpr genericPoints.closure).mono fun ξ hξ hξI ↦ ?_
    have hξ0 := Order.coheight_eq_zero.mpr (TauCeti.isMax_iff_mem_genericPoints.mpr hξ)
    simpa [hξ0] using hI ξ hξI
  have := IsModification.of_witness _ (witness_blowupToBase hint)
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  have hcomap (y : I.blowup) :
      y ∈ (I.comap I.blowupToBase).support ↔ I.blowupToBase y ∈ I.support := by
    rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage, SetLike.mem_coe]
  -- Take the generic point `w` of a component of the exceptional divisor.
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, rfl⟩ := I.blowupToBase.surjective x
  obtain ⟨w, hw, -⟩ :=
    I.isEffectiveCartier_comap_blowupToBase.mem_support_iff_exists_codimensionOnePoint.mp
      ((hcomap y).mpr hx)
  refine ⟨w, ?_, w.property⟩
  by_contra h
  simpa [I.blowupToBase.coheight_apply_eq_one_of_notMem_exceptionalLocus h] using
    hI _ ((hcomap w).mp hw)

/-- **Point blowups are divisorial.** The blowup of a locally Noetherian scheme along the reduced
closure of a point `p` of codimension at least two is divisorial. In particular it is not small,
although `p` has codimension at least two in `X`. For a closed point `p` this is the blowup at
`p`. -/
theorem isDivisorial_blowupToBase_ker_fromSpecResidueField [IsLocallyNoetherian X] {p : X}
    (hp : 2 ≤ Order.coheight p) : IsDivisorial (X.fromSpecResidueField p).ker.blowupToBase := by
  have hsupp : ((X.fromSpecResidueField p).ker.support : Set X) = closure {p} := by
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal, coe_support_vanishingIdeal,
      Closeds.coe_mk]
  refine isDivisorial_blowupToBase (hsupp ▸ ⟨p, subset_closure rfl⟩) fun x hx ↦ ?_
  rw [← SetLike.mem_coe, hsupp, ← specializes_iff_mem_closure] at hx
  exact hp.trans (Order.coheight_anti (Scheme.le_iff_specializes.mpr hx))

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
