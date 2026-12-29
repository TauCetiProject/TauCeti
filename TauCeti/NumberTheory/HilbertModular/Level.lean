/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.DetSubgroup
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Scalar
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Extension
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Homeomorph.IsEmbedding

/-!
# Finite adelic levels of the Hilbert group

For a totally real field `F`, consider the split quaternion case of Milne, *Introduction to
Shimura Varieties*, Example 5.24. Imposing a scalar determinant on the restriction of scalars
of `GL₂` gives the Hilbert group `G*`. Its finite adelic realization `finiteAdelicStar` is a
closed subgroup of `GL₂(𝔸ᶠ[F])`. Its compact open subgroups are precisely the intersections
with compact open subgroups of the ambient general linear group.

We apply `finiteAdelicPointsContinuousMulEquiv` to the restriction of scalars and use its
naturality for `GeneralLinear.determinantCoordinateMap`. The comparison
`finiteAdelicStarEquiv` then forgets the unique scalar coordinate in the fibre product.

The determinant condition uses the image of the **finite ideles** with their units topology.
On the diagonal image of `GL₂(F)` it recovers the rational determinant condition.
These finite-place statements hold for every number field.
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing MatrixGroups

namespace TauCeti.HilbertModular

open GlobalNumberFields AdelicPoints Algebra.WeilRestriction
open scoped TauCeti.PointTopology

variable (F : Type*) [Field F] [NumberField F]

/-- The finite adelic points of the restriction of scalars of `GL₂`, as matrices over
the finite adeles of `F`. -/
noncomputable def finiteAdelicPointsEquiv :
    FiniteAdelicPoints (𝓞 ℚ) ℚ (Algebra.WeilRestriction ℚ F
      (GeneralLinear.coordinateHopfAlgebra F 2)) ≃ₜ* GL (Fin 2) 𝔸ᶠ[F] :=
  (finiteAdelicPointsContinuousMulEquiv ℚ F _).trans (GeneralLinear.pointsContinuousMulEquiv 2)

/-- Read the point over the finite adeles of `F` as a matrix. -/
theorem finiteAdelicPointsEquiv_apply (x) :
    finiteAdelicPointsEquiv F x =
      GeneralLinear.pointsMulEquiv 2 (finiteAdelicPointsContinuousMulEquiv ℚ F _ x) := by
  rw [finiteAdelicPointsEquiv, ContinuousMulEquiv.trans_apply,
    GeneralLinear.pointsContinuousMulEquiv_apply]

/-- Recover a Weil restriction point from a matrix over the finite adeles. -/
theorem finiteAdelicPointsEquiv_symm_apply (g : GL (Fin 2) 𝔸ᶠ[F]) :
    (finiteAdelicPointsEquiv F).symm g =
      (finiteAdelicPointsContinuousMulEquiv ℚ F _).symm
        ((GeneralLinear.pointsMulEquiv (R := F) 2).symm g) := by
  rw [finiteAdelicPointsEquiv, ContinuousMulEquiv.symm_trans_apply,
    GeneralLinear.pointsContinuousMulEquiv_symm_apply]

/-- The Hilbert comparison carries the rational diagonal to entrywise diagonal inclusion. -/
@[simp]
theorem finiteAdelicPointsEquiv_finiteDiagonal
    (x : WithConv (Algebra.WeilRestriction ℚ F
      (GeneralLinear.coordinateHopfAlgebra F 2) →ₐ[ℚ] ℚ)) :
    finiteAdelicPointsEquiv F (finiteDiagonal (𝓞 ℚ) ℚ _ x) =
      GeneralLinearGroup.map (algebraMap F 𝔸ᶠ[F])
        (GeneralLinear.pointsMulEquiv 2 (basePointsMulEquiv ℚ F _ x)) := by
  rw [finiteAdelicPointsEquiv_apply, finiteAdelicPointsContinuousMulEquiv_finiteDiagonal,
    finiteDiagonal_def, GeneralLinear.pointsMulEquiv_mapValue, Algebra.toRingHom_ofId]

/-- The homomorphism on finite adelic points induced by restriction of scalars of the
determinant, expressed as a finite idele via the multiplicative group comparison. -/
noncomputable def finiteAdelicDet :
    FiniteAdelicPoints (𝓞 ℚ) ℚ (Algebra.WeilRestriction ℚ F
      (GeneralLinear.coordinateHopfAlgebra F 2)) →* 𝔸ᶠ[F]ˣ :=
  let d := (GeneralLinear.determinantCoordinateMap F 2).hom
  let e := finiteAdelicPointsContinuousMulEquiv ℚ F (MonoidAlgebra F (Multiplicative ℤ))
  (MonoidHom.eval (Multiplicative.ofAdd (1 : ℤ))).comp
    (DiagonalizableGroup.pointsMulEquiv.toMonoidHom.comp
      (e.toMulEquiv.toMonoidHom.comp (BialgHom.mapDomain (mapBialgHom ℚ F d))))

/-- Evaluate the restricted determinant on the generator of the character group of `𝔾ₘ`. -/
theorem finiteAdelicDet_def (x) :
    finiteAdelicDet F x =
      DiagonalizableGroup.pointsMulEquiv
        (finiteAdelicPointsContinuousMulEquiv ℚ F (MonoidAlgebra F (Multiplicative ℤ))
          (BialgHom.mapDomain (mapBialgHom ℚ F (GeneralLinear.determinantCoordinateMap F 2).hom) x))
        (Multiplicative.ofAdd (1 : ℤ)) :=
  (rfl)

/-- The restricted determinant is the unit-valued determinant of the associated matrix. -/
@[simp]
theorem finiteAdelicDet_apply (x) :
    finiteAdelicDet F x = (finiteAdelicPointsEquiv F x).det := by
  have h (y : FiniteAdelicPoints (𝓞 F) F (GeneralLinear.coordinateHopfAlgebra F 2)) :
      BialgHom.mapDomain (GeneralLinear.determinantCoordinateMap F 2).hom y =
        GeneralLinear.determinantPoints F 2 y := by
    ext z
    rw [GeneralLinear.determinantPoints_apply_apply, BialgHom.mapDomain_apply_apply]
  rw [finiteAdelicDet_def, finiteAdelicPointsContinuousMulEquiv_mapDomain_mapBialgHom, h,
    GeneralLinear.pointsMulEquiv_determinantPoints, finiteAdelicPointsEquiv_apply]

/-- The restricted determinant is continuous for the finite idele topology. -/
@[continuity, fun_prop]
theorem continuous_finiteAdelicDet : Continuous (finiteAdelicDet F) :=
  (GeneralLinearGroup.continuous_det.comp (finiteAdelicPointsEquiv F).continuous).congr
    fun x ↦ (finiteAdelicDet_apply F x).symm

/-- The finite adelic Hilbert subgroup with determinant in the scalar finite ideles. -/
noncomputable def finiteAdelicStar : Subgroup (GL (Fin 2) 𝔸ᶠ[F]) :=
  detSubgroup (Fin 2) (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom).range

/-- The determinant must be the extension of a single finite idele of `ℚ`. -/
@[simp]
theorem mem_finiteAdelicStar_iff {g : GL (Fin 2) 𝔸ᶠ[F]} :
    g ∈ finiteAdelicStar F ↔
      g.det ∈ (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom).range :=
  mem_detSubgroup _ _

/-- The scalar determinant condition cuts out a closed subgroup. -/
theorem isClosed_finiteAdelicStar : IsClosed (finiteAdelicStar F : Set (GL (Fin 2) 𝔸ᶠ[F])) := by
  have h : Topology.IsClosedEmbedding
      (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom) :=
    Topology.IsClosedEmbedding.units_map (isClosedEmbedding_finiteAdeleExtension ℚ F)
  have he : (finiteAdelicStar F : Set (GL (Fin 2) 𝔸ᶠ[F])) =
      GeneralLinearGroup.det ⁻¹' Set.range
        (Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom) :=
    Set.ext fun _ ↦ mem_finiteAdelicStar_iff F
  rw [he]
  exact h.isClosed_range.preimage (GeneralLinearGroup.continuous_det (n := Fin 2))

/-- The finite adelic points of the determinant fibre product, before forgetting the
scalar coordinate. -/
noncomputable def finiteAdelicStarFiber :
    Subgroup (FiniteAdelicPoints (𝓞 ℚ) ℚ (Algebra.WeilRestriction ℚ F
      (GeneralLinear.coordinateHopfAlgebra F 2)) × 𝔸ᶠ[ℚ]ˣ) :=
  ((finiteAdelicDet F).comp (MonoidHom.fst _ _)).eqLocus
      ((Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom).comp (MonoidHom.snd _ _))

/-- The determinant of the matrix point agrees with the given scalar idele. -/
@[simp]
theorem mem_finiteAdelicStarFiber_iff {x} :
    x ∈ finiteAdelicStarFiber F ↔
      (finiteAdelicPointsEquiv F x.1).det =
        Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom x.2 := by
  rw [← finiteAdelicDet_apply]
  exact Iff.rfl

/-- Forgetting the scalar identifies the determinant fibre product with the closed
scalar-determinant subgroup, including its topology. -/
noncomputable def finiteAdelicStarEquiv :
    finiteAdelicStarFiber F ≃ₜ* finiteAdelicStar F := by
  let i := Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom
  have hi : Topology.IsEmbedding i :=
    (Topology.IsClosedEmbedding.units_map (f := (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F).toMonoidHom)
      (isClosedEmbedding_finiteAdeleExtension ℚ F)).isEmbedding
  let e := finiteAdelicPointsEquiv F
  let d (g : finiteAdelicStar F) : Set.range i :=
    ⟨g.val.det, (mem_finiteAdelicStar_iff F).mp g.property⟩
  let t := hi.toHomeomorph.symm ∘ d
  have ht (g) : i (t g) = g.val.det := hi.apply_toHomeomorph_symm (d g)
  have ct : Continuous t := hi.toHomeomorph.symm.continuous.comp
    ((GeneralLinearGroup.continuous_det.comp continuous_subtypeVal).subtype_mk _)
  refine
    { toFun := fun x ↦ ⟨e x.val.1, (mem_finiteAdelicStar_iff F).mpr
        ⟨x.val.2, ((mem_finiteAdelicStarFiber_iff F).mp x.property).symm⟩⟩
      invFun := fun g ↦ ⟨(e.symm g.val, t g), (mem_finiteAdelicStarFiber_iff F).mpr ?_⟩
      left_inv := ?_
      right_inv := fun g ↦ Subtype.ext (e.apply_symm_apply _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val.1 y.val.1)
      continuous_toFun :=
        (e.continuous.comp (continuous_fst.comp continuous_subtypeVal)).subtype_mk _
      continuous_invFun := ((e.symm.continuous.comp continuous_subtypeVal).prodMk ct).subtype_mk _ }
  · exact (congrArg GeneralLinearGroup.det (e.apply_symm_apply g.val)).trans (ht g).symm
  · intro x
    refine Subtype.ext (Prod.ext (e.symm_apply_apply _) (hi.injective ?_))
    exact (ht _).trans ((mem_finiteAdelicStarFiber_iff F).mp x.property)

/-- The matrix coordinate of the comparison is the restriction-of-scalars comparison. -/
@[simp]
theorem finiteAdelicStarEquiv_apply (x : finiteAdelicStarFiber F) :
    (finiteAdelicStarEquiv F x).val = finiteAdelicPointsEquiv F x.val.1 :=
  (rfl)

/-- The inverse comparison recovers the underlying Weil restriction point. -/
@[simp]
theorem finiteAdelicStarEquiv_symm_apply_fst (g : finiteAdelicStar F) :
    ((finiteAdelicStarEquiv F).symm g).val.1 = (finiteAdelicPointsEquiv F).symm g.val :=
  (rfl)

/-- The scalar coordinate of the inverse is the unique idele extending to the determinant. -/
@[simp]
theorem map_finiteAdelicStarEquiv_symm_apply_snd (g : finiteAdelicStar F) :
    Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F)
        ((finiteAdelicStarEquiv F).symm g).val.2 = g.val.det := by
  have h := (mem_finiteAdelicStarFiber_iff F).mp ((finiteAdelicStarEquiv F).symm g).property
  rw [finiteAdelicStarEquiv_symm_apply_fst, ContinuousMulEquiv.apply_symm_apply] at h
  exact h.symm

/-- Intersecting with `GL₂(F)` recovers exactly the matrices of rational determinant. -/
@[simp]
theorem comap_finiteAdelicStar :
    (finiteAdelicStar F).comap (GeneralLinearGroup.map (algebraMap F 𝔸ᶠ[F])) =
      detSubgroup (Fin 2) (Units.map (algebraMap ℚ F).toMonoidHom).range := by
  ext g
  rw [Subgroup.mem_comap, mem_finiteAdelicStar_iff, GeneralLinearGroup.map_det, mem_detSubgroup]
  exact units_map_algebraMap_mem_range_finiteAdeleExtension_iff ℚ F g.det

/-- Compact open levels of `G*` are precisely the traces of compact open levels of
`GL₂(𝔸ᶠ[F])`. -/
theorem isCompact_isOpen_iff_exists_comap (U : Subgroup (finiteAdelicStar F)) :
    IsCompact (U : Set (finiteAdelicStar F)) ∧ IsOpen (U : Set (finiteAdelicStar F)) ↔
      ∃ V : CompactOpenSubgroup (GL (Fin 2) 𝔸ᶠ[F]),
        V.toSubgroup.comap (finiteAdelicStar F).subtype = U := by
  constructor
  · rintro ⟨hc, ho⟩
    exact U.exists_compactOpenSubgroup_comap_eq hc ho Topology.IsInducing.subtypeVal
  · rintro ⟨V, rfl⟩
    exact ⟨OpenSubgroup.isCompact_comap_subtype (U := V.toOpenSubgroup) V.isCompact
      (isClosed_finiteAdelicStar F), V.isOpen.preimage continuous_subtypeVal⟩

end TauCeti.HilbertModular
