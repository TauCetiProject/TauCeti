/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel

/-!
# Affine kernels and their coordinate Hopf algebras

`AffineGroupSchemeCat.kernelObject` is the group-scheme kernel with its affineness proof.
`GroupScheme.kernelQuotientLift` identifies its coordinates with the Hopf quotient by
the extended augmentation ideal, using the coordinate anti-equivalence.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

universe u
variable {R : Type u} [CommRing R]

local notation "S" => CommRingCat.of R
local notation "E" => commHopfAlgCatOpEquivAffineGroupSchemeCat S
local notation "Coord" => CategoryTheory.Equivalence.inverse E

namespace AffineGroupSchemeCat

/-- The categorical kernel in group schemes is affine when the source and target are affine. -/
noncomputable abbrev kernelObject {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    AffineGroupSchemeCat S :=
  ⟨kernel f.hom, (affineGroupSchemeProperty_iff _).mpr
    (IsAffine.of_isPullback (GroupScheme.isPullback_kernel_left f.hom))⟩

/-- The affine group scheme inclusion of `kernelObject` into the source. -/
noncomputable abbrev kernelι {G H : AffineGroupSchemeCat S} (f : G ⟶ H) : kernelObject f ⟶ G :=
  ObjectProperty.homMk (kernel.ι f.hom)

/-- An affine morphism with trivial composite through `f` lifts to the affine kernel. -/
noncomputable def kernelLift {G H L : AffineGroupSchemeCat S} {f : G ⟶ H} (g : L ⟶ G)
    (h : g.hom ≫ f.hom = 0) : L ⟶ kernelObject f :=
  ObjectProperty.homMk (kernel.lift f.hom g.hom h)

/-- The affine kernel lift factors the given morphism through the inclusion. -/
@[reassoc (attr := simp)] theorem kernelLift_ι {G H L : AffineGroupSchemeCat S}
    {f : G ⟶ H} (g : L ⟶ G) (h : g.hom ≫ f.hom = 0) : kernelLift g h ≫ kernelι f = g :=
  (affineGroupSchemeProperty S).ι.map_injective (kernel.lift_ι f.hom g.hom h)

/-- Factorizations through the affine kernel are unique, by cancellation of its inclusion. -/
instance {G H : AffineGroupSchemeCat S} (f : G ⟶ H) : Mono (kernelι f) :=
  (affineGroupSchemeProperty S).ι.mono_of_mono_map (inferInstanceAs (Mono (kernel.ι f.hom)))

end AffineGroupSchemeCat

namespace GroupScheme

open TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat
open AffineGroupSchemeCat

/-- A composite is trivial precisely when the second coordinate map annihilates the extension of
the augmentation ideal along the first coordinate map. -/
theorem comp_eq_zero_iff_kernelHopfIdeal_le {G H L : AffineGroupSchemeCat S}
    (f : G ⟶ H) (g : L ⟶ G) :
    g.hom ≫ f.hom = 0 ↔
      (kernelHopfIdeal ((Coord).map f).unop).toIdeal ≤
        RingHom.ker ((Coord).map g).unop.hom.toAlgHom.toRingHom := by
  let i := commHopfAlgCatOpEquivAffineGroupSchemeCat.inverseCompHopfSpecIso S
  have hn : (hopfSpec S).map ((Coord).map (g ≫ f)) ≫ i.hom.app H =
      i.hom.app L ≫ (g.hom ≫ f.hom) := i.hom.naturality (g ≫ f)
  have hz : g.hom ≫ f.hom = 0 ↔ (hopfSpec S).map ((Coord).map (g ≫ f)) = 0 := by
    constructor <;> intro h
    · apply (cancel_mono (i.hom.app H)).mp
      rw [hn, h, comp_zero, zero_comp]
    · apply (cancel_epi (i.hom.app L)).mp
      rw [← hn, h, zero_comp, comp_zero]
  rw [hz, ← comp_eq_unit_comp_counit_iff, Functor.map_comp]
  rw [← hopfSpec_map_unitBialgHom_comp_counitBialgHom_eq_zero (R := R)]
  let := (hopfSpec.fullyFaithful (R := S)).faithful
  rw [Functor.map_injective_iff, ← unop_comp]
  exact ⟨congrArg Quiver.Hom.unop, fun h ↦ Quiver.Hom.unop_inj h⟩

/-- The coordinate map of `AffineGroupSchemeCat.kernelι` factors through the quotient
by the kernel Hopf ideal. -/
noncomputable def kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    quotient _ (kernelHopfIdeal ((Coord).map f).unop) ⟶ ((Coord).obj (kernelObject f)).unop :=
  liftQuotient (kernelHopfIdeal ((Coord).map f).unop)
    ((Coord).map (AffineGroupSchemeCat.kernelι f)).unop
    ((comp_eq_zero_iff_kernelHopfIdeal_le f _).mp (by
      simpa only [ObjectProperty.homMk_hom] using kernel.condition f.hom))

/-- The quotient comparison factors the coordinate map of the affine kernel inclusion. -/
@[reassoc (attr := simp)] theorem kernelQuotientLift_fac
    {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    mkQuotient _ (kernelHopfIdeal ((Coord).map f).unop) ≫ kernelQuotientLift f =
      ((Coord).map (kernelι f)).unop := mkQuotient_comp_liftQuotient _ _ _

/-- The factorization `kernelQuotientLift` is an isomorphism by the kernel universal property. -/
instance isIso_kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    IsIso (kernelQuotientLift f) := by
  let F := hopfSpec S
  let i := commHopfAlgCatOpEquivAffineGroupSchemeCat.inverseCompHopfSpecIso S
  let K := kernelObject f
  let φ := ((Coord).map f).unop
  let q := mkQuotient _ (kernelHopfIdeal φ)
  have hn {X Y : AffineGroupSchemeCat S} (g : X ⟶ Y) :
      F.map ((Coord).map g) ≫ i.hom.app Y = i.hom.app X ≫ g.hom :=
    i.hom.naturality g
  have hK : IsPullback (F.map ((Coord).map (kernelι f)))
      (0 : F.obj ((Coord).obj K) ⟶ Grp.trivial _)
      (F.map ((Coord).map f)) (0 : Grp.trivial _ ⟶ F.obj ((Coord).obj H)) :=
    (GroupScheme.isPullback_kernel f.hom).of_iso' (i.app K) (i.app G) (Iso.refl _) (i.app H)
      (hn (kernelι f)).symm (by simp) (hn f).symm (by simp)
  have hQ : IsPullback (F.map q.op)
      (0 : F.obj (op (quotient _ (kernelHopfIdeal φ))) ⟶ Grp.trivial _)
      (F.map ((Coord).map f)) (0 : Grp.trivial _ ⟶ F.obj ((Coord).obj H)) := by
    simpa only [F, q, φ, kernelSpecι_def, quotientSpecι_def, Quiver.Hom.op_unop] using
      isPullback_kernelSpec φ
  let e := hK.isoIsPullback _ _ hQ
  have he : F.map (kernelQuotientLift f).op = e.hom := by
    apply hQ.hom_ext
    · rw [IsPullback.isoIsPullback_hom_fst, ← F.map_comp, ← op_comp,
        kernelQuotientLift_fac, Quiver.Hom.op_unop]
    · simp only [comp_zero]
  let ff := hopfSpec.fullyFaithful (R := S)
  have he' : (kernelQuotientLift f).op = (ff.preimageIso e).hom :=
    ff.map_injective (he.trans (ff.map_preimage e.hom).symm)
  have : IsIso (kernelQuotientLift f).op := by
    rw [he']
    infer_instance
  exact isIso_of_op (kernelQuotientLift f)

end GroupScheme
end TauCeti
