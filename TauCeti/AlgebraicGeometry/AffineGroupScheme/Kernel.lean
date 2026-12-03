/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic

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

/-- The affine kernel inclusion has trivial composite with the original morphism. -/
@[simp] theorem kernel_condition {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    kernelι f ≫ f = ObjectProperty.homMk 0 :=
  ObjectProperty.hom_ext _ (kernel.condition f.hom)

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
  let i : (Coord) ⋙ hopfSpec S ≅ (affineGroupSchemeProperty S).ι :=
    Functor.isoWhiskerLeft (Coord)
        (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso S).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (E).counitIso _ ≪≫ Functor.leftUnitor _
  have hn : (hopfSpec S).map ((Coord).map (g ≫ f)) ≫ i.hom.app H =
      i.hom.app L ≫ (g.hom ≫ f.hom) := i.hom.naturality (g ≫ f)
  have hz : g.hom ≫ f.hom = 0 ↔ (hopfSpec S).map ((Coord).map (g ≫ f)) = 0 := by
    constructor <;> intro h
    · apply (cancel_mono (i.hom.app H)).mp
      rw [hn, h, comp_zero, zero_comp]
    · apply (cancel_epi (i.hom.app L)).mp
      rw [← hn, h, zero_comp, comp_zero]
  rw [hz, ← comp_eq_unit_comp_counit_iff, Functor.map_comp]
  rw [← hopfSpec_map_counit_unit (R := R)]
  let := (hopfSpec.fullyFaithful (R := S)).faithful
  rw [Functor.map_injective_iff, ← unop_comp]
  exact ⟨congrArg Quiver.Hom.unop, fun h ↦ Quiver.Hom.unop_inj h⟩

/-- The coordinate map of `AffineGroupSchemeCat.kernelι` factors through the quotient
by the kernel Hopf ideal. -/
noncomputable def kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :=
  liftQuotient (kernelHopfIdeal ((Coord).map f).unop)
    ((Coord).map (AffineGroupSchemeCat.kernelι f)).unop
    ((comp_eq_zero_iff_kernelHopfIdeal_le f _).mp
      (congrArg (fun k ↦ k.hom) (kernel_condition f)))

/-- The quotient comparison factors the coordinate map of the affine kernel inclusion. -/
@[reassoc (attr := simp)] theorem kernelQuotientLift_fac
    {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    mkQuotient _ (kernelHopfIdeal ((Coord).map f).unop) ≫ kernelQuotientLift f =
      ((Coord).map (kernelι f)).unop := mkQuotient_comp_liftQuotient _ _ _

/-- The factorization `kernelQuotientLift` is an isomorphism by the kernel universal property. -/
instance isIso_kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    IsIso (kernelQuotientLift f) := by
  let J := kernelHopfIdeal ((Coord).map f).unop
  let Q := quotient _ J
  let q := mkQuotient _ J
  let ι := AffineGroupSchemeCat.kernelι f
  let j := ((Coord).map ι).unop
  let φ := kernelQuotientLift f
  have hφ : q ≫ φ = j := kernelQuotientLift_fac f
  let P := (E).functor.obj (op Q)
  let e : op Q ≅ (Coord).obj P := (E).unitIso.app (op Q)
  let k : P ⟶ G := (Coord).preimage (e.inv ≫ q.op)
  have hk : ((Coord).map k).unop = q ≫ e.inv.unop := by
    simp only [k, Functor.map_preimage, unop_comp, Quiver.Hom.unop_op]
  have hk₀ : k.hom ≫ f.hom = 0 := (comp_eq_zero_iff_kernelHopfIdeal_le f k).mpr (by
    rw [hk]
    intro x hx
    have hxq := (mkQuotient_eq_zero_iff _ J x).mpr (HopfIdeal.mem_toIdeal.mp hx)
    have hxe : e.inv.unop.hom (q.hom x) = 0 := by rw [hxq, map_zero]
    exact hxe)
  let l := AffineGroupSchemeCat.kernelLift k hk₀
  have hl : l ≫ ι = k := AffineGroupSchemeCat.kernelLift_ι k hk₀
  let ψ := ((Coord).map l).unop ≫ e.hom.unop
  have hψ : j ≫ ψ = q := by
    have hm := congrArg (fun t ↦ ((Coord).map t).unop) hl
    rw [Functor.map_comp, unop_comp, hk] at hm
    have he : e.inv.unop ≫ e.hom.unop = 𝟙 Q := by
      rw [← unop_comp, e.hom_inv_id, unop_id]
    dsimp only [j, ψ]
    rw [← Category.assoc, hm, Category.assoc, he, Category.comp_id]
  have : Epi j := inferInstanceAs (Epi (((Coord).map ι).unop))
  have hleft : φ ≫ ψ = 𝟙 _ := (cancel_epi q).mp (by
    rw [← Category.assoc, hφ, hψ, Category.comp_id])
  have hright : ψ ≫ φ = 𝟙 _ := (cancel_epi j).mp (by
    rw [← Category.assoc, hψ, hφ, Category.comp_id])
  exact ⟨⟨ψ, hleft, hright⟩⟩

end GroupScheme
end TauCeti
