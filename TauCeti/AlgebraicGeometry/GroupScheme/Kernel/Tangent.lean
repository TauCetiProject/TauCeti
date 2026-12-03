/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel

/-!
# Lie algebras of affine group-scheme kernels

`TauCeti.GroupScheme.lie_kernel_inclusion_eq_ker_differential` identifies the differential of
`kernel.ι` with the inclusion of the kernel of the differential, using the affine group-scheme
anti-equivalence and `TauCeti.CommHopfAlgCat.kernelLieEquiv`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti

universe u v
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
/-- The Lie algebra of an affine group scheme, realized as derivations at the counit
of its coordinate Hopf algebra with coefficients in the base algebra `B`. -/
abbrev LieAt (G : AffineGroupSchemeCat S) (B : Type v) [CommRing B] [Algebra R B] :=
  Derivation R ((Coord).obj G).unop (Bialgebra.CounitAlgebra R ((Coord).obj G).unop B)

/-- The differential at the identity of a homomorphism of affine group schemes. -/
noncomputable def differential {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    (B : Type v) [CommRing B] [Algebra R B] : G.LieAt B →ₗ⁅B⁆ H.LieAt B :=
  derivationCompLieHom ((Coord).map f).unop.hom

/-- `differential` acts by precomposition with the coordinate Hopf algebra map. -/
@[simp] theorem differential_apply {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    {B : Type v} [CommRing B] [Algebra R B] (d : G.LieAt B) :
    differential f B d = derivationCompLieHom ((Coord).map f).unop.hom d := by rfl
end AffineGroupSchemeCat

namespace GroupScheme

open TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

/-- The Hopf spectrum of a counit followed by a unit is the trivial homomorphism. -/
private theorem hopfSpec_map_counit_unit {A D : _root_.CommHopfAlgCat.{u} R} :
    (hopfSpec S).map (_root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom R D).comp (Bialgebra.counitBialgHom R A))).op = 0 := by
  apply Grp.hom_ext
  ext
  have hz : (0 : (hopfSpec S).obj (op D) ⟶ (hopfSpec S).obj (op A)).hom.hom =
      CategoryTheory.CartesianMonoidalCategory.toUnit ((hopfSpec S).obj (op D)).X ≫
        MonObj.one (X := ((hopfSpec S).obj (op A)).X) := rfl
  rw [hz]
  simp only [Over.comp_left, Over.toUnit_left, hopfSpec_obj_one_left]
  rw [hopfSpec_obj_X_hom, Category.assoc, ← Spec.map_comp_assoc]
  apply (conj_eqToHom_iff_heq _ _ (hopfSpec_obj_X_left R D) (hopfSpec_obj_X_left R A)).2
  exact heq_of_eq (hopfSpec_map_hom_hom_left _)

/-- A composite is trivial precisely when the second coordinate map kills the kernel ideal
of the first coordinate map. -/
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
private noncomputable def kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :=
  liftQuotient (kernelHopfIdeal ((Coord).map f).unop)
    ((Coord).map (AffineGroupSchemeCat.kernelι f)).unop
    ((comp_eq_zero_iff_kernelHopfIdeal_le f _).mp (kernel.condition f.hom))

/-- The factorization `kernelQuotientLift` is an isomorphism by the kernel universal property. -/
private theorem isIso_kernelQuotientLift {G H : AffineGroupSchemeCat S} (f : G ⟶ H) :
    IsIso (kernelQuotientLift f) := by
  let J := kernelHopfIdeal ((Coord).map f).unop
  let Q := quotient _ J
  let q := mkQuotient _ J
  let ι := AffineGroupSchemeCat.kernelι f
  let j := ((Coord).map ι).unop
  let φ := kernelQuotientLift f
  have hφ : q ≫ φ = j := mkQuotient_comp_liftQuotient _ _ _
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
  let l : P ⟶ AffineGroupSchemeCat.kernelObject f :=
    ObjectProperty.homMk (kernel.lift f.hom k.hom hk₀)
  have hl : l ≫ ι = k := by
    apply (affineGroupSchemeProperty S).ι.map_injective
    exact kernel.lift_ι f.hom k.hom hk₀
  let ψ := ((Coord).map l).unop ≫ e.hom.unop
  have hψ : j ≫ ψ = q := by
    have hm := congrArg (fun t ↦ ((Coord).map t).unop) hl
    rw [Functor.map_comp, unop_comp, hk] at hm
    have he : e.inv.unop ≫ e.hom.unop = 𝟙 Q := by
      rw [← unop_comp, e.hom_inv_id, unop_id]
    dsimp only [j, ψ]
    rw [← Category.assoc, hm, Category.assoc, he, Category.comp_id]
  have : Mono ι := (affineGroupSchemeProperty S).ι.mono_of_mono_map
    (inferInstanceAs (Mono (kernel.ι f.hom)))
  have : Epi j := inferInstanceAs (Epi (((Coord).map ι).unop))
  have hleft : φ ≫ ψ = 𝟙 _ := (cancel_epi q).mp (by
    rw [← Category.assoc, hφ, hψ, Category.comp_id])
  have hright : ψ ≫ φ = 𝟙 _ := (cancel_epi j).mp (by
    rw [← Category.assoc, hψ, hφ, Category.comp_id])
  exact ⟨⟨ψ, hleft, hright⟩⟩

/-- The Lie algebra of the scheme-theoretic kernel of `f` is the kernel of its differential,
without a smoothness hypothesis (Milne, *Algebraic Groups*, 10.14). -/
noncomputable def kernelLieEquiv {G H : AffineGroupSchemeCat S} (f : G ⟶ H)
    (B : Type v) [CommRing B] [Algebra R B] :
    (AffineGroupSchemeCat.kernelObject f).LieAt B ≃ₗ⁅B⁆
      LieHom.ker (AffineGroupSchemeCat.differential f B) := by
  let φ := kernelQuotientLift f
  have : IsIso φ := isIso_kernelQuotientLift f
  let d := derivationCompLieHom (B := B) φ.hom
  let dInv := derivationCompLieHom (B := B) (inv φ).hom
  have h₁ : dInv.comp d = LieHom.id := by
    rw [← derivationCompLieHom_comp]
    have h := congrArg _root_.CommHopfAlgCat.Hom.hom (IsIso.inv_hom_id φ)
    exact (congrArg (derivationCompLieHom (B := B)) h).trans derivationCompLieHom_id
  have h₂ : d.comp dInv = LieHom.id := by
    rw [← derivationCompLieHom_comp]
    have h := congrArg _root_.CommHopfAlgCat.Hom.hom (IsIso.hom_inv_id φ)
    exact (congrArg (derivationCompLieHom (B := B)) h).trans derivationCompLieHom_id
  exact (LieEquiv.ofBijective d ⟨Function.LeftInverse.injective (fun x ↦
    congrArg (fun h ↦ h x) h₁), Function.RightInverse.surjective (fun x ↦
    congrArg (fun h ↦ h x) h₂)⟩).trans (CommHopfAlgCat.kernelLieEquiv _)

/-- The comparison `kernelLieEquiv` commutes with the inclusion into the source Lie algebra. -/
@[simp] theorem lie_kernel_inclusion_eq_ker_differential {G H : AffineGroupSchemeCat S}
    (f : G ⟶ H) (B : Type v) [CommRing B] [Algebra R B] :
    (LieHom.ker (AffineGroupSchemeCat.differential f B)).incl.comp
        (kernelLieEquiv f B).toLieHom =
      AffineGroupSchemeCat.differential (AffineGroupSchemeCat.kernelι f) B := by
  let p := ((Coord).map f).unop
  let J := kernelHopfIdeal p
  let φ := kernelQuotientLift f
  let j := ((Coord).map (AffineGroupSchemeCat.kernelι f)).unop
  have hφ : mkQuotient _ J ≫ φ = j := mkQuotient_comp_liftQuotient _ _ _
  have hd : (derivationCompLieHom (B := B) (mkQuotient _ J).hom).comp
      (derivationCompLieHom (B := B) φ.hom) = derivationCompLieHom (B := B) j.hom := by
    rw [← derivationCompLieHom_comp]
    exact congrArg (derivationCompLieHom (B := B))
      (congrArg _root_.CommHopfAlgCat.Hom.hom hφ)
  ext x : 1
  refine (kernelLieEquiv_apply_coe (B := B) p (derivationCompLieHom φ.hom x)).trans ?_
  simpa only [LieHom.comp_apply, HopfIdeal.quotientLieHom_apply, hom_mkQuotient,
    AffineGroupSchemeCat.differential_apply, derivationCompLieHom_apply, J, p, j] using
    congrArg (fun h ↦ h x) hd

end GroupScheme
end TauCeti
