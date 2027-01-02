/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Character.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Continuous
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Smooth.Dual.Basic

/-!
# Functoriality of geometric character groups

A morphism of commutative Hopf algebras sends group-like elements to group-like elements after
extension to an algebraic closure. This gives a morphism between geometric character groups. The
map is equivariant for the absolute-Galois actions because scalar extension applies the Hopf map
only to the second tensor factor.

The resulting additive maps assemble the geometric character groups into a functor from
commutative Hopf algebras to integral representations of the absolute Galois group. Restricting
this functor to coordinate rings of tori is the character-lattice functor used in Galois descent.

## Main declarations

* `TauCeti.CommHopfAlgCat.geometricCharacterMap`: the map on geometric characters induced by a
  Hopf-algebra morphism.
* `TauCeti.CommHopfAlgCat.geometricCharacterMap_injective_of_injective`: that map is injective if
  the morphism is.
* `TauCeti.CommHopfAlgCat.geometricCharacterMap_quotientMap_injective`: the pullback of characters
  to the inverse image of a closed subgroup is injective.
* `TauCeti.CommHopfAlgCat.geometricCharacterMap_groupLikeBaseChange`: that map extends the map on
  characters defined over the ground field.
* `TauCeti.CommHopfAlgCat.additiveCharacterMap`: its integral-linear additive form.
* `TauCeti.CommHopfAlgCat.additiveCharacterLinearEquiv`: the integral-linear equivalence induced by
  an isomorphism of Hopf algebras.
* `TauCeti.CommHopfAlgCat.geometricCharacterRepresentation`: the absolute-Galois representation
  on geometric characters.
* `TauCeti.CommHopfAlgCat.characterDualRepresentation`: the contragredient representation on
  integral functionals on geometric characters. If the characters are finitely generated, then the
  stabilizers are open (`TauCeti.CommHopfAlgCat.isOpen_stabilizer_characterDualRepresentation`).
* `TauCeti.CommHopfAlgCat.geometricCharacterFunctor`: functoriality of that representation.

## References

See J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti

universe u

namespace CommHopfAlgCat

variable {k : Type u} [Field k]

/-- A morphism of commutative Hopf algebras induces a homomorphism of their geometric character
groups by scalar extension and restriction to group-like elements. -/
noncomputable def geometricCharacterMap {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) :
    geometricCharacterGroup H →* geometricCharacterGroup K :=
  MultiplicativeType.characterMap (AlgebraicClosure k) f.hom

/-- The value underlying the image of a geometric character is obtained by applying the
base-changed Hopf-algebra morphism. -/
@[simp]
theorem val_geometricCharacterMap {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
    (x : geometricCharacterGroup H) :
    (geometricCharacterMap f x).val =
      (baseChangeMap (K := AlgebraicClosure k) f).hom x.val := by
  rw [geometricCharacterMap, MultiplicativeType.val_characterMap_apply, hom_baseChangeMap]

/-- The geometric character map is `BialgHom.mapGroupLike` of the base-changed morphism. -/
theorem geometricCharacterMap_eq_mapGroupLike {H K : _root_.CommHopfAlgCat.{u} k}
    (f : H ⟶ K) :
    geometricCharacterMap f =
      (baseChangeMap (K := AlgebraicClosure k) f).hom.mapGroupLike := by
  ext x
  rw [val_geometricCharacterMap, BialgHom.val_mapGroupLike]

/-- An injective morphism of Hopf algebras, such as the coordinate map of a faithfully flat
homomorphism of affine groups, is injective on geometric characters. -/
theorem geometricCharacterMap_injective_of_injective {H K : _root_.CommHopfAlgCat.{u} k}
    {f : H ⟶ K} (hf : Function.Injective f.hom) : Function.Injective (geometricCharacterMap f) := by
  rw [geometricCharacterMap_eq_mapGroupLike]
  exact BialgHom.mapGroupLike_injective (baseChangeMap_injective f hf)

/-- **The pullback of characters to an inverse image is injective.** Let `Spec K → Spec H` be
faithfully flat, and let `T` be the inverse image in `Spec K` of a closed subgroup `S` of `Spec H`.
Then every geometric character of `S` is determined by its pullback to `T`. -/
theorem geometricCharacterMap_quotientMap_injective {H K : _root_.CommHopfAlgCat.{u} k} {f : H ⟶ K}
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat) {J : HopfIdeal k H} {I : HopfIdeal k K}
    (h : J.map f.hom = I) :
    Function.Injective (geometricCharacterMap (CommHopfAlgCat.quotientMap J I f h.le)) :=
  geometricCharacterMap_injective_of_injective
    (isShortExact_quotientMap_of_map_eq hf h).faithfullyFlat.injective

/-- The map on geometric characters induced by a Hopf-algebra morphism extends the map on
characters defined over the ground field. -/
@[simp]
theorem geometricCharacterMap_groupLikeBaseChange {H K : _root_.CommHopfAlgCat.{u} k}
    (f : H ⟶ K) (g : _root_.GroupLike k H) :
    geometricCharacterMap f (groupLikeBaseChange g) =
      groupLikeBaseChange (f.hom.mapGroupLike g) := by
  apply _root_.GroupLike.val_injective
  rw [val_geometricCharacterMap, val_groupLikeBaseChange, baseChangeMap_apply_tmul,
    val_groupLikeBaseChange, BialgHom.val_mapGroupLike]

/-- The map on geometric characters commutes with the absolute-Galois action. -/
@[simp]
theorem geometricCharacterMap_smul {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
    (sigma : Field.absoluteGaloisGroup k) (x : geometricCharacterGroup H) :
    geometricCharacterMap f (sigma • x) = sigma • geometricCharacterMap f x :=
  -- Expose the algebra equivalence behind Mathlib's opaque absolute-Galois-group wrapper.
  MultiplicativeType.characterMap_smul (AlgebraicClosure k) f.hom
    (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from sigma) x

/-- Mapping geometric characters along an identity morphism is the identity. -/
@[simp]
theorem geometricCharacterMap_id (H : _root_.CommHopfAlgCat.{u} k) :
    geometricCharacterMap (𝟙 H) = MonoidHom.id (geometricCharacterGroup H) := by
  have h : (𝟙 H : H ⟶ H).hom = _root_.BialgHom.id k H :=
    _root_.BialgHom.coe_toAlgHom_injective <| by
      rw [_root_.CommHopfAlgCat.hom_id, BialgHom.id_toAlgHom]
  rw [geometricCharacterMap, h, MultiplicativeType.characterMap_id]

/-- Mapping geometric characters respects composition of Hopf-algebra morphisms. -/
@[simp]
theorem geometricCharacterMap_comp {H K L : _root_.CommHopfAlgCat.{u} k}
    (f : H ⟶ K) (g : K ⟶ L) :
    geometricCharacterMap (f ≫ g) = (geometricCharacterMap g).comp (geometricCharacterMap f) := by
  rw [geometricCharacterMap, _root_.CommHopfAlgCat.hom_comp, MultiplicativeType.characterMap_comp,
    geometricCharacterMap, geometricCharacterMap]

/-- The integral-linear map on additive geometric character groups induced by a Hopf-algebra
morphism. -/
noncomputable def additiveCharacterMap {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) :
    additiveCharacterGroup H →ₗ[ℤ] additiveCharacterGroup K :=
  (geometricCharacterMap f).toAdditive.toIntLinearMap

/-- Passing to the underlying multiplicative character identifies `additiveCharacterMap` with
`geometricCharacterMap`. -/
@[simp]
theorem toMul_additiveCharacterMap {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
    (x : additiveCharacterGroup H) :
    (additiveCharacterMap f x).toMul = geometricCharacterMap f x.toMul :=
  by
    rw [additiveCharacterMap]
    -- `toIntLinearMap` preserves the underlying additive map definitionally; it has no
    -- pointwise projection lemma specialized to the `Additive` wrapper.
    rfl

/-- The multiplicative character underlying `additiveCharacterMap f x` is the image of that of `x`
under the scalar extension of `f` to the algebraic closure. -/
theorem toMul_additiveCharacterMap_eq_mapGroupLike {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
    (x : additiveCharacterGroup H) :
    (additiveCharacterMap f x).toMul =
      (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
        f.hom).mapGroupLike x.toMul := by
  rw [toMul_additiveCharacterMap, geometricCharacterMap_eq_mapGroupLike, hom_baseChangeMap]

/-- The additive character map is equivariant for the absolute-Galois action. -/
@[simp]
theorem additiveCharacterMap_smul {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
    (sigma : Field.absoluteGaloisGroup k) (x : additiveCharacterGroup H) :
    additiveCharacterMap f (sigma • x) = sigma • additiveCharacterMap f x := by
  apply Additive.toMul.injective
  simp only [toMul_additiveCharacterMap, toMul_smul, geometricCharacterMap_smul]

/-- The additive character map of an identity morphism is the identity linear map. -/
@[simp]
theorem additiveCharacterMap_id (H : _root_.CommHopfAlgCat.{u} k) :
    additiveCharacterMap (𝟙 H) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  rw [toMul_additiveCharacterMap, geometricCharacterMap_id, MonoidHom.id_apply,
    LinearMap.id_apply]

/-- Additive character maps respect composition of Hopf-algebra morphisms. -/
@[simp]
theorem additiveCharacterMap_comp {H K L : _root_.CommHopfAlgCat.{u} k}
    (f : H ⟶ K) (g : K ⟶ L) :
    additiveCharacterMap (f ≫ g) = additiveCharacterMap g ∘ₗ additiveCharacterMap f := by
  apply LinearMap.ext
  intro x
  apply Additive.toMul.injective
  rw [toMul_additiveCharacterMap, LinearMap.comp_apply, toMul_additiveCharacterMap,
    toMul_additiveCharacterMap, geometricCharacterMap_comp, MonoidHom.comp_apply]

/-- An isomorphism of commutative Hopf algebras induces an integral-linear equivalence of their
additive geometric character groups. -/
noncomputable def additiveCharacterLinearEquiv {H K : _root_.CommHopfAlgCat.{u} k} (e : H ≅ K) :
    additiveCharacterGroup H ≃ₗ[ℤ] additiveCharacterGroup K :=
  LinearEquiv.ofLinearMap (additiveCharacterMap e.hom) (additiveCharacterMap e.inv)
    (by rw [← additiveCharacterMap_comp, e.inv_hom_id, additiveCharacterMap_id])
    (by rw [← additiveCharacterMap_comp, e.hom_inv_id, additiveCharacterMap_id])

/-- The forward map of `additiveCharacterLinearEquiv e` is the additive character map of
`e.hom`. -/
@[simp]
theorem additiveCharacterLinearEquiv_apply {H K : _root_.CommHopfAlgCat.{u} k} (e : H ≅ K)
    (x : additiveCharacterGroup H) :
    additiveCharacterLinearEquiv e x = additiveCharacterMap e.hom x := by
  rw [additiveCharacterLinearEquiv, LinearEquiv.coe_ofLinearMap]

/-- The inverse map of `additiveCharacterLinearEquiv e` is the additive character map of
`e.inv`. -/
@[simp]
theorem additiveCharacterLinearEquiv_symm_apply {H K : _root_.CommHopfAlgCat.{u} k} (e : H ≅ K)
    (x : additiveCharacterGroup K) :
    (additiveCharacterLinearEquiv e).symm x = additiveCharacterMap e.inv x := by
  rw [additiveCharacterLinearEquiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap]

/-- The geometric character group as an integral representation of the absolute Galois group. -/
noncomputable abbrev geometricCharacterRepresentation (H : _root_.CommHopfAlgCat.{u} k) :
    Rep.{u} ℤ (Field.absoluteGaloisGroup k) :=
  Rep.ofMulDistribMulAction (Field.absoluteGaloisGroup k) (geometricCharacterGroup H)

/-- The integral representation attached to the Galois action on geometric characters, which is the
action map of `TauCeti.CommHopfAlgCat.geometricCharacterRepresentation`, is the scalar action on
additive characters. -/
theorem ofMulDistribMulAction_geometricCharacterGroup_apply_apply (H : _root_.CommHopfAlgCat.{u} k)
    (sigma : Field.absoluteGaloisGroup k) (x : additiveCharacterGroup H) :
    Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
      (geometricCharacterGroup H) sigma x = sigma • x := by
  rw [Representation.ofMulDistribMulAction_apply_apply, ← toMul_smul, ofMul_toMul]

/-- The Galois action of `geometricCharacterRepresentation H` is the scalar action on additive
characters. -/
theorem geometricCharacterRepresentation_ρ_apply_apply (H : _root_.CommHopfAlgCat.{u} k)
    (sigma : Field.absoluteGaloisGroup k) (x : additiveCharacterGroup H) :
    (geometricCharacterRepresentation H).ρ sigma x = sigma • x := by
  rw [Rep.ofMulDistribMulAction_ρ_apply_apply, ← toMul_smul, ofMul_toMul]

/-- The contragredient action of the absolute Galois group on the integral functionals on the
geometric characters. For a torus these functionals are the geometric cocharacters; see
`TauCeti.MultiplicativeTypeCommHopfAlgCat.cocharacterLatticeLinearEquivDual`. -/
noncomputable def characterDualRepresentation (H : _root_.CommHopfAlgCat.{u} k) :
    Representation ℤ (Field.absoluteGaloisGroup k) (Module.Dual ℤ (additiveCharacterGroup H)) :=
  (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
    (geometricCharacterGroup H)).dual

/-- `characterDualRepresentation H` is the contragredient of
`geometricCharacterRepresentation H`. -/
theorem characterDualRepresentation_eq_dual (H : _root_.CommHopfAlgCat.{u} k) :
    characterDualRepresentation H = (geometricCharacterRepresentation H).ρ.dual := by
  ext sigma mu x
  rw [characterDualRepresentation, Representation.dual_apply_apply,
    ofMulDistribMulAction_geometricCharacterGroup_apply_apply,
    ← geometricCharacterRepresentation_ρ_apply_apply]
  -- By definition, but not for `rw`, the carrier of `geometricCharacterRepresentation H` is
  -- `additiveCharacterGroup H`.
  exact (Representation.dual_apply_apply (geometricCharacterRepresentation H).ρ sigma mu x).symm

/-- The Galois group acts on functionals through the inverse action on characters. -/
@[simp]
theorem characterDualRepresentation_apply_apply (H : _root_.CommHopfAlgCat.{u} k)
    (sigma : Field.absoluteGaloisGroup k) (mu : Module.Dual ℤ (additiveCharacterGroup H))
    (x : additiveCharacterGroup H) :
    characterDualRepresentation H sigma mu x = mu (sigma⁻¹ • x) := by
  rw [characterDualRepresentation, Representation.dual_apply_apply,
    ofMulDistribMulAction_geometricCharacterGroup_apply_apply]

/-- Pulling functionals back along the character map of a morphism is equivariant. -/
theorem characterDualRepresentation_comp_additiveCharacterMap
    {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) (sigma : Field.absoluteGaloisGroup k)
    (mu : Module.Dual ℤ (additiveCharacterGroup K)) :
    characterDualRepresentation H sigma (mu ∘ₗ additiveCharacterMap f) =
      characterDualRepresentation K sigma mu ∘ₗ additiveCharacterMap f := by
  ext x
  simp

/-- If the group of geometric characters is finitely generated, for instance for an affine group of
finite type, then every integral functional on it has an open stabilizer in the absolute Galois
group. For a torus this says that every cocharacter is defined over a finite extension. -/
theorem isOpen_stabilizer_characterDualRepresentation (H : _root_.CommHopfAlgCat.{u} k)
    [Module.Finite ℤ (additiveCharacterGroup H)] (mu : Module.Dual ℤ (additiveCharacterGroup H)) :
    IsOpen ((characterDualRepresentation H).stabilizer mu : Set (Field.absoluteGaloisGroup k)) := by
  have : (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
      (geometricCharacterGroup H)).IsSmooth := ⟨fun x ↦ by
    convert stabilizer_additiveGroupLike_isOpen x using 1
    ext sigma
    rw [SetLike.mem_coe, SetLike.mem_coe, Representation.mem_stabilizer,
      MulAction.mem_stabilizer_iff, ofMulDistribMulAction_geometricCharacterGroup_apply_apply]⟩
  rw [characterDualRepresentation, ← Representation.mem_smoothVectors_iff,
    Representation.smoothVectors_dual_eq_top]
  exact Subrepresentation.mem_top

/-- The additive character map bundled as an intertwining map between the geometric-character
representations. -/
private noncomputable def additiveCharacterIntertwiningMap
    {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) :
    (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
      (geometricCharacterGroup H)).IntertwiningMap
        (Representation.ofMulDistribMulAction (Field.absoluteGaloisGroup k)
          (geometricCharacterGroup K)) where
  __ := additiveCharacterMap f
  isIntertwining' := fun sigma ↦ by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply,
      ofMulDistribMulAction_geometricCharacterGroup_apply_apply] using
      additiveCharacterMap_smul f sigma x

@[simp]
private theorem additiveCharacterIntertwiningMap_apply
    {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) (x : additiveCharacterGroup H) :
    additiveCharacterIntertwiningMap f x = additiveCharacterMap f x :=
  rfl

/-- The equivariant morphism of geometric-character representations induced by a Hopf-algebra
morphism. -/
noncomputable def geometricCharacterRepresentationMap
    {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) :
    geometricCharacterRepresentation H ⟶ geometricCharacterRepresentation K :=
  Rep.ofHom (additiveCharacterIntertwiningMap f)

/-- Evaluation of the representation morphism induced on geometric characters. -/
@[simp]
theorem geometricCharacterRepresentationMap_hom_apply
    {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) (x : additiveCharacterGroup H) :
    (geometricCharacterRepresentationMap f).hom x = additiveCharacterMap f x :=
  by
    have hhom : (geometricCharacterRepresentationMap f).hom =
        additiveCharacterIntertwiningMap f := by
      rw [geometricCharacterRepresentationMap]
      exact Rep.hom_ofHom (additiveCharacterIntertwiningMap f)
    exact (congrArg (fun q ↦ q x) hhom).trans (additiveCharacterIntertwiningMap_apply f x)

/-- If every Galois-equivariant homomorphism of geometric character groups is induced by a
Hopf-algebra morphism, then so is every morphism of geometric-character representations. -/
theorem geometricCharacterRepresentationMap_surjective_of_exists_geometricCharacterMap_eq
    {H K : _root_.CommHopfAlgCat.{u} k}
    (h : ∀ q : geometricCharacterGroup H →* geometricCharacterGroup K,
      (∀ (sigma : Field.absoluteGaloisGroup k) x, q (sigma • x) = sigma • q x) →
        ∃ g : H ⟶ K, geometricCharacterMap g = q) :
    Function.Surjective (geometricCharacterRepresentationMap (H := H) (K := K)) := by
  intro f
  -- Normalize the representation carrier to the additive character group for scalar inference.
  dsimp only [geometricCharacterRepresentation, Rep.ofMulDistribMulAction] at f
  let q : geometricCharacterGroup H →* geometricCharacterGroup K :=
    MonoidHom.toAdditive.symm f.hom.toLinearMap.toAddMonoidHom
  have hq (sigma : Field.absoluteGaloisGroup k) x : q (sigma • x) = sigma • q x := by
    have hx := Representation.IntertwiningMap.isIntertwining _ _ f.hom sigma
      (Additive.ofMul (α := geometricCharacterGroup H) x)
    simpa only [q, MonoidHom.toAdditive_symm_apply_apply, LinearMap.toAddMonoidHom_coe,
      Representation.IntertwiningMap.toLinearMap_apply,
      Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul] using
        congrArg (Additive.toMul (α := geometricCharacterGroup K)) hx
  -- Evaluate `q` through the type tags rather than by unfolding them.
  have hq_apply (x : additiveCharacterGroup H) :
      q x.toMul = Additive.toMul (α := geometricCharacterGroup K) (f.hom x) := by
    simp only [q, MonoidHom.toAdditive_symm_apply_apply, LinearMap.toAddMonoidHom_coe,
      Representation.IntertwiningMap.toLinearMap_apply, ofMul_toMul]
  obtain ⟨g, hg⟩ := h q hq
  refine ⟨g, ?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  have hx := geometricCharacterRepresentationMap_hom_apply g x
  apply (Additive.toMul (α := geometricCharacterGroup K)).injective
  exact (congrArg Additive.toMul hx).trans
    ((toMul_additiveCharacterMap g x).trans ((DFunLike.congr_fun hg x.toMul).trans (hq_apply x)))

/-- Geometric character groups and their absolute-Galois actions are functorial in the
coordinate Hopf algebra. -/
noncomputable def geometricCharacterFunctor :
    _root_.CommHopfAlgCat.{u} k ⥤ Rep.{u} ℤ (Field.absoluteGaloisGroup k) where
  obj := geometricCharacterRepresentation
  map := geometricCharacterRepresentationMap
  map_id H := by
    apply Rep.hom_ext
    simp only [geometricCharacterRepresentationMap, Rep.hom_id]
    exact Representation.IntertwiningMap.ext (additiveCharacterMap_id H)
  map_comp f g := by
    apply Rep.hom_ext
    simp only [geometricCharacterRepresentationMap]
    exact Representation.IntertwiningMap.ext (additiveCharacterMap_comp f g)

/-- The object part of `geometricCharacterFunctor` is the geometric-character representation. -/
@[simp]
theorem geometricCharacterFunctor_obj (H : _root_.CommHopfAlgCat.{u} k) :
    (geometricCharacterFunctor (k := k)).obj H = geometricCharacterRepresentation H := by
  rw [geometricCharacterFunctor]

/-- The morphism part of `geometricCharacterFunctor` is the induced equivariant character map. -/
@[simp]
theorem geometricCharacterFunctor_map {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K) :
    (geometricCharacterFunctor (k := k)).map f =
      eqToHom (geometricCharacterFunctor_obj H) ≫ geometricCharacterRepresentationMap f ≫
        eqToHom (geometricCharacterFunctor_obj K).symm :=
  by
    -- The displayed transports are definitionally identities; their equality proofs are
    -- propositionally irrelevant, and no public category lemma exposes this constructor equality.
    rfl

end CommHopfAlgCat

end TauCeti
