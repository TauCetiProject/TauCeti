/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.VectorExtension.OfTwoCocycle
public import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Product
public import TauCeti.Algebra.AlgebraicGroup.VectorExtension.Section

/-!
# Classification of vector extensions by their factor sets

Let `Q` be an affine group over a commutative ring `R`, with coordinate Hopf algebra `D`, acting
linearly on the vector group `𝕍 = Spec (Sym P)` of a finite projective module `P` through a
comodule structure on `P*` over `D`. An extension `1 → 𝕍 → G → Q → 1` inducing this action is
given on coordinate Hopf algebras by `p : D → O(G)` and `i : O(G) → Sym P`
(`TauCeti.CommHopfAlgCat.IsShortExact`). A regular section `s` of `G → Q` has a factor set
`TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSet`, a regular two-cocycle of `Q` with
coefficients in `P*`, and the factor sets of the regular sections of `G` form one cohomology
class (`TauCeti.CommHopfAlgCat.IsShortExact.exists_vectorFactorSet_eq_iff`).

This file proves that this class determines the extension. An isomorphism of extensions is an
isomorphism of the middle groups that commutes with the projections onto `Q` and with the
inclusions of `𝕍`.

* Two extensions with regular sections that have the same factor set are isomorphic, by the
  isomorphism `TauCeti.CommHopfAlgCat.IsShortExact.isoOfVectorFactorSetEq`, which is the identity
  in the product coordinates `(v, g) ↦ i(v) · s(g)` of the two sections. It carries one section
  to the other, and it is the only morphism of extensions that does
  (`TauCeti.CommHopfAlgCat.IsShortExact.eq_isoOfVectorFactorSetEq_hom`).
* Two extensions are isomorphic exactly when the factor sets of their regular sections differ
  by a coboundary
  (`TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_iff_exists_vectorFactorSet_eq_add`).
* Every extension is isomorphic to the vector extension `CommHopfAlgCat.vectorExtension` of some
  normalized regular two-cocycle
  (`TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_vectorExtension`, an existence statement).
  For a given regular section `s` that preserves the identity, the isomorphism
  `isoOfVectorFactorSetEq` identifies the extension with the vector extension of the factor set
  of `s`. The vector extensions of two normalized cocycles `c` and `c'` are isomorphic exactly
  when `c' - c` is a coboundary (`CommHopfAlgCat.exists_vectorExtension_iso_iff`).
* The class of the factor sets in the second cohomology
  `TauCeti.Comodule.Cohomology.cohomology R D P* 2` of the Hochschild complex is
  `TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSetClass`. Two extensions are isomorphic
  exactly when their classes are equal
  (`TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_iff_vectorFactorSetClass_eq`), and every
  class is the class of a vector extension
  (`CommHopfAlgCat.exists_vectorFactorSetClass_vectorExtension_eq`).

So the class is a bijection from the isomorphism classes of the extensions of `Q` by `𝕍`
inducing the given action onto the second cohomology of the Hochschild complex.

## Main declarations

* `TauCeti.CommHopfAlgCat.IsShortExact.isoOfVectorFactorSetEq`: the isomorphism of two vector
  extensions whose regular sections have the same factor set.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_iff_exists_vectorFactorSet_eq_add`: two vector
  extensions are isomorphic exactly when their factor sets are cohomologous.
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_vectorExtension`: every vector extension is the
  vector extension of a normalized regular two-cocycle.
* `TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSetClass`: the cohomology class of a vector
  extension. It is the class of the factor set of any regular section
  (`TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSetClass_eq_homologyπ_cocyclesMk`).
* `TauCeti.CommHopfAlgCat.IsShortExact.exists_iso_iff_vectorFactorSetClass_eq`: two vector
  extensions are isomorphic exactly when their cohomology classes are equal.
* `CommHopfAlgCat.exists_vectorExtension_iso_iff`: the vector extensions of two normalized
  regular two-cocycles are isomorphic exactly when the cocycles are cohomologous.
* `CommHopfAlgCat.exists_vectorFactorSetClass_vectorExtension_eq`: every class in the second
  cohomology is the class of a vector extension.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§4.14–4.16.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §§2.2–2.3 and §4.4.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {R : Type u} [CommRing R] {D E E' : _root_.CommHopfAlgCat.{u} R}
  {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
  {p' : D ⟶ E'} {i' : E' ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
  [Comodule R D (Module.Dual R P)]
  (h : IsShortExact p i) (h' : IsShortExact p' i')
  (hconj : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P),
    e * BialgHom.mapDomain i.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) (BialgHom.mapDomain p.hom e).ofConv x))))
  (hconj' : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E' →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P),
    e * BialgHom.mapDomain i'.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i'.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) (BialgHom.mapDomain p'.hom e).ofConv x))))
  {s : E →ₐ[R] D} (hs : s.comp p.hom.toAlgHom = AlgHom.id R D)
  {s' : E' →ₐ[R] D} (hs' : s'.comp p'.hom.toAlgHom = AlgHom.id R D)

section Iso

variable (hc : h.vectorFactorSet s hs = h'.vectorFactorSet s' hs')

/-- The identity in the product coordinates of two regular sections with the same factor set is
an isomorphism between the groups of points of two vector extensions: both groups carry the
twisted product law of the common factor set. -/
private noncomputable def pointsMulEquivOfVectorFactorSetEq (A : CommAlgCat.{u} R) :
    WithConv (E' →ₐ[R] A) ≃* WithConv (E →ₐ[R] A) :=
  MulEquiv.mk'
    ((h'.vectorProductPointsEquiv s' hs' A).symm.trans (h.vectorProductPointsEquiv s hs A))
    fun x y ↦ by
      obtain ⟨⟨v, g⟩, rfl⟩ := (h'.vectorProductPointsEquiv s' hs' A).surjective x
      obtain ⟨⟨w, j⟩, rfl⟩ := (h'.vectorProductPointsEquiv s' hs' A).surjective y
      simp only [h'.vectorProductPointsEquiv_mul_vectorProductPointsEquiv s' hs'
          (h'.conjAct_vectorPointsExtension hconj' s' hs'),
        h.vectorProductPointsEquiv_mul_vectorProductPointsEquiv s hs
          (h.conjAct_vectorPointsExtension hconj s hs),
        Equiv.trans_apply, Equiv.symm_apply_apply, hc]

private theorem pointsMulEquivOfVectorFactorSetEq_apply (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    pointsMulEquivOfVectorFactorSetEq h h' hconj hconj' hs hs' hc A
        (h'.vectorProductPointsEquiv s' hs' A q) = h.vectorProductPointsEquiv s hs A q :=
  congrArg (h.vectorProductPointsEquiv s hs A) (Equiv.symm_apply_apply _ q)

private theorem pointsMulEquivOfVectorFactorSetEq_symm_apply (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    (pointsMulEquivOfVectorFactorSetEq h h' hconj hconj' hs hs' hc A).symm
        (h.vectorProductPointsEquiv s hs A q) = h'.vectorProductPointsEquiv s' hs' A q := by
  rw [MulEquiv.symm_apply_eq, pointsMulEquivOfVectorFactorSetEq_apply]

/-- The isomorphisms of the groups of points of two vector extensions with the same factor set
form an isomorphism of their functors of points. -/
private noncomputable def pointsIsoOfVectorFactorSetEq :
    (pointsFunctor.{u, u, u} (R := R)).obj (Opposite.op E') ≅
      (pointsFunctor.{u, u, u} (R := R)).obj (Opposite.op E) :=
  NatIso.ofComponents
    (fun A ↦ (pointsMulEquivOfVectorFactorSetEq h h' hconj hconj' hs hs' hc A).toGrpIso)
    fun {A B} φ ↦ by
      ext x
      obtain ⟨q, rfl⟩ := (h'.vectorProductPointsEquiv s' hs' A).surjective x
      refine (congrArg (pointsMulEquivOfVectorFactorSetEq h h' hconj hconj' hs hs' hc B)
        (HopfAlgebra.pointsFunctor_map_eq_mapValue φ _)).trans ?_
      refine Eq.trans ?_ (congrArg ((HopfAlgebra.pointsFunctor (R := R) (H := E)).map φ)
        (pointsMulEquivOfVectorFactorSetEq_apply h h' hconj hconj' hs hs' hc A q).symm)
      rw [h'.mapValue_vectorProductPointsEquiv s' hs' φ, pointsMulEquivOfVectorFactorSetEq_apply,
        HopfAlgebra.pointsFunctor_map_eq_mapValue, h.mapValue_vectorProductPointsEquiv s hs φ]

/-- **Vector extensions with the same factor set are isomorphic.** Let `E` and `E'` be the
coordinate Hopf algebras of two extensions of an affine group by the vector group of a finite
projective module `P`, inducing the same linear action on `P*`, with regular sections `s` and
`s'` that have the same factor set. Then the two extensions are isomorphic. The isomorphism is
given here on coordinate Hopf algebras, as `E ≅ E'`; its map `E ⟶ E'` induces the map of points
from the group represented by `E'` to the group represented by `E` that is the identity in the
product coordinates `(v, g) ↦ i(v) · s(g)` of the two sections. -/
noncomputable def isoOfVectorFactorSetEq : E ≅ E' :=
  ((pointsFunctor.{u, u, u} (R := R)).preimageIso
    (pointsIsoOfVectorFactorSetEq h h' hconj hconj' hs hs' hc)).unop

/-- The isomorphism of two vector extensions with the same factor set induces on points the
identity in the product coordinates of the two sections. -/
private theorem mapPointsFunctor_isoOfVectorFactorSetEq_hom :
    _root_.CommHopfAlgCat.Hom.mapPointsFunctor
        (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom =
      (pointsIsoOfVectorFactorSetEq h h' hconj hconj' hs hs' hc).hom := by
  rw [isoOfVectorFactorSetEq, Iso.unop_hom, Functor.preimageIso_hom, ← pointsFunctor_map,
    Functor.map_preimage]

private theorem mapPointsFunctor_isoOfVectorFactorSetEq_inv :
    _root_.CommHopfAlgCat.Hom.mapPointsFunctor
        (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv =
      (pointsIsoOfVectorFactorSetEq h h' hconj hconj' hs hs' hc).inv := by
  rw [isoOfVectorFactorSetEq, Iso.unop_inv, Functor.preimageIso_inv, ← pointsFunctor_map,
    Functor.map_preimage]

/-- On points, the isomorphism of two vector extensions with the same factor set sends the point
of `E'` with product coordinates `(v, g)` to the point of `E` with the same product
coordinates. -/
theorem mapDomain_isoOfVectorFactorSetEq_hom (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom.hom
        (h'.vectorProductPointsEquiv s' hs' A q) = h.vectorProductPointsEquiv s hs A q :=
  (congrArg (fun τ ↦ τ.app A (h'.vectorProductPointsEquiv s' hs' A q))
    (mapPointsFunctor_isoOfVectorFactorSetEq_hom h h' hconj hconj' hs hs' hc)).trans
    (pointsMulEquivOfVectorFactorSetEq_apply h h' hconj hconj' hs hs' hc A q)

/-- On points, the inverse of the isomorphism of two vector extensions with the same factor set
sends the point of `E` with product coordinates `(v, g)` to the point of `E'` with the same
product coordinates. -/
theorem mapDomain_isoOfVectorFactorSetEq_inv (A : CommAlgCat.{u} R)
    (q : (A ⊗[R] Module.Dual R P) × WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv.hom
        (h.vectorProductPointsEquiv s hs A q) = h'.vectorProductPointsEquiv s' hs' A q :=
  (congrArg (fun τ ↦ τ.app A (h.vectorProductPointsEquiv s hs A q))
    (mapPointsFunctor_isoOfVectorFactorSetEq_inv h h' hconj hconj' hs hs' hc)).trans
    (pointsMulEquivOfVectorFactorSetEq_symm_apply h h' hconj hconj' hs hs' hc A q)

/-- The isomorphism of two vector extensions with the same factor set commutes with the
projections onto the quotient. -/
@[reassoc (attr := simp)]
theorem comp_isoOfVectorFactorSetEq_hom :
    p ≫ (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom = p' := by
  have heq : _root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (p ≫ (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom) =
        _root_.CommHopfAlgCat.Hom.mapPointsFunctor p' := by
    ext A x
    obtain ⟨q, rfl⟩ := (h'.vectorProductPointsEquiv s' hs' A).surjective x
    -- Both sides send the point with product coordinates `q` to its second coordinate.
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
    exact (congrArg (BialgHom.mapDomain p.hom)
      (h.mapDomain_isoOfVectorFactorSetEq_hom h' hconj hconj' hs hs' hc A q)).trans
        ((h.mapDomain_hom_vectorProductPointsEquiv s hs A q).trans
          (h'.mapDomain_hom_vectorProductPointsEquiv s' hs' A q).symm)
  rw [← homOfPointsMap_mapPointsFunctor (p ≫ _), heq, homOfPointsMap_mapPointsFunctor]

/-- The isomorphism of two vector extensions with the same factor set commutes with the
inclusions of the vector group. -/
@[reassoc (attr := simp)]
theorem isoOfVectorFactorSetEq_hom_comp :
    (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom ≫ i' = i := by
  have heq : _root_.CommHopfAlgCat.Hom.mapPointsFunctor
      ((h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom ≫ i') =
        _root_.CommHopfAlgCat.Hom.mapPointsFunctor i := by
    ext A v
    obtain ⟨y, rfl⟩ := (AdditiveGroup.tensorPointsMulEquiv P A).surjective v
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective y
    -- In the product coordinates of either section, the point `y` of the kernel is
    -- `(y - c(1, 1), 1)`, for the common factor set `c`.
    have hy' := h'.vectorPointsExtension_inl_eq_vectorProductPointsEquiv s' hs' A y
    have hy := h.vectorPointsExtension_inl_eq_vectorProductPointsEquiv s hs A y
    rw [vectorPointsExtension_inl] at hy hy'
    rw [hc] at hy
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
    exact (congrArg (BialgHom.mapDomain
      (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom.hom) hy').trans
        ((h.mapDomain_isoOfVectorFactorSetEq_hom h' hconj hconj' hs hs' hc A _).trans hy.symm)
  rw [← homOfPointsMap_mapPointsFunctor (_ ≫ i'), heq, homOfPointsMap_mapPointsFunctor]

/-- The isomorphism of two vector extensions with the same factor set carries the regular
section of one to the regular section of the other. -/
@[simp]
theorem comp_isoOfVectorFactorSetEq_hom_toAlgHom :
    s'.comp (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom.hom.toAlgHom = s := by
  -- Both sections are the points with product coordinates `(0, id)` over `D`.
  have key := h.mapDomain_isoOfVectorFactorSetEq_hom h' hconj hconj' hs hs' hc
    (CommAlgCat.of R D) (0, toConv (AlgHom.id R D))
  rw [vectorProductPointsEquiv_zero_toConv_id, vectorProductPointsEquiv_zero_toConv_id,
    BialgHom.mapDomain_apply, ofConv_toConv] at key
  exact WithConv.toConv_injective key

/-- The inverse of the isomorphism of two vector extensions with the same factor set commutes
with the projections onto the quotient. -/
@[reassoc (attr := simp)]
theorem comp_isoOfVectorFactorSetEq_inv :
    p' ≫ (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv = p := by
  rw [Iso.comp_inv_eq, comp_isoOfVectorFactorSetEq_hom]

/-- The inverse of the isomorphism of two vector extensions with the same factor set commutes
with the inclusions of the vector group. -/
@[reassoc (attr := simp)]
theorem isoOfVectorFactorSetEq_inv_comp :
    (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv ≫ i = i' := by
  rw [Iso.inv_comp_eq, isoOfVectorFactorSetEq_hom_comp]

/-- The inverse of the isomorphism of two vector extensions with the same factor set carries the
regular section of one to the regular section of the other. -/
@[simp]
theorem comp_isoOfVectorFactorSetEq_inv_toAlgHom :
    s.comp (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv.hom.toAlgHom = s' := by
  have key : (s'.comp (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom.hom.toAlgHom).comp
      (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv.hom.toAlgHom =
        s.comp (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).inv.hom.toAlgHom := by
    rw [h.comp_isoOfVectorFactorSetEq_hom_toAlgHom h' hconj hconj' hs hs' hc]
  rw [AlgHom.comp_assoc, ← BialgHom.comp_toAlgHom, ← _root_.CommHopfAlgCat.hom_comp,
    Iso.inv_hom_id, hom_id_eq_bialgHom_id, BialgHom.id_toAlgHom, AlgHom.comp_id] at key
  exact key.symm

/-- **Uniqueness of the isomorphism of two vector extensions with the same factor set.** A
morphism of coordinate Hopf algebras `φ : E ⟶ E'` that commutes with the inclusions of the vector
group and carries the regular section `s'` to the regular section `s` is the isomorphism
`TauCeti.CommHopfAlgCat.IsShortExact.isoOfVectorFactorSetEq`. -/
theorem eq_isoOfVectorFactorSetEq_hom (φ : E ⟶ E') (hi : φ ≫ i' = i)
    (hss : s'.comp φ.hom.toAlgHom = s) :
    φ = (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom := by
  have heq : _root_.CommHopfAlgCat.Hom.mapPointsFunctor φ =
      _root_.CommHopfAlgCat.Hom.mapPointsFunctor
        (h.isoOfVectorFactorSetEq h' hconj hconj' hs hs' hc).hom := by
    ext A x
    obtain ⟨q, rfl⟩ := (h'.vectorProductPointsEquiv s' hs' A).surjective x
    -- Both morphisms are the identity in the product coordinates of the two sections.
    exact (h.mapDomain_vectorProductPointsEquiv_of_comp_eq s hs h' φ hi s' hs' hss A q).trans
      (h.mapDomain_isoOfVectorFactorSetEq_hom h' hconj hconj' hs hs' hc A q).symm
  rw [← homOfPointsMap_mapPointsFunctor φ, heq, homOfPointsMap_mapPointsFunctor]

end Iso


include hconj hconj' in
/-- **Classification of vector extensions.** Two extensions `E` and `E'` of an affine group by
the vector group of a finite projective module `P`, inducing the same linear action on `P*`, are
isomorphic as extensions exactly when the factor sets of their regular sections `s` and `s'`
differ by the coboundary of a regular one-cochain. An isomorphism of extensions is an
isomorphism that commutes with the projections onto the quotient and with the inclusions of the
vector group. -/
theorem exists_iso_iff_exists_vectorFactorSet_eq_add :
    (∃ φ : E ≅ E', p ≫ φ.hom = p' ∧ φ.hom ≫ i' = i) ↔
      ∃ a : Module.Dual R P ⊗[R] D, h'.vectorFactorSet s' hs' = h.vectorFactorSet s hs +
        Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  rw [← h.exists_vectorFactorSet_eq_iff hconj hs]
  constructor
  · -- An isomorphism of extensions carries `s'` to a regular section with the same factor set.
    rintro ⟨φ, hp, hi⟩
    have ht : (s'.comp φ.hom.hom.toAlgHom).comp p.hom.toAlgHom = AlgHom.id R D := by
      rw [AlgHom.comp_assoc, ← BialgHom.comp_toAlgHom, ← _root_.CommHopfAlgCat.hom_comp, hp, hs']
    exact ⟨_, ht, h.vectorFactorSet_eq_of_hom_of_section_comp_eq _ ht h' φ.hom hi s' hs' rfl⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨h.isoOfVectorFactorSetEq h' hconj hconj' ht hs' hc,
      h.comp_isoOfVectorFactorSetEq_hom h' hconj hconj' ht hs' hc,
      h.isoOfVectorFactorSetEq_hom_comp h' hconj hconj' ht hs' hc⟩

include h hconj in
/-- **Every vector extension is the vector extension of a normalized regular two-cocycle.** An
extension `E` of an affine group by the vector group of a finite projective module `P`, inducing
a given linear action on `P*`, is isomorphic as an extension to `CommHopfAlgCat.vectorExtension`
of some regular two-cocycle `c` with `c(1, 1) = 0`. This is an existence statement, and does not
record which cocycle is chosen. For a given regular section `s` of `E` that preserves the
identity, `TauCeti.CommHopfAlgCat.IsShortExact.isoOfVectorFactorSetEq`, applied to `s` and to the
section `CommHopfAlgCat.vectorExtensionSection`, is such an isomorphism for the factor set of
`s`. -/
theorem exists_iso_vectorExtension :
    ∃ (c : (Module.Dual R P ⊗[R] D) ⊗[R] D)
      (hc : Comodule.hochschildDifferential R D (Module.Dual R P) 2 c = 0)
      (hc₁ : Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] R)).ofConv
        (1 : WithConv (D →ₐ[R] R)).ofConv c = 0)
      (φ : E ≅ D.vectorExtension P c hc hc₁),
      p ≫ φ.hom = D.vectorExtensionRightHom P c hc hc₁ ∧
        φ.hom ≫ D.vectorExtensionInl P c hc hc₁ = i := by
  have hs := h.regularVectorSection_comp
  have hc := h.hochschildDifferential_vectorFactorSet _ hs
    (h.conjAct_vectorPointsExtension hconj _ hs)
  have hc₁ := h.pointTwoCochain_vectorFactorSet_one_left _ hs
    h.counit_comp_regularVectorSection (CommAlgCat.of R R) 1
  have hcs := (D.vectorFactorSet_vectorExtension P _ hc hc₁).symm
  exact ⟨_, hc, hc₁,
    h.isoOfVectorFactorSetEq (D.isShortExact_vectorExtension P _ hc hc₁) hconj
      (D.mul_mapDomain_vectorExtensionInl_mul_inv P _ hc hc₁) hs
      (D.vectorExtensionSection_comp_vectorExtensionRightHom P _ hc hc₁) hcs,
    h.comp_isoOfVectorFactorSetEq_hom _ hconj _ hs _ hcs,
    h.isoOfVectorFactorSetEq_hom_comp _ hconj _ hs _ hcs⟩

/-! ### The cohomology class of a vector extension -/

/-- **The cohomology class of a vector extension.** Let `E` be an extension of an affine group
with coordinate Hopf algebra `D` by the vector group of a finite projective module `P`, inducing
a given linear action on `P*`. Its class in the second cohomology of the Hochschild complex of
`P*` over `D` is the class of the factor set of a regular section. It does not depend on the
section (`TauCeti.CommHopfAlgCat.IsShortExact.vectorFactorSetClass_eq_homologyπ_cocyclesMk`). -/
noncomputable def vectorFactorSetClass :
    Comodule.Cohomology.cohomology.{u, u, u} R D (Module.Dual R P) 2 :=
  ((Comodule.hochschildComplex R D (Module.Dual R P)).homologyπ 2).hom
    (Comodule.Cohomology.cocyclesMk
      (h.vectorFactorSet h.regularVectorSection h.regularVectorSection_comp)
      (h.hochschildDifferential_vectorFactorSet _ h.regularVectorSection_comp
        (h.conjAct_vectorPointsExtension hconj _ h.regularVectorSection_comp)))

/-- The cohomology class of a vector extension is the class of the factor set of each of its
regular sections. -/
theorem vectorFactorSetClass_eq_homologyπ_cocyclesMk :
    h.vectorFactorSetClass hconj =
      ((Comodule.hochschildComplex R D (Module.Dual R P)).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk (h.vectorFactorSet s hs)
          (h.hochschildDifferential_vectorFactorSet s hs
            (h.conjAct_vectorPointsExtension hconj s hs))) := by
  rw [vectorFactorSetClass, Comodule.Cohomology.homologyπ_cocyclesMk_eq_iff]
  exact (h.exists_vectorFactorSet_eq_iff hconj h.regularVectorSection_comp _).mp ⟨s, hs, rfl⟩

/-- **Classification of vector extensions by the second cohomology.** Two extensions `E` and `E'`
of an affine group by the vector group of a finite projective module `P`, inducing the same
linear action on `P*`, are isomorphic as extensions exactly when they have the same cohomology
class. An isomorphism of extensions is an isomorphism that commutes with the projections onto
the quotient and with the inclusions of the vector group. -/
theorem exists_iso_iff_vectorFactorSetClass_eq :
    (∃ φ : E ≅ E', p ≫ φ.hom = p' ∧ φ.hom ≫ i' = i) ↔
      h.vectorFactorSetClass hconj = h'.vectorFactorSetClass hconj' := by
  rw [h.exists_iso_iff_exists_vectorFactorSet_eq_add h' hconj hconj' h.regularVectorSection_comp
    h'.regularVectorSection_comp, vectorFactorSetClass, vectorFactorSetClass,
    Comodule.Cohomology.homologyπ_cocyclesMk_eq_iff]

end TauCeti.CommHopfAlgCat.IsShortExact

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (D : _root_.CommHopfAlgCat.{u} R)
  (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  [Comodule R D (Module.Dual R P)]
  (c c' : (Module.Dual R P ⊗[R] D) ⊗[R] D)
  (hc : Comodule.hochschildDifferential R D (Module.Dual R P) 2 c = 0)
  (hc₁ : Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] R)).ofConv
    (1 : WithConv (D →ₐ[R] R)).ofConv c = 0)
  (hc' : Comodule.hochschildDifferential R D (Module.Dual R P) 2 c' = 0)
  (hc₁' : Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] R)).ofConv
    (1 : WithConv (D →ₐ[R] R)).ofConv c' = 0)

/-- **The vector extensions of two normalized regular two-cocycles are isomorphic exactly when
the cocycles are cohomologous**: there is an isomorphism between the vector extensions of `c` and
of `c'` that commutes with the projections onto the quotient and with the inclusions of the
vector group if and only if `c' - c` is the coboundary of a regular one-cochain. -/
theorem exists_vectorExtension_iso_iff :
    (∃ φ : D.vectorExtension P c hc hc₁ ≅ D.vectorExtension P c' hc' hc₁',
        D.vectorExtensionRightHom P c hc hc₁ ≫ φ.hom = D.vectorExtensionRightHom P c' hc' hc₁' ∧
          φ.hom ≫ D.vectorExtensionInl P c' hc' hc₁' = D.vectorExtensionInl P c hc hc₁) ↔
      ∃ a : Module.Dual R P ⊗[R] D,
        c' = c + Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  have key := IsShortExact.exists_iso_iff_exists_vectorFactorSet_eq_add
    (D.isShortExact_vectorExtension P c hc hc₁) (D.isShortExact_vectorExtension P c' hc' hc₁')
    (D.mul_mapDomain_vectorExtensionInl_mul_inv P c hc hc₁)
    (D.mul_mapDomain_vectorExtensionInl_mul_inv P c' hc' hc₁')
    (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁)
    (D.vectorExtensionSection_comp_vectorExtensionRightHom P c' hc' hc₁')
  rwa [vectorFactorSet_vectorExtension, vectorFactorSet_vectorExtension] at key

/-- The cohomology class of the vector extension of a normalized regular two-cocycle `c` is the
class of `c`. -/
@[simp]
theorem vectorFactorSetClass_vectorExtension :
    (D.isShortExact_vectorExtension P c hc hc₁).vectorFactorSetClass
        (D.mul_mapDomain_vectorExtensionInl_mul_inv P c hc hc₁) =
      ((Comodule.hochschildComplex R D (Module.Dual R P)).homologyπ 2).hom
        (Comodule.Cohomology.cocyclesMk c hc) := by
  rw [IsShortExact.vectorFactorSetClass_eq_homologyπ_cocyclesMk _ _
    (D.vectorExtensionSection_comp_vectorExtensionRightHom P c hc hc₁),
    Comodule.Cohomology.homologyπ_cocyclesMk_eq_iff]
  exact ⟨0, by rw [map_zero, add_zero, vectorFactorSet_vectorExtension]⟩

/-- **Every class in the second cohomology is the class of a vector extension.** Each class in
the second cohomology of the Hochschild complex of `P*` over `D` is the cohomology class of the
vector extension of a normalized regular two-cocycle. -/
theorem exists_vectorFactorSetClass_vectorExtension_eq
    (z : Comodule.Cohomology.cohomology.{u, u, u} R D (Module.Dual R P) 2) :
    ∃ (c : (Module.Dual R P ⊗[R] D) ⊗[R] D)
      (hc : Comodule.hochschildDifferential R D (Module.Dual R P) 2 c = 0)
      (hc₁ : Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] R)).ofConv
        (1 : WithConv (D →ₐ[R] R)).ofConv c = 0),
      (D.isShortExact_vectorExtension P c hc hc₁).vectorFactorSetClass
        (D.mul_mapDomain_vectorExtensionInl_mul_inv P c hc hc₁) = z := by
  obtain ⟨c, hc, hc₁, rfl⟩ :=
    Comodule.Cohomology.exists_pointTwoCochain_one_one_eq_zero_and_homologyπ_cocyclesMk_eq
      (Module.Dual R P) z
  exact ⟨c, hc, hc₁, D.vectorFactorSetClass_vectorExtension P c hc hc₁⟩

end CommHopfAlgCat
