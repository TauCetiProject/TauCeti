/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Map.Basic

/-!
# Component groups of centralizers of Lie algebra elements

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, with
Lie algebra `𝔤`, and let `x ∈ 𝔤`. The component group of the centralizer is the finite group
`A(x) = π₀(C_G(x))`, written `(centralizerHopfIdeal H x).ComponentGroup`. By the general theory
of component groups of closed subgroups (`TauCeti.HopfIdeal.quotientMulEquivComponentGroup`) it is
`C_G(x)(k) ⧸ C_G(x)°(k)`, and `TauCeti.HopfIdeal.componentGroupInclusion` induces the
homomorphism `A(x) →* π₀(G)` from the inclusion `C_G(x) ⊆ G`. Actions and homomorphisms on
`C_G(x)(k)` trivial on `C_G(x)°(k)` descend to `A(x)` via the closed-subgroup API in
`TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup.Action`.

Exactness and injectivity criteria for `centralizerComponentGroupMap` live in
`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.ComponentGroup.Exact` (with
isogeny specializations in `TauCeti.Algebra.AlgebraicGroup.Isogeny.Centralizer.ComponentGroup`).

* **Transport and trivial cases**:
  - `MulEquiv.cast` transports centralizer component groups across equalities of Lie algebra
    elements
    (`TauCeti.FiniteTypeCommHopfAlgCat.cast_centralizerComponentGroup_rationalComponentMap`).
  - `TauCeti.FiniteTypeCommHopfAlgCat.centralizerComponentGroupZeroEquiv`: `A(0) ≃* π₀(G)`.
* **Conjugation**:
  - `TauCeti.centralizerComponentGroupConjugationEquiv`: a rational point `g ∈ G(k)` induces
    `A(x) ≃* A(Ad(g) x)`, satisfying identity (`centralizerComponentGroupConjugationEquiv_one`),
    composition (`centralizerComponentGroupConjugationEquiv_trans`), inverse
    (`centralizerComponentGroupConjugationEquiv_symm`), and inner self-conjugation for
    `g ∈ C_G(x)(k)` (`centralizerComponentGroupConjugationEquiv_self_eq_conj`).
* **Homomorphisms and surjectivity**:
  - `TauCeti.centralizerComponentGroupMap`: a homomorphism `φ : G' → G` (with coordinate arrow
    `f : H ⟶ K`) induces `A_G'(x) →* A_G(dφ x)`, functorial in `f`
    (`centralizerComponentGroupMap_id`, `centralizerComponentGroupMap_comp`), natural under
    conjugation (`centralizerComponentGroupMap_conjugationEquiv`), compatible with the
    homomorphisms `A_K(x) →* π₀(K)` and `A_H(df(x)) →* π₀(H)` induced by the centralizer
    inclusions (`componentGroupInclusion_centralizerComponentGroupMap`), and equal to
    `mapComponentGroup (ofHom ((toBialgHom f).centralizerMap x))`
    (`centralizerComponentGroupMap_eq_mapComponentGroup`).
  - Surjectivity (`TauCeti.centralizerComponentGroupMap_surjective`): holds whenever `f` is
    surjective on centralizer rational points `C_K(x)(k) → C_H(df(x))(k)`, in particular when
    `toBialgHom f` is injective and `C_K(x)` is the scheme-theoretic inverse image of `C_H(df(x))`
    (`TauCeti.centralizerComponentGroupMap_surjective_of_injective_coordinateMap_of_map_eq`), or
    when `toBialgHom f` and `dualCotangentMap (toBialgHom f)` are both injective
    (`centralizerComponentGroupMap_surjective_of_injective_coordinateMap_of_injective_differential`
    is a specialization of this).

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  Van Nostrand Reinhold, 1993, §6.1, for the component groups `A(x)` of centralizers.
* J. C. Jantzen, *Nilpotent Orbits in Representation Theory*, Progress in Mathematics 228,
  Birkhäuser, 2004, §3.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 2.37 and Chapters 5, 10, and 18.
-/

public section

open CategoryTheory Derivation WithConv

namespace TauCeti

universe u

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Transporting a rational-point component class along an equality of Lie algebra elements
preserves the underlying rational point. -/
@[simp]
theorem cast_centralizerComponentGroup_rationalComponentMap
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    {x y : Module.Dual k (Bialgebra.CotangentSpace k H)} (hxy : x = y)
    (g : CommHopfAlgCat.quotientPointsSubgroup H.obj (centralizerHopfIdeal H x)
      (CommAlgCat.of k k)) :
    _root_.cast (congrArg (fun z ↦ (centralizerHopfIdeal H z).ComponentGroup) hxy)
        ((centralizerHopfIdeal H x).rationalComponentMap g) =
      (centralizerHopfIdeal H y).rationalComponentMap ⟨g.val, hxy ▸ g.property⟩ :=
  HopfIdeal.cast_rationalComponentMap (congrArg (centralizerHopfIdeal H) hxy) g

/-- The centralizer component group of `0` is canonically isomorphic to `π₀(G)`. -/
noncomputable def centralizerComponentGroupZeroEquiv (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (centralizerHopfIdeal H (0 : Module.Dual k (Bialgebra.CotangentSpace k H))).ComponentGroup ≃*
      ConnectedComponents (PrimeSpectrum H) :=
  HopfIdeal.componentGroupEquivOfEqBot (centralizerHopfIdeal_zero (k := k) (H := H))

/-- On rational points, the canonical isomorphism `A(0) ≃* π₀(G)` sends the component of a
centralizer point `g ∈ C_G(0)(k)` to its ambient component in `π₀(G)`. -/
@[simp]
theorem centralizerComponentGroupZeroEquiv_rationalComponentMap
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (g : CommHopfAlgCat.quotientPointsSubgroup H.obj
      (centralizerHopfIdeal H (0 : Module.Dual k (Bialgebra.CotangentSpace k H)))
      (CommAlgCat.of k k)) :
    centralizerComponentGroupZeroEquiv H
        ((centralizerHopfIdeal H 0).rationalComponentMap g) =
      rationalComponentMap H g.val :=
  HopfIdeal.componentGroupEquivOfEqBot_rationalComponentMap
    (centralizerHopfIdeal_zero (k := k) (H := H)) g

end FiniteTypeCommHopfAlgCat

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k]

attribute [local instance] Derivation.adjointComodule

section Conjugation

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Conjugation of centralizer component groups.** Conjugation by a rational point `g` of `G`
identifies the component group of `C_G(x)` with that of `C_G(Ad(g) x) = g C_G(x) g⁻¹`. -/
noncomputable def centralizerComponentGroupConjugationEquiv
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    (centralizerHopfIdeal H x).ComponentGroup ≃*
      (centralizerHopfIdeal H (Comodule.basePointsRepresentation (H := H) _ g x)).ComponentGroup :=
  HopfIdeal.componentGroupConjugationEquiv _ _ g
    (centralizerHopfIdeal_basePointsRepresentation x g)

/-- On rational points, conjugation of centralizer component groups sends the component of `c`
to the component of `gcg⁻¹`. -/
@[simp]
theorem centralizerComponentGroupConjugationEquiv_rationalComponentMap
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k))
    (c : CommHopfAlgCat.quotientPointsSubgroup H.obj (centralizerHopfIdeal H x)
      (CommAlgCat.of k k)) :
    centralizerComponentGroupConjugationEquiv x g
        ((centralizerHopfIdeal H x).rationalComponentMap c) =
      HopfIdeal.rationalComponentMap
        (centralizerHopfIdeal H (Comodule.basePointsRepresentation (H := H) _ g x))
        ⟨g * c * g⁻¹, centralizerHopfIdeal_basePointsRepresentation x g ▸
          (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff _ g c).mpr c.property⟩ :=
  HopfIdeal.componentGroupConjugationEquiv_rationalComponentMap _ _ g _ c

/-- Conjugation by the identity point induces the identity of `A(x)`. -/
@[simp]
theorem centralizerComponentGroupConjugationEquiv_one
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    (centralizerComponentGroupConjugationEquiv x 1).trans
        (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          (by rw [map_one]; exact one_apply_eq_self x)) =
      MulEquiv.refl (centralizerHopfIdeal H x).ComponentGroup := by
  rw [MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
    (fun z ↦ centralizerHopfIdeal H z)]
  exact (HopfIdeal.componentGroupConjugationEquiv_trans_cast _ _ _ 1 _ _).trans
    (HopfIdeal.componentGroupConjugationEquiv_one _)

/-- Conjugating a centralizer component group by `g` and then by `g'` agrees with conjugating by
`g' * g`, modulo canonical transport along `Ad(g')(Ad(g) x) = Ad(g' * g) x`. -/
@[simp]
theorem centralizerComponentGroupConjugationEquiv_trans
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g g' : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    (centralizerComponentGroupConjugationEquiv x g).trans
        (centralizerComponentGroupConjugationEquiv
          (Comodule.basePointsRepresentation (H := H) _ g x) g') =
      (centralizerComponentGroupConjugationEquiv x (g' * g)).trans
        (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          (by rw [map_mul]; exact mul_apply_eq_comp _ _ x)) := by
  rw [MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
    (fun z ↦ centralizerHopfIdeal H z)]
  exact (HopfIdeal.componentGroupConjugationEquiv_trans _ _ _ g g' _ _).trans
    (HopfIdeal.componentGroupConjugationEquiv_trans_cast _ _ _ (g' * g) _ _).symm

/-- The inverse of conjugation by `g` on centralizer component groups is conjugation by `g⁻¹`,
modulo canonical transport along `Ad(g⁻¹)(Ad(g) x) = x`. -/
@[simp]
theorem centralizerComponentGroupConjugationEquiv_symm
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    (centralizerComponentGroupConjugationEquiv x g).symm =
      (centralizerComponentGroupConjugationEquiv
          (Comodule.basePointsRepresentation (H := H) _ g x) g⁻¹).trans
        (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          (by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
            exact one_apply_eq_self x)) := by
  rw [MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
    (fun z ↦ centralizerHopfIdeal H z)]
  exact (HopfIdeal.componentGroupConjugationEquiv_symm _ _ g _).trans
    (HopfIdeal.componentGroupConjugationEquiv_trans_cast _ _ _ g⁻¹ _ _).symm

/-- Self-conjugation by a rational point `g ∈ C_G(x)(k)` acts on `A(x)` by inner conjugation by
`[g] ∈ A(x)`. -/
theorem centralizerComponentGroupConjugationEquiv_self_eq_conj
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : CommHopfAlgCat.quotientPointsSubgroup H.obj (centralizerHopfIdeal H x)
      (CommAlgCat.of k k)) :
    (centralizerComponentGroupConjugationEquiv x g.val).trans
        (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          ((mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_basePointsRepresentation x
            g.val).mp g.property)) =
      MulAut.conj ((centralizerHopfIdeal H x).rationalComponentMap g) := by
  rw [MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
    (fun z ↦ centralizerHopfIdeal H z)]
  exact (HopfIdeal.componentGroupConjugationEquiv_trans_cast
      (centralizerHopfIdeal H x) _ _ g.val _ _).trans
    (HopfIdeal.componentGroupConjugationEquiv_self_eq_conj (centralizerHopfIdeal H x) g)

end Conjugation

section Map

variable {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Centralizer component groups under homomorphisms.** A homomorphism `φ : G' → G` of affine
groups induces `π₀(C_G'(x)) →* π₀(C_G(dφ x))`. -/
noncomputable def centralizerComponentGroupMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    (centralizerHopfIdeal K x).ComponentGroup →*
      (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).ComponentGroup :=
  HopfIdeal.componentGroupMap _ _ f ((toBialgHom f).map_centralizerHopfIdeal_le x)

/-- `centralizerComponentGroupMap` is `HopfIdeal.componentGroupMap` on the centralizer Hopf
ideals. -/
lemma centralizerComponentGroupMap_eq_componentGroupMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    centralizerComponentGroupMap f x =
      HopfIdeal.componentGroupMap (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x))
        (centralizerHopfIdeal K x) f ((toBialgHom f).map_centralizerHopfIdeal_le x) := by
  rw [centralizerComponentGroupMap]

/-- On rational points, the induced map of centralizer component groups sends the component of
`c` to the component of `φ(c)`. -/
@[simp]
theorem centralizerComponentGroupMap_rationalComponentMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (c : CommHopfAlgCat.quotientPointsSubgroup K.obj (centralizerHopfIdeal K x)
      (CommAlgCat.of k k)) :
    centralizerComponentGroupMap f x ((centralizerHopfIdeal K x).rationalComponentMap c) =
      (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).rationalComponentMap
        (f.hom.mapDomainQuotientPointsSubgroup
          ((toBialgHom f).map_centralizerHopfIdeal_le x) (CommAlgCat.of k k) c) :=
  HopfIdeal.componentGroupMap_rationalComponentMap _ _ f _ c

/-- Along the identity morphism, `centralizerComponentGroupMap` is the identity modulo canonical
transport along `d(id)(x) = x`. -/
@[simp]
theorem centralizerComponentGroupMap_id (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          (dualCotangentMap_toBialgHom_id H x) : _ →* _).comp
        (centralizerComponentGroupMap (𝟙 H) x) =
      MonoidHom.id (centralizerHopfIdeal H x).ComponentGroup := by
  rw [← MulEquiv.toMonoidHom_eq_coe,
    MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
      (fun z ↦ centralizerHopfIdeal H z)]
  exact (HopfIdeal.cast_comp_componentGroupMap _ (centralizerHopfIdeal H x)
    (𝟙 H) _).trans (HopfIdeal.componentGroupMap_id (centralizerHopfIdeal H x) _)

/-- `centralizerComponentGroupMap` is contravariantly functorial in coordinate homomorphisms,
modulo canonical transport along `df(dg(x)) = d(g ∘ f)(x)`. -/
@[simp]
theorem centralizerComponentGroupMap_comp {L : FiniteTypeCommHopfAlgCat.{u, u} k}
    (f : H ⟶ K) (g : K ⟶ L) (x : Module.Dual k (Bialgebra.CotangentSpace k L)) :
    (MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
          (dualCotangentMap_toBialgHom_comp f g x) : _ →* _).comp
        ((centralizerComponentGroupMap f (dualCotangentMap (toBialgHom g) x)).comp
          (centralizerComponentGroupMap g x)) =
      centralizerComponentGroupMap (f ≫ g) x := by
  rw [← MulEquiv.toMonoidHom_eq_coe, ← MonoidHom.comp_assoc, centralizerComponentGroupMap,
    centralizerComponentGroupMap,
    MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
      (fun z ↦ centralizerHopfIdeal H z),
    HopfIdeal.cast_comp_componentGroupMap, HopfIdeal.componentGroupMap_comp,
    centralizerComponentGroupMap]

/-- `centralizerComponentGroupMap` equals the component-group map of the coordinate arrow
`BialgHom.centralizerMap`. -/
theorem centralizerComponentGroupMap_eq_mapComponentGroup (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    centralizerComponentGroupMap f x =
      mapComponentGroup (ofHom ((toBialgHom f).centralizerMap x)) := by
  rw [centralizerComponentGroupMap, HopfIdeal.componentGroupMap_eq_mapComponentGroup,
    ofHom_centralizerMap]

/-- `centralizerComponentGroupMap` commutes with the homomorphisms `A_K(x) →* π₀(K)` and
`A_H(df(x)) →* π₀(H)` induced by the centralizer inclusions into the ambient groups. -/
theorem componentGroupInclusion_centralizerComponentGroupMap (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (C : (centralizerHopfIdeal K x).ComponentGroup) :
    (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).componentGroupInclusion
        (centralizerComponentGroupMap f x C) =
      mapComponentGroup f ((centralizerHopfIdeal K x).componentGroupInclusion C) :=
  DFunLike.congr_fun
    (HopfIdeal.componentGroupInclusion_comp_componentGroupMap _ _ f
      ((toBialgHom f).map_centralizerHopfIdeal_le x)) C

/-- `centralizerComponentGroupMap` commutes with conjugation by a rational point `g ∈ K(k)`. -/
theorem centralizerComponentGroupMap_conjugationEquiv (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (g : HopfAlgebra.points (R := k) (H := K) (CommAlgCat.of k k))
    (C : (centralizerHopfIdeal K x).ComponentGroup) :
    MulEquiv.cast (M := fun z ↦ (centralizerHopfIdeal H z).ComponentGroup)
        ((toBialgHom f).dualCotangentMap_basePointsRepresentation g x)
        (centralizerComponentGroupMap f (Comodule.basePointsRepresentation (H := K) _ g x)
          (centralizerComponentGroupConjugationEquiv x g C)) =
      centralizerComponentGroupConjugationEquiv (dualCotangentMap (toBialgHom f) x)
        (BialgHom.mapDomain (A := k) (toBialgHom f) g)
        (centralizerComponentGroupMap f x C) := by
  have hcast := DFunLike.congr_fun
    (HopfIdeal.cast_comp_componentGroupMap
      (congrArg (centralizerHopfIdeal H)
        ((toBialgHom f).dualCotangentMap_basePointsRepresentation g x))
      (centralizerHopfIdeal K (Comodule.basePointsRepresentation (H := K) _ g x)) f
      ((toBialgHom f).map_centralizerHopfIdeal_le
        (Comodule.basePointsRepresentation (H := K) _ g x)))
    (centralizerComponentGroupConjugationEquiv x g C)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← MulEquiv.cast_comp (M := fun I : HopfIdeal k H ↦ I.ComponentGroup)
      (centralizerHopfIdeal H)] at hcast
  exact hcast.trans
    (HopfIdeal.componentGroupMap_componentGroupConjugationEquiv f
      ((toBialgHom f).map_centralizerHopfIdeal_le x) g
      (centralizerHopfIdeal_basePointsRepresentation (dualCotangentMap (toBialgHom f) x)
        (BialgHom.mapDomain (A := k) (toBialgHom f) g))
      (centralizerHopfIdeal_basePointsRepresentation x g) _ C)

/-- **Surjectivity of centralizer component group maps.** Let `φ : G' → G` be a homomorphism of
affine groups with coordinate arrow `f : H ⟶ K`. If the induced map on rational points
`C_G'(x)(k) → C_G(dφ x)(k)` is surjective, then `π₀(C_G'(x)) →* π₀(C_G(dφ x))` is surjective. -/
theorem centralizerComponentGroupMap_surjective (f : H ⟶ K)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hf : Function.Surjective (f.hom.mapDomainQuotientPointsSubgroup
      ((toBialgHom f).map_centralizerHopfIdeal_le x) (CommAlgCat.of k k))) :
    Function.Surjective (centralizerComponentGroupMap f x) :=
  HopfIdeal.componentGroupMap_surjective _ _ f ((toBialgHom f).map_centralizerHopfIdeal_le x) hf

/-- **Surjectivity of centralizer component group maps from an ambient pullback.** Let
`φ : G' → G` be a homomorphism of affine groups whose coordinate map is injective, so that `φ` is
surjective on rational points, and suppose `C_G'(x)` is the scheme-theoretic inverse image of
`C_G(dφ x)`. Then `π₀(C_G'(x)) →* π₀(C_G(dφ x))` is surjective. -/
theorem centralizerComponentGroupMap_surjective_of_injective_coordinateMap_of_map_eq (f : H ⟶ K)
    (hf : Function.Injective (toBialgHom f))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K))
    (hx : (centralizerHopfIdeal H (dualCotangentMap (toBialgHom f) x)).map (toBialgHom f) =
      centralizerHopfIdeal K x) :
    Function.Surjective (centralizerComponentGroupMap f x) :=
  HopfIdeal.componentGroupMap_surjective_of_injective_of_map_eq _ _ f hf hx

/-- A homomorphism with injective coordinate map and injective differential induces a surjection
`A_K(x) ↠ A_H(df(x))`. -/
theorem centralizerComponentGroupMap_surjective_of_injective_coordinateMap_of_injective_differential
    (f : H ⟶ K) (hf : Function.Injective (toBialgHom f))
    (hinj : Function.Injective (dualCotangentMap (toBialgHom f)))
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Function.Surjective (centralizerComponentGroupMap f x) :=
  centralizerComponentGroupMap_surjective_of_injective_coordinateMap_of_map_eq f hf x
    ((toBialgHom f).map_centralizerHopfIdeal_eq_of_injective hinj x)

end Map

end TauCeti
