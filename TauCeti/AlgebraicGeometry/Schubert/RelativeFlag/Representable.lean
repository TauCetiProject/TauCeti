/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Representable
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# The flag functor and its representability

Let `E` be a sheaf of modules on a scheme `X` and `q : Fin n → ℕ` a list of quotient ranks. The
*flag functor* of `E` sends a scheme `g : T ⟶ X` over `X` to the set of families of quotients
`p i : g^* E ⟶ Q i`, up to isomorphism under `g^* E`, such that `Q i` is finite locally free of
constant rank `q i` and `p j` factors through `p i` whenever `i ≤ j`. Equivalently, the kernels
increase with `i`. It is a subfunctor of the functor of all families of `n` quotients of the
pullbacks of `E`, and its `i`th members lie in the Grassmannian functor of rank `q i`.

If `E` is quasi-coherent, then the flag bundle `E.flagBundle q ⟶ X` represents this functor. A
morphism to the flag bundle over `X` corresponds to the family of quotients that its projections to
the relative Grassmannians classify. No finiteness of `E` and no hypothesis on `X` is needed, and
`q` may be empty or have repeated entries.

The two directions of the correspondence for a fixed `T` are in
`TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.flagSubfunctor E q`: the flag functor.
* `AlgebraicGeometry.Scheme.Modules.flagBundleRepresentableBy E q`: for quasi-coherent `E`, the flag
  bundle represents the flag functor.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mk_op_mem_flagSubfunctor_obj_iff`: the classes of a family of
  finite locally free quotients lie in the flag functor if and only if the family is nested and has
  the prescribed constant ranks.
* `AlgebraicGeometry.Scheme.Modules.coe_flagBundleRepresentableBy_homEquiv_apply`: a morphism to
  the flag bundle over `X` corresponds to the family of quotients that its projections classify.
* `AlgebraicGeometry.Scheme.Modules.flagBundleRepresentableBy_homEquiv_symm_mk`: a nested family
  of quotients corresponds to its classifying morphism.
* `existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff_mem_flagSubfunctor` in
  `AlgebraicGeometry.Scheme.Modules`: a morphism over `X` to the product of the relative
  Grassmannians factors through the flag bundle if and only if the quotients that it classifies
  form an element of the flag functor.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9.2 for
  the functor and 9.9.3 for its representability. There the kernels decrease along the list, so the
  quotient ranks run in the opposite order.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) {n : ℕ} (q : Fin n → ℕ)

/-- The **flag functor** of a sheaf of modules `E` on `X`, as a subfunctor of the functor of
families of `n` quotients of the pullbacks of `E`. Its value at `g : T ⟶ X` is the set of families
of classes of quotients of `g^* E`, the `i`th one finite locally free of constant rank `q i`, such
that the `j`th quotient factors through the `i`th one whenever `i ≤ j`. A class of quotients lies
below those through which it factors, so this condition says that the family is antitone. -/
def flagSubfunctor : Subfunctor (FunctorToTypes.pi fun _ : Fin n ↦ pullbackQuotientsFunctor E) where
  obj T := {x : Fin n → Subobject (op ((pullback T.unop.hom).obj E)) |
    (∀ i, x i ∈ (grassmannianSubfunctor E (q i)).obj T) ∧ Antitone x}
  map φ _ hx := ⟨fun i ↦ (grassmannianSubfunctor E (q i)).map φ (hx.1 i),
    (pullbackQuotient_monotone (Over.w φ.unop)).comp_antitone hx.2⟩

variable {E q}

/-- An element of the flag functor is an antitone family of classes of quotients whose `i`th member
lies in the Grassmannian functor of rank `q i`. -/
theorem mem_flagSubfunctor_obj_iff {T : (Over X)ᵒᵖ}
    {x : Fin n → Subobject (op ((pullback T.unop.hom).obj E))} :
    x ∈ (flagSubfunctor E q).obj T ↔
      (∀ i, x i ∈ (grassmannianSubfunctor E (q i)).obj T) ∧ Antitone x :=
  .rfl

/-- The classes of a family of finite locally free quotients `p i` form an element of the flag
functor if and only if the `i`th quotient has constant rank `q i` and the family is nested, that is,
`p j` factors through `p i` whenever `i ≤ j`. -/
@[simp]
theorem mk_op_mem_flagSubfunctor_obj_iff {T : (Over X)ᵒᵖ}
    {Q : Fin n → FiniteLocallyFreeSheaf T.unop.left}
    (p : ∀ i, (pullback T.unop.hom).obj E ⟶ (Q i).obj) [∀ i, Epi (p i)] :
    (fun i ↦ Subobject.mk (p i).op) ∈ (flagSubfunctor E q).obj T ↔
      (∀ i t, (Q i).rank t = q i) ∧ ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j := by
  simp only [mem_flagSubfunctor_obj_iff, Hom.mk_op_mem_grassmannianSubfunctor_obj_iff, Antitone,
    Subobject.mk_op_le_mk_op_iff]

variable [E.IsQuasicoherent]

/-- The element of the flag functor given by the quotients that the projections of `F` classify. -/
private def classifiedFamily {T : Over X} (F : T ⟶ Over.mk (E.flagBundleToBase q)) :
    (flagSubfunctor E q).toFunctor.obj (op T) :=
  ⟨fun i ↦ ((grassmannianRepresentableBy E (q i)).homEquiv
      (F ≫ Over.homMk (E.flagBundleπ q i) (E.flagBundleπ_toBase q i))).val,
    fun i ↦ ((grassmannianRepresentableBy E (q i)).homEquiv _).property,
    fun _ _ h ↦ by
      simp only [coe_grassmannianRepresentableBy_homEquiv]
      exact (Subobject.mk_op_le_mk_op_iff _ _).mpr
        (T.hom.exists_grassmannianClassifiedQuotientπ_comp_eq F.left (Over.w F) h)⟩

/-- The `i`th member of `classifiedFamily F` is the element of the Grassmannian functor given by the
`i`th projection of `F`. -/
private theorem coe_classifiedFamily_apply {T : Over X} (F : T ⟶ Over.mk (E.flagBundleToBase q))
    (i : Fin n) :
    (classifiedFamily F).val i = ((grassmannianRepresentableBy E (q i)).homEquiv
      (F ≫ Over.homMk (E.flagBundleπ q i) (E.flagBundleπ_toBase q i))).val :=
  rfl

/-- The projections of the morphism classifying a nested family classify its members. -/
private theorem classifiedFamily_homMk {T : Over X} {Q : Fin n → FiniteLocallyFreeSheaf T.left}
    (p : ∀ i, (pullback T.hom).obj E ⟶ (Q i).obj) [∀ i, Epi (p i)]
    (hq : ∀ i t, (Q i).rank t = q i) (hp : ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j) :
    classifiedFamily (Over.homMk (flagBundleClassifyingHom p hq hp)
        (flagBundleClassifyingHom_toBase p hq hp)) =
      ⟨fun i ↦ Subobject.mk (p i).op, (mk_op_mem_flagSubfunctor_obj_iff p).mpr ⟨hq, hp⟩⟩ := by
  refine Subtype.ext <| funext fun i ↦ ?_
  have h := (p i).mk_op_mem_grassmannianSubfunctor_obj_iff (T := op T).mpr (hq i)
  rw [coe_classifiedFamily_apply, ← Subtype.ext_iff (a2 := ⟨_, h⟩), ← Equiv.eq_symm_apply,
    Hom.grassmannianRepresentableBy_homEquiv_symm_mk]
  exact Over.OverMorphism.ext (flagBundleClassifyingHom_flagBundleπ p hq hp i)

/-- Every element of the flag functor over `T` is given by exactly one morphism to the flag bundle
over `X`. -/
private theorem classifiedFamily_bijective (T : Over X) :
    Function.Bijective (classifiedFamily (E := E) (q := q) (T := T)) := by
  constructor
  · intro F F' h
    -- The projections agree because the Grassmannians represent their functors.
    have hπ (i : Fin n) : F.left ≫ E.flagBundleπ q i = F'.left ≫ E.flagBundleπ q i := by
      have hi : (classifiedFamily F).val i = (classifiedFamily F').val i := by rw [h]
      rw [coe_classifiedFamily_apply, coe_classifiedFamily_apply, Subtype.val_inj,
        EmbeddingLike.apply_eq_iff_eq] at hi
      simpa using congrArg CommaMorphism.left hi
    exact Over.OverMorphism.ext <| flagBundle_hom_ext_of_flagBundleπ
      ((Over.w F).trans (Over.w F').symm) hπ
  · rintro ⟨x, hx⟩
    choose Q p _ _ hpx using fun i ↦ mem_grassmannianSubfunctor_obj_iff.mp (hx.1 i)
    obtain rfl : (fun i ↦ Subobject.mk (p i).op) = x := funext hpx
    obtain ⟨hq, hp⟩ := (mk_op_mem_flagSubfunctor_obj_iff p).mp hx
    exact ⟨_, classifiedFamily_homMk p hq hp⟩

/-- The family given by `h ≫ F` is the restriction along `h` of the family given by `F`. -/
private theorem classifiedFamily_comp {T T' : Over X} (h : T' ⟶ T)
    (F : T ⟶ Over.mk (E.flagBundleToBase q)) :
    classifiedFamily (h ≫ F) = (flagSubfunctor E q).toFunctor.map h.op (classifiedFamily F) := by
  refine Subtype.ext <| funext fun i ↦ ?_
  rw [Subfunctor.toFunctor_map_val, FunctorToTypes.pi_map_apply, coe_classifiedFamily_apply,
    coe_classifiedFamily_apply, Category.assoc, Functor.RepresentableBy.homEquiv_comp_val]

variable (E q)

/-- **The flag bundle represents the flag functor.** For a quasi-coherent sheaf `E` on `X`,
morphisms `T ⟶ E.flagBundle q` over `X` correspond, naturally in the `X`-scheme `g : T ⟶ X`, to the
nested families of finite locally free quotients of `g^* E` of constant ranks `q i`, up to
isomorphism under `g^* E`. A morphism corresponds to the family of quotients that its projections to
the relative Grassmannians classify (`coe_flagBundleRepresentableBy_homEquiv_apply`). -/
def flagBundleRepresentableBy :
    (flagSubfunctor E q).toFunctor.RepresentableBy (Over.mk (E.flagBundleToBase q)) where
  homEquiv := .ofBijective classifiedFamily (classifiedFamily_bijective _)
  homEquiv_comp h F := by
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, classifiedFamily_comp]

/-- The flag functor of a quasi-coherent sheaf is representable. -/
instance : (flagSubfunctor E q).toFunctor.IsRepresentable :=
  (flagBundleRepresentableBy E q).isRepresentable

variable {E q}

/-- The representation is given by `classifiedFamily`. -/
private theorem flagBundleRepresentableBy_homEquiv {T : Over X}
    (F : T ⟶ Over.mk (E.flagBundleToBase q)) :
    (flagBundleRepresentableBy E q).homEquiv F = classifiedFamily F :=
  rfl

/-- The `i`th member of the family given by a morphism `F` to the flag bundle over `X` is the class
of the quotient that the `i`th projection of `F` classifies. In particular, the identity of the flag
bundle corresponds to the family of classes of the tautological quotients `flagQuotientπ E q i`,
which is therefore the universal element. -/
-- Apply before `Subfunctor.toFunctor_obj` changes the type of the equivalence.
@[simp↓]
theorem coe_flagBundleRepresentableBy_homEquiv_apply {T : Over X}
    (F : T ⟶ Over.mk (E.flagBundleToBase q)) (i : Fin n) :
    ((flagBundleRepresentableBy E q).homEquiv F).val i =
      Subobject.mk (T.hom.grassmannianClassifiedQuotientπ (F.left ≫ E.flagBundleπ q i)
        (by rw [Category.assoc, flagBundleπ_toBase]; exact Over.w F)).op := by
  rw [flagBundleRepresentableBy_homEquiv, coe_classifiedFamily_apply]
  exact coe_grassmannianRepresentableBy_homEquiv _

/-- The classes of a nested family of finite locally free quotients `p i` of constant ranks `q i`
correspond to the morphism to the flag bundle classifying the family. -/
-- Apply before `Subfunctor.toFunctor_obj` changes the type of the equivalence.
@[simp↓]
theorem flagBundleRepresentableBy_homEquiv_symm_mk {T : Over X}
    {Q : Fin n → FiniteLocallyFreeSheaf T.left} (p : ∀ i, (pullback T.hom).obj E ⟶ (Q i).obj)
    [∀ i, Epi (p i)]
    (h : (fun i ↦ Subobject.mk (p i).op) ∈ (flagSubfunctor E q).obj (op T)) :
    (flagBundleRepresentableBy E q).homEquiv.symm ⟨fun i ↦ Subobject.mk (p i).op, h⟩ =
      Over.homMk
        (flagBundleClassifyingHom p ((mk_op_mem_flagSubfunctor_obj_iff p).mp h).1
          ((mk_op_mem_flagSubfunctor_obj_iff p).mp h).2)
        (flagBundleClassifyingHom_toBase p _ _) := by
  rw [Equiv.symm_apply_eq, flagBundleRepresentableBy_homEquiv, classifiedFamily_homMk]

/-- **The flag functor cuts out the flag bundle in the product of the relative Grassmannians.** A
morphism `t` over `X` to the product factors through the closed immersion of the flag bundle, then
uniquely, if and only if the quotients that the components of `t` classify form an element of the
flag functor, that is, if and only if they are nested. -/
theorem existsUnique_comp_flagBundleToGrassmannianProduct_eq_iff_mem_flagSubfunctor {T : Over X}
    (t : T ⟶ E.grassmannianProduct q) :
    (∃! F : T ⟶ Over.mk (E.flagBundleToBase q),
        F ≫ Over.homMk (E.flagBundleToGrassmannianProduct q)
          (E.flagBundleToGrassmannianProduct_hom q) = t) ↔
      (fun i ↦ ((grassmannianRepresentableBy E (q i)).homEquiv
        (t ≫ Over.homMk (E.grassmannianProductπ q i) (E.grassmannianProductπ_toBase q i))).val) ∈
        (flagSubfunctor E q).obj (op T) := by
  have key (F : T ⟶ Over.mk (E.flagBundleToBase q)) :
      F ≫ Over.homMk (E.flagBundleToGrassmannianProduct q)
          (E.flagBundleToGrassmannianProduct_hom q) = t ↔
        ((flagBundleRepresentableBy E q).homEquiv F).val = fun i ↦
          ((grassmannianRepresentableBy E (q i)).homEquiv (t ≫ Over.homMk
            (E.grassmannianProductπ q i) (E.grassmannianProductπ_toBase q i))).val := by
    refine .trans ?_ funext_iff.symm
    simp only [flagBundleRepresentableBy_homEquiv, coe_classifiedFamily_apply, Subtype.val_inj,
      EmbeddingLike.apply_eq_iff_eq]
    refine ⟨?_, fun h ↦ Limits.Fan.IsLimit.hom_ext (E.grassmannianProductIsLimit q) _ _ fun i ↦ ?_⟩
    · rintro rfl i
      ext
      simp
    · ext
      simpa using congrArg CommaMorphism.left (h i)
  simp only [key]
  refine ⟨fun ⟨F, hF, _⟩ ↦ hF ▸ ((flagBundleRepresentableBy E q).homEquiv F).property, fun h ↦ ?_⟩
  exact (existsUnique_congr fun F ↦ Subtype.ext_iff).mp <|
    (flagBundleRepresentableBy E q).homEquiv.bijective.existsUnique ⟨_, h⟩

end AlgebraicGeometry.Scheme.Modules
