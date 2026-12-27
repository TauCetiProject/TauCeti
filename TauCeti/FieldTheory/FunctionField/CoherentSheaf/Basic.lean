/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.CategoryTheory.Preadditive.Comma
public import TauCeti.CategoryTheory.Preadditive.Pi
public import TauCeti.FieldTheory.FunctionField.Zeta.TorsionMass
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Coherent sheaves on the curve of a function field, by stalks

Let `F / k` be an algebraic function field and `X` the complete regular curve with function field
`F`, whose closed points are the places of `F`. A coherent sheaf `E` on `X` is determined by its
stalks: a finite-dimensional `F`-vector space `V` (the generic stalk), a finitely generated module
`E_P` over the local ring `𝒪_P` of each place, and maps `E_P → V` inducing isomorphisms
`F ⊗ E_P ≃ V`. The kernel of `E_P → V` is the torsion of `E_P`, and its image is a lattice. Such
data come from a coherent sheaf exactly when almost all torsion submodules vanish and some basis of
`V` spans the lattice at almost all places. This file works with these families. The comparison with
sheaves of modules on a scheme `X` is not made here.

Without finiteness conditions, and without the condition on `F ⊗ E_P`, these families are the
objects of a comma category, `TauCeti.StalkFamily k F`, which is preadditive and has biproducts.
Families are built with `StalkFamily.of` and `StalkFamily.homMk`, and `StalkFamily.toGeneric` is the
map `E_P → V`.

For every such family, the *torsion* of `E` at `P` means the kernel of `E_P → V` in this file
(`StalkFamily.torsion`), a *torsion-free* family is one for which all these maps are injective, and
a *torsion family* is one with generic stalk zero (`StalkFamily.ofTorsion`). The kernel contains the
torsion submodule of `E_P`, and equals it if `F ⊗ E_P → V` is injective, as it is for a coherent
sheaf. In general it can be larger: if `V = 0` it is all of `E_P`, which can be free.

The lattice at `P` is described by a *local basis*: a basis `c` of `V` such that the image of `E_P`
consists of the vectors with coordinates in `𝒪_P`. If `c_P` is a local basis for every `P`, equal to
a fixed basis `b` for almost all `P`, then the torsion-free quotient of `E` has rank `dim V` and
degree `-∑_P deg P * ord_P (det_b c_P)`. For example `𝒪(D)` has the local bases `t_P ^ (-D P)`, with
`t_P` a uniformizer, and degree `deg D`. By the product formula the degree does not depend on the
choices (`StalkFamily.HasLatticeDegree.unique`). The degree of a coherent sheaf is the degree of
this quotient plus the degree of the torsion.

## Main definitions

* `TauCeti.StalkFamily k F`: families of stalks with their maps to a generic stalk.
* `TauCeti.StalkFamily.IsLocalBasis`: bases spanning the lattice at a place.
* `TauCeti.StalkFamily.HasLatticeDegree`: the rank and degree of the torsion-free quotient.
* `TauCeti.StalkFamily.torsion` and `TauCeti.StalkFamily.ofTorsion`: the torsion of a family, and a
  family of torsion modules as a stalk family.
* `TauCeti.vectorBundleOfDegree k F r d`: the vector bundles of rank `r` and degree `d`.
* `TauCeti.coherentSheafOfDegree k F r d`: the coherent sheaves of rank `r` and degree `d`.

## Main results

* `TauCeti.StalkFamily.HasLatticeDegree.unique` and `TauCeti.coherentSheafOfDegree.unique`: the rank
  and degree are well defined.
* `TauCeti.StalkFamily.subsingleton_ofTorsion_hom`: there are no nonzero morphisms from a torsion
  family to a torsion-free one.
* `TauCeti.StalkFamily.isoEquivOfInjective`: the isomorphisms of torsion-free families are the
  linear equivalences of the generic stalks which preserve the lattices.
* `TauCeti.StalkFamily.nonempty_iso_ofBases_biprod_ofTorsion`: the torsion is a direct summand.
* `TauCeti.coherentSheafOfDegree_iff_exists_iso`: the coherent sheaves of rank `r` and degree `d`
  are the sums of a vector bundle of rank `r` and degree `d - l` and a torsion sheaf of degree `l`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §2.1 and §4.2.
-/

public noncomputable section

open CategoryTheory Limits Module Function Filter

universe v u

namespace TauCeti

section Defs

variable (k : Type v) (F : Type u) [Field k] [Field F] [Algebra k F]

/-- **Stalk families** on the complete regular curve with function field `F / k`: an `F`-vector
space (the generic stalk), a module over the local ring `𝒪_P` of each place `P` (the stalk at `P`),
and `𝒪_P`-linear maps from the stalks to the generic stalk. -/
abbrev StalkFamily : Type _ :=
  Comma (𝟭 (∀ P : Place k F, ModuleCat.{u} P.integers))
    (Functor.pi' fun P : Place k F ↦ ModuleCat.restrictScalars.{u} (algebraMap P.integers F))

end Defs

variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]

namespace StalkFamily

variable (E E' : StalkFamily k F) (P : Place k F)

/-- The map from the stalk at a place to the generic stalk, semilinear over `𝒪_P → F`. -/
def toGeneric : E.left P →ₛₗ[algebraMap P.integers F] E.right :=
  (ModuleCat.semilinearMapAddEquiv _ _ _).symm (E.hom P)

/-- The map to the generic stalk is the structure morphism of the comma category. -/
theorem toGeneric_apply (x : E.left P) : E.toGeneric P x = (E.hom P).hom x := (rfl)

/-- The stalk family with given stalks, generic stalk and maps between them. -/
abbrev of (M : ∀ P : Place k F, ModuleCat.{u} P.integers) (V : ModuleCat.{u} F)
    (φ : ∀ P, M P →ₛₗ[algebraMap P.integers F] V) : StalkFamily k F where
  left := M
  right := V
  hom P := ModuleCat.semilinearMapAddEquiv _ _ _ (φ P)

variable {E E' P}

@[simp]
theorem toGeneric_of (M : ∀ P : Place k F, ModuleCat.{u} P.integers) (V : ModuleCat.{u} F)
    (φ : ∀ P, M P →ₛₗ[algebraMap P.integers F] V) (P : Place k F) :
    (of M V φ).toGeneric P = φ P :=
  (ModuleCat.semilinearMapAddEquiv _ _ _).symm_apply_apply (φ P)

/-- A morphism of stalk families is compatible with the maps to the generic stalks. -/
theorem right_toGeneric (f : E ⟶ E') (x : E.left P) :
    f.right.hom (E.toGeneric P x) = E'.toGeneric P ((f.left P).hom x) :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (congrFun f.w P)) x).symm

/-- A morphism of stalk families from its linear maps on stalks. -/
def homMk (f : ∀ P : Place k F, E.left P →ₗ[P.integers] E'.left P) (g : E.right →ₗ[F] E'.right)
    (h : ∀ (P : Place k F) (x : E.left P), g (E.toGeneric P x) = E'.toGeneric P (f P x)) :
    E ⟶ E' where
  left := fun P ↦ ModuleCat.ofHom (f P)
  right := ModuleCat.ofHom g
  w := funext fun P ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (h P x).symm

@[simp]
theorem homMk_left_hom (f : ∀ P : Place k F, E.left P →ₗ[P.integers] E'.left P)
    (g : E.right →ₗ[F] E'.right) (h) : ((homMk f g h).left P).hom = f P := (rfl)

@[simp]
theorem homMk_right_hom (f : ∀ P : Place k F, E.left P →ₗ[P.integers] E'.left P)
    (g : E.right →ₗ[F] E'.right) (h) : (homMk f g h).right.hom = g := (rfl)

section

variable {E'' : StalkFamily k F}

/-- Composition of morphisms of stalk families, on the stalk at a place. -/
theorem comp_left_hom_apply (f : E ⟶ E') (g : E' ⟶ E'') (P : Place k F) (x : E.left P) :
    ((f ≫ g).left P).hom x = (g.left P).hom ((f.left P).hom x) := by simp

/-- Composition of morphisms of stalk families, on the generic stalk. -/
theorem comp_right_hom_apply (f : E ⟶ E') (g : E' ⟶ E'') (v : E.right) :
    (f ≫ g).right.hom v = g.right.hom (f.right.hom v) := by simp

/-- Addition of morphisms of stalk families, on the stalk at a place. -/
theorem add_left_hom_apply (f g : E ⟶ E') (P : Place k F) (x : E.left P) :
    ((f + g).left P).hom x = (f.left P).hom x + (g.left P).hom x := by simp

/-- Addition of morphisms of stalk families, on the generic stalk. -/
theorem add_right_hom_apply (f g : E ⟶ E') (v : E.right) :
    (f + g).right.hom v = f.right.hom v + g.right.hom v := by simp

/-- An isomorphism of stalk families followed by its inverse, on the stalk at a place. -/
@[simp]
theorem hom_inv_id_left_apply (e : E ≅ E') (P : Place k F) (x : E.left P) :
    (e.inv.left P).hom ((e.hom.left P).hom x) = x := by
  rw [← comp_left_hom_apply, e.hom_inv_id]
  simp

/-- An isomorphism of stalk families followed by its inverse, on the generic stalk. -/
@[simp]
theorem hom_inv_id_right_apply (e : E ≅ E') (v : E.right) :
    e.inv.right.hom (e.hom.right.hom v) = v := by
  rw [← comp_right_hom_apply, e.hom_inv_id]
  simp

/-- The inverse of an isomorphism of stalk families followed by the isomorphism, on the stalk at a
place. -/
@[simp]
theorem inv_hom_id_left_apply (e : E ≅ E') (P : Place k F) (x : E'.left P) :
    (e.hom.left P).hom ((e.inv.left P).hom x) = x :=
  hom_inv_id_left_apply e.symm P x

/-- The inverse of an isomorphism of stalk families followed by the isomorphism, on the generic
stalk. -/
@[simp]
theorem inv_hom_id_right_apply (e : E ≅ E') (v : E'.right) :
    e.hom.right.hom (e.inv.right.hom v) = v :=
  hom_inv_id_right_apply e.symm v

end

/-- Morphisms of stalk families are equal when they agree on all stalks. -/
theorem hom_ext {f g : E ⟶ E'} (hl : ∀ P x, (f.left P).hom x = (g.left P).hom x)
    (hr : ∀ v, f.right.hom v = g.right.hom v) : f = g :=
  Comma.hom_ext _ _ (funext fun P ↦ ModuleCat.hom_ext <| LinearMap.ext (hl P))
    (ModuleCat.hom_ext <| LinearMap.ext hr)

variable (E P) in
/-- A basis `c` of the generic stalk is a **local basis** of `E` at `P` if the image of the stalk at
`P` consists of the vectors with coordinates in `𝒪_P`, that is, if this image is the `𝒪_P`-lattice
spanned by `c`. -/
def IsLocalBasis {r : ℕ} (c : Basis (Fin r) F E.right) : Prop :=
  ∀ v, v ∈ Set.range (E.toGeneric P) ↔ ∀ i, c.repr v i ∈ P.integers

variable (E) in
/-- The torsion-free quotient of `E` has **rank `r` and degree `d`**: there are a basis `b` of the
generic stalk with `r` elements and local bases `c P` at the places, almost all equal to `b`, such
that `d = -∑_P ord_P (det_b (c P)) * deg P`. -/
def HasLatticeDegree (r : ℕ) (d : ℤ) : Prop :=
  ∃ (b : Basis (Fin r) F E.right) (c : Place k F → Basis (Fin r) F E.right),
    (∀ᶠ P in cofinite, c P = b) ∧ (∀ P, E.IsLocalBasis P (c P)) ∧
      -∑ᶠ P : Place k F, P.ord (b.det (c P)) * P.degree = d

/-- The defining condition of a local basis. -/
theorem isLocalBasis_iff {r : ℕ} {c : Basis (Fin r) F E.right} : E.IsLocalBasis P c ↔
    ∀ v, v ∈ Set.range (E.toGeneric P) ↔ ∀ i, c.repr v i ∈ P.integers := (Iff.rfl)

/-- The defining condition for the rank and degree of the torsion-free quotient. -/
theorem hasLatticeDegree_iff {r : ℕ} {d : ℤ} : E.HasLatticeDegree r d ↔
    ∃ (b : Basis (Fin r) F E.right) (c : Place k F → Basis (Fin r) F E.right),
      (∀ᶠ P in cofinite, c P = b) ∧ (∀ P, E.IsLocalBasis P (c P)) ∧
        -∑ᶠ P : Place k F, P.ord (b.det (c P)) * P.degree = d := (Iff.rfl)

-- The bodies of `torsion` and `ofTorsion` are exposed because the stalks of these families, which
-- are the given kernels and modules, occur in the types of the statements about them.
-- The lemmas `torsion_obj` and `ofTorsion_obj` are not simp lemmas: rewriting the object would keep
-- the simp lemmas about `(torsion k F).map` and `(ofTorsion k F).obj T` from applying.
variable (k F) in
/-- The kernels of the maps from the stalks to the generic stalk. For a coherent sheaf, or whenever
the maps `F ⊗ E_P → V` are injective, these are the torsion submodules of the stalks; for a general
family they can also contain elements that are not torsion. By definition the value of
`(torsion k F).obj E` at `P` is `ModuleCat.of P.integers (LinearMap.ker (E.toGeneric P))`. -/
@[expose, simps -isSimp obj]
def torsion : StalkFamily k F ⥤ ∀ P : Place k F, ModuleCat.{u} P.integers where
  obj E P := ModuleCat.of P.integers (LinearMap.ker (E.toGeneric P))
  map f P := ModuleCat.ofHom <| (f.left P).hom.restrict fun x hx ↦ by
    rw [LinearMap.mem_ker, ← right_toGeneric, LinearMap.mem_ker.mp hx, map_zero]

variable (k F) in
/-- A family of modules over the local rings as a stalk family with generic stalk zero. By
definition `(ofTorsion k F).obj T` is `of T (ModuleCat.of F PUnit) 0`, so its stalk at `P` is
`T P`. -/
@[expose, simps -isSimp obj]
def ofTorsion : (∀ P : Place k F, ModuleCat.{u} P.integers) ⥤ StalkFamily k F where
  obj T := of T (ModuleCat.of F PUnit) 0
  map f := homMk (fun P ↦ (f P).hom) 0 fun _ _ ↦ by simp

/-- The inclusion in `V` of the `𝒪_P`-lattice spanned by a basis `c` of `V`, as a map from the free
module of coordinates. -/
def latticeMap {r : ℕ} {V : ModuleCat.{u} F} (P : Place k F) (c : Basis (Fin r) F V) :
    (Fin r → P.integers) →ₛₗ[algebraMap P.integers F] V where
  toFun a := c.equivFun.symm fun i ↦ (a i : F)
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp [mul_smul, Finset.smul_sum, ValuationSubring.algebraMap_apply]

/-- The coordinates of a lattice vector are the given integral ones. -/
@[simp]
theorem repr_latticeMap {r : ℕ} {V : ModuleCat.{u} F} (c : Basis (Fin r) F V)
    (a : Fin r → P.integers) (i : Fin r) : c.repr (latticeMap P c a) i = a i :=
  congrFun (c.equivFun.apply_symm_apply _) i

/-- The lattice spanned by `c` consists of the vectors with integral coordinates. -/
theorem mem_range_latticeMap {r : ℕ} {V : ModuleCat.{u} F} (c : Basis (Fin r) F V) (v : V) :
    v ∈ Set.range (latticeMap P c) ↔ ∀ i, c.repr v i ∈ P.integers := by
  refine ⟨?_, fun h ↦ ⟨fun i ↦ ⟨c.repr v i, h i⟩, c.ext_elem fun i ↦ ?_⟩⟩
  · rintro ⟨a, rfl⟩ i
    rw [repr_latticeMap]
    exact (a i).property
  · rw [repr_latticeMap]

/-- An integral combination of a basis determines its coordinates. -/
theorem latticeMap_injective {r : ℕ} {V : ModuleCat.{u} F} (c : Basis (Fin r) F V) :
    Injective (latticeMap P c) := fun a a' h ↦ funext fun i ↦ Subtype.ext <| by
  rw [← repr_latticeMap c, h, repr_latticeMap]

/-- The torsion-free family with generic stalk `V` whose stalk at `P` is the lattice spanned by
`c P`. -/
abbrev ofBases {r : ℕ} (V : ModuleCat.{u} F) (c : Place k F → Basis (Fin r) F V) :
    StalkFamily k F :=
  of (fun P ↦ ModuleCat.of P.integers (Fin r → P.integers)) V fun P ↦ latticeMap P (c P)

/-- A morphism which is bijective on generic stalks and maps the lattices onto each other preserves
rank and degree. -/
theorem HasLatticeDegree.of_hom {r : ℕ} {d : ℤ} (h : E.HasLatticeDegree r d) (f : E ⟶ E')
    (hf : Bijective f.right.hom)
    (hr : ∀ P y, ∃ x, E'.toGeneric P ((f.left P).hom x) = E'.toGeneric P y) :
    E'.HasLatticeDegree r d := by
  obtain ⟨b, c, hbc, hc, hd⟩ := h
  let e := LinearEquiv.ofBijective f.right.hom hf
  have he (v) : e v = f.right.hom v := LinearEquiv.ofBijective_apply _ v
  refine ⟨b.map e, fun P ↦ (c P).map e, hbc.mono fun P hP ↦ congrArg (·.map e) hP, fun P v ↦ ?_, ?_⟩
  · have : v ∈ Set.range (E'.toGeneric P) ↔ e.symm v ∈ Set.range (E.toGeneric P) := by
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := hr P y
        exact ⟨x, by rw [← hx, ← right_toGeneric, ← he, e.symm_apply_apply]⟩
      · rintro ⟨x, hx⟩
        exact ⟨(f.left P).hom x, by rw [← right_toGeneric, hx, ← he, e.apply_symm_apply]⟩
    rw [this, hc P]
    simp
  · simpa [Basis.det_map, Function.comp_def] using hd

/-! ### Torsion -/

/-- A morphism acts on the kernels of the maps to the generic stalks by restriction. -/
@[simp]
theorem coe_torsion_map_apply (f : E ⟶ E') (P : Place k F)
    (x : LinearMap.ker (E.toGeneric P)) :
    (((torsion k F).map f P).hom x : LinearMap.ker (E'.toGeneric P)).val =
      (f.left P).hom x.val := (rfl)

@[simp]
theorem ofTorsion_map_left (T T' : ∀ P : Place k F, ModuleCat.{u} P.integers) (f : T ⟶ T')
    (P : Place k F) : ((ofTorsion k F).map f).left P = f P := (rfl)

/-- The generic stalk of a torsion family is zero. -/
instance subsingleton_ofTorsion_right (T : ∀ P : Place k F, ModuleCat.{u} P.integers) :
    Subsingleton ((ofTorsion k F).obj T).right :=
  inferInstanceAs (Subsingleton PUnit)

/-- Morphisms between torsion families are the families of linear maps. -/
def fullyFaithfulOfTorsion : (ofTorsion k F).FullyFaithful where
  preimage f := f.left
  map_preimage f := hom_ext (fun P x ↦ congr($(ofTorsion_map_left _ _ f.left P).hom x))
    fun _ ↦ Subsingleton.elim _ _

/-- The morphisms from a stalk family to a torsion family are the families of linear maps between
the stalks. -/
def homOfTorsionEquiv (E : StalkFamily k F) (T : ∀ P : Place k F, ModuleCat.{u} P.integers) :
    (E ⟶ (ofTorsion k F).obj T) ≃ ∀ P : Place k F, E.left P ⟶ T P where
  toFun f := f.left
  invFun f := homMk (fun P ↦ (f P).hom) 0 fun _ _ ↦ Subsingleton.elim _ _
  left_inv _ := hom_ext (fun _ x ↦ LinearMap.congr_fun (homMk_left_hom _ _ _) x)
    fun _ ↦ Subsingleton.elim _ _
  right_inv _ := funext fun _ ↦ ModuleCat.hom_ext (homMk_left_hom _ _ _)

@[simp]
theorem homOfTorsionEquiv_apply (E : StalkFamily k F)
    (T : ∀ P : Place k F, ModuleCat.{u} P.integers) (f : E ⟶ (ofTorsion k F).obj T)
    (P : Place k F) : homOfTorsionEquiv E T f P = f.left P := (rfl)

@[simp]
theorem homOfTorsionEquiv_symm_left (E : StalkFamily k F)
    (T : ∀ P : Place k F, ModuleCat.{u} P.integers) (f : ∀ P : Place k F, E.left P ⟶ T P)
    (P : Place k F) : ((homOfTorsionEquiv E T).symm f).left P = f P := (rfl)

/-- The map to the generic stalk of a torsion family vanishes. -/
@[simp]
theorem toGeneric_ofTorsion (T : ∀ P : Place k F, ModuleCat.{u} P.integers) (x : T P) :
    ((ofTorsion k F).obj T).toGeneric P x = 0 := Subsingleton.elim _ _

/-- There are no nonzero morphisms from a torsion family to a torsion-free one. -/
theorem subsingleton_ofTorsion_hom (hE : ∀ P, Injective (E.toGeneric P))
    (T : ∀ P : Place k F, ModuleCat.{u} P.integers) :
    Subsingleton ((ofTorsion k F).obj T ⟶ E) := by
  have hr (f : (ofTorsion k F).obj T ⟶ E) (v) : f.right.hom v = 0 := by
    rw [Subsingleton.elim v 0, map_zero]
  have hl (f : (ofTorsion k F).obj T ⟶ E) (P x) : (f.left P).hom x = 0 :=
    hE P (by rw [← right_toGeneric, hr, map_zero])
  exact ⟨fun f g ↦ hom_ext (fun P x ↦ by rw [hl, hl]) fun v ↦ by rw [hr, hr]⟩

/-! ### Torsion-free families -/

/-- Morphisms into a torsion-free family are determined by the map on generic stalks. -/
theorem hom_ext_of_injective (hE' : ∀ P, Injective (E'.toGeneric P)) {f g : E ⟶ E'}
    (h : f.right = g.right) : f = g :=
  hom_ext (fun P x ↦ hE' P (by rw [← right_toGeneric, ← right_toGeneric, h])) fun v ↦ by rw [h]

/-- A linear map of generic stalks which maps the images of the stalks into each other comes from a
morphism, if the target is torsion-free. -/
def homOfInjective (hE' : ∀ P, Injective (E'.toGeneric P)) (g : E.right →ₗ[F] E'.right)
    (h : ∀ P x, g (E.toGeneric P x) ∈ Set.range (E'.toGeneric P)) : E ⟶ E' :=
  -- `E.toGeneric P` is `E.hom P` as a semilinear map, so `φ P` is `g ∘ E.toGeneric P`.
  let φ (P : Place k F) := ((ModuleCat.restrictScalars (algebraMap P.integers F)).map
    (ModuleCat.ofHom g)).hom ∘ₗ (E.hom P).hom
  homMk (fun P ↦ (φ P).codLift (E'.hom P).hom (hE' P) (h P)) g
    fun P x ↦ (LinearMap.congr_fun ((φ P).comp_codLift _ (hE' P) (h P)) x).symm

@[simp]
theorem homOfInjective_right (hE' : ∀ P, Injective (E'.toGeneric P)) (g : E.right →ₗ[F] E'.right)
    (h : ∀ P x, g (E.toGeneric P x) ∈ Set.range (E'.toGeneric P)) :
    (homOfInjective hE' g h).right = ModuleCat.ofHom g := (rfl)

/-- The isomorphisms between torsion-free families are the linear equivalences of the generic stalks
which map the lattices onto each other. -/
def isoEquivOfInjective (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) : (E ≅ E') ≃ {g : E.right ≃ₗ[F] E'.right //
      ∀ P v, v ∈ Set.range (E.toGeneric P) ↔ g v ∈ Set.range (E'.toGeneric P)} where
  toFun e := ⟨((Comma.snd _ _).mapIso e).toLinearEquiv, fun P v ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(e.hom.left P).hom x, by simp [← right_toGeneric]⟩
    · rintro ⟨y, hy⟩
      exact ⟨(e.inv.left P).hom y, by simp [← right_toGeneric, hy]⟩⟩
  invFun g :=
    { hom := homOfInjective hE' g.val fun P x ↦ (g.property P _).mp ⟨x, rfl⟩
      inv := homOfInjective hE g.val.symm fun P y ↦ (g.property P _).mpr
        ⟨y, (g.val.apply_symm_apply _).symm⟩
      hom_inv_id := hom_ext_of_injective hE <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
        simp
      inv_hom_id := hom_ext_of_injective hE' <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
        simp }
  left_inv e := Iso.ext <| hom_ext_of_injective hE' <| ModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
    simp
  right_inv g := Subtype.ext <| LinearEquiv.ext fun v ↦ by simp

@[simp]
theorem isoEquivOfInjective_apply (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) (e : E ≅ E') (v : E.right) :
    (isoEquivOfInjective hE hE' e).val v = e.hom.right.hom v := (rfl)

@[simp]
theorem isoEquivOfInjective_apply_symm (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) (e : E ≅ E') (v : E'.right) :
    (isoEquivOfInjective hE hE' e).val.symm v = e.inv.right.hom v := (rfl)

@[simp]
theorem isoEquivOfInjective_symm_apply_hom_right (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) (g) :
    ((isoEquivOfInjective hE hE').symm g).hom.right = ModuleCat.ofHom g.val.toLinearMap := (rfl)

@[simp]
theorem isoEquivOfInjective_symm_apply_inv_right (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) (g) :
    ((isoEquivOfInjective hE hE').symm g).inv.right = ModuleCat.ofHom g.val.symm.toLinearMap :=
  (rfl)

/-- The linear equivalence of the identity is the identity. -/
@[simp]
theorem isoEquivOfInjective_refl (hE : ∀ P, Injective (E.toGeneric P)) :
    (isoEquivOfInjective hE hE (Iso.refl E)).val = LinearEquiv.refl F E.right :=
  LinearEquiv.ext fun v ↦ by simp

/-- The linear equivalence of a composite is the composite of the linear equivalences. -/
@[simp]
theorem isoEquivOfInjective_trans {E'' : StalkFamily k F} (hE : ∀ P, Injective (E.toGeneric P))
    (hE' : ∀ P, Injective (E'.toGeneric P)) (hE'' : ∀ P, Injective (E''.toGeneric P))
    (e : E ≅ E') (e' : E' ≅ E'') : (isoEquivOfInjective hE hE'' (e ≪≫ e')).val =
      (isoEquivOfInjective hE hE' e).val ≪≫ₗ (isoEquivOfInjective hE' hE'' e').val :=
  LinearEquiv.ext fun v ↦ by simp

/-! ### Local bases -/

/-- The bases defining a torsion-free family are local bases of it. -/
theorem isLocalBasis_ofBases {r : ℕ} (V : ModuleCat.{u} F) (c : Place k F → Basis (Fin r) F V)
    (P : Place k F) : (ofBases V c).IsLocalBasis P (c P) := fun v ↦ by
  rw [toGeneric_of]
  exact mem_range_latticeMap _ v

/-- A family defined by bases is torsion-free. -/
theorem toGeneric_ofBases_injective {r : ℕ} (V : ModuleCat.{u} F)
    (c : Place k F → Basis (Fin r) F V) (P : Place k F) :
    Injective ((ofBases V c).toGeneric P) := by
  rw [toGeneric_of]
  exact latticeMap_injective _

/-- The rank and degree of the family defined by bases `c P`, almost all equal to a basis `b`. -/
theorem hasLatticeDegree_ofBases {r : ℕ} {V : ModuleCat.{u} F} {b : Basis (Fin r) F V}
    {c : Place k F → Basis (Fin r) F V} (hbc : ∀ᶠ P in cofinite, c P = b) :
    (ofBases V c).HasLatticeDegree r (-∑ᶠ P : Place k F, P.ord (b.det (c P)) * P.degree) :=
  hasLatticeDegree_iff.mpr ⟨b, c, hbc, isLocalBasis_ofBases V c, rfl⟩

/-- The integral coordinates of an element of the stalk in a local basis. -/
def IsLocalBasis.coord {r : ℕ} {c : Basis (Fin r) F E.right} (hc : E.IsLocalBasis P c) :
    E.left P →ₗ[P.integers] (Fin r → P.integers) where
  toFun x i := ⟨c.repr (E.toGeneric P x) i, (hc _).mp ⟨x, rfl⟩ i⟩
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp [LinearMap.map_smulₛₗ]

@[simp]
theorem IsLocalBasis.coe_coord_apply {r : ℕ} {c : Basis (Fin r) F E.right}
    (hc : E.IsLocalBasis P c) (x : E.left P) (i : Fin r) :
    (hc.coord x i : F) = c.repr (E.toGeneric P x) i := (rfl)

/-- The image of an element of the stalk is the combination of the local basis with its integral
coordinates. -/
@[simp]
theorem IsLocalBasis.latticeMap_coord {r : ℕ} {c : Basis (Fin r) F E.right}
    (hc : E.IsLocalBasis P c) (x : E.left P) : latticeMap P c (hc.coord x) = E.toGeneric P x :=
  c.ext_elem fun i ↦ by rw [repr_latticeMap, hc.coe_coord_apply]

/-- Every family of integral coordinates is attained on the stalk. -/
theorem IsLocalBasis.coord_surjective {r : ℕ} {c : Basis (Fin r) F E.right}
    (hc : E.IsLocalBasis P c) : Surjective hc.coord := fun a ↦ by
  obtain ⟨x, hx⟩ := (hc (latticeMap P c a)).mpr ((mem_range_latticeMap c _).mp ⟨a, rfl⟩)
  exact ⟨x, latticeMap_injective c (by rw [hc.latticeMap_coord, hx])⟩

/-- The elements of the stalk with coordinates zero are those with zero image in the generic
stalk. -/
@[simp]
theorem IsLocalBasis.coord_eq_zero_iff {r : ℕ} {c : Basis (Fin r) F E.right}
    (hc : E.IsLocalBasis P c) {x : E.left P} : hc.coord x = 0 ↔ E.toGeneric P x = 0 := by
  rw [← hc.latticeMap_coord, ← map_zero (latticeMap P c), (latticeMap_injective c).eq_iff]

/-- Two local bases at `P` differ by a matrix with unit determinant. -/
theorem IsLocalBasis.ord_det_eq_zero {r : ℕ} {c c' : Basis (Fin r) F E.right}
    (hc : E.IsLocalBasis P c) (hc' : E.IsLocalBasis P c') : P.ord (c.det c') = 0 := by
  have key {c c' : Basis (Fin r) F E.right} (hc : E.IsLocalBasis P c)
      (hc' : E.IsLocalBasis P c') : 0 ≤ P.ord (c.det c') := by
    rw [← P.mem_integers_iff_ord_nonneg, Basis.det_apply, ← ValuationSubring.mem_toSubring,
      ← mem_subalgebraOfSubring]
    refine Subalgebra.det_mem (Subalgebra.mem_matrix.mpr fun i j ↦ ?_)
    rw [mem_subalgebraOfSubring, ValuationSubring.mem_toSubring, Basis.toMatrix_apply]
    exact (hc _).mp ((hc' _).mpr fun l ↦ by
      rw [c'.repr_self, Finsupp.single_apply]; split_ifs <;> simp [one_mem, zero_mem]) i
  have h := P.ord_mul (c.isUnit_det c').ne_zero (c'.isUnit_det c).ne_zero
  rw [Basis.det_mul_det, Basis.det_self, P.ord_one] at h
  have h1 := key hc hc'
  have h2 := key hc' hc
  omega

/-- **The rank and the degree are well defined.** For the degree this is the product formula,
applied to the determinant of the change between two bases of the generic stalk. -/
theorem HasLatticeDegree.unique (hF : IsFunctionField k F) {r r' : ℕ} {d d' : ℤ}
    (h : E.HasLatticeDegree r d) (h' : E.HasLatticeDegree r' d') : r = r' ∧ d = d' := by
  obtain ⟨b, c, -, hc, rfl⟩ := h
  obtain ⟨b', c', hbc', hc', rfl⟩ := h'
  obtain rfl : r = r' := by
    simpa using (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis b')
  refine ⟨rfl, congrArg _ ?_⟩
  have hfin {b : Basis (Fin r) F E.right} {c : Place k F → Basis (Fin r) F E.right}
      (h : ∀ᶠ P in cofinite, c P = b) :
      (support fun P : Place k F ↦ P.ord (b.det (c P)) * (P.degree : ℤ)).Finite :=
    (eventually_cofinite.mp h).subset fun P hP (hP' : c P = b) ↦ hP (by
      simp only [hP', b.det_self, P.ord_one, zero_mul])
  let z : Fˣ := (b.isUnit_det b').unit
  have hz : (support fun P : Place k F ↦ P.ord (z : F) * (P.degree : ℤ)).Finite :=
    (Place.finite_setOf_ord_ne_zero hF (z : F)).subset fun P hP ↦ left_ne_zero_of_mul hP
  have key (P : Place k F) : P.ord (b.det (c P)) * (P.degree : ℤ) =
      P.ord (z : F) * P.degree + P.ord (b'.det (c' P)) * P.degree := by
    rw [← Basis.det_mul_det b b' (c P), ← Basis.det_mul_det b' (c' P) (c P),
      P.ord_mul (b.isUnit_det b').ne_zero
        (mul_ne_zero (b'.isUnit_det (c' P)).ne_zero ((c' P).isUnit_det (c P)).ne_zero),
      P.ord_mul (b'.isUnit_det (c' P)).ne_zero ((c' P).isUnit_det (c P)).ne_zero,
      (hc' P).ord_det_eq_zero (hc P), add_zero, add_mul, IsUnit.unit_spec]
  rw [finsum_congr key, finsum_add_distrib hz (hfin hbc'), Divisor.finsum_ord_mul_degree hF,
    zero_add]

/-- If every stalk of `E` is, by maps `s`, `i` and `p`, the direct sum of the free module on a local
basis and of a module `T P` with zero image in the generic stalk, then `E` is the direct sum of the
torsion-free family spanned by the local bases and of the torsion family `T`. The latter is written
out as `of T (ModuleCat.of F PUnit) 0`, so that its stalks are syntactically the modules `T P`. -/
private theorem nonempty_iso_ofBases_biprod_of_split {r : ℕ}
    {c : Place k F → Basis (Fin r) F E.right} (hc : ∀ P, E.IsLocalBasis P (c P))
    {T : ∀ P : Place k F, ModuleCat.{u} P.integers}
    (s : ∀ P : Place k F, (Fin r → P.integers) →ₗ[P.integers] E.left P)
    (i : ∀ P : Place k F, T P →ₗ[P.integers] E.left P)
    (p : ∀ P : Place k F, E.left P →ₗ[P.integers] T P) (hs : ∀ P a, (hc P).coord (s P a) = a)
    (hi : ∀ P x, E.toGeneric P (i P x) = 0) (hps : ∀ P a, p P (s P a) = 0)
    (hpi : ∀ P x, p P (i P x) = x) (htot : ∀ P x, s P ((hc P).coord x) + i P (p P x) = x) :
    Nonempty (E ≅ ofBases E.right c ⊞ of T (ModuleCat.of F PUnit) 0) := by
  let b : BinaryBicone (ofBases E.right c) (of T (ModuleCat.of F PUnit) 0) :=
    { pt := E
      fst := homMk (fun P ↦ (hc P).coord) LinearMap.id fun P x ↦ by
        rw [toGeneric_of, (hc P).latticeMap_coord, LinearMap.id_apply]
      snd := homMk p 0 fun P x ↦ by simp
      inl := homMk s LinearMap.id fun P a ↦ by
        rw [toGeneric_of, ← (hc P).latticeMap_coord, hs, LinearMap.id_apply]
      inr := homMk i 0 fun P x ↦ by simp [hi]
      inl_fst := hom_ext (fun P a ↦ by simp [hs]) fun _ ↦ by simp
      inl_snd := hom_ext (fun P a ↦ by simp [hps]) fun _ ↦ by simp
      inr_fst := Subsingleton.elim (h := subsingleton_ofTorsion_hom
        (toGeneric_ofBases_injective E.right c) _) _ _
      inr_snd := hom_ext (fun P x ↦ by simp [hpi]) fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨biprod.uniqueUpToIso _ _ (b := b) (isBinaryBilimitOfTotal b <| hom_ext
    (fun P x ↦ by simp [b, htot]) fun v ↦ by simp [b])⟩

/-- **The torsion of a coherent sheaf is a direct summand.** If `E` has a local basis at every
place, it is the direct sum of the torsion-free family spanned by these bases and of the kernels
`(torsion k F).obj E` of the maps to the generic stalk: the maps to the lattices split because
lattices are free. -/
theorem nonempty_iso_ofBases_biprod_ofTorsion {r : ℕ} {c : Place k F → Basis (Fin r) F E.right}
    (hc : ∀ P, E.IsLocalBasis P (c P)) :
    Nonempty (E ≅ ofBases E.right c ⊞ (ofTorsion k F).obj ((torsion k F).obj E)) := by
  choose s hs using fun P ↦ (hc P).coord.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hc P).coord_surjective)
  have hs (P : Place k F) (a) : (hc P).coord (s P a) = a := LinearMap.congr_fun (hs P) a
  let p (P : Place k F) : E.left P →ₗ[P.integers] LinearMap.ker (E.toGeneric P) :=
    (LinearMap.id - s P ∘ₗ (hc P).coord).codRestrict _ fun x ↦ by
      rw [LinearMap.mem_ker, ← (hc P).coord_eq_zero_iff]
      simp [hs]
  have hps (P : Place k F) (a) : p P (s P a) = 0 := Subtype.ext <| by simp [p, hs]
  have hpi (P : Place k F) (x : LinearMap.ker (E.toGeneric P)) : p P x = x := Subtype.ext <| by
    simp [p, (hc P).coord_eq_zero_iff.mpr x.property]
  have htot (P : Place k F) (x) : s P ((hc P).coord x) + (p P x : E.left P) = x := by simp [p]
  exact nonempty_iso_ofBases_biprod_of_split hc s (fun P ↦ (LinearMap.ker (E.toGeneric P)).subtype)
    p hs (fun P x ↦ x.property) hps hpi htot

variable (E E') in
/-- The identity `fst ≫ inl + snd ≫ inr = 𝟙` on the stalk at a place. -/
private theorem biprod_total_left (P : Place k F) (x : (E ⊞ E').left P) :
    ((biprod.inl : E ⟶ E ⊞ E').left P).hom (((biprod.fst : E ⊞ E' ⟶ E).left P).hom x) +
      ((biprod.inr : E' ⟶ E ⊞ E').left P).hom (((biprod.snd : E ⊞ E' ⟶ E').left P).hom x) = x := by
  rw [← comp_left_hom_apply, ← comp_left_hom_apply, ← add_left_hom_apply, biprod.total]
  simp

variable (E E') in
/-- The identity `fst ≫ inl + snd ≫ inr = 𝟙` on the generic stalk. -/
private theorem biprod_total_right (v : (E ⊞ E').right) :
    (biprod.inl : E ⟶ E ⊞ E').right.hom ((biprod.fst : E ⊞ E' ⟶ E).right.hom v) +
      (biprod.inr : E' ⟶ E ⊞ E').right.hom ((biprod.snd : E ⊞ E' ⟶ E').right.hom v) = v := by
  rw [← comp_right_hom_apply, ← comp_right_hom_apply, ← add_right_hom_apply, biprod.total]
  simp

variable (E E') in
/-- The identity `inr ≫ snd = 𝟙` on the stalk at a place. -/
private theorem biprod_inr_snd_left (P : Place k F) (x : E'.left P) :
    ((biprod.snd : E ⊞ E' ⟶ E').left P).hom (((biprod.inr : E' ⟶ E ⊞ E').left P).hom x) = x := by
  rw [← comp_left_hom_apply, biprod.inr_snd]
  simp

variable (E E') in
/-- The identity `inl ≫ fst = 𝟙` on the generic stalk. -/
private theorem biprod_inl_fst_right (v : E.right) :
    (biprod.fst : E ⊞ E' ⟶ E).right.hom ((biprod.inl : E ⟶ E ⊞ E').right.hom v) = v := by
  rw [← comp_right_hom_apply, biprod.inl_fst]
  simp

/-- Adding a torsion family does not change the lattices. -/
theorem HasLatticeDegree.biprod_ofTorsion {r : ℕ} {d : ℤ} (h : E.HasLatticeDegree r d)
    (T : ∀ P : Place k F, ModuleCat.{u} P.integers) :
    (E ⊞ (ofTorsion k F).obj T).HasLatticeDegree r d := by
  let E' := (ofTorsion k F).obj T
  have h0 (v : E'.right) : (biprod.inr : E' ⟶ E ⊞ E').right.hom v = 0 := by
    rw [Subsingleton.elim v 0, map_zero]
  refine h.of_hom (biprod.inl : E ⟶ E ⊞ E') (bijective_iff_has_inverse.mpr
    ⟨(biprod.fst : E ⊞ E' ⟶ E).right.hom, fun v ↦ ?_, fun v ↦ ?_⟩) fun P y ↦
      ⟨((biprod.fst : E ⊞ E' ⟶ E).left P).hom y, ?_⟩
  · exact biprod_inl_fst_right E E' v
  · simpa only [h0, add_zero] using biprod_total_right E E' v
  · conv_rhs => rw [← biprod_total_left E E' P y, map_add, ← right_toGeneric biprod.inr, h0,
      add_zero]

/-- The torsion of the sum of a torsion-free family and a torsion family is isomorphic to the
torsion family. -/
theorem nonempty_iso_torsion_biprod_ofTorsion (hE : ∀ P, Injective (E.toGeneric P))
    (T : ∀ P : Place k F, ModuleCat.{u} P.integers) :
    Nonempty ((torsion k F).obj (E ⊞ (ofTorsion k F).obj T) ≅ T) := by
  let E' := (ofTorsion k F).obj T
  let f (P : Place k F) : T P →ₗ[P.integers] LinearMap.ker ((E ⊞ E').toGeneric P) :=
    ((biprod.inr : E' ⟶ E ⊞ E').left P).hom.codRestrict _ fun x ↦ by
      rw [LinearMap.mem_ker, ← right_toGeneric (E := E')]
      exact (congrArg _ (toGeneric_ofTorsion T x)).trans (map_zero _)
  refine ⟨(Pi.isoMk fun P ↦
    (LinearEquiv.ofBijective (f P) ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩).toModuleIso).symm⟩
  · have hs (x : T P) : ((biprod.snd : E ⊞ E' ⟶ E').left P).hom (f P x).val = x :=
      (congrArg _ (LinearMap.codRestrict_apply _ _ x)).trans (biprod_inr_snd_left E E' P x)
    rw [← hs x, h, hs]
  · refine ⟨((biprod.snd : E ⊞ E' ⟶ E').left P).hom x.val, Subtype.ext ?_⟩
    have h0 : ((biprod.fst : E ⊞ E' ⟶ E).left P).hom x.val = 0 := hE P <| by
      rw [← right_toGeneric, LinearMap.mem_ker.mp x.property, map_zero, map_zero]
    have h := biprod_total_left E E' P x.val
    rw [h0, map_zero, zero_add] at h
    exact h

end StalkFamily

variable (k F) in
/-- **Vector bundles of rank `r` and degree `d`**, by their stalks: the torsion-free stalk families
whose lattices have rank `r` and degree `d`. -/
def vectorBundleOfDegree (r : ℕ) (d : ℤ) : ObjectProperty (StalkFamily k F) :=
  fun E ↦ (∀ P, Injective (E.toGeneric P)) ∧ E.HasLatticeDegree r d

variable (k F) in
/-- **Coherent sheaves of rank `r` and degree `d`**, by their stalks: the stalk families whose
torsion is a torsion sheaf of some degree `l` and whose torsion-free quotient has rank `r` and
degree `d - l`. -/
def coherentSheafOfDegree (r : ℕ) (d : ℤ) : ObjectProperty (StalkFamily k F) :=
  fun E ↦ ∃ l : ℕ, torsionSheafOfDegree k F l ((StalkFamily.torsion k F).obj E) ∧
    E.HasLatticeDegree r (d - l)

variable {r : ℕ} {d : ℤ}

/-- The defining condition of a vector bundle of rank `r` and degree `d`. -/
theorem vectorBundleOfDegree_iff {E : StalkFamily k F} : vectorBundleOfDegree k F r d E ↔
    (∀ P, Injective (E.toGeneric P)) ∧ E.HasLatticeDegree r d := (Iff.rfl)

/-- A family defined by bases `c P`, almost all equal to a basis `b`, is a vector bundle. -/
theorem vectorBundleOfDegree_ofBases {V : ModuleCat.{u} F} {b : Basis (Fin r) F V}
    {c : Place k F → Basis (Fin r) F V} (hbc : ∀ᶠ P in cofinite, c P = b) :
    vectorBundleOfDegree k F r (-∑ᶠ P : Place k F, P.ord (b.det (c P)) * P.degree)
      (StalkFamily.ofBases V c) :=
  vectorBundleOfDegree_iff.mpr
    ⟨StalkFamily.toGeneric_ofBases_injective V c, StalkFamily.hasLatticeDegree_ofBases hbc⟩

/-- The defining condition of a coherent sheaf of rank `r` and degree `d`. -/
theorem coherentSheafOfDegree_iff {E : StalkFamily k F} : coherentSheafOfDegree k F r d E ↔
    ∃ l : ℕ, torsionSheafOfDegree k F l ((StalkFamily.torsion k F).obj E) ∧
      E.HasLatticeDegree r (d - l) := (Iff.rfl)

namespace StalkFamily

/-- The rank and degree of the torsion-free quotient are invariant under isomorphism. -/
theorem HasLatticeDegree.of_iso {E E' : StalkFamily k F} (h : E.HasLatticeDegree r d)
    (e : E ≅ E') : E'.HasLatticeDegree r d :=
  h.of_hom e.hom (bijective_iff_has_inverse.mpr ⟨e.inv.right.hom, hom_inv_id_right_apply e,
    inv_hom_id_right_apply e⟩) fun P y ↦
      ⟨(e.inv.left P).hom y, congrArg _ (inv_hom_id_left_apply e P y)⟩

end StalkFamily

instance : (vectorBundleOfDegree k F r d).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨fun P x y hxy ↦
    (LeftInverse.injective (StalkFamily.inv_hom_id_left_apply e P))
    (h.1 P ((StalkFamily.right_toGeneric e.inv x).symm.trans
      ((congrArg _ hxy).trans (StalkFamily.right_toGeneric e.inv y)))), h.2.of_iso e⟩

instance : (coherentSheafOfDegree k F r d).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨l, hl, h⟩ ↦
    ⟨l, (torsionSheafOfDegree k F l).prop_of_iso ((StalkFamily.torsion k F).mapIso e) hl,
      h.of_iso e⟩

/-- The rank and the degree of a coherent sheaf are well defined. -/
theorem coherentSheafOfDegree.unique (hF : IsFunctionField k F) {r' : ℕ} {d' : ℤ}
    {E : StalkFamily k F} (h : coherentSheafOfDegree k F r d E)
    (h' : coherentSheafOfDegree k F r' d' E) : r = r' ∧ d = d' := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨l', hl', h'⟩ := h'
  obtain rfl := hl.unique hl'
  exact (h.unique hF h').imp_right sub_left_inj.mp

/-- **A coherent sheaf is the sum of a vector bundle and a torsion sheaf.** The coherent sheaves of
rank `r` and degree `d` are the families isomorphic to `B ⊕ T`, with `B` a vector bundle of rank `r`
and degree `d - l` and `T` a torsion sheaf of degree `l`, for some `l`. -/
theorem coherentSheafOfDegree_iff_exists_iso {E : StalkFamily k F} :
    coherentSheafOfDegree k F r d E ↔ ∃ (l : ℕ) (B : StalkFamily k F)
      (T : ∀ P : Place k F, ModuleCat.{u} P.integers), vectorBundleOfDegree k F r (d - l) B ∧
        torsionSheafOfDegree k F l T ∧
          Nonempty (E ≅ B ⊞ (StalkFamily.ofTorsion k F).obj T) := by
  constructor
  · rintro ⟨l, hl, b, c, hbc, hc, hd⟩
    exact ⟨l, _, _, hd ▸ vectorBundleOfDegree_ofBases hbc, hl,
      StalkFamily.nonempty_iso_ofBases_biprod_ofTorsion hc⟩
  · rintro ⟨l, B, T, hB, hT, ⟨e⟩⟩
    obtain ⟨e'⟩ := StalkFamily.nonempty_iso_torsion_biprod_ofTorsion hB.1 T
    exact (coherentSheafOfDegree k F r d).prop_of_iso e.symm
      ⟨l, (torsionSheafOfDegree k F l).prop_of_iso e'.symm hT, hB.2.biprod_ofTorsion T⟩

end TauCeti
