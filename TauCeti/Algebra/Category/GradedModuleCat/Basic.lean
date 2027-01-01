/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Module.GradedModule.Shift
import Mathlib.Order.Int.LeastGreatest
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# The category of graded modules

Let `𝒜 : ℤ → Submodule k A` be a family of `k`-submodules of a `k`-algebra `A`, typically the
pieces of a `GradedAlgebra`. A **graded `𝒜`-module** is an `A`-module `M` with an internal
`ℤ`-grading `M = ⨁ₚ Mₚ` by `k`-submodules, in the sense of `TauCeti.InternalGrading`, on which
`𝒜` acts compatibly: `𝒜ᵢ • Mₚ ⊆ M_{i+p}`. A morphism of graded modules is an `A`-linear map of
degree zero, sending `Mₚ` into `Nₚ` for every `p`.

This file makes graded `𝒜`-modules into a `k`-linear category `TauCeti.GradedModuleCat 𝒜`, with
a faithful additive forgetful functor to `ModuleCat A`, and constructs its **grading shift**
`TauCeti.GradedModuleCat.shift 𝒜`, the `k`-linear autoequivalence `M ↦ M{1}` of the category
with `(M{1})ₚ = M_{p-1}`. This is the convention under which the class of `M{1}` in a graded
Grothendieck group is `q` times the class of `M`, and it agrees with the shift of
`TauCeti.GradedVectorSpace`. Graded Grothendieck groups, graded Ext and graded Cartan maps of
graded algebras are formed in this category with this shift.

## Main definitions

* `TauCeti.GradedModuleCat 𝒜`: the category of graded `𝒜`-modules.
* `TauCeti.GradedModuleCat.ofInternalGrading`: an internally graded module over the trivially
  graded coefficient ring.
* `TauCeti.GradedModuleCat.ofHom`: the morphism given by an `A`-linear map of degree zero.
* `TauCeti.GradedModuleCat.isoMk`: the isomorphism given by an `A`-linear equivalence which
  preserves and reflects degrees.
* `TauCeti.GradedModuleCat.toModuleCat`: the forgetful functor to `ModuleCat A`.
* `TauCeti.GradedModuleCat.shiftFunctor`: the shift `M ↦ M{n}`, with `(M{n})ₚ = M_{p-n}`.
* `TauCeti.GradedModuleCat.shift`: the grading shift `M ↦ M{1}`, as an autoequivalence.

## Main results

* `TauCeti.GradedModuleCat.algebraModule_smul_eq_baseModule_smul`: the algebra and base
  scalar actions agree when the algebra is the base ring itself.
* `TauCeti.GradedModuleCat.shift_functor_obj`: the shift autoequivalence sends `M` to `M{1}`.
* `TauCeti.GradedModuleCat.eq_zero_of_forall_lt_piece_eq_bot_of_iso_shiftObj`: a nonzero
  bounded-below graded module has no nontrivial self-shift.
* `TauCeti.GradedModuleCat.mem_shiftObj_piece_iff` and
  `TauCeti.GradedModuleCat.mem_shift_inverse_obj_piece_iff`: `(M{n})ₚ = M_{p-n}` and
  `(M{-1})ₚ = M_{p+1}`.
-/

public section

namespace TauCeti

open CategoryTheory

/-- An element of degree zero commutes with the homogeneous projections of a graded module: the
degree-`i` component of `a • x` is `a` acting on that of `x`. This is the module analogue of
Mathlib's `DirectSum.coe_decompose_mul_of_left_mem_zero`. -/
theorem _root_.DirectSum.coe_decompose_smul_of_left_mem_zero {ι A M σA σM : Type*}
    [DecidableEq ι] [AddZeroClass ι] [SetLike σA A] [AddCommMonoid M] [DistribSMul A M]
    [SetLike σM M] [AddSubmonoidClass σM M] (𝒜 : ι → σA) (ℳ : ι → σM)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] {a : A} (ha : a ∈ 𝒜 0) {x : M} {i : ι} :
    (DirectSum.decompose ℳ (a • x) i : M) = a • (DirectSum.decompose ℳ x i : M) :=
  (DirectSum.map_decompose_shift ℳ ℳ (DistribSMul.toAddMonoidHom M a) id Function.injective_id
    (fun i z hz ↦ by simpa using SetLike.GradedSMul.smul_mem (B := ℳ) ha hz) i x).symm

universe v uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
variable (𝒜 : ℤ → Submodule k A)

/-- The category of **graded `𝒜`-modules**: `A`-modules with an internal `ℤ`-grading by
`k`-submodules on which `𝒜ᵢ` raises degrees by `i`. -/
structure GradedModuleCat where
  /-- The underlying type of the module. -/
  carrier : Type v
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A carrier]
  [isModuleBase : Module k carrier]
  [isScalarTower : IsScalarTower k A carrier]
  /-- The internal grading of the module. -/
  grading : InternalGrading k carrier ℤ
  [gradedSMul : SetLike.GradedSMul 𝒜 grading.piece]

namespace GradedModuleCat

attribute [instance] isAddCommGroup isModule isModuleBase isScalarTower gradedSMul

variable {𝒜}

instance : CoeSort (GradedModuleCat.{v} 𝒜) (Type v) :=
  ⟨GradedModuleCat.carrier⟩

/-- A module with an integer grading, as a graded module over the trivially graded
coefficient ring. -/
abbrev ofInternalGrading {Q : Type v} [AddCommGroup Q] [Module k Q]
    (H : InternalGrading k Q ℤ) : GradedModuleCat.{v} (trivialGrading k k) :=
  { carrier := Q, grading := H }

/-- When the coefficient algebra is the base ring itself, its action on a graded
module agrees with the carried base-ring action. -/
theorem algebraModule_smul_eq_baseModule_smul {ℬ : ℤ → Submodule k k}
    (M : GradedModuleCat.{v} ℬ) (r : k) (x : M) :
    M.isModule.smul r x = M.isModuleBase.smul r x :=
  @IsScalarTower.algebraMap_smul k k M _ _ (Algebra.id k)
    M.isModule.toDistribMulAction.toMulAction M.isModuleBase.toDistribMulAction.toSMul
    M.isScalarTower r x

/-- The regular graded module of a graded algebra, with its given homogeneous pieces. -/
noncomputable abbrev regular [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    GradedModuleCat.{uA} 𝒜 where
  carrier := A
  grading := InternalGrading.ofDecomposition 𝒜

/-- The degree-`p` homogeneous piece of the regular graded module is `𝒜 p`. -/
theorem regular_grading_piece [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] (p : ℤ) :
    (regular (𝒜 := 𝒜)).grading.piece p = 𝒜 p :=
  congrFun (InternalGrading.ofDecomposition_piece 𝒜) p

/-- A nontrivial graded module has a nonzero homogeneous element. -/
theorem exists_ne_zero_mem_piece (M : GradedModuleCat.{v} 𝒜) [Nontrivial M] :
    ∃ d, ∃ m ∈ M.grading.piece d, m ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  by_contra! h
  exact hx (_root_.DirectSum.Decomposition.inductionOn M.grading.piece
    (motive := fun y : M ↦ y = 0) rfl (fun y ↦ h _ y y.property)
    (fun _ _ hy hz ↦ by rw [hy, hz, add_zero]) x)

/-- A nontrivial graded module whose pieces vanish below some degree has a lowest nonzero
homogeneous piece. -/
theorem exists_least_piece_ne_bot (M : GradedModuleCat.{v} 𝒜) [Nontrivial M]
    {b : ℤ} (hb : ∀ p < b, M.grading.piece p = ⊥) :
    ∃ e, M.grading.piece e ≠ ⊥ ∧ ∀ p < e, M.grading.piece p = ⊥ := by
  classical
  obtain ⟨d, m, hm, hne⟩ := exists_ne_zero_mem_piece M
  obtain ⟨e, he, hmin⟩ := Int.exists_least_of_bdd (P := fun p ↦ M.grading.piece p ≠ ⊥)
    ⟨b, fun p hp ↦ not_lt.mp fun hlt ↦ hp (hb p hlt)⟩ ⟨d, fun h ↦ hne (by simpa [h] using hm)⟩
  exact ⟨e, he, fun p hp ↦ by_contra fun h ↦ (hmin p h).not_gt hp⟩

/-- The action of an element of degree `s` on a graded module raises degrees by `s`. -/
theorem isHomogeneous_distribSMul_toLinearMap {a : A} {s : ℤ} (ha : a ∈ 𝒜 s)
    (M : GradedModuleCat.{v} 𝒜) :
    LinearMap.IsHomogeneous (DistribSMul.toLinearMap k M a) M.grading.piece M.grading.piece s :=
  LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [DistribSMul.toLinearMap_apply, add_comm]
    exact SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx

/-- If the pieces of a graded module vanish below degree `b`, a homogeneous scalar of degree `i`
kills every homogeneous vector of degree `j` with `i + j < b`. -/
theorem smul_eq_zero_of_add_lt {M : GradedModuleCat.{v} 𝒜} {b : ℤ}
    (hb : ∀ p < b, M.grading.piece p = ⊥) {a : A} {i : ℤ} (ha : a ∈ 𝒜 i) {m : M} {j : ℤ}
    (hm : m ∈ M.grading.piece j) (hij : i + j < b) : a • m = 0 := by
  have h := SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hm
  rwa [vadd_eq_add, hb _ hij, Submodule.mem_bot] at h

/-- A morphism of graded `𝒜`-modules: an `A`-linear map of degree zero. -/
structure Hom (M N : GradedModuleCat.{v} 𝒜) where
  /-- The underlying `A`-linear map. -/
  hom : M →ₗ[A] N
  /-- The underlying map sends `Mₚ` into `Nₚ`. -/
  isHomogeneous : LinearMap.IsHomogeneous hom M.grading.piece N.grading.piece 0

instance : Category (GradedModuleCat.{v} 𝒜) where
  Hom := Hom
  id M := ⟨LinearMap.id, LinearMap.isHomogeneous_id _⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by simpa using g.isHomogeneous.comp f.isHomogeneous⟩

section Hom

variable {M N P : GradedModuleCat.{v} 𝒜}

/-- The morphism of graded modules given by an `A`-linear map of degree zero. -/
abbrev ofHom (f : M →ₗ[A] N) (hf : LinearMap.IsHomogeneous f M.grading.piece N.grading.piece 0) :
    M ⟶ N :=
  ⟨f, hf⟩

@[simp]
theorem hom_ofHom (f : M →ₗ[A] N)
    (hf : LinearMap.IsHomogeneous f M.grading.piece N.grading.piece 0) : (ofHom f hf).hom = f :=
  rfl

@[simp]
theorem hom_id : (𝟙 M : M ⟶ M).hom = LinearMap.id :=
  rfl

@[simp]
theorem hom_comp (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  rfl

/-- Two morphisms of graded modules are equal when their underlying linear maps are. -/
@[ext]
theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, _⟩
  rcases g with ⟨g, _⟩
  cases h
  rfl

theorem hom_injective : Function.Injective (fun f : M ⟶ N ↦ f.hom) :=
  fun _ _ ↦ hom_ext

/-- An idempotent endomorphism in a full subcategory of graded modules has an idempotent
underlying linear map, since composition of graded maps is composition of linear maps. -/
theorem isIdempotentElem_hom_hom {Q : ObjectProperty (GradedModuleCat.{v} 𝒜)}
    {X : Q.FullSubcategory} {φ : X ⟶ X} (hφ : φ ≫ φ = φ) : IsIdempotentElem φ.hom.hom := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp]
  simpa only [ObjectProperty.FullSubcategory.comp_hom, hom_comp] using
    congrArg (fun ψ => ψ.hom.hom) hφ

/-- A morphism of graded modules sends elements of degree `p` to elements of degree `p`. -/
theorem map_mem (f : M ⟶ N) {p : ℤ} {x : M} (hx : x ∈ M.grading.piece p) :
    f.hom x ∈ N.grading.piece p := by
  simpa using f.isHomogeneous.map_mem hx

/-- Two graded maps agree on a piece whenever the corresponding target piece is zero. -/
theorem hom_apply_eq_of_piece_eq_bot {p : ℤ}
    (hN : N.grading.piece p = ⊥) (f g : M ⟶ N) {x : M} (hx : x ∈ M.grading.piece p) :
    f.hom x = g.hom x := by
  have hf := map_mem f hx
  have hg := map_mem g hx
  rw [hN, Submodule.mem_bot] at hf hg
  exact hf.trans hg.symm

/-- Along a surjective morphism of graded modules, every element of degree `p` has a preimage of
degree `p`. -/
theorem exists_mem_piece_of_surjective (f : M ⟶ N) (hf : Function.Surjective f.hom) (p : ℤ)
    {y : N} (hy : y ∈ N.grading.piece p) :
    ∃ x ∈ M.grading.piece p, f.hom x = y := by
  obtain ⟨x, rfl⟩ := hf y
  have h := f.isHomogeneous.map_decompose p x
  rw [add_zero, _root_.DirectSum.decompose_of_mem_same N.grading.piece hy] at h
  exact ⟨_, (_root_.DirectSum.decompose M.grading.piece x p).property, h⟩

/-- A graded surjection preserves vanishing of a homogeneous piece. In particular, a quotient
of a module concentrated in one degree is concentrated in that degree. -/
theorem piece_eq_bot_of_surjective (f : M ⟶ N)
    (hf : Function.Surjective f.hom) (p : ℤ) (hp : M.grading.piece p = ⊥) :
    N.grading.piece p = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  have hx : (_root_.DirectSum.decompose M.grading.piece x p : M) = 0 := by
    simpa only [hp, Submodule.mem_bot] using
      (_root_.DirectSum.decompose M.grading.piece x p).property
  have h := f.isHomogeneous.map_decompose p x
  rw [add_zero, _root_.DirectSum.decompose_of_mem_same N.grading.piece hy, hx, map_zero] at h
  exact h.symm

/-- Morphisms of graded modules commute with the Koszul twist. -/
@[simp]
theorem koszulTwist_hom_apply (f : M ⟶ N) (q : ℤ) (x : M) :
    N.grading.koszulTwist q (f.hom x) = f.hom (M.grading.koszulTwist q x) := by
  simpa only [LinearMap.restrictScalars_apply, mul_zero, Int.negOnePow_zero, Units.val_one,
    Int.cast_one, one_smul] using (f.isHomogeneous.restrictScalars k).koszulTwist_apply q x

end Hom

section Linear

variable {M N P : GradedModuleCat.{v} 𝒜}

instance : Zero (M ⟶ N) :=
  ⟨⟨0, LinearMap.isHomogeneous_zero _ _ _⟩⟩

instance : Add (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.hom + g.hom, f.isHomogeneous.add g.isHomogeneous⟩⟩

instance : Neg (M ⟶ N) :=
  ⟨fun f ↦ ⟨-f.hom, f.isHomogeneous.neg⟩⟩

instance : Sub (M ⟶ N) :=
  ⟨fun f g ↦ ⟨f.hom - g.hom, f.isHomogeneous.sub g.isHomogeneous⟩⟩

instance : SMul ℕ (M ⟶ N) :=
  ⟨fun n f ↦ ⟨n • f.hom, LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    simpa using nsmul_mem (f.isHomogeneous.map_mem hx) n⟩⟩

instance : SMul ℤ (M ⟶ N) :=
  ⟨fun n f ↦ ⟨n • f.hom, LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    simpa using zsmul_mem (f.isHomogeneous.map_mem hx) n⟩⟩

instance : SMul k (M ⟶ N) :=
  ⟨fun c f ↦ ⟨c • f.hom, f.isHomogeneous.smul c⟩⟩

@[simp]
theorem hom_zero : (0 : M ⟶ N).hom = 0 :=
  rfl

@[simp]
theorem hom_add (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom :=
  rfl

@[simp]
theorem hom_neg (f : M ⟶ N) : (-f).hom = -f.hom :=
  rfl

@[simp]
theorem hom_sub (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom :=
  rfl

@[simp]
theorem hom_nsmul (n : ℕ) (f : M ⟶ N) : (n • f).hom = n • f.hom :=
  rfl

@[simp]
theorem hom_zsmul (n : ℤ) (f : M ⟶ N) : (n • f).hom = n • f.hom :=
  rfl

@[simp]
theorem hom_smul (c : k) (f : M ⟶ N) : (c • f).hom = c • f.hom :=
  rfl

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup _ hom_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module k (M ⟶ N) :=
  Function.Injective.module k ⟨⟨fun f : M ⟶ N ↦ f.hom, rfl⟩, fun _ _ ↦ rfl⟩ hom_injective
    (fun _ _ ↦ rfl)

instance : Preadditive (GradedModuleCat.{v} 𝒜) where
  add_comp _ _ _ _ _ _ := by ext; simp
  comp_add _ _ _ _ _ _ := by ext; simp

instance : Linear k (GradedModuleCat.{v} 𝒜) where
  smul_comp _ _ _ _ _ _ := by ext; simp
  comp_smul _ _ _ _ _ _ := by ext; simp

/-- A graded module with subsingleton underlying type is a zero object. -/
theorem isZero_of_subsingleton (M : GradedModuleCat.{v} 𝒜) [Subsingleton M] : Limits.IsZero M :=
  (Limits.IsZero.iff_id_eq_zero M).2 (hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _))

end Linear

/-- The isomorphism of graded modules given by an `A`-linear equivalence which preserves and
reflects degrees. -/
@[expose, simps]
def isoMk {M N : GradedModuleCat.{v} 𝒜} (e : M ≃ₗ[A] N)
    (he : ∀ p x, x ∈ M.grading.piece p ↔ e x ∈ N.grading.piece p) : M ≅ N where
  hom := ofHom e.toLinearMap <| LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    simpa using (he p x).1 hx
  inv := ofHom e.symm.toLinearMap <| LinearMap.isHomogeneous_def.2 fun p y hy ↦ by
    simpa using (he p (e.symm y)).2 (by simpa using hy)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

section Forget

/-- The forgetful functor from graded `𝒜`-modules to `A`-modules. -/
@[expose, simps]
def toModuleCat : GradedModuleCat.{v} 𝒜 ⥤ ModuleCat.{v} A where
  obj M := ModuleCat.of A M
  map f := ModuleCat.ofHom f.hom

instance : (toModuleCat (𝒜 := 𝒜)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (toModuleCat (𝒜 := 𝒜)).Additive where
  map_add := rfl

/-- Over a field `K`, the forgetful functor is `K`-linear for the `K`-linear structure of
`ModuleCat A` obtained by restricting scalars along `algebraMap K A`. -/
instance {K : Type*} [Field K] [Algebra K A] {ℬ : ℤ → Submodule K A} :
    (toModuleCat.{v} (𝒜 := ℬ)).Linear K where
  map_smul f c := by
    apply ModuleCat.hom_ext
    ext x
    exact (algebraMap_smul A c (f.hom x)).symm

end Forget

section Shift

variable (M : GradedModuleCat.{v} 𝒜)

/-- The graded module `M{n}`: the module `M` with `(M{n})ₚ = M_{p-n}`. -/
abbrev shiftObj (n : ℤ) : GradedModuleCat.{v} 𝒜 where
  carrier := M
  grading := M.grading.shift (-n)
  gradedSMul := ⟨fun {i j} _ _ ha hx ↦ by
    rw [InternalGrading.shift_piece] at hx ⊢
    simpa [add_assoc] using SetLike.GradedSMul.smul_mem (B := M.grading.piece) ha hx⟩

/-- A shift of a graded module has the same underlying `k`-module, so it is finite whenever the
module is. -/
instance [Module.Finite k M] (n : ℤ) : Module.Finite k (M.shiftObj n) :=
  inferInstanceAs (Module.Finite k M)

theorem mem_shiftObj_piece_iff (n p : ℤ) (x : M) :
    x ∈ (M.shiftObj n).grading.piece p ↔ x ∈ M.grading.piece (p - n) := by
  simp [sub_eq_add_neg]

/-- **A nonzero graded module vanishing below some degree is not isomorphic to a nontrivial shift
of itself.** The lower bound is necessary: multiplication by `t⁻¹` identifies the graded Laurent
polynomial ring `k[t,t⁻¹]` with its shift by one. -/
theorem eq_zero_of_forall_lt_piece_eq_bot_of_iso_shiftObj (M : GradedModuleCat.{v} 𝒜)
    [Nontrivial M] {b : ℤ} (hM : ∀ p < b, M.grading.piece p = ⊥) {n : ℤ}
    (i : M ≅ M.shiftObj n) : n = 0 := by
  obtain ⟨e, he, hlow⟩ := exists_least_piece_ne_bot M hM
  have hsurj {X Y : GradedModuleCat.{v} 𝒜} (f : X ≅ Y) : Function.Surjective f.hom.hom :=
    (toModuleCat.mapIso f).toLinearEquiv.surjective
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · -- `i` maps `M_{e+n} = 0` onto `(M{n})_{e+n} = M_e`.
    exact he (by simpa using
      piece_eq_bot_of_surjective i.hom (hsurj i) (e + n) (hlow _ (by omega)))
  · -- The inverse maps `(M{n})_e = M_{e-n} = 0` onto `M_e`.
    exact he (piece_eq_bot_of_surjective i.inv (hsurj i.symm) e
      (by simpa using hlow (e + -n) (by omega)))

/-- The shift `M ↦ M{n}` of graded modules, the identity on underlying linear maps.
Its objects compute during type inference, agreeing with `shiftObj` in morphism types. -/
@[expose, implicit_reducible]
def shiftFunctor (n : ℤ) : GradedModuleCat.{v} 𝒜 ⥤ GradedModuleCat.{v} 𝒜 where
  obj M := M.shiftObj n
  map {M N} f := ofHom (M := M.shiftObj n) (N := N.shiftObj n) f.hom <|
    LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      simp only [InternalGrading.shift_piece, add_zero] at hx ⊢
      exact map_mem f hx

@[simp]
theorem shiftFunctor_obj (n : ℤ) : (shiftFunctor n).obj M = M.shiftObj n :=
  rfl

@[simp]
theorem hom_shiftFunctor_map {M N : GradedModuleCat.{v} 𝒜} (n : ℤ) (f : M ⟶ N) :
    ((shiftFunctor n).map f).hom = f.hom :=
  rfl

section

variable (𝒜)

/-- Transport along equality of internal shift amounts fixes the underlying module. -/
@[simp]
theorem hom_eqToHom_shiftObj (M : GradedModuleCat.{v} 𝒜) {a b : ℤ} (h : a = b) :
    (eqToHom (congrArg M.shiftObj h)).hom = LinearMap.id := by
  subst b
  exact hom_id

/-- The internal shift by zero is naturally isomorphic to the identity functor. -/
def shiftFunctorZeroIso : shiftFunctor (𝒜 := 𝒜) 0 ≅ 𝟭 (GradedModuleCat.{v} 𝒜) :=
  NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by simp)
    fun _ ↦ by ext; rfl

@[simp]
theorem hom_shiftFunctorZeroIso_hom_app (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorZeroIso 𝒜).hom.app M).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_shiftFunctorZeroIso_inv_app (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorZeroIso 𝒜).inv.app M).hom = LinearMap.id :=
  (rfl)

/-- Successive internal shifts add their amounts; the comparison preserves the underlying
linear maps. -/
def shiftFunctorAddIso (a b : ℤ) :
    shiftFunctor (𝒜 := 𝒜) a ⋙ shiftFunctor b ≅ shiftFunctor (a + b) :=
  NatIso.ofComponents (fun M ↦ isoMk (LinearEquiv.refl A M) fun p x ↦ by
    simp [add_comm]) fun _ ↦ by ext; rfl

@[simp]
theorem hom_shiftFunctorAddIso_hom_app (a b : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorAddIso 𝒜 a b).hom.app M).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem hom_shiftFunctorAddIso_inv_app (a b : ℤ) (M : GradedModuleCat.{v} 𝒜) :
    ((shiftFunctorAddIso 𝒜 a b).inv.app M).hom = LinearMap.id :=
  (rfl)

/-- Internal shifts by opposite integers are inverse equivalences. -/
@[expose]
def shiftFunctorEquivalence (n : ℤ) : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{v} 𝒜 where
  functor := shiftFunctor n
  inverse := shiftFunctor (-n)
  unitIso := (shiftFunctorAddIso 𝒜 n (-n) ≪≫
    eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜)) (add_neg_cancel n)) ≪≫
      shiftFunctorZeroIso 𝒜).symm
  counitIso := shiftFunctorAddIso 𝒜 (-n) n ≪≫
    eqToIso (congrArg (shiftFunctor (𝒜 := 𝒜)) (neg_add_cancel n)) ≪≫
      shiftFunctorZeroIso 𝒜
  functor_unitIso_comp M := by
    apply hom_ext
    simp [hom_comp, hom_shiftFunctor_map, eqToHom_app]

/-- The forward functor of the internal-shift equivalence is shift by `n`. -/
@[simp]
theorem shiftFunctorEquivalence_functor (n : ℤ) :
    (shiftFunctorEquivalence 𝒜 n).functor = shiftFunctor n := (rfl)

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).IsEquivalence :=
  (shiftFunctorEquivalence 𝒜 n).isEquivalence_functor

/-- The inverse functor of the internal-shift equivalence is shift by `-n`. -/
@[simp]
theorem shiftFunctorEquivalence_inverse (n : ℤ) :
    (shiftFunctorEquivalence 𝒜 n).inverse = shiftFunctor (-n) := (rfl)

/-- The hom components of the shift equivalence's unitIso preserve vectors. -/
@[simp]
theorem hom_shiftFunctorEquivalence_unitIso_hom_app (n : ℤ)
    (M : GradedModuleCat.{v} 𝒜) :
    (((shiftFunctorEquivalence 𝒜 n).unitIso.hom).app M).hom = LinearMap.id := by
  simp [shiftFunctorEquivalence, eqToHom_app]
  rfl

/-- The inv components of the shift equivalence's unitIso preserve vectors. -/
@[simp]
theorem hom_shiftFunctorEquivalence_unitIso_inv_app (n : ℤ)
    (M : GradedModuleCat.{v} 𝒜) :
    (((shiftFunctorEquivalence 𝒜 n).unitIso.inv).app M).hom = LinearMap.id := by
  simp [shiftFunctorEquivalence, eqToHom_app]
  rfl

/-- The hom components of the shift equivalence's counitIso preserve vectors. -/
@[simp]
theorem hom_shiftFunctorEquivalence_counitIso_hom_app (n : ℤ)
    (M : GradedModuleCat.{v} 𝒜) :
    (((shiftFunctorEquivalence 𝒜 n).counitIso.hom).app M).hom = LinearMap.id := by
  simp [shiftFunctorEquivalence, eqToHom_app]
  rfl

/-- The inv components of the shift equivalence's counitIso preserve vectors. -/
@[simp]
theorem hom_shiftFunctorEquivalence_counitIso_inv_app (n : ℤ)
    (M : GradedModuleCat.{v} 𝒜) :
    (((shiftFunctorEquivalence 𝒜 n).counitIso.inv).app M).hom = LinearMap.id := by
  simp [shiftFunctorEquivalence, eqToHom_app]
  rfl


end

variable (𝒜) in
/-- The **grading shift** `M ↦ M{1}` of graded `𝒜`-modules, with `(M{1})ₚ = M_{p-1}`, as an
autoequivalence; its inverse is `M ↦ M{-1}`. -/
@[expose]
def shift : GradedModuleCat.{v} 𝒜 ≌ GradedModuleCat.{v} 𝒜 :=
  shiftFunctorEquivalence 𝒜 1

/-- The grading-shift autoequivalence sends a module to its shift by one. -/
@[simp]
theorem shift_functor_obj : (shift 𝒜).functor.obj M = M.shiftObj 1 :=
  rfl

@[simp]
theorem mem_shift_inverse_obj_piece_iff (p : ℤ) (x : M) :
    x ∈ ((shift 𝒜).inverse.obj M).grading.piece p ↔ x ∈ M.grading.piece (p + 1) := by
  rw [← sub_neg_eq_add]
  exact M.mem_shiftObj_piece_iff (-1) p x

@[simp]
theorem hom_shift_functor_map {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    ((shift 𝒜).functor.map f).hom = f.hom :=
  rfl

@[simp]
theorem hom_shift_inverse_map {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) :
    ((shift 𝒜).inverse.map f).hom = f.hom :=
  rfl

/-- Forgetting the internal grading identifies every grading shift with the identity functor
on underlying modules. -/
def shiftFunctorCompToModuleCatIso (n : ℤ) :
    shiftFunctor (𝒜 := 𝒜) n ⋙ toModuleCat ≅ toModuleCat :=
  -- `shiftObj` changes only the grading, so its carrier and module instances reduce to those
  -- of `M`; the identity linear equivalence therefore supplies each component.
  NatIso.ofComponents (fun M ↦ (LinearEquiv.refl A M).toModuleIso) fun f ↦ by
    simp only [Functor.comp_map, toModuleCat_map, hom_shiftFunctor_map,
      LinearEquiv.toModuleIso_hom, LinearEquiv.refl_toLinearMap, ModuleCat.ofHom_id]
    -- The shifted carrier has the same module instances, so both identities are on the
    -- underlying source and target of `f.hom`.
    exact (Category.comp_id (ModuleCat.ofHom f.hom)).trans
      (Category.id_comp (ModuleCat.ofHom f.hom)).symm

@[simp]
theorem shiftFunctorCompToModuleCatIso_hom_app_hom (n : ℤ) :
    ((shiftFunctorCompToModuleCatIso (𝒜 := 𝒜) n).hom.app M).hom = LinearMap.id :=
  (rfl)

@[simp]
theorem shiftFunctorCompToModuleCatIso_inv_app_hom (n : ℤ) :
    ((shiftFunctorCompToModuleCatIso (𝒜 := 𝒜) n).inv.app M).hom = LinearMap.id :=
  (rfl)

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).Additive where
  map_add := rfl

instance (n : ℤ) : (shiftFunctor (𝒜 := 𝒜) n).Linear k where
  map_smul _ _ := rfl

instance : (shift 𝒜).functor.Additive :=
  inferInstanceAs (shiftFunctor (𝒜 := 𝒜) 1).Additive

instance : (shift 𝒜).functor.Linear k :=
  inferInstanceAs ((shiftFunctor (𝒜 := 𝒜) 1).Linear k)

end Shift

end GradedModuleCat

end TauCeti
