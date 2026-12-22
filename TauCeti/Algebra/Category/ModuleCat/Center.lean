/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.CategoryTheory.Center.Equivalence

/-!
# The centre of a module category

For a ring `R`, the centre of the category of `R`-modules is the centre of `R`: a central element
`c` acts on every module by `m ↦ c • m`, and a natural endomorphism `z` of the identity functor is
the action of `z_R(1)`. Naturality for right multiplications shows that `z_R(1)` is central, and
naturality for the maps `r ↦ r • m` shows that it acts on `m` as `z` does.

An equivalence between the categories of `A`-modules and of `B`-modules therefore gives an
isomorphism between the centres of `A` and `B`. It is the only map that takes the action of `c` on
`M` to the action of its image on the image of `M`. For a Morita equivalence over a commutative
ring `S` it is an isomorphism of `S`-algebras. For the equivalence between modules over `R` and
over the matrix ring it sends `c` to the scalar matrix of `c`.

## Main definitions

* `ModuleCat.centerToCatCenter`: the action of the centre of `R` on `R`-modules in any universe.
* `ModuleCat.centerEquivCatCenter`: the isomorphism of the centre of `R` with the centre of the
  category of modules, in a universe that contains a copy of `R`.
* `CategoryTheory.Equivalence.centerRingEquiv`: the isomorphism of the centres of two rings with
  equivalent module categories.
* `CategoryTheory.Equivalence.centerAlgEquiv`: the same isomorphism for a linear equivalence, as an
  isomorphism of algebras.

## Main results

* `ModuleCat.centerEquivCatCenter_symm_smul`: an element of the centre of the category acts on
  every module as the corresponding central scalar.
* `CategoryTheory.Equivalence.centerRingEquiv_smul`: the action of the image of `c`.
* `CategoryTheory.Equivalence.eq_centerRingEquiv_iff`: this action characterizes the image.
* `CategoryTheory.Equivalence.centerRingEquiv_refl`,
  `CategoryTheory.Equivalence.centerRingEquiv_symm`,
  `CategoryTheory.Equivalence.centerRingEquiv_trans`,
  `CategoryTheory.Equivalence.centerRingEquiv_congr`: the identity, the inverse, composition, and
  invariance under isomorphisms of functors.
* `ModuleCat.coe_centerRingEquiv_matrixEquivalence`: the case of matrix rings.
* `IsMoritaEquivalent.nonempty_centerAlgEquiv`: Morita equivalent algebras have isomorphic centres.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, GTM 189 (1999), §18.
-/

public section

universe v w x u₁ u₂ u₃

open CategoryTheory

namespace ModuleCat

variable (R : Type u₁) [Ring R]

/-- The action of the centre of `R` on all `R`-modules, as a homomorphism to the centre of the
category of modules. -/
def centerToCatCenter : Subring.center R →+* CatCenter (ModuleCat.{v} R) where
  toFun c := .of
    { app M := ofHom (Module.End.smulLeft (c : R) c.property)
      naturality _ _ f := by ext m; exact (map_smul f.hom (c : R) m).symm }
  map_one' := CatCenter.ext _ _ fun M ↦ by ext m; exact one_smul R m
  map_mul' c d := CatCenter.ext _ _ fun M ↦ by ext m; exact mul_smul (c : R) (d : R) m
  map_zero' := CatCenter.ext _ _ fun M ↦ by ext m; exact zero_smul R m
  map_add' c d := CatCenter.ext _ _ fun M ↦ by ext m; exact add_smul (c : R) (d : R) m

/-- A central scalar acts on a module by scalar multiplication. -/
@[simp]
theorem centerToCatCenter_app_hom_apply (c : Subring.center R) (M : ModuleCat.{v} R) (m : M) :
    ((centerToCatCenter R c).app M).hom m = (c : R) • m :=
  (rfl)

variable {R} in
/-- An element of the centre of the category of modules commutes with every linear map. -/
theorem catCenter_app_hom_comm (z : CatCenter (ModuleCat.{v} R)) {M N : ModuleCat.{v} R}
    (f : M →ₗ[R] N) (m : M) : (z.app N).hom (f m) = f ((z.app M).hom m) :=
  congr($(z.naturality (ofHom f)).hom m)

variable [Small.{v} R]

/-- **The centre of a module category.** The centre of `R` is the centre of the category of
`R`-modules in a universe that contains a copy of `R`. -/
noncomputable def centerEquivCatCenter :
    Subring.center R ≃+* CatCenter (ModuleCat.{v} R) :=
  .ofBijective (centerToCatCenter R) <| by
    let ε := (Shrink.linearEquiv.{v} R R).symm
    refine ⟨fun c d h ↦ Subtype.ext ?_, fun z ↦ ?_⟩
    · have h' : (c : R) • ε 1 = (d : R) • ε 1 :=
        congr((($h).app (of R (Shrink.{v} R))).hom (ε 1))
      simpa using congrArg ε.symm h'
    · let c := ε.symm ((z.app (of R (Shrink.{v} R))).hom (ε 1))
      have key (M : ModuleCat.{v} R) (m : M) : (z.app M).hom m = c • m := by
        simpa [c] using
          catCenter_app_hom_comm z (M := of R (Shrink.{v} R))
            (LinearMap.toSpanSingleton R M m ∘ₗ ε.symm.toLinearMap) (ε 1)
      refine ⟨⟨c, Subring.mem_center_iff.mpr fun r ↦ ε.injective ?_⟩, ?_⟩
      · have h := (z.app (of R (Shrink.{v} R))).hom.map_smul r (ε 1)
        rw [key, key] at h
        simpa [← map_smul] using h.symm
      · exact CatCenter.ext _ _ fun M ↦ by ext m; simp [key]

/-- The isomorphism is the action of central scalars. -/
@[simp]
theorem centerEquivCatCenter_apply (c : Subring.center R) :
    centerEquivCatCenter.{v} R c = centerToCatCenter R c :=
  (rfl)

variable {R}

/-- An element of the centre of the category acts on every module as the corresponding central
scalar. -/
theorem centerEquivCatCenter_symm_smul (z : CatCenter (ModuleCat.{v} R)) (M : ModuleCat.{v} R)
    (m : M) : ((centerEquivCatCenter R).symm z : R) • m = (z.app M).hom m := by
  rw [← centerToCatCenter_app_hom_apply, ← centerEquivCatCenter_apply, RingEquiv.apply_symm_apply]

/-- The central scalar of `z` is the value of `z` at `1`, computed in any copy of the regular
module. -/
theorem coe_centerEquivCatCenter_symm_apply (z : CatCenter (ModuleCat.{v} R)) {M : ModuleCat.{v} R}
    (ε : R ≃ₗ[R] M) : ((centerEquivCatCenter R).symm z : R) = ε.symm ((z.app M).hom (ε 1)) := by
  rw [← centerEquivCatCenter_symm_smul, map_smul, ε.symm_apply_apply, smul_eq_mul, mul_one]

end ModuleCat

namespace CategoryTheory.Equivalence

open ModuleCat

variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B] {C : Type u₃} [Ring C]
  [Small.{v} A] [Small.{w} B] [Small.{x} C]

/-- **Rings with equivalent module categories have isomorphic centres.** The action of the image of
`c` on `e.functor.obj M` is the image of the action of `c` on `M`. -/
noncomputable def centerRingEquiv (e : ModuleCat.{v} A ≌ ModuleCat.{w} B) :
    Subring.center A ≃+* Subring.center B :=
  haveI : e.functor.Additive := e.functor.additive_of_preserves_binary_products
  (centerEquivCatCenter A).trans (e.catCenterRingEquiv.trans (centerEquivCatCenter B).symm)

/-- The action of the image of a central element is the transported action. -/
@[simp]
theorem centerToCatCenter_centerRingEquiv (e : ModuleCat.{v} A ≌ ModuleCat.{w} B)
    (c : Subring.center A) :
    centerToCatCenter B (e.centerRingEquiv c) = e.catCenterMulEquiv (centerToCatCenter A c) := by
  rw [← centerEquivCatCenter_apply, centerRingEquiv]
  simp

/-- The image of `c` acts on `e.functor.obj M` as the image of the action of `c` on `M`. -/
theorem centerRingEquiv_smul (e : ModuleCat.{v} A ≌ ModuleCat.{w} B) (c : Subring.center A)
    (M : ModuleCat.{v} A) (x : e.functor.obj M) :
    (e.centerRingEquiv c : B) • x = (e.functor.map ((centerToCatCenter A c).app M)).hom x := by
  rw [← centerToCatCenter_app_hom_apply, centerToCatCenter_centerRingEquiv,
    catCenterMulEquiv_app_functor_obj]

/-- The image of `c` is the only central element that acts on every `e.functor.obj M` as the image
of the action of `c` on `M`. -/
theorem eq_centerRingEquiv_iff (e : ModuleCat.{v} A ≌ ModuleCat.{w} B) {c : Subring.center A}
    {d : Subring.center B} :
    d = e.centerRingEquiv c ↔ ∀ (M : ModuleCat.{v} A) (x : e.functor.obj M),
      (d : B) • x = (e.functor.map ((centerToCatCenter A c).app M)).hom x := by
  refine ⟨fun h M x ↦ by rw [h, centerRingEquiv_smul], fun h ↦ ?_⟩
  apply (centerEquivCatCenter.{w} B).injective
  rw [centerEquivCatCenter_apply, centerEquivCatCenter_apply, centerToCatCenter_centerRingEquiv,
    eq_catCenterMulEquiv_iff]
  exact fun M ↦ by ext x; simpa using h M x

/-- The identity equivalence gives the identity of the centre. -/
@[simp]
theorem centerRingEquiv_refl :
    (Equivalence.refl (C := ModuleCat.{v} A)).centerRingEquiv = .refl _ :=
  RingEquiv.ext fun _ ↦ ((eq_centerRingEquiv_iff _).mpr fun _ _ ↦ rfl).symm

/-- The inverse equivalence gives the inverse isomorphism. -/
@[simp]
theorem centerRingEquiv_symm (e : ModuleCat.{v} A ≌ ModuleCat.{w} B) :
    e.symm.centerRingEquiv = e.centerRingEquiv.symm :=
  RingEquiv.ext fun d ↦ by
    obtain ⟨c, rfl⟩ := e.centerRingEquiv.surjective d
    rw [RingEquiv.symm_apply_apply]
    exact (centerEquivCatCenter.{v} A).injective (by simp)

/-- A composite of equivalences gives the composite isomorphism. -/
@[simp]
theorem centerRingEquiv_trans (e : ModuleCat.{v} A ≌ ModuleCat.{w} B)
    (f : ModuleCat.{w} B ≌ ModuleCat.{x} C) :
    (e.trans f).centerRingEquiv = e.centerRingEquiv.trans f.centerRingEquiv :=
  RingEquiv.ext fun c ↦ (centerEquivCatCenter.{x} C).injective <| by simp

/-- Equivalences with isomorphic functors give the same isomorphism. -/
theorem centerRingEquiv_congr {e f : ModuleCat.{v} A ≌ ModuleCat.{w} B}
    (i : e.functor ≅ f.functor) : e.centerRingEquiv = f.centerRingEquiv :=
  RingEquiv.ext fun c ↦ (centerEquivCatCenter.{w} B).injective <| by
    simp [catCenterMulEquiv_congr i]

section Algebra

open scoped ModuleCat.Algebra

variable (S : Type*) [CommRing S] [Algebra S A] [Algebra S B]
  (e : ModuleCat.{v} A ≌ ModuleCat.{w} B) [e.functor.Linear S]

/-- **Algebras with linearly equivalent module categories have isomorphic centres.** -/
noncomputable def centerAlgEquiv : Subalgebra.center S A ≃ₐ[S] Subalgebra.center S B :=
  -- The two centres have the same elements and operations as the centres of the rings.
  AlgEquiv.ofCommutes (A₁ := Subalgebra.center S A) (A₂ := Subalgebra.center S B)
    e.centerRingEquiv fun s ↦ by
    refine ((eq_centerRingEquiv_iff e (d := algebraMap S (Subalgebra.center S B) s)).mpr
      fun M x ↦ ?_).symm
    have h : (centerToCatCenter A (algebraMap S (Subalgebra.center S A) s)).app M = s • 𝟙 M := by
      ext m
      exact algebraMap_smul A s m
    rw [h, e.functor.map_smul, e.functor.map_id]
    exact algebraMap_smul B s x

/-- The algebra isomorphism has the values of the ring isomorphism. -/
@[simp]
theorem coe_centerAlgEquiv_apply (c : Subalgebra.center S A) :
    (e.centerAlgEquiv S c : B) = e.centerRingEquiv ⟨c, c.property⟩ :=
  (rfl)

/-- The inverse algebra isomorphism has the values of the inverse ring isomorphism. -/
@[simp]
theorem coe_centerAlgEquiv_symm_apply (d : Subalgebra.center S B) :
    ((e.centerAlgEquiv S).symm d : A) = e.centerRingEquiv.symm ⟨d, d.property⟩ :=
  (rfl)

end Algebra

end CategoryTheory.Equivalence

/-- **The centre is a Morita invariant**: Morita equivalent algebras have isomorphic centres. -/
theorem IsMoritaEquivalent.nonempty_centerAlgEquiv {S : Type*} [CommRing S]
    {A : Type u₁} [Ring A] [Algebra S A] {B : Type u₂} [Ring B] [Algebra S B]
    (h : IsMoritaEquivalent S A B) :
    Nonempty (Subalgebra.center S A ≃ₐ[S] Subalgebra.center S B) :=
  h.cond.map fun e ↦ e.eqv.centerAlgEquiv S

/-- Under the equivalence between modules over `R` and over the matrix ring, a central element `c`
of `R` corresponds to the scalar matrix of `c`. -/
@[simp]
theorem ModuleCat.coe_centerRingEquiv_matrixEquivalence {R : Type u₁} [Ring R] {ι : Type u₂}
    [Fintype ι] [DecidableEq ι] (i : ι) (c : Subring.center R) :
    ((ModuleCat.matrixEquivalence.{u₁, u₂, max u₁ u₂} R i).centerRingEquiv c : Matrix ι ι R) =
      Matrix.scalar ι (c : R) := by
  have hc : Matrix.scalar ι (c : R) ∈ Subring.center (Matrix ι ι R) := by
    rw [← SetLike.mem_coe, Subring.coe_center, Matrix.center_eq_scalar_image]
    exact ⟨c, c.property, rfl⟩
  refine congrArg Subtype.val ((CategoryTheory.Equivalence.eq_centerRingEquiv_iff _
    (d := ⟨_, hc⟩)).mpr fun M x ↦ ?_).symm
  exact Matrix.Module.scalar_smul (M := M) (c : R) x
