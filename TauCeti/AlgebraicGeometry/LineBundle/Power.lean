/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Functor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
public import Mathlib.CategoryTheory.Core

/-!
# Tensor powers of line bundles

For a line bundle `L` on a scheme `X` and `n : ℕ`, the tensor power `L^{⊗n}` is the line bundle
given by `TauCeti.tensorPow`, with `L^{⊗0} = 𝒪_X` and `L^{⊗(n+1)} = L ⊗ L^{⊗n}`.
These powers retain invertibility as bundled line bundles and provide the objects used in
global generation and ample twisting. The invertible sheaf `L.objTensorPow n` packages the
power formed in `X.Modules`, so its sections are definitionally those of the module tensor
power, as used in the projective embedding construction.
An isomorphism `e : L ≅ K` induces the isomorphism `TauCeti.tensorPowMapIso e n` of tensor powers,
functorial in `e`, and the powers of the trivial line bundle are trivial by a specified
isomorphism. These are the operations on tensor powers needed to compare `n`-th roots
`M^{⊗n} ≅ L` of a line bundle. The exponent laws below are still only stated as the existence of
isomorphisms.

Since pullback of line bundles is strong monoidal (`InvertibleSheaf.pullbackBraided`), pullback
commutes with tensor powers by the specified isomorphism
`(InvertibleSheaf.pullback f).mapTensorPowIso L n : f^*(L^{⊗n}) ≅ (f^*L)^{⊗n}` of
`CategoryTheory.Functor.mapTensorPowIso`. It is natural in `L`
(`CategoryTheory.Functor.mapTensorPowIso_hom_naturality`), and compatible with the identity and
composition comparisons `InvertibleSheaf.pullbackId` and `InvertibleSheaf.pullbackComp`, because
these are monoidal natural isomorphisms.

Ported from `roed-math/TauCeti-w2-fresh`, branch
`lookahead/StableReduction/relative-ampleness`, commit `efa6fc8f3735`.

## Main declarations

* `TauCeti.tensorPow L n`: the tensor power `L^{⊗n}`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPow`: the module tensor power bundled as
  an invertible sheaf.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.objTensorPowIso`: the comparison with the tensor
  power in `InvertibleSheaf X`.
* `TauCeti.AlgebraicGeometry.LineBundle.powerFunctor`: tensor powers as a functor on the core
  of invertible sheaves.
* `TauCeti.AlgebraicGeometry.LineBundle.pullbackCompPowerFunctorIso`: the tensor-power functors
  commute with pullback of line bundles.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow`: the class of `L^{⊗n}` is the `n`-th
  power of the class of `L` in the Picard group.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_obj_iso`: tensor powers of
  isomorphic line bundles are isomorphic, via `TauCeti.tensorPowMapIso`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPowTrivialIso X n`: the isomorphism
  `𝒪_X^{⊗n} ≅ 𝒪_X`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_add_iso` and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_tensorPow_iso`: the exponent laws
  `L^{⊗(m + n)} ≅ L^{⊗m} ⊗ L^{⊗n}` and `(L^{⊗m})^{⊗n} ≅ L^{⊗(m * n)}`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId_hom_app_tensorPow` and
  `InvertibleSheaf.pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom`: the comparison
  `f^*(L^{⊗n}) ≅ (f^*L)^{⊗n}` is compatible with the identity and composition comparisons of
  pullback. `InvertibleSheaf.pullbackId_app_tensorPow` and
  `InvertibleSheaf.pullbackComp_app_tensorPow_trans_mapTensorPowIso` are the same statements as
  equalities of isomorphisms.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mapTensorPowIso_trivial_trans_tensorPowTrivialIso`:
  pullback carries `tensorPowTrivialIso Y n` to `tensorPowTrivialIso X n`.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.6 (the Picard group).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace LineBundle

noncomputable section

/-- The tensor-power functor on the core of invertible sheaves. Its objects use the
right-associated tensor-power convention `TauCeti.tensorPow`. -/
abbrev powerFunctor (X : Scheme.{u}) (n : ℕ) :
    Core (InvertibleSheaf X) ⥤ Core (InvertibleSheaf X) :=
  ((Functor.pi' (fun _ : Fin n ↦ 𝟭 (InvertibleSheaf X)) ⋙
    (𝟭 (InvertibleSheaf X)).tensorPow n).copyObj
      (fun M ↦ TauCeti.tensorPow M n)
      (fun M ↦ eqToIso ((𝟭 (InvertibleSheaf X)).tensorPow_obj_const M n))).core

@[simp]
lemma powerFunctor_obj (n : ℕ) (M : Core (InvertibleSheaf X)) :
    (powerFunctor X n).obj M = ⟨TauCeti.tensorPow M.of n⟩ := (rfl)

/-- The power functor acts on arrows by the specified tensor power of an isomorphism. -/
@[simp]
lemma powerFunctor_map_iso (n : ℕ) {M N : Core (InvertibleSheaf X)} (e : M ⟶ N) :
    ((powerFunctor X n).map e).iso = TauCeti.tensorPowMapIso e.iso n := by
  apply Iso.ext
  dsimp [powerFunctor, Functor.core, Core.functorToCore, Functor.copyObj]
  symm
  apply (conj_eqToHom_iff_heq' ..).mpr
  · simpa only [TauCeti.tensorPowMapIso_hom, Functor.pi', Functor.id_map, Functor.id_obj] using
      ((𝟭 (InvertibleSheaf X)).tensorPow_map_const e.iso.hom n).symm

/-- Pullback of line bundles commutes with the tensor-power functors on the cores, by the
specified comparison `(f^*M)^{⊗n} ≅ f^*(M^{⊗n})`, the inverse of
`(InvertibleSheaf.pullback f).mapTensorPowIso M n`. -/
def pullbackCompPowerFunctorIso (f : X ⟶ Y) (n : ℕ) :
    (InvertibleSheaf.pullback f).core ⋙ powerFunctor X n ≅
      powerFunctor Y n ⋙ (InvertibleSheaf.pullback f).core :=
  NatIso.ofComponents
    (fun M ↦ Core.isoMk ((InvertibleSheaf.pullback f).mapTensorPowIso M.of n).symm) (by
      intro M N e
      apply CoreHom.ext
      rw [coreCategory_comp_iso, Functor.comp_map, powerFunctor_map_iso]
      -- Both functors act on arrows by `Functor.mapIso`.
      exact ((InvertibleSheaf.pullback f).mapTensorPowIso_symm_naturality e.iso n).trans
        (congrArg (_ ≪≫ (InvertibleSheaf.pullback f).mapIso ·) (powerFunctor_map_iso n e).symm))

@[simp]
lemma pullbackCompPowerFunctorIso_hom_app_iso (f : X ⟶ Y) (n : ℕ)
    (M : Core (InvertibleSheaf Y)) :
    ((pullbackCompPowerFunctorIso f n).hom.app M).iso =
      ((InvertibleSheaf.pullback f).mapTensorPowIso M.of n).symm := (rfl)

@[simp]
lemma pullbackCompPowerFunctorIso_inv_app_iso (f : X ⟶ Y) (n : ℕ)
    (M : Core (InvertibleSheaf Y)) :
    ((pullbackCompPowerFunctorIso f n).inv.app M).iso =
      (InvertibleSheaf.pullback f).mapTensorPowIso M.of n := (rfl)

end

end LineBundle

namespace InvertibleSheaf

noncomputable section

open MonoidalCategory

/-- The tensor power of `L.obj` taken in `X.Modules` and packaged as an invertible sheaf.
Its sections are definitionally those of `TauCeti.tensorPow L.obj n`. The isomorphism
`objTensorPowIso` compares this construction with the tensor power in `InvertibleSheaf X`. -/
@[expose, reducible]
def objTensorPow (L : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  ⟨TauCeti.tensorPow L.obj n, inferInstance⟩

/-- The underlying sheaf of `L.objTensorPow n` is invertible. -/
instance isInvertible_objTensorPow_obj (L : InvertibleSheaf X) (n : ℕ) :
    SheafOfModules.isInvertible X (L.objTensorPow n).obj :=
  (L.objTensorPow n).property

/-- The underlying sheaf of `L.objTensorPow n` is the tensor power of `L.obj` in `X.Modules`. -/
@[simp]
theorem objTensorPow_obj (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPow n).obj = TauCeti.tensorPow L.obj n := rfl

/-- The bundled tensor power formed in `X.Modules` is canonically isomorphic to the tensor
power formed in `InvertibleSheaf X`. -/
def objTensorPowIso (L : InvertibleSheaf X) (n : ℕ) :
    L.objTensorPow n ≅ TauCeti.tensorPow L n :=
  ObjectProperty.isoMk _ (eqToIso (tensorPow_obj L n).symm)

end

variable (X) in
/-- The `n`-th tensor power of the trivial line bundle is the trivial line bundle: transport to
the monoidal unit and remove its tensor powers with `TauCeti.tensorPowUnitIso`. -/
noncomputable def tensorPowTrivialIso (n : ℕ) : TauCeti.tensorPow (trivial X) n ≅ trivial X :=
  TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n ≪≫ TauCeti.tensorPowUnitIso n ≪≫
    (trivialIsoTensorUnit X).symm

variable (X) in
/-- The isomorphism `𝒪_X^{⊗n} ≅ 𝒪_X` is `TauCeti.tensorPowUnitIso n` transported along the
identification `trivialIsoTensorUnit X` of `𝒪_X` with the monoidal unit. -/
theorem tensorPowTrivialIso_def (n : ℕ) :
    tensorPowTrivialIso X n = TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n ≪≫
      TauCeti.tensorPowUnitIso n ≪≫ (trivialIsoTensorUnit X).symm :=
  (rfl)

end InvertibleSheaf

namespace LineBundleClass

/-- The class of the tensor power `L^{⊗n}` is the `n`-th power of the class of `L`. -/
@[simp]
lemma mk_tensorPow (L : InvertibleSheaf X) (n : ℕ) : mk (TauCeti.tensorPow L n) = mk L ^ n := by
  induction n with
  | zero => exact mk_tensorUnit X
  | succ n ih => simp [ih, pow_succ, mul_comm]

/-- The class of the tensor power `L^{⊗n}` formed in `X.Modules` is the `n`-th power of the class
of `L`. -/
@[simp]
lemma mk_objTensorPow (L : InvertibleSheaf X) (n : ℕ) : mk (L.objTensorPow n) = mk L ^ n := by
  rw [← mk_tensorPow, mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (L.objTensorPowIso n)⟩

end LineBundleClass

namespace InvertibleSheaf

/-- The underlying sheaves of `L^{⊗n}` and `K^{⊗n}` are isomorphic whenever the underlying sheaves
of `L` and `K` are. -/
theorem nonempty_tensorPow_obj_iso {L K : InvertibleSheaf X} (h : Nonempty (L.obj ≅ K.obj))
    (n : ℕ) : Nonempty ((TauCeti.tensorPow L n).obj ≅ (TauCeti.tensorPow K n).obj) :=
  h.map fun e ↦ (SheafOfModules.isInvertible X).ι.mapIso
    (TauCeti.tensorPowMapIso (ObjectProperty.isoMk _ e) n)

/-- The tensor power `L^{⊗(m + n)}` is isomorphic to `L^{⊗m} ⊗ L^{⊗n}`. -/
theorem nonempty_tensorPow_add_iso (L : InvertibleSheaf X) (m n : ℕ) :
    Nonempty ((TauCeti.tensorPow L (m + n)).obj ≅
      (tensorProduct (TauCeti.tensorPow L m) (TauCeti.tensorPow L n)).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff]
  simp [pow_add]

/-- The tensor power `(L^{⊗m})^{⊗n}` is isomorphic to `L^{⊗(m * n)}`. -/
theorem nonempty_tensorPow_tensorPow_iso (L : InvertibleSheaf X) (m n : ℕ) :
    Nonempty ((TauCeti.tensorPow (TauCeti.tensorPow L m) n).obj ≅
      (TauCeti.tensorPow L (m * n)).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff]
  simp [pow_mul]

/-- Along the identity, the comparison `(𝟙 X)^*(L^{⊗n}) ≅ ((𝟙 X)^*L)^{⊗n}` followed by the
`n`-th tensor power of the identity comparison `(𝟙 X)^*L ≅ L` is the identity comparison of
`L^{⊗n}`. -/
theorem pullbackId_hom_app_tensorPow (L : InvertibleSheaf X) (n : ℕ) :
    (pullbackId X).hom.app (TauCeti.tensorPow L n) =
      ((pullback (𝟙 X)).mapTensorPowIso L n).hom ≫
        TauCeti.tensorPowMap ((pullbackId X).hom.app L) n := by
  simpa using NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackId X).hom L n

/-- The comparison `f^*(L^{⊗n}) ≅ (f^*L)^{⊗n}` is compatible with composition: the composition
comparison of `L^{⊗n}` followed by the comparison for `f ≫ g` is the pullback along `f` of the
comparison for `g`, followed by the comparison for `f` and the `n`-th tensor power of the
composition comparison of `L`. -/
@[reassoc]
theorem pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) (n : ℕ) :
    (pullbackComp f g).hom.app (TauCeti.tensorPow L n) ≫
        ((pullback (f ≫ g)).mapTensorPowIso L n).hom =
      (pullback f).map ((pullback g).mapTensorPowIso L n).hom ≫
        ((pullback f).mapTensorPowIso ((pullback g).obj L) n).hom ≫
          TauCeti.tensorPowMap ((pullbackComp f g).hom.app L) n := by
  rw [NatTrans.app_tensorPow_comp_mapTensorPowIso_hom, Functor.mapTensorPowIso_comp,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc]

/-- The compatibility `pullbackId_hom_app_tensorPow` of the comparison
`(𝟙 X)^*(L^{⊗n}) ≅ ((𝟙 X)^*L)^{⊗n}` with `pullbackId`, as an equality of isomorphisms. -/
theorem pullbackId_app_tensorPow (L : InvertibleSheaf X) (n : ℕ) :
    (pullbackId X).app (TauCeti.tensorPow L n) =
      (pullback (𝟙 X)).mapTensorPowIso L n ≪≫
        TauCeti.tensorPowMapIso ((pullbackId X).app L) n := by
  simpa using NatIso.app_tensorPow_trans_mapTensorPowIso (pullbackId X) L n

/-- The compatibility `pullbackComp_hom_app_tensorPow_comp_mapTensorPowIso_hom` of the comparison
`f^*(L^{⊗n}) ≅ (f^*L)^{⊗n}` with `pullbackComp`, as an equality of isomorphisms. -/
@[reassoc]
theorem pullbackComp_app_tensorPow_trans_mapTensorPowIso (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) (n : ℕ) :
    (pullbackComp f g).app (TauCeti.tensorPow L n) ≪≫ (pullback (f ≫ g)).mapTensorPowIso L n =
      (pullback f).mapIso ((pullback g).mapTensorPowIso L n) ≪≫
        (pullback f).mapTensorPowIso ((pullback g).obj L) n ≪≫
          TauCeti.tensorPowMapIso ((pullbackComp f g).app L) n := by
  rw [NatIso.app_tensorPow_trans_mapTensorPowIso, Functor.mapTensorPowIso_comp, Iso.trans_assoc]

/-- Pullback carries the trivialization `𝒪_Y^{⊗n} ≅ 𝒪_Y` to the trivialization
`𝒪_X^{⊗n} ≅ 𝒪_X`, after the comparisons `f^*(𝒪_Y^{⊗n}) ≅ (f^*𝒪_Y)^{⊗n}` and `f^*𝒪_Y ≅ 𝒪_X`. -/
theorem mapTensorPowIso_trivial_trans_tensorPowTrivialIso (f : X ⟶ Y) (n : ℕ) :
    (pullback f).mapTensorPowIso (trivial Y) n ≪≫
        TauCeti.tensorPowMapIso (pullbackTrivialIso f) n ≪≫ tensorPowTrivialIso X n =
      (pullback f).mapIso (tensorPowTrivialIso Y n) ≪≫ pullbackTrivialIso f := by
  have h := congrArg Iso.hom ((pullback f).mapTensorPowIso_unit_trans_tensorPowUnitIso n)
  have N := (pullback f).mapTensorPowIso_hom_naturality (trivialIsoTensorUnit Y).hom n
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv] at h
  have I := (TauCeti.tensorPowMapIso (trivialIsoTensorUnit X) n).inv_hom_id
  simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMapIso_inv] at I
  apply Iso.ext
  simp [tensorPowTrivialIso_def, pullbackTrivialIso_def, reassoc_of% I, ← reassoc_of% N,
    reassoc_of% h]

end InvertibleSheaf

end AlgebraicGeometry

end TauCeti
