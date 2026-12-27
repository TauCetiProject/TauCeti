/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Functor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
public import Mathlib.CategoryTheory.Core
import TauCeti.AlgebraicGeometry.LineBundle.InvertibleObject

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
`M^{⊗n} ≅ L` of a line bundle.

For `n : ℤ`, `InvertibleSheaf.tensorZPow L n` extends these objects using tensor powers of the
internal-Hom dual at negative exponents. Transport through isomorphisms is functorial, and
`LineBundleClass.mk_tensorZPow` identifies their classes with integer powers in the Picard group.
The specified addition comparison `InvertibleSheaf.tensorZPowAddIso` is built from associators,
unitors and evaluation against the dual; it also covers exponents of opposite signs. Integer
powers commute with pullback through `InvertibleSheaf.pullbackTensorZPowIso`, obtained from the
natural-power comparison and the internal-Hom dual pullback comparison. This allows the same
line bundle to be used with positive and negative twists over an arbitrary base.

Since pullback of line bundles is strong monoidal (`InvertibleSheaf.pullbackBraided`), pullback
commutes with tensor powers by the specified isomorphism
`(InvertibleSheaf.pullback f).mapTensorPowIso L n : f^*(L^{⊗n}) ≅ (f^*L)^{⊗n}` of
`CategoryTheory.Functor.mapTensorPowIso`. It is natural in `L`
(`CategoryTheory.Functor.mapTensorPowIso_hom_naturality`), and compatible with the identity and
composition comparisons `InvertibleSheaf.pullbackId` and `InvertibleSheaf.pullbackComp`, because
these are monoidal natural isomorphisms. An identification `e : f^*L ≅ M` of line bundles then
gives `f^*(L^{⊗m}) ≅ M^{⊗m}` on underlying sheaves (`pullbackTensorPowIsoOfIso`). These
naturality and coherence results here concern the natural-power comparison; the integer-power
pullback comparison is specified by its two cases.

A family of line bundles `F n`, for `n : ℤ`, with isomorphisms `𝒪_X ≅ F 0` and
`L ⊗ F n ≅ F (n + 1)` is identified with the integer powers of `L` by
`InvertibleSheaf.tensorZPowIsoOfSucc`. No comparison of `F (-1)` with the dual of `L` has to be
supplied: tensoring with `L` is an equivalence, so the isomorphism at `n` is determined by the one
at `n + 1`.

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
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPowMap_hom_eq_globalSectionsSmul`: the `n`-th
  tensor power of multiplication by a global function `r` is multiplication by `r ^ n`.
* `TauCeti.AlgebraicGeometry.LineBundle.pullbackCompPowerFunctorIso`: the tensor-power functors
  commute with pullback of line bundles.
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow`: the class of `L^{⊗n}` is the `n`-th
  power of the class of `L` in the Picard group.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_pow_eq_mk_iff`: a power relation in the
  Picard group is equivalent to the existence of an isomorphism of line bundles.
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
* `TauCeti.AlgebraicGeometry.pullbackTensorPowIsoOfIso`: the isomorphism
  `f^*(L^{⊗m}) ≅ M^{⊗m}` induced by an identification `f^*L ≅ M` of line bundles. It is computed on
  modules by `TauCeti.AlgebraicGeometry.pullbackTensorPowIsoOfIso_hom`, and satisfies the identity
  and composition laws `TauCeti.AlgebraicGeometry.pullbackTensorPowIsoOfIso_pullbackId` and
  `TauCeti.AlgebraicGeometry.pullbackTensorPowIsoOfIso_comp`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPow`: integer tensor powers as line bundles.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowMapIso`: functorial transport of integer
  powers through isomorphisms.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowAddIso`: the specified comparison
  `L^m ⊗ L^n ≅ L^(m + n)` for integer exponents.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorZPowIso`: the specified comparison
  `f^*(L^n) ≅ (f^*L)^n` for integer exponents.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorZPowIsoOfSucc`: the isomorphisms `L^n ≅ F n`
  for a family `F` with `𝒪_X ≅ F 0` and `L ⊗ F n ≅ F (n + 1)`, and
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_tensorZPowIsoOfSucc`: their uniqueness.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.6 (the Picard group).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}

namespace InvertibleSheaf

open MonoidalCategory in
/-- If an endomorphism of a line bundle is multiplication by the global function `r`, then its
`n`-th tensor power is multiplication by `r ^ n`. -/
lemma tensorPowMap_hom_eq_globalSectionsSmul {M : InvertibleSheaf X} {f : M ⟶ M} {r : Γ(X, ⊤)}
    (h : f.hom = M.obj.globalSectionsSmul r) (n : ℕ) :
    (TauCeti.tensorPowMap f n).hom =
      (TauCeti.tensorPow M n).obj.globalSectionsSmul (r ^ n) := by
  -- The inclusion into `X.Modules` is monoidal, so it carries tensor powers of line bundles to
  -- tensor powers of the underlying modules.
  let c : (TauCeti.tensorPow M n).obj ≅ TauCeti.tensorPow M.obj n :=
    (SheafOfModules.isInvertible X).ι.mapTensorPowIso M n
  rw [← cancel_mono c.hom, Scheme.Modules.globalSectionsSmul_naturality,
    ← Scheme.Modules.tensorPowMap_globalSectionsSmul, ← h]
  exact (SheafOfModules.isInvertible X).ι.mapTensorPowIso_hom_naturality f n

end InvertibleSheaf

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

/-- The power functor on automorphisms of a line bundle is the power map on global units. -/
@[simp]
lemma powerFunctor_mapAut_unitsGlobalSectionsMulEquivCoreAut (M : InvertibleSheaf X)
    (a : Γ(X, ⊤)ˣ) (n : ℕ) :
    (powerFunctor X n).mapAut (Core.mk M) (M.unitsGlobalSectionsMulEquivCoreAut a) =
      (TauCeti.tensorPow M n).unitsGlobalSectionsMulEquivCoreAut (a ^ n) := by
  apply Aut.ext
  apply Iso.ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  simp only [Functor.mapAut_apply_asIso, Functor.mapIso_hom, powerFunctor_map_iso,
    TauCeti.tensorPowMapIso_hom, InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom,
    Units.val_pow_eq_pow_val]
  exact InvertibleSheaf.tensorPowMap_hom_eq_globalSectionsSmul
    (InvertibleSheaf.unitsGlobalSectionsMulEquivCoreAut_apply_hom M a) n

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

/-- For the exponent `0` both tensor powers are the structure sheaf, and `objTensorPowIso` is the
identity on it. -/
@[simp]
theorem objTensorPowIso_zero_hom_hom (L : InvertibleSheaf X) :
    (L.objTensorPowIso 0).hom.hom = 𝟙 (𝟙_ X.Modules) :=
  (rfl)

/-- For the exponent `0` the inverse of `objTensorPowIso` is the identity of the structure
sheaf. -/
@[simp]
theorem objTensorPowIso_zero_inv_hom (L : InvertibleSheaf X) :
    (L.objTensorPowIso 0).inv.hom = 𝟙 (𝟙_ X.Modules) :=
  (rfl)

/-- On `L^{⊗(n+1)} = L ⊗ L^{⊗n}`, the comparison `objTensorPowIso` is the comparison for `L^{⊗n}` on
the right factor. -/
@[simp]
theorem objTensorPowIso_succ_hom_hom (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPowIso (n + 1)).hom.hom = L.obj ◁ (L.objTensorPowIso n).hom.hom :=
  -- by definition both comparisons are transports `eqToHom`, and `L^{⊗(n+1)}` is `L ⊗ L^{⊗n}`
  (whiskerLeft_eqToHom L.obj (tensorPow_obj L n).symm).symm

/-- On `L^{⊗(n+1)} = L ⊗ L^{⊗n}`, the inverse of `objTensorPowIso` is the inverse of the comparison
for `L^{⊗n}` on the right factor. -/
@[simp]
theorem objTensorPowIso_succ_inv_hom (L : InvertibleSheaf X) (n : ℕ) :
    (L.objTensorPowIso (n + 1)).inv.hom = L.obj ◁ (L.objTensorPowIso n).inv.hom :=
  -- by definition both comparisons are transports `eqToHom`, and `L^{⊗(n+1)}` is `L ⊗ L^{⊗n}`
  (whiskerLeft_eqToHom L.obj (tensorPow_obj L n)).symm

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

/-- The class of `M` raised to the `n`-th power is the class of `L` exactly when
the `n`-th tensor power of `M` is isomorphic to `L`. -/
theorem mk_pow_eq_mk_iff {n : ℕ} (M L : InvertibleSheaf X) :
    LineBundleClass.mk M ^ n = LineBundleClass.mk L ↔ Nonempty (tensorPow M n ≅ L) := by
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.mk_eq_mk_iff]
  exact ((SheafOfModules.isInvertible X).fullyFaithfulι.isoEquiv
    (X := tensorPow M n) (Y := L)).symm.nonempty_congr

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

noncomputable section

open MonoidalCategory

-- As for `TauCeti.tensorPow`, concrete exponents must compute in the endpoints of the
-- comparison isomorphisms, including when an exponent crosses zero.
/-- The integer tensor powers of a line bundle. Nonnegative exponents use `TauCeti.tensorPow`;
the power of exponent `-(n + 1)` is the `(n + 1)`-st tensor power of the internal-Hom dual. -/
@[expose, reducible]
def tensorZPow (L : InvertibleSheaf X) : ℤ → InvertibleSheaf X
  | (n : ℕ) => TauCeti.tensorPow L n
  | Int.negSucc n => TauCeti.tensorPow L.dual (n + 1)

/-- A nonnegative integer tensor power is the existing natural tensor power. -/
theorem tensorZPow_natCast (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (n : ℤ) = TauCeti.tensorPow L n := (rfl)

/-- A negative integer tensor power is a positive tensor power of the dual. -/
theorem tensorZPow_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (Int.negSucc n) = TauCeti.tensorPow L.dual (n + 1) := (rfl)

/-- The zeroth integer tensor power is the monoidal unit. -/
theorem tensorZPow_zero (L : InvertibleSheaf X) :
    L.tensorZPow 0 = 𝟙_ (InvertibleSheaf X) := (rfl)

/-- Negating a natural exponent gives the corresponding tensor power of the dual, including
exponent zero. -/
theorem tensorZPow_neg_natCast (L : InvertibleSheaf X) (n : ℕ) :
    L.tensorZPow (-(n : ℤ)) = TauCeti.tensorPow L.dual n := by
  cases n <;> rfl

/-- The integer tensor powers of an isomorphism of line bundles. At a negative exponent this
uses the dual of its inverse, so it has the same direction as the original isomorphism. -/
def tensorZPowMapIso {L K : InvertibleSheaf X} (e : L ≅ K) :
    (n : ℤ) → L.tensorZPow n ≅ K.tensorZPow n
  | (n : ℕ) => TauCeti.tensorPowMapIso e n
  | Int.negSucc n => TauCeti.tensorPowMapIso (dualCongr e) (n + 1)

/-- At a nonnegative exponent, transport is the existing natural tensor power. -/
@[simp]
theorem tensorZPowMapIso_natCast {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℕ) :
    tensorZPowMapIso e (n : ℤ) = TauCeti.tensorPowMapIso e n := (rfl)

/-- At a negative exponent, transport is the tensor power of the induced isomorphism of duals. -/
@[simp]
theorem tensorZPowMapIso_negSucc {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℕ) :
    tensorZPowMapIso e (Int.negSucc n) = TauCeti.tensorPowMapIso (dualCongr e) (n + 1) := (rfl)

/-- Integer tensor powers preserve identity isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_refl (L : InvertibleSheaf X) (n : ℤ) :
    tensorZPowMapIso (Iso.refl L) n = Iso.refl (L.tensorZPow n) := by
  cases n <;> simp

/-- Integer tensor powers preserve composition of isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_trans {L K M : InvertibleSheaf X} (e : L ≅ K) (e' : K ≅ M) (n : ℤ) :
    tensorZPowMapIso (e ≪≫ e') n = tensorZPowMapIso e n ≪≫ tensorZPowMapIso e' n := by
  cases n <;> apply Iso.ext <;> simp [TauCeti.tensorPowMap_comp]

/-- Integer tensor powers preserve inverse isomorphisms. -/
@[simp]
theorem tensorZPowMapIso_symm {L K : InvertibleSheaf X} (e : L ≅ K) (n : ℤ) :
    tensorZPowMapIso e.symm n = (tensorZPowMapIso e n).symm := by
  apply Iso.ext
  apply (cancel_mono (tensorZPowMapIso e n).hom).mp
  rw [← Iso.trans_hom, ← tensorZPowMapIso_trans, Iso.symm_self_id, tensorZPowMapIso_refl]
  simp

/-- Multiplication by `L` increases its integer tensor exponent by one. On negative powers this
cancels one factor of the dual by evaluation. -/
def tensorZPowSuccIso (L : InvertibleSheaf X) :
    (n : ℤ) → L ⊗ L.tensorZPow n ≅ L.tensorZPow (n + 1)
  | (n : ℕ) => Iso.refl _
  | Int.negSucc n =>
    (α_ L L.dual (TauCeti.tensorPow L.dual n)).symm ≪≫
      whiskerRightIso (tensorDualUnitIso L) _ ≪≫
      λ_ _ ≪≫ eqToIso (tensorZPow_neg_natCast L n).symm ≪≫
        eqToIso (congrArg L.tensorZPow (by omega))

/-- On nonnegative powers, the successor comparison is the identity. -/
@[simp]
theorem tensorZPowSuccIso_natCast (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowSuccIso L (n : ℤ) = Iso.refl _ := (rfl)

/-- On negative powers, the successor comparison evaluates the first dual factor. -/
theorem tensorZPowSuccIso_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowSuccIso L (Int.negSucc n) =
      (α_ L L.dual (TauCeti.tensorPow L.dual n)).symm ≪≫
        whiskerRightIso (tensorDualUnitIso L) _ ≪≫
        λ_ _ ≪≫ eqToIso (tensorZPow_neg_natCast L n).symm ≪≫
          eqToIso (congrArg L.tensorZPow (by omega)) := (rfl)

/-- On negative powers, once its target is written as a power of the dual, the successor comparison
is evaluation of `L` against the first dual factor, with no further transport. For a numeral `n` the
hypothesis `h` holds by `rfl`. -/
@[reassoc]
theorem tensorZPowSuccIso_negSucc_hom_comp_eqToHom (L : InvertibleSheaf X) (n : ℕ)
    (h : L.tensorZPow (Int.negSucc n + 1) = TauCeti.tensorPow L.dual n) :
    (tensorZPowSuccIso L (Int.negSucc n)).hom ≫ eqToHom h =
      (α_ L L.dual (TauCeti.tensorPow L.dual n)).inv ≫
        (tensorDualUnitIso L).hom ▷ TauCeti.tensorPow L.dual n ≫ (λ_ _).hom := by
  simp [tensorZPowSuccIso_negSucc]

/-- Multiplication by the dual decreases the integer tensor exponent by one. On positive powers
this cancels one factor of `L` by evaluation after exchanging the two factors. -/
def tensorZPowPredIso (L : InvertibleSheaf X) :
    (n : ℤ) → L.dual ⊗ L.tensorZPow n ≅ L.tensorZPow (n - 1)
  | (0 : ℕ) => Iso.refl _
  | ((n + 1 : ℕ) : ℤ) =>
    (α_ L.dual L (TauCeti.tensorPow L n)).symm ≪≫
      whiskerRightIso (dualTensorUnitIso L) _ ≪≫
      λ_ _ ≪≫ eqToIso (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right])
  | Int.negSucc n => Iso.refl _

/-- At exponent zero, the predecessor comparison is the identity. -/
@[simp]
theorem tensorZPowPredIso_zero (L : InvertibleSheaf X) :
    tensorZPowPredIso L 0 = Iso.refl _ := (rfl)

/-- On positive powers, the predecessor comparison exchanges and evaluates the first factors. -/
theorem tensorZPowPredIso_natCast_add_one (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowPredIso L ((n + 1 : ℕ) : ℤ) =
      (α_ L.dual L (TauCeti.tensorPow L n)).symm ≪≫
        whiskerRightIso (dualTensorUnitIso L) _ ≪≫
        λ_ _ ≪≫ eqToIso (by rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]) := (rfl)

/-- On negative powers, the predecessor comparison is the identity. -/
@[simp]
theorem tensorZPowPredIso_negSucc (L : InvertibleSheaf X) (n : ℕ) :
    tensorZPowPredIso L (Int.negSucc n) = Iso.refl _ := (rfl)

/-- The addition comparison `L^m ⊗ L^n ≅ L^(m + n)` for integer tensor powers. It is built from
associators, unitors and evaluation against the internal-Hom dual by induction on `m`, using
`tensorZPowSuccIso` and `tensorZPowPredIso` to cross exponent zero. -/
def tensorZPowAddIso (L : InvertibleSheaf X) (m n : ℤ) :
    L.tensorZPow m ⊗ L.tensorZPow n ≅ L.tensorZPow (m + n) := by
  refine Int.inductionOn' m 0 ?_ (fun m _ ih ↦ ?_) (fun m _ ih ↦ ?_)
  · exact λ_ _ ≪≫ eqToIso (congrArg L.tensorZPow (zero_add n).symm)
  · exact whiskerRightIso (tensorZPowSuccIso L m).symm _ ≪≫
      α_ L (L.tensorZPow m) (L.tensorZPow n) ≪≫ whiskerLeftIso L ih ≪≫
        tensorZPowSuccIso L (m + n) ≪≫ eqToIso (congrArg L.tensorZPow (by omega))
  · exact whiskerRightIso (tensorZPowPredIso L m).symm _ ≪≫
      α_ L.dual (L.tensorZPow m) (L.tensorZPow n) ≪≫ whiskerLeftIso L.dual ih ≪≫
        tensorZPowPredIso L (m + n) ≪≫ eqToIso (congrArg L.tensorZPow (by omega))

/-- The addition comparison at exponent zero on the left is the left unitor. -/
@[simp]
theorem tensorZPowAddIso_zero_left (L : InvertibleSheaf X) (n : ℤ) :
    tensorZPowAddIso L 0 n = λ_ (L.tensorZPow n) ≪≫
      eqToIso (congrArg L.tensorZPow (zero_add n).symm) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_self

/-- The upward recursion for the addition comparison at a nonnegative first exponent. -/
theorem tensorZPowAddIso_natCast_add_one (L : InvertibleSheaf X) (m : ℕ) (n : ℤ) :
    tensorZPowAddIso L ((m : ℤ) + 1) n =
      whiskerRightIso (tensorZPowSuccIso L (m : ℤ)).symm _ ≪≫
        α_ L (L.tensorZPow (m : ℤ)) (L.tensorZPow n) ≪≫
          whiskerLeftIso L (tensorZPowAddIso L (m : ℤ) n) ≪≫
            tensorZPowSuccIso L ((m : ℤ) + n) ≪≫
              eqToIso (congrArg L.tensorZPow (by omega)) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_add_one (Int.natCast_nonneg m)

/-- The downward recursion for the addition comparison at a nonpositive first exponent. -/
theorem tensorZPowAddIso_neg_natCast_sub_one (L : InvertibleSheaf X) (m : ℕ) (n : ℤ) :
    tensorZPowAddIso L (-(m : ℤ) - 1) n =
      whiskerRightIso (tensorZPowPredIso L (-(m : ℤ))).symm _ ≪≫
        α_ L.dual (L.tensorZPow (-(m : ℤ))) (L.tensorZPow n) ≪≫
          whiskerLeftIso L.dual (tensorZPowAddIso L (-(m : ℤ)) n) ≪≫
            tensorZPowPredIso L (-(m : ℤ) + n) ≪≫
              eqToIso (congrArg L.tensorZPow (by omega)) := by
  unfold tensorZPowAddIso
  exact Int.inductionOn'_sub_one (neg_nonpos.mpr (Int.natCast_nonneg m))

/-- Pullback commutes with integer tensor powers. On negative powers this is the natural-power
comparison followed by the tensor power of the internal-Hom dual pullback comparison. -/
def pullbackTensorZPowIso (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (n : ℤ) → (pullback f).obj (L.tensorZPow n) ≅ ((pullback f).obj L).tensorZPow n
  | (n : ℕ) => (pullback f).mapTensorPowIso L n
  | Int.negSucc n =>
    (pullback f).mapTensorPowIso L.dual (n + 1) ≪≫
      TauCeti.tensorPowMapIso (pullbackDualIso f L) (n + 1)

/-- At a nonnegative exponent, the pullback comparison is the natural-power comparison. -/
@[simp]
theorem pullbackTensorZPowIso_natCast (f : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    pullbackTensorZPowIso f L (n : ℤ) = (pullback f).mapTensorPowIso L n := (rfl)

/-- At a negative exponent, the pullback comparison uses pullback of the dual. -/
@[simp]
theorem pullbackTensorZPowIso_negSucc (f : X ⟶ Y) (L : InvertibleSheaf Y) (n : ℕ) :
    pullbackTensorZPowIso f L (Int.negSucc n) =
      (pullback f).mapTensorPowIso L.dual (n + 1) ≪≫
        TauCeti.tensorPowMapIso (pullbackDualIso f L) (n + 1) := (rfl)

section OfSucc

variable {L : InvertibleSheaf X} {F : ℤ → InvertibleSheaf X}
  (e : 𝟙_ (InvertibleSheaf X) ≅ F 0) (s : ∀ n, L ⊗ F n ≅ F (n + 1))

/-- The isomorphisms `L^n ≅ F n` for natural `n`, by multiplication by `L`. -/
private def tensorPowIsoOfSucc : (n : ℕ) → TauCeti.tensorPow L n ≅ F n
  | 0 => e
  | n + 1 => whiskerLeftIso L (tensorPowIsoOfSucc n) ≪≫ s n

/-- The isomorphisms `L^(-(n + 1)) ≅ F (-(n + 1))`, by cancelling `L` from the isomorphism at the
next exponent. The endpoints agree because `Int.negSucc 0 + 1` and `Int.negSucc (n + 1) + 1`
compute to `0` and `Int.negSucc n`. -/
private def tensorZPowNegSuccIsoOfSucc :
    (n : ℕ) → L.tensorZPow (Int.negSucc n) ≅ F (Int.negSucc n)
  | 0 => (tensorLeft L).preimageIso
      (tensorZPowSuccIso L (Int.negSucc 0) ≪≫ e ≪≫ (s (Int.negSucc 0)).symm)
  | n + 1 => (tensorLeft L).preimageIso
      (tensorZPowSuccIso L (Int.negSucc (n + 1)) ≪≫ tensorZPowNegSuccIsoOfSucc n ≪≫
        (s (Int.negSucc (n + 1))).symm)

/-- **Recognizing the integer powers of a line bundle.** If `F n`, for `n : ℤ`, are line bundles
with isomorphisms `e : 𝒪_X ≅ F 0` and `s n : L ⊗ F n ≅ F (n + 1)`, these are the isomorphisms
`L^n ≅ F n` which are `e` at `n = 0` (`tensorZPowIsoOfSucc_zero`) and turn `L ⊗ L^n ≅ L^(n + 1)`
into `s n` (`tensorZPowSuccIso_trans_tensorZPowIsoOfSucc`). They are the only ones with these two
properties (`eq_tensorZPowIsoOfSucc`). -/
def tensorZPowIsoOfSucc : (n : ℤ) → L.tensorZPow n ≅ F n
  | (n : ℕ) => tensorPowIsoOfSucc e s n
  | Int.negSucc n => tensorZPowNegSuccIsoOfSucc e s n

/-- At exponent zero, `tensorZPowIsoOfSucc e s` is the given isomorphism `e : 𝒪_X ≅ F 0`. -/
@[simp]
theorem tensorZPowIsoOfSucc_zero : tensorZPowIsoOfSucc e s 0 = e := (rfl)

/-- At exponent one, `tensorZPowIsoOfSucc e s` is `L ⊗ 𝒪_X ≅ L ⊗ F 0 ≅ F 1`. -/
@[simp]
theorem tensorZPowIsoOfSucc_one :
    tensorZPowIsoOfSucc e s 1 = whiskerLeftIso L e ≪≫ s 0 := (rfl)

/-- The isomorphisms `L^n ≅ F n` turn the multiplication `L ⊗ L^n ≅ L^(n + 1)` into the given
isomorphism `s n : L ⊗ F n ≅ F (n + 1)`, for every integer `n`. -/
@[reassoc]
theorem tensorZPowSuccIso_trans_tensorZPowIsoOfSucc (n : ℤ) :
    tensorZPowSuccIso L n ≪≫ tensorZPowIsoOfSucc e s (n + 1) =
      whiskerLeftIso L (tensorZPowIsoOfSucc e s n) ≪≫ s n := by
  -- tensoring a preimage under `L ⊗ -` with `L` gives back the original isomorphism
  have key {A B C : InvertibleSheaf X} (a : L ⊗ A ≅ C) (b : L ⊗ B ≅ C) :
      whiskerLeftIso L ((tensorLeft L).preimageIso (a ≪≫ b.symm)) ≪≫ b = a := by
    ext1
    simpa using congr($((tensorLeft L).map_preimage (a ≪≫ b.symm).hom) ≫ b.hom)
  match n with
  | (n : ℕ) =>
    -- for natural `n` this is the recursion defining `tensorPowIsoOfSucc`
    rw [tensorZPowSuccIso_natCast]
    exact Iso.refl_trans _
  -- for negative `n` the isomorphism at `n` is the preimage of a composite ending in `(s n).symm`
  | Int.negSucc 0 => exact (key (_ ≪≫ _) _).symm
  | Int.negSucc (n + 1) => exact (key (_ ≪≫ _) _).symm

/-- The isomorphisms `tensorZPowIsoOfSucc e s` are the only isomorphisms `L^n ≅ F n` that are `e`
at `n = 0` and turn `L ⊗ L^n ≅ L^(n + 1)` into `s n` for every integer `n`. -/
theorem eq_tensorZPowIsoOfSucc (φ : ∀ n, L.tensorZPow n ≅ F n) (h0 : φ 0 = e)
    (hs : ∀ n, tensorZPowSuccIso L n ≪≫ φ (n + 1) = whiskerLeftIso L (φ n) ≪≫ s n) (n : ℤ) :
    φ n = tensorZPowIsoOfSucc e s n := by
  have hstep (n : ℤ) : φ (n + 1) = tensorZPowIsoOfSucc e s (n + 1) ↔
      φ n = tensorZPowIsoOfSucc e s n := by
    have hψ := tensorZPowSuccIso_trans_tensorZPowIsoOfSucc e s n
    refine ⟨fun h ↦ Iso.ext ((tensorLeft L).map_injective ?_), fun h ↦ Iso.ext ?_⟩
    · rw [← h, hs n] at hψ
      exact (cancel_mono (s n).hom).mp congr(($hψ).hom)
    · rw [← h, ← hs n] at hψ
      exact ((cancel_epi (tensorZPowSuccIso L n).hom).mp congr(($hψ).hom)).symm
  induction n with
  | zero => exact h0
  | succ n ih => exact (hstep n).mpr ih
  | pred n ih => exact (hstep _).mp (by rw [sub_add_cancel]; exact ih)

end OfSucc

end

end InvertibleSheaf

section TensorPowPullback

open MonoidalCategory

variable (f : X ⟶ Y) {L : InvertibleSheaf Y} {M : InvertibleSheaf X}
  (e : (InvertibleSheaf.pullback f).obj L ≅ M)

/-- The `m`-th tensor power of an identification `e : f^* L ≅ M` of line bundles, as an isomorphism
`f^* (L^{⊗m}) ≅ M^{⊗m}`: pullback of line bundles commutes with tensor powers
(`CategoryTheory.Functor.mapTensorPowIso`), and carries `L` to `M` by `e`. -/
noncomputable def pullbackTensorPowIsoOfIso (m : ℕ) :
    (Scheme.Modules.pullback f).obj (TauCeti.tensorPow L.obj m) ≅ TauCeti.tensorPow M.obj m :=
  (SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullback f).mapIso (InvertibleSheaf.objTensorPowIso _ m) ≪≫
      (InvertibleSheaf.pullback f).mapTensorPowIso _ m ≪≫
      TauCeti.tensorPowMapIso e m ≪≫
      (InvertibleSheaf.objTensorPowIso _ m).symm)

/-- `pullbackTensorPowIsoOfIso f e m` commutes pullback with the `m`-th tensor power and then
applies the `m`-th tensor power of `e`, read through the identifications
`InvertibleSheaf.objTensorPowIso`. -/
lemma pullbackTensorPowIsoOfIso_def (m : ℕ) :
    pullbackTensorPowIsoOfIso f e m =
      (SheafOfModules.isInvertible X).ι.mapIso
        ((InvertibleSheaf.pullback f).mapIso (InvertibleSheaf.objTensorPowIso _ m) ≪≫
          (InvertibleSheaf.pullback f).mapTensorPowIso _ m ≪≫
          TauCeti.tensorPowMapIso e m ≪≫
          (InvertibleSheaf.objTensorPowIso _ m).symm) :=
  (rfl)

private lemma pullbackTensorPowIsoOfIso_hom_aux (m : ℕ) :
    (pullbackTensorPowIsoOfIso f e m).hom =
      ((InvertibleSheaf.pullback f).map (L.objTensorPowIso m).hom ≫
        ((InvertibleSheaf.pullback f).mapTensorPowIso L m).hom ≫
          TauCeti.tensorPowMap e.hom m ≫ (M.objTensorPowIso m).inv).hom := by
  rw [pullbackTensorPowIsoOfIso_def, Functor.mapIso_hom, ObjectProperty.ι_map]
  simp only [Iso.trans_hom, Functor.mapIso_hom, TauCeti.tensorPowMapIso_hom, Iso.symm_hom]
  -- `TauCeti.tensorPow L.obj m` is the module underlying `L.objTensorPow m` by definition
  rfl

private lemma pullbackTensorPowIsoOfIso_succ_hom (m : ℕ) :
    (pullbackTensorPowIsoOfIso f e (m + 1)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj (TauCeti.tensorPow L.obj m) ≫
        (e.hom.hom ⊗ₘ (pullbackTensorPowIsoOfIso f e m).hom) := by
  -- The module underlying `(InvertibleSheaf.pullback f).obj A` is by definition
  -- `(Scheme.Modules.pullback f).obj A.obj`, so the transports `eqToHom` between the two in
  -- `InvertibleSheaf.pullback_map` and `InvertibleSheaf.pullback_δ_hom` are identities. They are
  -- removed here by `exact`: their source and target are different terms, so `Category.id_comp`
  -- does not rewrite them.
  have hmap {A B : InvertibleSheaf Y} (g : A ⟶ B) :
      ((InvertibleSheaf.pullback f).map g).hom = (Scheme.Modules.pullback f).map g.hom := by
    rw [InvertibleSheaf.pullback_map]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hδ (A : InvertibleSheaf Y) :
      (Functor.OplaxMonoidal.δ (InvertibleSheaf.pullback f) L A).hom =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj A.obj := by
    rw [InvertibleSheaf.pullback_δ_hom, eqToHom_tensorHom_eqToHom]
    exact (Category.id_comp _).trans (Category.comp_id _)
  -- naturality of `δ` in the second factor
  have key {A A' : Y.Modules} (g : A ⟶ A') {B C D : X.Modules}
      (p : (Scheme.Modules.pullback f).obj L.obj ⟶ M.obj)
      (q : (Scheme.Modules.pullback f).obj A' ⟶ B) (r : B ⟶ C) (t : C ⟶ D) :
      (Scheme.Modules.pullback f).map (L.obj ◁ g) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj A' ≫
          _ ◁ q ≫ (p ⊗ₘ r) ≫ M.obj ◁ t =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj A ≫
        (p ⊗ₘ ((Scheme.Modules.pullback f).map g ≫ q ≫ r ≫ t)) := by
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, whiskerLeft_comp_tensorHom_assoc,
      tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom]
    simp only [Category.assoc]
  rw [pullbackTensorPowIsoOfIso_hom_aux, pullbackTensorPowIsoOfIso_hom_aux,
    Functor.mapTensorPowIso_succ_hom, tensorPowMap_succ]
  simp only [ObjectProperty.whiskerLeft_def, ObjectProperty.tensorHom_def, Category.assoc,
    ObjectProperty.FullSubcategory.comp_hom, hmap, hδ, ObjectProperty.homMk_hom,
    InvertibleSheaf.objTensorPowIso_succ_hom_hom, InvertibleSheaf.objTensorPowIso_succ_inv_hom]
  -- the goal is `key`, with the module underlying `(InvertibleSheaf.pullback f).obj L` in place of
  -- `(Scheme.Modules.pullback f).obj L.obj`
  exact key _ _ _ _ _

private lemma pullbackTensorPowIsoOfIso_zero_hom :
    (pullbackTensorPowIsoOfIso f e 0).hom = (Scheme.Modules.pullbackObjUnitIso f).hom := by
  rw [pullbackTensorPowIsoOfIso_hom_aux, Functor.mapTensorPowIso_zero, tensorPowMap_zero]
  simp only [InvertibleSheaf.objTensorPowIso_zero_hom_hom,
    InvertibleSheaf.objTensorPowIso_zero_inv_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    Category.id_comp, ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map,
    CategoryTheory.Functor.map_id, eqToHom_trans, eqToHom_refl, InvertibleSheaf.pullback_η_hom]
  -- the remaining transport is along an equality that holds by definition
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- **The comparison as a morphism of modules.** `pullbackTensorPowIsoOfIso f e m` is the comparison
`f^* (L^{⊗m}) ≅ (f^* L)^{⊗m}` of the monoidal functor `Scheme.Modules.pullback f`, followed by the
`m`-th tensor power of the morphism of modules underlying `e`. -/
theorem pullbackTensorPowIsoOfIso_hom (m : ℕ) :
    (pullbackTensorPowIsoOfIso f e m).hom =
      ((Scheme.Modules.pullback f).mapTensorPowIso L.obj m).hom ≫
        TauCeti.tensorPowMap (C := X.Modules) e.hom.hom m := by
  induction m with
  | zero =>
    rw [pullbackTensorPowIsoOfIso_zero_hom, Functor.mapTensorPowIso_zero, tensorPowMap_zero,
      Iso.symm_hom, Functor.Monoidal.εIso_inv, Scheme.Modules.pullback_η, Category.comp_id]
  | succ m ih =>
    -- The source of `e.hom.hom` is the module underlying `(InvertibleSheaf.pullback f).obj L`,
    -- which is `(Scheme.Modules.pullback f).obj L.obj` only by definition; `key` is typed with the
    -- latter, so that rewriting applies.
    have key (a : (Scheme.Modules.pullback f).obj L.obj ⟶ M.obj) :
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj (TauCeti.tensorPow L.obj m) ≫
            (a ⊗ₘ (((Scheme.Modules.pullback f).mapTensorPowIso L.obj m).hom ≫
              TauCeti.tensorPowMap a m)) =
          ((Scheme.Modules.pullback f).mapTensorPowIso L.obj (m + 1)).hom ≫
            TauCeti.tensorPowMap a (m + 1) := by
      rw [Functor.mapTensorPowIso_succ_hom, tensorPowMap_succ, Category.assoc,
        whiskerLeft_comp_tensorHom]
    rw [pullbackTensorPowIsoOfIso_succ_hom, ih]
    exact key e.hom.hom

/-- For the identity morphism and the identity comparison `(𝟙 X)^* L ≅ L`, the isomorphism of tensor
powers is the identity comparison `(𝟙 X)^* (L^{⊗m}) ≅ L^{⊗m}`. -/
theorem pullbackTensorPowIsoOfIso_pullbackId (L : InvertibleSheaf X) (m : ℕ) :
    pullbackTensorPowIsoOfIso (𝟙 X) ((InvertibleSheaf.pullbackId X).app L) m =
      (Scheme.Modules.pullbackId X).app (TauCeti.tensorPow L.obj m) := by
  ext1
  rw [pullbackTensorPowIsoOfIso_hom]
  have h := NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (Scheme.Modules.pullbackId X).hom
    L.obj m
  rw [Functor.mapTensorPowIso_id, Iso.refl_hom] at h
  -- on underlying sheaves `InvertibleSheaf.pullbackId` is `Scheme.Modules.pullbackId`, after a
  -- transport along an equality of objects that holds by definition
  have hid : ((InvertibleSheaf.pullbackId X).app L).hom.hom =
      (Scheme.Modules.pullbackId X).hom.app L.obj :=
    (InvertibleSheaf.pullbackId_hom_app_hom X L).trans (Category.id_comp _)
  exact (congrArg (fun φ ↦ _ ≫ TauCeti.tensorPowMap φ m) hid).trans
    (h.symm.trans (Category.comp_id _))

/-- **Composition law.** For `e : g^* L ≅ M` and `e' : f^* M ≅ N`, the isomorphism
`(f ≫ g)^* (L^{⊗m}) ≅ N^{⊗m}` given by the composite `(f ≫ g)^* L ≅ f^* g^* L ≅ f^* M ≅ N` is the
composite `(f ≫ g)^* (L^{⊗m}) ≅ f^* g^* (L^{⊗m}) ≅ f^* (M^{⊗m}) ≅ N^{⊗m}`. -/
theorem pullbackTensorPowIsoOfIso_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    {L : InvertibleSheaf Z} {M : InvertibleSheaf Y} {N : InvertibleSheaf X}
    (e : (InvertibleSheaf.pullback g).obj L ≅ M)
    (e' : (InvertibleSheaf.pullback f).obj M ≅ N) (m : ℕ) :
    pullbackTensorPowIsoOfIso (f ≫ g) (((InvertibleSheaf.pullbackComp f g).app L).symm ≪≫
        (InvertibleSheaf.pullback f).mapIso e ≪≫ e') m =
      ((Scheme.Modules.pullbackComp f g).app (TauCeti.tensorPow L.obj m)).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (pullbackTensorPowIsoOfIso g e m) ≪≫
          pullbackTensorPowIsoOfIso f e' m := by
  ext1
  -- The statement for sheaves of modules: `pullbackComp` is monoidal, and the comparisons with
  -- tensor powers are natural.
  have key (a : (Scheme.Modules.pullback g).obj L.obj ⟶ M.obj)
      (b : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj) :
      ((Scheme.Modules.pullback (f ≫ g)).mapTensorPowIso L.obj m).hom ≫
          TauCeti.tensorPowMap ((Scheme.Modules.pullbackComp f g).inv.app L.obj ≫
            (Scheme.Modules.pullback f).map a ≫ b) m =
        (Scheme.Modules.pullbackComp f g).inv.app (TauCeti.tensorPow L.obj m) ≫
          (Scheme.Modules.pullback f).map
            (((Scheme.Modules.pullback g).mapTensorPowIso L.obj m).hom ≫
              TauCeti.tensorPowMap a m) ≫
          ((Scheme.Modules.pullback f).mapTensorPowIso M.obj m).hom ≫ TauCeti.tensorPowMap b m := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp f g).hom.app (TauCeti.tensorPow L.obj m)),
      NatTrans.app_tensorPow_comp_mapTensorPowIso_hom_assoc, Functor.mapTensorPowIso_comp,
      ← TauCeti.tensorPowMap_comp, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
      TauCeti.tensorPowMap_comp, Functor.mapTensorPowIso_hom_naturality_assoc]
  -- `key` applies to the underlying morphisms of `e` and `e'`: the line bundle `f^* L` has
  -- underlying module `f^* L` by definition.
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
    pullbackTensorPowIsoOfIso_hom]
  refine Eq.trans ?_ (key e.hom.hom e'.hom.hom)
  exact congrArg (fun φ ↦ _ ≫ TauCeti.tensorPowMap φ m)
    (congrArg (· ≫ _) (InvertibleSheaf.pullbackComp_inv_app_hom f g L))

end TensorPowPullback

namespace LineBundleClass

/-- Integer tensor powers of line bundles represent the integer powers in the Picard group. -/
@[simp]
theorem mk_tensorZPow (L : InvertibleSheaf X) (n : ℤ) :
    mk (L.tensorZPow n) = mk L ^ n := by
  cases n with
  | ofNat n => exact mk_tensorPow L n
  | negSucc n =>
    rw [InvertibleSheaf.tensorZPow_negSucc, mk_tensorPow, ← inv_mk, inv_pow, zpow_negSucc]

end LineBundleClass

end AlgebraicGeometry

end TauCeti
