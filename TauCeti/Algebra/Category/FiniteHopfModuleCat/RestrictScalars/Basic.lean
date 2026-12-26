/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Basic

/-!
# Restriction of scalars for finite-dimensional modules

Let `k` be a field and `g : H → H'` a map of `k`-algebras. Restriction of scalars along `g` maps
finite-dimensional `H'`-modules to finite-dimensional `H`-modules. The functor is the lift of
restriction of scalars for all modules (`TauCeti.HopfModuleCat.restrictScalars`).

## Main definitions

* `TauCeti.FiniteHopfModuleCat.restrictScalars`: the functor.
* `TauCeti.FiniteHopfModuleCat.restrictScalarsEquiv`: the `k`-linear identification of the
  restriction of `M` with `M`.
* `TauCeti.FiniteHopfModuleCat.restrictScalarsCompIso`: the comparison with restriction of scalars
  for all modules.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v v'

namespace FiniteHopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'} [Ring H']
  [Algebra k H'] (g : H →ₐ[k] H')

-- The body of `restrictScalars` is exposed, so that the monoidal lift of `RestrictScalars.Monoidal`
-- applies to it.
/-- Restriction of scalars along a map `g : H → H'` of `k`-algebras, on finite-dimensional
modules. -/
@[expose]
def restrictScalars : FiniteHopfModuleCat k H' ⥤ FiniteHopfModuleCat k H :=
  (HopfModuleCat.isFinite k H).lift
    (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙ HopfModuleCat.restrictScalars g)
    fun M =>
      have : Module.Finite k M.obj := M.property
      Module.Finite.equiv (HopfModuleCat.restrictScalarsEquiv g M.obj).symm

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def restrictScalarsEquiv (M : FiniteHopfModuleCat k H') : (restrictScalars g).obj M ≃ₗ[k] M :=
  HopfModuleCat.restrictScalarsEquiv g M.obj

/-- `restrictScalarsEquiv` is the identification for the underlying object of the category of all
modules. -/
theorem restrictScalarsEquiv_def (M : FiniteHopfModuleCat k H') :
    restrictScalarsEquiv g M = HopfModuleCat.restrictScalarsEquiv g M.obj :=
  (rfl)

/-- The restriction of `M` has the carrier of `M`. -/
theorem restrictScalars_obj_carrier (M : FiniteHopfModuleCat k H') :
    ((restrictScalars g).obj M : Type u) = M :=
  HopfModuleCat.restrictScalars_obj_carrier g M.obj

/-- `restrictScalarsEquiv` is the identity on the common carrier. This is not a `simp` lemma: `simp`
keeps `restrictScalarsEquiv`, for which `restrictScalarsEquiv_smul` and `restrictScalarsEquiv_map`
are stated. -/
theorem restrictScalarsEquiv_apply (M : FiniteHopfModuleCat k H')
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M m = cast (restrictScalars_obj_carrier g M) m := by
  rw [restrictScalarsEquiv_def]
  exact HopfModuleCat.restrictScalarsEquiv_apply g M.obj m

/-- The inverse of `restrictScalarsEquiv` is the identity on the common carrier. -/
theorem restrictScalarsEquiv_symm_apply (M : FiniteHopfModuleCat k H') (m : M) :
    (restrictScalarsEquiv g M).symm m = cast (restrictScalars_obj_carrier g M).symm m := by
  rw [restrictScalarsEquiv_def]
  exact HopfModuleCat.restrictScalarsEquiv_symm_apply g M.obj m

/-- An element `x` of `H` acts on the restriction of `M` as `g x`. -/
@[simp]
theorem restrictScalarsEquiv_smul (M : FiniteHopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M (x • m) = g x • restrictScalarsEquiv g M m := by
  rw [restrictScalarsEquiv_def]
  exact HopfModuleCat.restrictScalarsEquiv_smul g M.obj x m

/-- Restriction of scalars keeps the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsEquiv_map {M N : FiniteHopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g N (((restrictScalars g).map f).hom.hom m) =
      f.hom.hom (restrictScalarsEquiv g M m) := by
  rw [restrictScalarsEquiv_def, restrictScalarsEquiv_def]
  exact HopfModuleCat.restrictScalarsEquiv_map g f.hom m

instance : (restrictScalars g).Additive :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ HopfModuleCat.restrictScalars g) _).Additive

instance : (restrictScalars g).Linear k where
  map_smul f a :=
    ObjectProperty.hom_ext _ ((HopfModuleCat.restrictScalars g).map_smul a f.hom)

instance : (restrictScalars g).Faithful :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ HopfModuleCat.restrictScalars g) _).Faithful

/-- Restriction of scalars of finite-dimensional modules is restriction of scalars of all modules,
after inclusion. -/
def restrictScalarsCompIso :
    restrictScalars g ⋙ toHopfModuleCat k H ≅
      toHopfModuleCat k H' ⋙ HopfModuleCat.restrictScalars g :=
  (HopfModuleCat.isFinite k H).liftCompιIso _ _

/-- `restrictScalarsCompIso` is the comparison of the lift to the full subcategory with the lifted
functor. -/
theorem restrictScalarsCompIso_def :
    restrictScalarsCompIso g = (HopfModuleCat.isFinite k H).liftCompιIso
      (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙ HopfModuleCat.restrictScalars g)
      fun M => ((restrictScalars g).obj M).property :=
  (rfl)

/-- The components of `restrictScalarsCompIso` are the identity on the common carrier. -/
@[simp]
theorem restrictScalarsEquiv_restrictScalarsCompIso_hom_app (M : FiniteHopfModuleCat k H')
    (m : (restrictScalars g).obj M) :
    HopfModuleCat.restrictScalarsEquiv g M.obj
        (ModuleCat.Hom.hom (A := ((restrictScalars g).obj M).obj)
          (B := (HopfModuleCat.restrictScalars g).obj M.obj)
          ((restrictScalarsCompIso g).hom.app M) m) =
      restrictScalarsEquiv g M m := (rfl)

/-- The components of the inverse of `restrictScalarsCompIso` are the identity on the common
carrier. -/
@[simp]
theorem restrictScalarsEquiv_restrictScalarsCompIso_inv_app (M : FiniteHopfModuleCat k H')
    (m : (HopfModuleCat.restrictScalars g).obj M.obj) :
    restrictScalarsEquiv g M
        (ModuleCat.Hom.hom (A := (HopfModuleCat.restrictScalars g).obj M.obj)
          (B := ((restrictScalars g).obj M).obj) ((restrictScalarsCompIso g).inv.app M) m) =
      HopfModuleCat.restrictScalarsEquiv g M.obj m := (rfl)

end FiniteHopfModuleCat

end TauCeti
