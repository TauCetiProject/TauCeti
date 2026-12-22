/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Restriction of scalars for finite-dimensional modules

Let `k` be a field and `g : H → H'` a map of `k`-algebras. Restriction of scalars along `g` maps
finite-dimensional `H'`-modules to finite-dimensional `H`-modules. If `g` is a map of bialgebras,
the functor is monoidal for the tensor product over `k`. Both statements are lifts of those for all
modules (`TauCeti.HopfModuleCat.restrictScalars`).

## Main definitions

* `TauCeti.FiniteHopfModuleCat.restrictScalars`: the functor.
* `TauCeti.FiniteHopfModuleCat.restrictScalarsEquiv`: the `k`-linear identification of the
  restriction of `M` with `M`.
* `TauCeti.FiniteHopfModuleCat.restrictScalarsMonoidal`: the monoidal structure, for a map of
  bialgebras.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

open BialgebraModule

universe u v v'

namespace FiniteHopfModuleCat

section Algebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'} [Ring H']
  [Algebra k H'] (g : H →ₐ[k] H')

/-- Restriction of scalars along a map `g : H → H'` of `k`-algebras, on finite-dimensional
modules. -/
def restrictScalars : FiniteHopfModuleCat k H' ⥤ FiniteHopfModuleCat k H :=
  (HopfModuleCat.isFinite k H).lift
    (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙ HopfModuleCat.restrictScalars g)
    fun M =>
      have : Module.Finite k M.obj := M.property
      Module.Finite.equiv (HopfModuleCat.restrictScalarsEquiv g M.obj).symm

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def restrictScalarsEquiv (M : FiniteHopfModuleCat k H') : (restrictScalars g).obj M ≃ₗ[k] M :=
  HopfModuleCat.restrictScalarsEquiv g M.obj

/-- An element `x` of `H` acts on the restriction of `M` as `g x`. -/
@[simp]
theorem restrictScalarsEquiv_smul (M : FiniteHopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M (x • m) = g x • restrictScalarsEquiv g M m :=
  HopfModuleCat.restrictScalarsEquiv_smul g M.obj x m

/-- Restriction of scalars keeps the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsEquiv_map {M N : FiniteHopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g N (((restrictScalars g).map f).hom.hom m) =
      f.hom.hom (restrictScalarsEquiv g M m) :=
  HopfModuleCat.restrictScalarsEquiv_map g f.hom m

instance : (restrictScalars g).Additive where
  map_add {_ _ f f'} :=
    ObjectProperty.hom_ext _ ((HopfModuleCat.restrictScalars g).map_add (f := f.hom) (g := f'.hom))

instance : (restrictScalars g).Linear k where
  map_smul f a :=
    ObjectProperty.hom_ext _ ((HopfModuleCat.restrictScalars g).map_smul a f.hom)

instance : (restrictScalars g).Faithful :=
  inferInstanceAs (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ HopfModuleCat.restrictScalars g) _).Faithful

end Algebra

section Bialgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {H' : Type v'} [Ring H']
  [Bialgebra k H'] (g : H →ₐc[k] H')

local notation "𝓕" => restrictScalars (g : H →ₐ[k] H')
local notation "𝓮" => restrictScalarsEquiv (g : H →ₐ[k] H')

/-- **Restriction of scalars along a map of bialgebras is a monoidal functor** on finite-dimensional
modules. -/
@[no_expose]
instance restrictScalarsMonoidal : (restrictScalars (g : H →ₐ[k] H')).Monoidal :=
  inferInstanceAs ((HopfModuleCat.isFinite k H).lift
    (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙
      HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) _).Monoidal

/-- The comparison of tensor products is the identity on pure tensors. -/
@[simp]
theorem restrictScalarsEquiv_μ_tmul (M N : FiniteHopfModuleCat k H') (m : (𝓕).obj M)
    (n : (𝓕).obj N) :
    𝓮 (M ⊗ N) ((Functor.LaxMonoidal.μ 𝓕 M N).hom.hom (tmul k H m n)) =
      tmul k H' (𝓮 M m) (𝓮 N n) := by
  -- `𝓕` is by definition the lift of the restriction functor on all modules.
  have h : (Functor.LaxMonoidal.μ 𝓕 M N).hom =
      Functor.LaxMonoidal.μ (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) M.obj N.obj :=
    ObjectProperty.lift_ι_comp_μ_hom (HopfModuleCat.isFinite k H) (HopfModuleCat.isFinite k H')
      (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) (fun M => ((𝓕).obj M).property) M N
  rw [h]
  exact HopfModuleCat.restrictScalarsEquiv_μ_tmul g M.obj N.obj m n

/-- The inverse of the comparison of tensor products is the identity on pure tensors. -/
@[simp]
theorem δ_restrictScalarsEquiv_symm_tmul (M N : FiniteHopfModuleCat k H') (m : M) (n : N) :
    (Functor.OplaxMonoidal.δ 𝓕 M N).hom.hom ((𝓮 (M ⊗ N)).symm (tmul k H' m n)) =
      tmul k H ((𝓮 M).symm m) ((𝓮 N).symm n) := by
  have h : (𝓮 (M ⊗ N)).symm (tmul k H' m n) =
      (Functor.LaxMonoidal.μ 𝓕 M N).hom.hom (tmul k H ((𝓮 M).symm m) ((𝓮 N).symm n)) := by
    rw [LinearEquiv.symm_apply_eq, restrictScalarsEquiv_μ_tmul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [h, ← LinearMap.comp_apply, ← hom_hom_comp, Functor.Monoidal.μ_δ, hom_hom_id,
    LinearMap.id_apply]

/-- The comparison of unit objects is the identity of `k`. -/
@[simp]
theorem trivialEquiv_restrictScalarsEquiv_ε
    (y : (𝟙_ (FiniteHopfModuleCat k H) : FiniteHopfModuleCat k H)) :
    trivialEquiv k H' (𝓮 (𝟙_ (FiniteHopfModuleCat k H'))
      ((Functor.LaxMonoidal.ε 𝓕).hom.hom y)) = trivialEquiv k H y := by
  -- `𝓕` is by definition the lift of the restriction functor on all modules.
  have h : (Functor.LaxMonoidal.ε 𝓕).hom =
      Functor.LaxMonoidal.ε (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) :=
    ObjectProperty.lift_ι_comp_ε_hom (HopfModuleCat.isFinite k H) (HopfModuleCat.isFinite k H')
      (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) (fun M => ((𝓕).obj M).property)
  rw [h]
  exact HopfModuleCat.trivialEquiv_restrictScalarsEquiv_ε g y

/-- The inverse of the comparison of unit objects is the identity of `k`. -/
@[simp]
theorem trivialEquiv_restrictScalars_η (y : (𝓕).obj (𝟙_ (FiniteHopfModuleCat k H'))) :
    trivialEquiv k H ((Functor.OplaxMonoidal.η 𝓕).hom.hom y) =
      trivialEquiv k H' (𝓮 (𝟙_ (FiniteHopfModuleCat k H')) y) := by
  rw [← trivialEquiv_restrictScalarsEquiv_ε g, ← LinearMap.comp_apply, ← hom_hom_comp,
    Functor.Monoidal.η_ε, hom_hom_id, LinearMap.id_apply]

end Bialgebra

end FiniteHopfModuleCat

end TauCeti
