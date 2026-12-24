/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RestrictScalars.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Restriction of scalars for finite-dimensional modules is monoidal

Let `k` be a field and `g : H → H'` a map of `k`-bialgebras. Restriction of scalars along `g` is a
monoidal functor from the finite-dimensional `H'`-modules to the finite-dimensional `H`-modules, for
the tensor product over `k`. The structure is the lift of the one for all modules
(`TauCeti.HopfModuleCat.restrictScalarsMonoidal`), and the comparison with restriction of scalars
for all modules is monoidal.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.restrictScalarsMonoidal`: the monoidal structure.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

open BialgebraModule

universe u v v'

namespace FiniteHopfModuleCat

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H] {H' : Type v'} [Ring H']
  [Bialgebra k H'] (g : H →ₐc[k] H')

local notation "𝓕" => restrictScalars (g : H →ₐ[k] H')
local notation "𝓮" => restrictScalarsEquiv (g : H →ₐ[k] H')

/-- **Restriction of scalars along a map of bialgebras is a monoidal functor** on finite-dimensional
modules. The structure is the lift of the one for all modules
(`TauCeti.HopfModuleCat.restrictScalarsMonoidal`) to the full monoidal subcategories of
finite-dimensional modules, by `CategoryTheory.ObjectProperty.monoidalLift`. -/
@[no_expose]
instance restrictScalarsMonoidal : (restrictScalars (g : H →ₐ[k] H')).Monoidal :=
  inferInstanceAs ((HopfModuleCat.isFinite k H).lift
    (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙
      HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) _).Monoidal

/-- The comparison with restriction of scalars for all modules is monoidal. -/
instance : NatTrans.IsMonoidal (restrictScalarsCompIso (g : H →ₐ[k] H')).hom := by
  rw [restrictScalarsCompIso_def]
  exact ObjectProperty.isMonoidal_liftCompιIso_hom (HopfModuleCat.isFinite k H)
    (ObjectProperty.ι (HopfModuleCat.isFinite k H') ⋙
      HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) _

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
  rw [h, restrictScalarsEquiv_def, restrictScalarsEquiv_def, restrictScalarsEquiv_def]
  exact HopfModuleCat.restrictScalarsEquiv_μ_tmul g M.obj N.obj m n

/-- The inverse of the comparison of tensor products is the identity on pure tensors. -/
@[simp]
theorem δ_restrictScalarsEquiv_symm_tmul (M N : FiniteHopfModuleCat k H') (m : M) (n : N) :
    (Functor.OplaxMonoidal.δ 𝓕 M N).hom.hom ((𝓮 (M ⊗ N)).symm (tmul k H' m n)) =
      tmul k H ((𝓮 M).symm m) ((𝓮 N).symm n) := by
  -- `𝓕` is by definition the lift of the restriction functor on all modules.
  have h : (Functor.OplaxMonoidal.δ 𝓕 M N).hom =
      Functor.OplaxMonoidal.δ (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) M.obj N.obj :=
    ObjectProperty.lift_ι_comp_δ_hom (HopfModuleCat.isFinite k H) (HopfModuleCat.isFinite k H')
      (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) (fun M => ((𝓕).obj M).property) M N
  rw [h, restrictScalarsEquiv_def, restrictScalarsEquiv_def, restrictScalarsEquiv_def]
  exact HopfModuleCat.δ_restrictScalarsEquiv_symm_tmul g M.obj N.obj m n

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
  rw [h, restrictScalarsEquiv_def]
  exact HopfModuleCat.trivialEquiv_restrictScalarsEquiv_ε g y

/-- The inverse of the comparison of unit objects is the identity of `k`. -/
@[simp]
theorem trivialEquiv_restrictScalars_η (y : (𝓕).obj (𝟙_ (FiniteHopfModuleCat k H'))) :
    trivialEquiv k H ((Functor.OplaxMonoidal.η 𝓕).hom.hom y) =
      trivialEquiv k H' (𝓮 (𝟙_ (FiniteHopfModuleCat k H')) y) := by
  -- `𝓕` is by definition the lift of the restriction functor on all modules.
  have h : (Functor.OplaxMonoidal.η 𝓕).hom =
      Functor.OplaxMonoidal.η (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) :=
    ObjectProperty.lift_ι_comp_η_hom (HopfModuleCat.isFinite k H) (HopfModuleCat.isFinite k H')
      (HopfModuleCat.restrictScalars (g : H →ₐ[k] H')) (fun M => ((𝓕).obj M).property)
  rw [h, restrictScalarsEquiv_def]
  exact HopfModuleCat.trivialEquiv_restrictScalars_η g y

end FiniteHopfModuleCat

end TauCeti
