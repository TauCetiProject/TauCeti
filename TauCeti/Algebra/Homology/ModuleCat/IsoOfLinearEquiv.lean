/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Isomorphisms of chain complexes of modules given by explicit linear data

Let `C` and `D` be chain complexes of `R`-modules whose terms and differentials are given
explicitly: `C.X m` is `ModuleCat.of R (U m)` with differentials `∂ m : U (m + 1) →ₗ[R] U m`, and
`D.X m` is `ModuleCat.of R (V m)` with differentials `δ m`, up to the equalities of objects recorded
by `eqToHom`. This is the shape of a complex built with `ChainComplex.of` together with its
characteristic `_X` and `_d` lemmas. A family of `R`-linear equivalences `e m : U m ≃ₗ[R] V m`
which intertwines `∂` with `δ` gives an isomorphism `C ≅ D`
(`ChainComplex.isoOfLinearEquiv`), whose components are `e m` and `(e m).symm`.

Mathlib's `HomologicalComplex.Hom.isoOfComponents` builds an isomorphism from isomorphisms of the
terms commuting with the differentials; this file specializes it to linear equivalences of
explicitly given terms, so the commutation is checked on elements.
-/

public section

open CategoryTheory

namespace ChainComplex

universe u v

variable {R : Type u} [Ring R] {α : Type*} [AddRightCancelSemigroup α] [One α]
  {C D : ChainComplex (ModuleCat.{v} R) α}
  {U V : α → Type v} [∀ m, AddCommGroup (U m)] [∀ m, Module R (U m)]
  [∀ m, AddCommGroup (V m)] [∀ m, Module R (V m)]
  (hC : ∀ m, C.X m = ModuleCat.of R (U m)) {d : ∀ m : α, U (m + 1) →ₗ[R] U m}
  (hdC : ∀ m, C.d (m + 1) m = eqToHom (hC (m + 1)) ≫ ModuleCat.ofHom (d m) ≫ eqToHom (hC m).symm)
  (hD : ∀ m, D.X m = ModuleCat.of R (V m)) {δ : ∀ m : α, V (m + 1) →ₗ[R] V m}
  (hdD : ∀ m, D.d (m + 1) m = eqToHom (hD (m + 1)) ≫ ModuleCat.ofHom (δ m) ≫ eqToHom (hD m).symm)

include hdC hdD in
/-- The isomorphism of chain complexes `C ≅ D` whose terms and differentials are given by explicit
linear data `U`, `d` and `V`, `δ`, from `R`-linear equivalences `e m : U m ≃ₗ[R] V m` which
intertwine `d` with `δ`. -/
noncomputable def isoOfLinearEquiv (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) : C ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => eqToIso (hC m) ≪≫ (e m).toModuleIso ≪≫ eqToIso (hD m).symm) (by
    rintro _ m rfl
    rw [hdC, hdD]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
    ext c
    exact (he m c).symm)

/-- The isomorphism given by explicit linear data is `e m` in degree `m`. -/
@[simp]
theorem isoOfLinearEquiv_hom_f (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) (m : α) :
    (isoOfLinearEquiv hC hdC hD hdD e he).hom.f m =
      eqToHom (hC m) ≫ ModuleCat.ofHom (e m).toLinearMap ≫ eqToHom (hD m).symm :=
  (rfl)

/-- The inverse of the isomorphism given by explicit linear data is `(e m).symm` in degree `m`. -/
@[simp]
theorem isoOfLinearEquiv_inv_f (e : ∀ m, U m ≃ₗ[R] V m)
    (he : ∀ m c, e m (d m c) = δ m (e (m + 1) c)) (m : α) :
    (isoOfLinearEquiv hC hdC hD hdD e he).inv.f m =
      eqToHom (hD m) ≫ ModuleCat.ofHom (e m).symm.toLinearMap ≫ eqToHom (hC m).symm :=
  (rfl)

end ChainComplex
