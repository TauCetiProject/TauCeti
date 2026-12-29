/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-!
# Cohomology along arbitrary affine morphisms

For an affine morphism `f : X ⟶ Y` and a quasi-coherent module `M`, the positive
higher direct images vanish. Hence `Hⁿ(Y, f_* M) ≅ Hⁿ(X, M)` in every degree,
naturally in `M` and linearly over any base ring. No finite open cover or separation
hypothesis on the schemes is required. Over a field `k`, the dimensions of the cohomology
spaces, and hence the truncated Euler characteristic `χ(X, M)`, are preserved by `f_*`.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Exercise 4.1.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- An affine morphism preserves the cohomology of a quasi-coherent coefficient module. -/
def cohomologyPushforwardIsoOfIsAffineHom (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    AddCommGrpCat.of (Cohomology ((pushforward f).obj M) n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n

/-- The affine cohomology comparison is natural in the quasi-coherent coefficient module. -/
@[reassoc]
theorem cohomologyPushforwardIsoOfIsAffineHom_naturality {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N) (n : ℕ) :
    (cohomologyFunctor Y n).map ((pushforward f).map φ) ≫
        (cohomologyPushforwardIsoOfIsAffineHom f N n).hom =
      (cohomologyPushforwardIsoOfIsAffineHom f M n).hom ≫
        (cohomologyFunctor X n).map φ :=
  f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_naturality φ
    (f.isZero_higherDirectImage_succ_of_isAffineHom M)
    (f.isZero_higherDirectImage_succ_of_isAffineHom N) n

/-- The affine cohomology comparison intertwines a global function with its pullback. -/
lemma cohomologyPushforwardIsoOfIsAffineHom_hom_smul (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (r : Γ(Y, ⊤)) (x : Cohomology ((pushforward f).obj M) n) :
    (cohomologyPushforwardIsoOfIsAffineHom f M n).hom (r • x) =
      f.appTop r • (cohomologyPushforwardIsoOfIsAffineHom f M n).hom x :=
  f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_hom_smul M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n r x

/-- The inverse of the affine cohomology comparison is natural in the quasi-coherent coefficient
module. -/
theorem cohomologyPushforwardIsoOfIsAffineHom_inv_cohomologyMap {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) (n : ℕ) (x : Cohomology M n) :
    (cohomologyPushforwardIsoOfIsAffineHom f N n).inv (cohomologyMap φ n x) =
      cohomologyMap ((pushforward f).map φ) n
        ((cohomologyPushforwardIsoOfIsAffineHom f M n).inv x) := by
  have h := ConcreteCategory.congr_hom
    (CommSq.mk (cohomologyPushforwardIsoOfIsAffineHom_naturality f φ n).symm).horiz_inv.w x
  -- The composites are formed in `AddCommGrpCat` over objects of `SheafOfModules`, which
  -- `rw` does not identify with `X.Modules`, so the evaluation lemma is applied with `erw`.
  erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h
  rw [cohomologyFunctor_map, cohomologyFunctor_map] at h
  exact h.symm

/-- The inverse of the affine cohomology comparison is semilinear along
`f^♯ : Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`. -/
lemma cohomologyPushforwardIsoOfIsAffineHom_inv_smul (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (r : Γ(Y, ⊤)) (x : Cohomology M n) :
    (cohomologyPushforwardIsoOfIsAffineHom f M n).inv (f.appTop r • x) =
      r • (cohomologyPushforwardIsoOfIsAffineHom f M n).inv x := by
  obtain ⟨y, rfl⟩ : ∃ y, (cohomologyPushforwardIsoOfIsAffineHom f M n).hom y = x :=
    ⟨_, Iso.inv_hom_id_apply (cohomologyPushforwardIsoOfIsAffineHom f M n) x⟩
  rw [← cohomologyPushforwardIsoOfIsAffineHom_hom_smul, Iso.hom_inv_id_apply,
    Iso.hom_inv_id_apply]

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- An affine morphism over `R` preserves quasi-coherent cohomology as an `R`-module. -/
def cohomologyPushforwardBaseLinearEquivOfIsAffineHom (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) : Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n :=
  f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n

/-- The linear affine comparison has the forward map of the additive comparison. -/
@[simp]
lemma cohomologyPushforwardBaseLinearEquivOfIsAffineHom_apply (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (x : Cohomology ((pushforward f).obj M) n) :
    cohomologyPushforwardBaseLinearEquivOfIsAffineHom f R M n x =
      (cohomologyPushforwardIsoOfIsAffineHom f M n).hom x :=
  f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_apply R M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n x

/-- The inverse linear affine comparison has the map of the inverse additive comparison. -/
@[simp]
lemma cohomologyPushforwardBaseLinearEquivOfIsAffineHom_symm_apply (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) (x : Cohomology M n) :
    (cohomologyPushforwardBaseLinearEquivOfIsAffineHom f R M n).symm x =
      (cohomologyPushforwardIsoOfIsAffineHom f M n).inv x :=
  f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_symm_apply R M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n x

/-- Finiteness of quasi-coherent cohomology transfers through any affine morphism over `R`. -/
theorem moduleFinite_cohomology_pushforward_iff_of_isAffineHom (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) :
    Module.Finite R (Cohomology ((pushforward f).obj M) n) ↔
      Module.Finite R (Cohomology M n) :=
  Module.Finite.equiv_iff (cohomologyPushforwardBaseLinearEquivOfIsAffineHom f R M n)

/-- Direct image along an affine morphism over `R` preserves the `R`-ranks of quasi-coherent
cohomology, including the value zero assigned to modules of infinite rank. -/
@[simp]
theorem finrank_cohomology_pushforward_of_isAffineHom (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) :
    Module.finrank R (Cohomology ((pushforward f).obj M) n) = Module.finrank R (Cohomology M n) :=
  f.finrank_cohomology_pushforward_of_isZeroHigherDirectImage R M
    (f.isZero_higherDirectImage_succ_of_isAffineHom M) n

/-- Direct image along an affine morphism over a field `k` preserves the truncated Euler
characteristic of a quasi-coherent module: `χ(Y, f_* M) = χ(X, M)`. -/
@[simp]
theorem eulerCharBelow_pushforward_of_isAffineHom (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Y.Over (Spec (.of k))] [f.IsOver (Spec (.of k))] (M : X.Modules) [M.IsQuasicoherent]
    (n : ℕ) : eulerCharBelow k Y ((pushforward f).obj M) n = eulerCharBelow k X M n := by
  simp only [eulerCharBelow_def, finrank_cohomology_pushforward_of_isAffineHom]

end AlgebraicGeometry.Scheme.Hom
