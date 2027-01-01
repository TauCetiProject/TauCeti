/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.CommRing
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map

/-!
# Naturality of the left and right module descriptions of projective K₀

For commutative rings the identification `TauCeti.KZero.splitK0Equiv` commutes with extension
of scalars. This lets one compute the right-module map `TauCeti.KZero.map` using a left-module
trivialization, for instance when complexifying the sections of a real vector bundle.

The identification from left to right modules is itself extension along `RingEquiv.toOpposite`.
The square formed by a ring homomorphism and its opposite therefore compares two composite
extensions, to which `RingHom.finiteProjectiveModulesExtendScalarsCompIso` applies.

If a ring `D` is isomorphic to a commutative ring `R`, then the class over `R` of a right `D`-module
is the class of any left `R`-module that is semilinearly equivalent to it
(`TauCeti.KZero.map_of_semilinearEquiv`).
-/

public section

open CategoryTheory

namespace TauCeti.KZero

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Converting a left-module class to a right-module class commutes with scalar extension. -/
@[simp]
theorem map_splitK0Equiv_symm {f : R →+* S}
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    map f ((splitK0Equiv R).symm x) =
      (splitK0Equiv S).symm (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) := by
  have h : (map f).comp (splitK0Equiv R).symm.toAddMonoidHom =
      (splitK0Equiv S).symm.toAddMonoidHom.comp
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars) := by
    rw [map_eq_splitK0Map, splitK0Equiv_symm_toAddMonoidHom,
      splitK0Equiv_symm_toAddMonoidHom, ← SplitK0.map_comp, ← SplitK0.map_comp]
    exact SplitK0.map_congr fun P ↦ ⟨(RingHom.finiteProjectiveModulesExtendScalarsCompIso
      (RingEquiv.toOpposite R).toRingHom (RingHom.op f) f (RingEquiv.toOpposite S).toRingHom
      (RingHom.ext fun _ ↦ rfl)).app P⟩
  exact DFunLike.congr_fun h x

/-- The left-module description of the image under `KZero.map` is extension along the
original ring map. -/
@[simp]
theorem splitK0Equiv_map {f : R →+* S} (x : KZero R) :
    splitK0Equiv S (map f x) =
      SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars (splitK0Equiv R x) := by
  rw [← AddEquiv.eq_symm_apply, ← map_splitK0Equiv_symm, AddEquiv.symm_apply_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Let `f : D →+* R` be a ring homomorphism to a commutative ring that is inverse, up to passing to
the opposite ring, to an isomorphism `o : R ≃+* Dᵐᵒᵖ`. Then `K₀(f)` sends the class of a right
`D`-module `P` to the class of any left `R`-module `M` with an `o`-semilinear equivalence to `P`. -/
theorem map_of_semilinearEquiv {D R : Type u} [Ring D] [CommRing R] {f : D →+* R} {o : R ≃+* Dᵐᵒᵖ}
    (ho : ∀ d, o (f d) = .op d) (P : FiniteProjectiveRight D)
    (M : (finiteProjectiveModules R).FullSubcategory)
    (θ : M.obj ≃ₛₗ[(o : R →+* Dᵐᵒᵖ)] P.obj) :
    map f (SplitK0.of.{u} P) = (splitK0Equiv R).symm (SplitK0.of.{u} M) := by
  rw [splitK0Equiv_symm_of]
  apply map_of_linearEquiv
  rw [finiteProjectiveRightEquivalence_functor_obj_obj]
  -- `e` identifies the scalars of right modules, and `M` becomes a right module by restriction of
  -- scalars along `r : Rᵐᵒᵖ ≃+* R`.
  let r := (RingEquiv.toOpposite R).symm
  let e : Dᵐᵒᵖ ≃+* Rᵐᵒᵖ := o.symm.trans r.symm
  have he : RingHom.op f = (e : Dᵐᵒᵖ →+* Rᵐᵒᵖ) := by
    ext d
    simp [e, r, ← o.injective.eq_iff, ho]
  have : RingHomCompTriple (r : Rᵐᵒᵖ →+* R) (o : R →+* Dᵐᵒᵖ) (e.symm : Rᵐᵒᵖ →+* Dᵐᵒᵖ) :=
    ⟨by ext; simp [e, r]⟩
  have : RingHomCompTriple (o.symm : Dᵐᵒᵖ →+* R) (r.symm : R →+* Rᵐᵒᵖ) (e : Dᵐᵒᵖ →+* Rᵐᵒᵖ) :=
    ⟨by ext; simp [e, r]⟩
  rw [he]
  exact BalancedExtension.equivOfSemilinearEquiv
    ((r.restrictScalarsSemilinearEquiv M.obj).trans θ).symm

end TauCeti.KZero
