/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteProjectiveModule.KTheory
public import TauCeti.LinearAlgebra.SymplecticModule.Hyperbolic
public import TauCeti.LinearAlgebra.SymplecticModule.KTheory

/-!
# The Betti and hyperbolic maps of symplectic K-theory

Let `R` be a commutative ring. Forgetting the form of a symplectic module is a braided monoidal
functor to the groupoid of finitely generated projective modules under direct sum, and in the other
direction a finitely generated projective module `P` has the hyperbolic module `P ⊕ P^∨`. On
K-groups these functors induce the *Betti map* `c_B` and the *hyperbolic map* `H` between the
symplectic K-theory of `R` and its linear K-theory.

Here the linear K-groups are the homotopy groups of Quillen's group completion `B(S⁻¹S)` of the
groupoid `S` of finitely generated projective modules,
`TauCeti.MonoidalActionCategory.KGroup (TauCeti.FiniteProjectiveModule R)`. This file does not
compare them with the K-groups of Quillen's Q-construction.

Write `ψ⁻¹` for the map of K-groups induced by the duality functor `P ↦ P^∨`, `f ↦ (f⁻¹)^∨`. Then
`c_B ∘ H = 1 + ψ⁻¹`, because the module underlying `P ⊕ P^∨` is the sum of `P` and its dual, and
`ψ⁻¹ ∘ c_B = c_B`, because a symplectic form identifies a module with its dual. In particular
`c_B ∘ H` is multiplication by `2` on classes fixed by `ψ⁻¹`, and not the identity.

The group operation of a K-group is that of a homotopy group, written multiplicatively in Mathlib,
so that `1 + ψ⁻¹` is `x ↦ x * ψ⁻¹ x`.

## Main definitions

* `TauCeti.kSpBettiMap`: the Betti map `KSpₙ(R) →* Kₙ(R)` for `n ≥ 1`.
* `TauCeti.kSpHyperbolicMap`: the hyperbolic map `Kₙ(R) →* KSpₙ(R)` for `n ≥ 1`.
* `TauCeti.kSpBettiMapZero`, `TauCeti.kSpHyperbolicMapZero`: the two maps for `n = 0`.

## Main results

* `TauCeti.kSpBettiMap_kSpHyperbolicMap`: `c_B ∘ H = 1 + ψ⁻¹`.
* `TauCeti.map_dual_kSpBettiMap`: `ψ⁻¹ ∘ c_B = c_B`.
* `TauCeti.kSpBettiMap_kSpHyperbolicMap_of_map_dual_eq`: `c_B ∘ H` is multiplication by `2` on the
  classes fixed by `ψ⁻¹`.
* `TauCeti.kGroupZeroEquiv_kSpBettiMapZero_kSpHyperbolicMapZero`,
  `TauCeti.mapZero_dual_kSpBettiMapZero`: the first two relations on `K₀`.
* `TauCeti.kGroupZeroEquivInt_kSpBettiMapZero`, `TauCeti.kSpZeroEquivInt_kSpHyperbolicMapZero`: over
  a principal ideal domain, the maps of `K₀ ≃ ℤ` are `g ↦ 2 * g` and `r ↦ r`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §§3.1–3.2, 3.4.
-/

public section

open CategoryTheory MonoidalCategory Module
open TauCeti.MonoidalActionCategory TauCeti.CategoryTheory.classifyingSpace

universe u

namespace TauCeti

variable (R : Type u) [CommRing R]

/-- **The Betti map** `c_B : KSpₙ(R) → Kₙ(R)`, for `n ≥ 1`: the map of K-groups induced by
forgetting the form of a symplectic module. -/
noncomputable def kSpBettiMap (n : ℕ) [Nonempty (Fin n)] :
    KSp R n →* KGroup (FiniteProjectiveModule.{u} R) n :=
  KGroup.map (SymplecticModule.forget R) n

/-- The Betti map is the map of K-groups induced by the forgetful functor. -/
theorem kSpBettiMap_def (n : ℕ) [Nonempty (Fin n)] :
    kSpBettiMap R n = KGroup.map (SymplecticModule.forget R) n :=
  (rfl)

/-- **The hyperbolic map** `H : Kₙ(R) → KSpₙ(R)`, for `n ≥ 1`: the map of K-groups induced by
`P ↦ P ⊕ P^∨` with the form `((x, ξ), (y, η)) ↦ η x - ξ y`. -/
noncomputable def kSpHyperbolicMap (n : ℕ) [Nonempty (Fin n)] :
    KGroup (FiniteProjectiveModule.{u} R) n →* KSp R n :=
  KGroup.map (SymplecticModule.hyperbolic R) n

/-- The hyperbolic map is the map of K-groups induced by the hyperbolic functor. -/
theorem kSpHyperbolicMap_def (n : ℕ) [Nonempty (Fin n)] :
    kSpHyperbolicMap R n = KGroup.map (SymplecticModule.hyperbolic R) n :=
  (rfl)

/-- **`c_B ∘ H = 1 + ψ⁻¹`**, written multiplicatively, where `ψ⁻¹` is the map of K-groups induced by
the duality functor `P ↦ P^∨`, `f ↦ (f⁻¹)^∨`. -/
theorem kSpBettiMap_kSpHyperbolicMap (n : ℕ) [Nonempty (Fin n)]
    (x : KGroup (FiniteProjectiveModule.{u} R) n) :
    kSpBettiMap R n (kSpHyperbolicMap R n x) =
      x * KGroup.map (FiniteProjectiveModule.dual R) n x := by
  rw [kSpBettiMap_def, kSpHyperbolicMap_def, ← MonoidHom.comp_apply, ← KGroup.map_comp,
    KGroup.map_eq_of_iso (SymplecticModule.hyperbolicCompForgetIso R), KGroup.map_prod'_comp_tensor,
    KGroup.map_id, MonoidHom.id_apply]

/-- **The Betti map takes values in the classes fixed by duality**: `ψ⁻¹ ∘ c_B = c_B`, since a
symplectic form identifies a module with its dual. -/
@[simp]
theorem map_dual_kSpBettiMap (n : ℕ) [Nonempty (Fin n)] (x : KSp R n) :
    KGroup.map (FiniteProjectiveModule.dual R) n (kSpBettiMap R n x) = kSpBettiMap R n x := by
  rw [kSpBettiMap_def, ← MonoidHom.comp_apply, ← KGroup.map_comp,
    ← KGroup.map_eq_of_iso (SymplecticModule.forgetIsoForgetCompDual R)]

/-- On the classes fixed by duality, `c_B ∘ H` is multiplication by `2`. -/
theorem kSpBettiMap_kSpHyperbolicMap_of_map_dual_eq (n : ℕ) [Nonempty (Fin n)]
    {x : KGroup (FiniteProjectiveModule.{u} R) n}
    (hx : KGroup.map (FiniteProjectiveModule.dual R) n x = x) :
    kSpBettiMap R n (kSpHyperbolicMap R n x) = x ^ 2 := by
  rw [kSpBettiMap_kSpHyperbolicMap, hx, sq]

/-! ### Degree zero -/

/-- **The Betti map** `c_B : KSp₀(R) → K₀(R)`, induced by forgetting the form of a symplectic
module. -/
noncomputable def kSpBettiMapZero : KSp R 0 → KGroup (FiniteProjectiveModule.{u} R) 0 :=
  KGroup.mapZero (SymplecticModule.forget R)

/-- The Betti map on `K₀` is the map induced by the forgetful functor. -/
theorem kSpBettiMapZero_def :
    kSpBettiMapZero R = KGroup.mapZero (SymplecticModule.forget R) :=
  (rfl)

/-- **The hyperbolic map** `H : K₀(R) → KSp₀(R)`, induced by `P ↦ P ⊕ P^∨` with the form
`((x, ξ), (y, η)) ↦ η x - ξ y`. -/
noncomputable def kSpHyperbolicMapZero :
    KGroup (FiniteProjectiveModule.{u} R) 0 → KSp R 0 :=
  KGroup.mapZero (SymplecticModule.hyperbolic R)

/-- The hyperbolic map on `K₀` is the map induced by the hyperbolic functor. -/
theorem kSpHyperbolicMapZero_def :
    kSpHyperbolicMapZero R = KGroup.mapZero (SymplecticModule.hyperbolic R) :=
  (rfl)

/-- **`c_B ∘ H = 1 + ψ⁻¹` on `K₀`**, written multiplicatively in the Grothendieck group of the
monoid of isomorphism classes of finitely generated projective modules. -/
theorem kGroupZeroEquiv_kSpBettiMapZero_kSpHyperbolicMapZero
    (x : KGroup (FiniteProjectiveModule.{u} R) 0) :
    kGroupZeroEquiv _ (kSpBettiMapZero R (kSpHyperbolicMapZero R x)) =
      kGroupZeroEquiv _ x *
        kGroupZeroEquiv _ (KGroup.mapZero (FiniteProjectiveModule.dual R) x) := by
  rw [kSpBettiMapZero_def, kSpHyperbolicMapZero_def, ← Function.comp_apply (f := KGroup.mapZero _),
    ← KGroup.mapZero_comp,
    KGroup.mapZero_eq_of_natTrans (SymplecticModule.hyperbolicCompForgetIso R).hom,
    kGroupZeroEquiv_mapZero_prod'_comp_tensor, KGroup.mapZero_id, id_eq]

/-- **The Betti map on `K₀` takes values in the classes fixed by duality.** -/
@[simp]
theorem mapZero_dual_kSpBettiMapZero (x : KSp R 0) :
    KGroup.mapZero (FiniteProjectiveModule.dual R) (kSpBettiMapZero R x) =
      kSpBettiMapZero R x := by
  rw [kSpBettiMapZero_def, ← Function.comp_apply (f := KGroup.mapZero _), ← KGroup.mapZero_comp,
    ← KGroup.mapZero_eq_of_natTrans (SymplecticModule.forgetIsoForgetCompDual R).hom]

section PID

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- On components the Betti map is multiplication by `2`: a symplectic module of half-rank `g` has
rank `2 * g`. -/
@[simp]
theorem kGroupZeroEquivInt_kSpBettiMapZero (x : KSp R 0) :
    FiniteProjectiveModule.kGroupZeroEquivInt R (kSpBettiMapZero R x) =
      2 * kSpZeroEquivInt R x := by
  obtain ⟨y, rfl⟩ := KGroup.exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  simp only [kSpBettiMapZero_def, KGroup.mapZero_pi0EquivZerothHomotopy_symm_mk_vertex,
    FiniteProjectiveModule.kGroupZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex,
    kSpZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex]
  -- The module underlying `(forget R).obj X` is that of `X` by definition.
  have h (X : SymplecticModule.{u} R) :
      (finrank R ((SymplecticModule.forget R).obj X) : ℤ) = 2 * X.halfRank := by
    exact_mod_cast X.two_mul_halfRank.symm
  simp only [Functor.mapLoc_obj, Functor.prod_obj, h, mul_sub]

/-- On components the hyperbolic map is the identity of `ℤ`: the hyperbolic module of a module of
rank `r` has half-rank `r`. -/
@[simp]
theorem kSpZeroEquivInt_kSpHyperbolicMapZero (x : KGroup (FiniteProjectiveModule.{u} R) 0) :
    kSpZeroEquivInt R (kSpHyperbolicMapZero R x) =
      FiniteProjectiveModule.kGroupZeroEquivInt R x := by
  obtain ⟨y, rfl⟩ := KGroup.exists_pi0EquivZerothHomotopy_symm_mk_vertex_eq x
  simp only [kSpHyperbolicMapZero_def, KGroup.mapZero_pi0EquivZerothHomotopy_symm_mk_vertex,
    FiniteProjectiveModule.kGroupZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex,
    kSpZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex]
  have h (P : FiniteProjectiveModule.{u} R) :
      ((SymplecticModule.hyperbolic R).obj P).halfRank = finrank R P := by
    have : Module.Free R P := Module.free_of_finite_type_torsion_free'
    exact SymplecticModule.halfRank_hyperbolic_obj P
  simp only [Functor.mapLoc_obj, Functor.prod_obj, h]

end PID

end TauCeti
