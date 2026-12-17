/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.CohomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Sphere

/-!
# The reduced cohomology of spheres

Let `E` be a reduced cohomology theory on pointed CW complexes. Since the reduced suspension of the
pointed sphere `Sʳ` is `Sʳ⁺¹` (`TauCeti.PointedCWHomotopyCat.reducedSuspensionSphereIso`), the
suspension isomorphism of `E` at `Sʳ` is an isomorphism `Eᵐ(Sʳ) ≅ Eᵐ⁺¹(Sʳ⁺¹)`
(`TauCeti.ReducedCohomologyTheory.sphereSuspensionIso`). Applying it `r` times identifies

`Eⁿ(Sʳ) ≅ Eⁿ⁻ʳ(S⁰)`

for every integer `n` and every `r ≥ 0` (`TauCeti.ReducedCohomologyTheory.sphereIso`). Since `S⁰`
is a point with a disjoint basepoint added, `Eᵐ(S⁰)` is the coefficient group of the theory: the
value at a point of the corresponding unreduced theory. (The value of the reduced theory itself at
a point vanishes, `TauCeti.ReducedCohomologyTheory.isZero_obj_of_subsingleton`.)

A morphism of reduced cohomology theories commutes with the suspension isomorphisms, so it
commutes with these identifications
(`TauCeti.ReducedCohomologyTheory.Hom.app_sphere_comp_sphereIso_hom`). In particular it is an
isomorphism on `Eⁿ(Sʳ)` exactly when it is one on `Eⁿ⁻ʳ(S⁰)`
(`TauCeti.ReducedCohomologyTheory.Hom.isIso_app_sphere_iff`), so a morphism that is an isomorphism
on `S⁰` in every degree is an isomorphism on every sphere in every degree. This is where the
comparison of theories by their coefficients starts.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, p. 448
  (the reduced groups of `Sʳ` are those of a point shifted by `r`, by iterated suspension).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace TauCeti.ReducedCohomologyTheory

open PointedCWHomotopyCat

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (E : ReducedCohomologyTheory.{u} C)

/-- **The suspension isomorphism on spheres** `Eᵐ(Sʳ) ≅ Eᵐ⁺¹(Sʳ⁺¹)`: the suspension isomorphism
of `E` at `Sʳ`, followed by the isomorphism `ΣSʳ ≅ Sʳ⁺¹`. -/
def sphereSuspensionIso (m : ℤ) (r : ℕ) :
    (E.E m).obj (op (sphere r)) ≅ (E.E (m + 1)).obj (op (sphere (r + 1))) :=
  (E.suspensionIso m).app (op (sphere r)) ≪≫
    (E.E (m + 1)).mapIso (reducedSuspensionSphereIso r).symm.op

/-- The forward map of `TauCeti.ReducedCohomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_hom (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).hom = (E.suspensionIso m).hom.app (op (sphere r)) ≫
      (E.E (m + 1)).map (reducedSuspensionSphereIso r).inv.op :=
  (rfl)

/-- The inverse map of `TauCeti.ReducedCohomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_inv (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).inv = (E.E (m + 1)).map (reducedSuspensionSphereIso r).hom.op ≫
      (E.suspensionIso m).inv.app (op (sphere r)) :=
  (rfl)

/-- **Suspension identifies the reduced cohomology of spheres.** For integers `n` and `m` with
`m + r = n`, applying the suspension isomorphism `r` times identifies `Eⁿ(Sʳ)` with `Eᵐ(S⁰)`. -/
def sphereIso : (r : ℕ) → {n m : ℤ} → m + r = n →
    ((E.E n).obj (op (sphere r)) ≅ (E.E m).obj (op (sphere 0)))
  | 0, _, _, h => eqToIso (by rw [← h, Nat.cast_zero, add_zero])
  | r + 1, _, m, h => eqToIso (by rw [← h, Nat.cast_succ, add_assoc]) ≪≫
      (E.sphereSuspensionIso (m + r) r).symm ≪≫ sphereIso r rfl

/-- On `S⁰` the identification `TauCeti.ReducedCohomologyTheory.sphereIso` is the identity. -/
@[simp]
lemma sphereIso_zero (n : ℤ) :
    E.sphereIso 0 (n := n) (m := n) (by rw [Nat.cast_zero, add_zero]) = Iso.refl _ := by
  rw [sphereIso, eqToIso_refl]

/-- The identification of `Eᵐ⁺ʳ⁺¹(Sʳ⁺¹)` with `Eᵐ(S⁰)` desuspends once to `Eᵐ⁺ʳ(Sʳ)` and then
applies the identification for `Sʳ`. -/
lemma sphereIso_succ (r : ℕ) (m : ℤ) :
    E.sphereIso (r + 1) (n := m + r + 1) (m := m) (by rw [Nat.cast_succ, add_assoc]) =
      (E.sphereSuspensionIso (m + r) r).symm ≪≫ E.sphereIso r rfl := by
  rw [sphereIso, eqToIso_refl, Iso.refl_trans]

variable {E} {F : ReducedCohomologyTheory.{u} C}

/-- A morphism of reduced cohomology theories commutes with the suspension isomorphisms on
spheres. -/
@[reassoc]
lemma Hom.app_sphere_comp_sphereSuspensionIso_hom (f : E ⟶ F) (m : ℤ) (r : ℕ) :
    (f.hom m).app (op (sphere r)) ≫ (F.sphereSuspensionIso m r).hom =
      (E.sphereSuspensionIso m r).hom ≫ (f.hom (m + 1)).app (op (sphere (r + 1))) := by
  rw [sphereSuspensionIso_hom, sphereSuspensionIso_hom, ← f.comm_app_assoc, Category.assoc,
    NatTrans.naturality]
  -- The two sides differ only by `(op X).unop = X`, which holds by definition.
  rfl

/-- **A morphism of reduced cohomology theories commutes with the identifications
`Eⁿ(Sʳ) ≅ Eᵐ(S⁰)`.** -/
@[reassoc]
lemma Hom.app_sphere_comp_sphereIso_hom (f : E ⟶ F) (r : ℕ) {n m : ℤ} (h : m + r = n) :
    (f.hom n).app (op (sphere r)) ≫ (F.sphereIso r h).hom =
      (E.sphereIso r h).hom ≫ (f.hom m).app (op (sphere 0)) := by
  -- Natural transformations commute with the identifications of degrees.
  have hdeg {a b : ℤ} (hab : a = b) (X : PointedCWHomotopyCat.{u}ᵒᵖ) :
      (f.hom a).app X ≫ eqToHom (congrArg (fun k ↦ (F.E k).obj X) hab) =
        eqToHom (congrArg (fun k ↦ (E.E k).obj X) hab) ≫ (f.hom b).app X := by
    subst hab
    simp
  induction r generalizing n m with
  | zero => exact hdeg (by rw [← h, Nat.cast_zero, add_zero]) _
  | succ r ih =>
    simp only [sphereIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% hdeg (by rw [← h, Nat.cast_succ, add_assoc]), ← ih rfl]
    simp only [← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, app_sphere_comp_sphereSuspensionIso_hom]
    simp

/-- **A morphism of reduced cohomology theories is an isomorphism on `Eⁿ(Sʳ)` exactly when it is
an isomorphism on `Eᵐ(S⁰)`**, for `m + r = n`. In particular a morphism that is an isomorphism on
`S⁰` in every degree is an isomorphism on every sphere in every degree. -/
lemma Hom.isIso_app_sphere_iff (f : E ⟶ F) (r : ℕ) {n m : ℤ} (h : m + r = n) :
    IsIso ((f.hom n).app (op (sphere r))) ↔ IsIso ((f.hom m).app (op (sphere 0))) := by
  have key := f.app_sphere_comp_sphereIso_hom r h
  constructor <;> intro
  · rw [← Iso.inv_comp_eq] at key
    rw [← key]
    infer_instance
  · rw [← Iso.eq_comp_inv] at key
    rw [key]
    infer_instance

end TauCeti.ReducedCohomologyTheory
