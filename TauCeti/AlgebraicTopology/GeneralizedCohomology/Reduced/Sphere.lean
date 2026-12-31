/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GeneralizedCohomology.Reduced.HomologyTheory
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Sphere

/-!
# The reduced cohomology and homology of spheres

Let `E` be a reduced cohomology theory on pointed CW complexes. Since the reduced suspension of the
pointed sphere `Sʳ` is `Sʳ⁺¹` (`TauCeti.PointedCWHomotopyCat.sphereReducedSuspensionIso`), the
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

The same holds for a reduced homology theory `E`: `Eₙ(Sʳ) ≅ Eₙ₋ᵣ(S⁰)`
(`TauCeti.ReducedHomologyTheory.sphereIso`), naturally in morphisms of theories
(`TauCeti.ReducedHomologyTheory.Hom.app_sphere_comp_sphereIso_hom`). The suspension
isomorphisms on spheres and these identifications are the opposites of the inverses of those of the
opposite cohomology theory `TauCeti.ReducedHomologyTheory.op`
(`TauCeti.ReducedHomologyTheory.op_sphereSuspensionIso`,
`TauCeti.ReducedHomologyTheory.op_sphereIso`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, p. 448
  (the reduced groups of `Sʳ` are those of a point shifted by `r`, by iterated suspension) and
  Section 2.3, pp. 160–161 (reduced homology theories and their suspension isomorphism).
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
    (E.E (m + 1)).mapIso (sphereReducedSuspensionIso r).symm.op

/-- The forward map of `TauCeti.ReducedCohomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_hom (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).hom = (E.suspensionIso m).hom.app (op (sphere r)) ≫
      (E.E (m + 1)).map (sphereReducedSuspensionIso r).inv.op :=
  (rfl)

/-- The inverse map of `TauCeti.ReducedCohomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_inv (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).inv = (E.E (m + 1)).map (sphereReducedSuspensionIso r).hom.op ≫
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
  -- The components of `f` commute with the identifications of degrees (`eqToHom_naturality`).
  induction r generalizing n m with
  | zero =>
    exact eqToHom_naturality (fun k ↦ (f.hom k).app _) (by rw [← h, Nat.cast_zero, add_zero])
  | succ r ih =>
    simp only [sphereIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% eqToHom_naturality (fun k ↦ (f.hom k).app (op (sphere (r + 1))))
      (by rw [← h, Nat.cast_succ, add_assoc]), ← ih rfl]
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

namespace TauCeti.ReducedHomologyTheory

open PointedCWHomotopyCat

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (E : ReducedHomologyTheory.{u} C)

/-- **The suspension isomorphism on spheres** `Eₘ(Sʳ) ≅ Eₘ₊₁(Sʳ⁺¹)`: the suspension isomorphism
of `E` at `Sʳ`, followed by the isomorphism `ΣSʳ ≅ Sʳ⁺¹`. -/
def sphereSuspensionIso (m : ℤ) (r : ℕ) :
    (E.E m).obj (sphere r) ≅ (E.E (m + 1)).obj (sphere (r + 1)) :=
  (E.suspensionIso m).app (sphere r) ≪≫ (E.E (m + 1)).mapIso (sphereReducedSuspensionIso r)

/-- The forward map of `TauCeti.ReducedHomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_hom (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).hom = (E.suspensionIso m).hom.app (sphere r) ≫
      (E.E (m + 1)).map (sphereReducedSuspensionIso r).hom :=
  (rfl)

/-- The inverse map of `TauCeti.ReducedHomologyTheory.sphereSuspensionIso`. -/
lemma sphereSuspensionIso_inv (m : ℤ) (r : ℕ) :
    (E.sphereSuspensionIso m r).inv = (E.E (m + 1)).map (sphereReducedSuspensionIso r).inv ≫
      (E.suspensionIso m).inv.app (sphere r) :=
  (rfl)

/-- **Suspension identifies the reduced homology of spheres.** For integers `n` and `m` with
`m + r = n`, applying the suspension isomorphism `r` times identifies `Eₙ(Sʳ)` with `Eₘ(S⁰)`. -/
def sphereIso (r : ℕ) {n m : ℤ} (h : m + r = n) :
    (E.E n).obj (sphere r) ≅ (E.E m).obj (sphere 0) :=
  (E.op.sphereIso r h).unop.symm

/-- The identification of the values on spheres of the opposite cohomology theory
`TauCeti.ReducedHomologyTheory.op` is the opposite of the inverse of that of the homology theory. -/
lemma op_sphereIso (r : ℕ) {n m : ℤ} (h : m + r = n) :
    E.op.sphereIso r h = (E.sphereIso r h).symm.op :=
  (rfl)

/-- On `S⁰` the identification `TauCeti.ReducedHomologyTheory.sphereIso` is the identity. -/
@[simp]
lemma sphereIso_zero (n : ℤ) :
    E.sphereIso 0 (n := n) (m := n) (by rw [Nat.cast_zero, add_zero]) = Iso.refl _ := by
  rw [sphereIso, ReducedCohomologyTheory.sphereIso_zero]
  -- `(Iso.refl (op X)).unop.symm` is `Iso.refl X`: both components are `𝟙 X` by definition.
  rfl

/-- The suspension isomorphism on spheres of the opposite cohomology theory
`TauCeti.ReducedHomologyTheory.op` is the opposite of the inverse of that of the homology theory. -/
lemma op_sphereSuspensionIso (m : ℤ) (r : ℕ) :
    E.op.sphereSuspensionIso m r = (E.sphereSuspensionIso m r).symm.op := by
  refine Iso.ext ?_
  rw [Iso.op_hom, Iso.symm_hom, ReducedCohomologyTheory.sphereSuspensionIso_hom,
    sphereSuspensionIso_inv, op_comp]
  -- By the definition of `op`, the suspension isomorphism of `E.op` is the opposite of the inverse
  -- of that of `E`, followed by an identity.
  exact congrArg (· ≫ _) (Category.comp_id _)

/-- The identification of `Eₘ₊ᵣ₊₁(Sʳ⁺¹)` with `Eₘ(S⁰)` desuspends once to `Eₘ₊ᵣ(Sʳ)` and then
applies the identification for `Sʳ`. -/
lemma sphereIso_succ (r : ℕ) (m : ℤ) :
    E.sphereIso (r + 1) (n := m + r + 1) (m := m) (by rw [Nat.cast_succ, add_assoc]) =
      (E.sphereSuspensionIso (m + r) r).symm ≪≫ E.sphereIso r rfl := by
  rw [sphereIso, ReducedCohomologyTheory.sphereIso_succ]
  -- The forward maps of both sides are composites in `C`, since `unop` reverses a composite in
  -- `Cᵒᵖ` by definition; they differ by `op_sphereSuspensionIso` in the first factor.
  exact Iso.ext (congrArg (·.unop ≫ (E.op.sphereIso r rfl).inv.unop)
    (congrArg Iso.hom (E.op_sphereSuspensionIso (m + r) r)))

variable {E} {F : ReducedHomologyTheory.{u} C}

/-- A morphism of reduced homology theories commutes with the suspension isomorphisms on
spheres. -/
@[reassoc]
lemma Hom.app_sphere_comp_sphereSuspensionIso_hom (f : E ⟶ F) (m : ℤ) (r : ℕ) :
    (f.hom m).app (sphere r) ≫ (F.sphereSuspensionIso m r).hom =
      (E.sphereSuspensionIso m r).hom ≫ (f.hom (m + 1)).app (sphere (r + 1)) := by
  rw [sphereSuspensionIso_hom, sphereSuspensionIso_hom, ← f.comm_app_assoc, Category.assoc,
    NatTrans.naturality]

/-- **A morphism of reduced homology theories commutes with the identifications
`Eₙ(Sʳ) ≅ Eₘ(S⁰)`.** -/
@[reassoc]
lemma Hom.app_sphere_comp_sphereIso_hom (f : E ⟶ F) (r : ℕ) {n m : ℤ} (h : m + r = n) :
    (f.hom n).app (sphere r) ≫ (F.sphereIso r h).hom =
      (E.sphereIso r h).hom ≫ (f.hom m).app (sphere 0) := by
  have h' := ReducedCohomologyTheory.Hom.app_sphere_comp_sphereIso_hom ((opFunctor C).map f.op) r h
  -- `h'` is the square of the opposite theories, with the opposites of the components of `f` as
  -- vertical maps (`opFunctor_map_hom`); reversing its horizontal isomorphisms gives the claim.
  exact Quiver.Hom.op_inj
    ((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 h')))

/-- **A morphism of reduced homology theories is an isomorphism on `Eₙ(Sʳ)` exactly when it is an
isomorphism on `Eₘ(S⁰)`**, for `m + r = n`. In particular a morphism that is an isomorphism on
`S⁰` in every degree is an isomorphism on every sphere in every degree. -/
lemma Hom.isIso_app_sphere_iff (f : E ⟶ F) (r : ℕ) {n m : ℤ} (h : m + r = n) :
    IsIso ((f.hom n).app (sphere r)) ↔ IsIso ((f.hom m).app (sphere 0)) :=
  Arrow.isIso_iff_isIso_of_isIso (Arrow.isoMk' _ _ (E.sphereIso r h) (F.sphereIso r h)
    (f.app_sphere_comp_sphereIso_hom r h).symm).hom

end TauCeti.ReducedHomologyTheory
