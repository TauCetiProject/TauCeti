/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import TauCeti.Algebra.Algebra.Subalgebra.Basic

/-!
# Ranges of algebra maps, images of subalgebras and induced maps

Let `φ : A → B` be a map of algebras and `e` an automorphism of `B`. This file describes the
intersection of `φ(A)` with `e(φ(A))` as the image of a subalgebra of `A`.

Let `ψ : A' → B'` be a map of algebras over an `R`-algebra `S`, and suppose that `φ` is injective. A
map `κ : A → A'` of `R`-algebras then induces a map `φ(A) → ψ(A')`, which sends `φ x` to `ψ (κ x)`.

If a group acts on `A` by automorphisms, the image of a subalgebra `S` under the action of `g`
consists of the `x` with `g⁻¹ • x ∈ S`. An example is conjugation by a unit of `A`.

## Main definitions and results

* `AlgHom.range_inf_map_range_of_forall_exists`: `φ(A) ∩ e(φ(A)) = φ(S)` if `e⁻¹(φ x) ∈ φ(A)` for
  `x ∈ S`, and every `x` with `e⁻¹(φ x) ∈ φ(A)` has the same image as an element of `S`.
* `AlgHom.range_inf_map_range`: if `S` consists of the `x` with `e⁻¹(φ x) ∈ φ(A)`, then
  `φ(A) ∩ e(φ(A)) = φ(S)`.
* `AlgHom.mapOfRangeEq`: the homomorphism `P → P'` induced by `κ`, for subalgebras `P = φ(A)` and
  `P' = ψ(A')`.
* `AlgHom.coe_mapOfRangeEq_eq`: a map on `P` that sends `φ x` to `ψ (κ x)` for all `x` agrees with
  it.
* `Subalgebra.mem_map_toAlgHom_iff`: `x ∈ g(S)` exactly when `g⁻¹ • x ∈ S`, for an element `g` of a
  group acting on `A`.
-/

public section

/-- If a group acts on an algebra by automorphisms, then `x` lies in the image of a subalgebra `S`
under the action of `g` exactly when `g⁻¹ • x` lies in `S`. -/
@[simp]
theorem Subalgebra.mem_map_toAlgHom_iff {R A G : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Group G] [MulSemiringAction G A] [SMulCommClass G R A] {g : G} {S : Subalgebra R A} {x : A} :
    x ∈ S.map (MulSemiringAction.toAlgHom R A g) ↔ g⁻¹ • x ∈ S := by
  simp [mem_map, ← eq_inv_smul_iff]

namespace AlgHom

section Automorphism

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

variable {φ : A →ₐ[R] B} {e : B ≃ₐ[R] B} {S : Subalgebra R A}

/-- If `e⁻¹(φ x) ∈ φ(A)` for all `x ∈ S`, and every `x` with `e⁻¹(φ x) ∈ φ(A)` has the same image
under `φ` as an element of `S`, then `φ(A) ∩ e(φ(A)) = φ(S)`. -/
theorem range_inf_map_range_of_forall_exists
    (h : ∀ x, e.symm (φ x) ∈ φ.range → ∃ y ∈ S, φ y = φ x)
    (h' : ∀ x ∈ S, e.symm (φ x) ∈ φ.range) :
    φ.range ⊓ φ.range.map (e : B →ₐ[R] B) = S.map φ := by
  ext u
  simp only [Algebra.mem_inf, Subalgebra.mem_map, AlgEquiv.coe_toAlgHom]
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 hu
    rw [← hx]
    exact h x (by rwa [hx, e.symm_apply_apply])
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ.mem_range_self x, _, h' x hx, e.apply_symm_apply _⟩

/-- If `S` consists of the `x` with `e⁻¹(φ x) ∈ φ(A)`, then `φ(A) ∩ e(φ(A)) = φ(S)`. -/
theorem range_inf_map_range (h : ∀ x, e.symm (φ x) ∈ φ.range ↔ x ∈ S) :
    φ.range ⊓ φ.range.map (e : B →ₐ[R] B) = S.map φ :=
  range_inf_map_range_of_forall_exists (fun x hx => ⟨x, (h x).1 hx, rfl⟩) fun x => (h x).2

end Automorphism

section MapOfRangeEq

variable {R S A B A' B' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring A'] [Algebra S A'] [Algebra R A'] [IsScalarTower R S A']
  [Semiring B'] [Algebra S B'] [Algebra R B'] [IsScalarTower R S B']
  {κ : A →ₐ[R] A'} {φ : A →ₐ[R] B} {ψ : A' →ₐ[S] B'} {P : Subalgebra R B} {P' : Subalgebra S B'}

variable (κ) in
/-- Let `φ : A → B` be an injective homomorphism of `R`-algebras with range `P`, and `ψ : A' → B'` a
homomorphism of algebras over an `R`-algebra `S`, with range `P'`. This is the homomorphism `P → P'`
of `R`-algebras induced by a homomorphism `κ : A → A'`. It sends `φ x` to `ψ (κ x)`. -/
noncomputable def mapOfRangeEq (hφ : Function.Injective φ) (hP : φ.range = P)
    (hP' : ψ.range = P') : P →ₐ[R] P' :=
  ((ψ.codRestrict P' fun x => hP'.le (ψ.mem_range_self x)).restrictScalars R).comp
    (κ.comp (φ.equivOfRangeEq hφ hP).symm.toAlgHom)

variable (hφ : Function.Injective φ) (hP : φ.range = P) (hP' : ψ.range = P')

@[simp]
theorem coe_mapOfRangeEq_equivOfRangeEq (x : A) :
    (κ.mapOfRangeEq hφ hP hP' (φ.equivOfRangeEq hφ hP x) : B') = ψ (κ x) := by
  simp [mapOfRangeEq]

/-- The homomorphism `P → P'` induced by `κ` sends `φ x` to `ψ (κ x)`. -/
@[simp]
theorem coe_mapOfRangeEq_apply (x : A) (hx : φ x ∈ P) :
    (κ.mapOfRangeEq hφ hP hP' ⟨φ x, hx⟩ : B') = ψ (κ x) := by
  have h : φ.equivOfRangeEq hφ hP x = ⟨φ x, hx⟩ :=
    Subtype.ext (φ.coe_equivOfRangeEq_apply hφ hP x)
  rw [← h, coe_mapOfRangeEq_equivOfRangeEq]

/-- A map on `P` that sends `φ x` to `ψ (κ x)` for all `x` agrees with the homomorphism `P → P'`
induced by `κ`. -/
theorem coe_mapOfRangeEq_eq {g : P → B'} (hg : ∀ x (hx : φ x ∈ P), g ⟨φ x, hx⟩ = ψ (κ x))
    (y : P) :
    (κ.mapOfRangeEq hφ hP hP' y : B') = g y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := φ.mem_range.1 (hP.ge hy)
  rw [coe_mapOfRangeEq_apply, hg]

end MapOfRangeEq

end AlgHom
