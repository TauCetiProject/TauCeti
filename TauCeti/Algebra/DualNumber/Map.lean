/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.TrivSqZeroExt.Semilinear

/-!
# Coefficient maps on dual numbers

An algebra homomorphism `f : A →ₐ[R] B` induces a homomorphism `A[ε] →ₐ[R] B[ε]`
by applying `f` to both coefficients and preserving `ε`. This is the morphism of trivial
first-order deformations, constructed with Mathlib's universal property `DualNumber.lift`.
It is injective when `f` is (`AlgHom.dualNumberMap_injective`), and its range consists of the dual
numbers with both coefficients in the range of `f` (`AlgHom.mem_range_dualNumberMap`).

For the endomorphism `TrivSqZeroExt.map g` of `R[ε]` induced by an `R`-linear map `g : R →ₗ[R] R`,
the image of `ε` is `g 1 • ε` (`LinearMap.trivSqZeroExtMap_eps`).
-/

public section

open TrivSqZeroExt DualNumber

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Apply an algebra homomorphism to both coefficients of a dual number, fixing `ε`. -/
def dualNumberMap (f : A →ₐ[R] B) : A[ε] →ₐ[R] B[ε] :=
  DualNumber.lift ⟨((inlAlgHom R B B).comp f, ε), eps_mul_eps,
    fun _ ↦ commute_eps_left _⟩

@[simp]
theorem dualNumberMap_fst (f : A →ₐ[R] B) (z : A[ε]) :
    (f.dualNumberMap z).fst = f z.fst := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

@[simp]
theorem dualNumberMap_snd (f : A →ₐ[R] B) (z : A[ε]) :
    (f.dualNumberMap z).snd = f z.snd := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

@[simp]
theorem dualNumberMap_inl (f : A →ₐ[R] B) (a : A) :
    f.dualNumberMap (inl a) = inl (f a) := by
  ext <;> simp

/-- On constants, `f.dualNumberMap` is `f`. -/
@[simp]
theorem dualNumberMap_comp_inlAlgHom (f : A →ₐ[R] B) :
    f.dualNumberMap.comp (inlAlgHom R A A) = (inlAlgHom R B B).comp f :=
  AlgHom.ext (dualNumberMap_inl f)

@[simp]
theorem dualNumberMap_eps (f : A →ₐ[R] B) : f.dualNumberMap ε = ε := by
  ext <;> simp

@[simp]
theorem dualNumberMap_id : (AlgHom.id R A).dualNumberMap = AlgHom.id R A[ε] := by
  ext z <;> simp

@[simp]
theorem dualNumberMap_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    (g.comp f).dualNumberMap = g.dualNumberMap.comp f.dualNumberMap := by
  ext z <;> simp

/-- The map induced on dual numbers by an injective algebra homomorphism is injective. -/
theorem dualNumberMap_injective {f : A →ₐ[R] B} (hf : Function.Injective f) :
    Function.Injective f.dualNumberMap := fun x y h ↦
  TrivSqZeroExt.ext (hf (by simpa using congrArg TrivSqZeroExt.fst h))
    (hf (by simpa using congrArg TrivSqZeroExt.snd h))

/-- A dual number is in the range of `f.dualNumberMap` if and only if both of its coefficients are
in the range of `f`. -/
theorem mem_range_dualNumberMap {f : A →ₐ[R] B} {z : B[ε]} :
    z ∈ f.dualNumberMap.range ↔ z.fst ∈ f.range ∧ z.snd ∈ f.range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.fst, (f.dualNumberMap_fst x).symm⟩, ⟨x.snd, (f.dualNumberMap_snd x).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨inl a + inr b, TrivSqZeroExt.ext (by simpa using ha) (by simpa using hb)⟩

/-- For commutative algebras `A` and `B`, `f.dualNumberMap` agrees with the semilinear
`TrivSqZeroExt` map `f.trivSqZeroExtMapAlgHom f.toRingHom.toSemilinearMap`. -/
theorem dualNumberMap_eq_trivSqZeroExtMapAlgHom {A' B' : Type*} [CommSemiring A'] [CommSemiring B']
    [Algebra R A'] [Algebra R B'] (f : A' →ₐ[R] B') :
    f.dualNumberMap = f.trivSqZeroExtMapAlgHom f.toRingHom.toSemilinearMap :=
  AlgHom.ext fun _ ↦ by
    ext
    · rw [AlgHom.trivSqZeroExtMapAlgHom_apply]; simp
    -- `simp` rewrites `f.toRingHom` before `RingHom.coe_toSemilinearMap` fires, so use `rw`.
    · rw [AlgHom.trivSqZeroExtMapAlgHom_apply, RingHom.coe_toSemilinearMap]
      simp

end AlgHom

namespace LinearMap

variable {R : Type*} [CommSemiring R]

/-- `TrivSqZeroExt.map f` multiplies `ε` by `f 1`. -/
@[simp]
theorem trivSqZeroExtMap_eps (f : R →ₗ[R] R) : map f ε = f 1 • ε :=
  (map_inr f 1).trans (inr_eq_smul_eps _)

end LinearMap
