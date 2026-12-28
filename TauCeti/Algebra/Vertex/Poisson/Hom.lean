/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Basic
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic

/-!
# Verifying Poisson vertex homomorphisms on differential generators

The compatibility predicate compares independently supplied mode operations. Its
closure laws reduce genuine homomorphism obligations to algebra generators.
-/

/-!
Modified port of VOA/Maintained/Foundations/Commutative/PoissonVertexHom.lean
in jcguu95/Lean_VOA,
commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. The source authors are Fedor K. Popov
and Leonardo Rastelli. See their *Vertex Operator Algebras in Lean*, v1.1,
Definition 20.12, printed pages 1040–1041. This contribution was aided by Muse Spark
and Codex; Claude also assisted.
-/
public section

namespace TauCeti.PoissonVertexAlgebra
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- An algebra map preserving translation and every nonnegative product. -/
structure Hom (P : TauCeti.PoissonVertexAlgebra R A) (Q : TauCeti.PoissonVertexAlgebra R B) where
  /-- The underlying algebra homomorphism. -/
  toAlgHom : A →ₐ[R] B
  /-- Preservation of the translation derivation. -/
  map_translation : ∀ x, toAlgHom (P.translation x) = Q.translation (toAlgHom x)
  /-- Preservation of every nonnegative mode. -/
  map_mode : ∀ n x y, toAlgHom (P.mode n x y) = Q.mode n (toAlgHom x) (toAlgHom y)

/-- Compatibility for one pair, simultaneously in every nonnegative mode. -/
def Compatible (P : TauCeti.PoissonVertexAlgebra R A) (Q : TauCeti.PoissonVertexAlgebra R B)
    (F : A →ₐ[R] B) (x y : A) : Prop :=
  ∀ n, F (P.mode n x y) = Q.mode n (F x) (F y)

variable (P : TauCeti.PoissonVertexAlgebra R A) (Q : TauCeti.PoissonVertexAlgebra R B)
    (F : A →ₐ[R] B)

@[simp] theorem mode_one_right (n : ℕ) (x : A) : P.mode n x 1 = 0 := by
  have h := P.leibniz n x 1 1
  simp only [one_mul, mul_one] at h
  have hh : P.mode n x 1 + P.mode n x 1 = P.mode n x 1 + 0 := by
    simpa only [add_zero] using h.symm
  exact add_left_cancel hh

@[simp] theorem mode_algebraMap_right (n : ℕ) (x : A) (c : R) :
    P.mode n x (algebraMap R A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, mode_one_right, smul_zero]

theorem compatible_const_right (x : A) (c : R) :
    Compatible P Q F x (algebraMap R A c) := by
  intro n
  rw [mode_algebraMap_right, map_zero, F.commutes, mode_algebraMap_right]

theorem compatible_add_right {x y z : A} (hy : Compatible P Q F x y)
    (hz : Compatible P Q F x z) : Compatible P Q F x (y + z) := by
  intro n
  simp only [map_add, hy n, hz n]

theorem compatible_smul_right {x y : A} (hy : Compatible P Q F x y) (c : R) :
    Compatible P Q F x (c • y) := by
  intro n
  simp only [map_smul, hy n]

theorem compatible_smul_left {x y : A} (hx : Compatible P Q F x y) (c : R) :
    Compatible P Q F (c • x) y := by
  intro n
  simp only [map_smul, LinearMap.smul_apply, hx n]

theorem compatible_mul_right {x y z : A} (hy : Compatible P Q F x y)
    (hz : Compatible P Q F x z) : Compatible P Q F x (y * z) := by
  intro n
  rw [P.leibniz, map_add, map_mul, map_mul, hy n, hz n, map_mul, Q.leibniz]

theorem compatible_translate_left (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y : A} (h : Compatible P Q F x y) : Compatible P Q F (P.translation x) y := by
  intro n
  cases n with
  | zero => rw [P.translation_left_zero, map_zero, hT, Q.translation_left_zero]
  | succ n => rw [P.translation_left_succ, map_smul, h n, hT, Q.translation_left_succ]

theorem compatible_translate_right (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y : A} (h : Compatible P Q F x y) : Compatible P Q F x (P.translation y) := by
  intro n
  have hp := congrArg F (P.translation_mode n x y)
  rw [map_add, hT, h n, compatible_translate_left P Q F hT h n, hT] at hp
  have hq := Q.translation_mode n (F x) (F y)
  rw [hT y]
  exact add_left_cancel (hp.symm.trans hq)

/-- Skew-symmetry transfers compatibility to the reversed pair. -/
theorem compatible_swap (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y : A} (h : Compatible P Q F x y) : Compatible P Q F y x := by
  intro n
  rw [P.skew, Q.skew]
  have hfin := P.skew_finiteSupport n x y
  have hmap := F.toLinearMap.toAddMonoidHom.map_finsum hfin
  change F (∑ᶠ j : ℕ, _) = _ at hmap
  rw [hmap]
  apply finsum_congr
  intro j
  change F (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
    ((P.translation.toLinearMap ^ j) (P.mode (n + j) x y))) = _
  have hpow : F ((P.translation.toLinearMap ^ j) (P.mode (n + j) x y)) =
      (Q.translation.toLinearMap ^ j) (F (P.mode (n + j) x y)) := by
    simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe] using
      Function.Semiconj.iterate_right hT j (P.mode (n + j) x y)
  rw [map_smul, map_smul, hpow, h (n + j)]

variable {C : Type*} [CommRing C] [Algebra R C]

instance {P : TauCeti.PoissonVertexAlgebra R A} {Q : TauCeti.PoissonVertexAlgebra R B} :
    CoeFun (Hom P Q) (fun _ => A → B) := ⟨fun f => f.toAlgHom⟩

/-- Two PVA homomorphisms agree if they agree on every element. -/
@[ext] theorem Hom.ext {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {f g : Hom P Q}
    (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f fT fM =>
    cases g with
    | mk g gT gM =>
      have hfg : f = g := AlgHom.ext h
      cases hfg
      rfl

/-- The identity map preserves all PVA operations. -/
@[expose] def Hom.id (P : TauCeti.PoissonVertexAlgebra R A) : Hom P P where
  toAlgHom := AlgHom.id R A
  map_translation _ := rfl
  map_mode _ _ _ := rfl

/-- Composition of PVA homomorphisms. -/
@[expose] def Hom.comp {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {S : TauCeti.PoissonVertexAlgebra R C}
    (g : Hom Q S) (f : Hom P Q) : Hom P S where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_translation x := by simp only [AlgHom.comp_apply, f.map_translation, g.map_translation]
  map_mode n x y := by simp only [AlgHom.comp_apply, f.map_mode, g.map_mode]

@[simp] theorem Hom.id_apply (P : TauCeti.PoissonVertexAlgebra R A) (x : A) :
    Hom.id P x = x := rfl

@[simp] theorem Hom.comp_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {S : TauCeti.PoissonVertexAlgebra R C}
    (g : Hom Q S) (f : Hom P Q) (x : A) : g.comp f x = g (f x) := rfl

/-- Products with a scalar in the first slot vanish by skew-symmetry. -/
@[simp] theorem mode_algebraMap_left (n : ℕ) (x : A) (c : R) :
    P.mode n (algebraMap R A c) x = 0 := by
  rw [P.skew]
  simp only [mode_algebraMap_right, map_zero, smul_zero, finsum_zero]

/-- Scalar constants in the first slot are compatible with any algebra map. -/
theorem compatible_const_left (y : A) (c : R) :
    Compatible P Q F (algebraMap R A c) y := by
  intro n
  rw [mode_algebraMap_left, map_zero, F.commutes, mode_algebraMap_left]

/-- Compatibility is closed under sums in the first slot. -/
theorem compatible_add_left {x y z : A} (hx : Compatible P Q F x z)
    (hy : Compatible P Q F y z) : Compatible P Q F (x + y) z := by
  intro n
  simp only [map_add, LinearMap.add_apply, hx n, hy n]

/-- For a translation-preserving map, products in the first slot are compatible. -/
theorem compatible_mul_left (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y z : A} (hx : Compatible P Q F x z) (hy : Compatible P Q F y z) :
    Compatible P Q F (x * y) z :=
  compatible_swap P Q F hT (compatible_mul_right P Q F
    (compatible_swap P Q F hT hx) (compatible_swap P Q F hT hy))

end
end TauCeti.PoissonVertexAlgebra
