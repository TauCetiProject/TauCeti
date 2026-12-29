/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Basic

/-!
# Verifying Poisson vertex homomorphisms on differential generators

The compatibility predicate compares independently supplied mode operations. For an algebra
map that preserves translation, its closure laws propagate mode compatibility from
differential generators to the whole algebra; preservation of translation itself must be
checked separately.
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

/-- Compatibility of a pair means preservation of each of its modes. The two directions
introduce and eliminate compatibility. -/
theorem compatible_iff {x y : A} :
    Compatible P Q F x y ↔ ∀ n, F (P.mode n x y) = Q.mode n (F x) (F y) :=
  Iff.rfl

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
  simp only [P.leibniz, map_add, map_mul, hy n, hz n, Q.leibniz]

/-- Translating the first entry preserves compatibility when the map preserves translation at
that entry. -/
theorem compatible_translate_left {x y : A} (hT : F (P.translation x) = Q.translation (F x))
    (h : Compatible P Q F x y) : Compatible P Q F (P.translation x) y := by
  intro n
  cases n with
  | zero => simp only [P.translation_left_zero, map_zero, hT, Q.translation_left_zero]
  | succ n => simp only [P.translation_left_succ, map_smul, h n, hT, Q.translation_left_succ]

theorem compatible_translate_right (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y : A} (h : Compatible P Q F x y) : Compatible P Q F x (P.translation y) := by
  intro n
  have hp := congrArg F (P.translation_mode n x y)
  rw [map_add, hT, h n, compatible_translate_left P Q F (hT x) h n, hT] at hp
  have hq := Q.translation_mode n (F x) (F y)
  rw [hT y]
  exact add_left_cancel (hp.symm.trans hq)

/-- Skew-symmetry transfers compatibility to the reversed pair. -/
theorem compatible_swap (hT : ∀ x, F (P.translation x) = Q.translation (F x))
    {x y : A} (h : Compatible P Q F x y) : Compatible P Q F y x := by
  intro n
  refine (P.map_skew F.toLinearMap Q.translation hT n y x).trans ?_
  rw [Q.skew]
  refine finsum_congr fun j ↦ ?_
  simp only [AlgHom.toLinearMap_apply, h (n + j)]

variable {C : Type*} [CommRing C] [Algebra R C]

instance {P : TauCeti.PoissonVertexAlgebra R A} {Q : TauCeti.PoissonVertexAlgebra R B} :
    CoeFun (Hom P Q) (fun _ => A → B) := ⟨fun f => f.toAlgHom⟩

/-- A PVA homomorphism preserves translation. -/
@[simp] theorem Hom.map_translation_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (f : Hom P Q) (x : A) :
    f (P.translation x) = Q.translation (f x) :=
  f.map_translation x

/-- A PVA homomorphism preserves every nonnegative mode. -/
@[simp] theorem Hom.map_mode_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (f : Hom P Q) (n : ℕ) (x y : A) :
    f (P.mode n x y) = Q.mode n (f x) (f y) :=
  f.map_mode n x y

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
def Hom.id (P : TauCeti.PoissonVertexAlgebra R A) : Hom P P where
  toAlgHom := AlgHom.id R A
  map_translation _ := rfl
  map_mode _ _ _ := rfl

/-- Composition of PVA homomorphisms. -/
def Hom.comp {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {S : TauCeti.PoissonVertexAlgebra R C}
    (g : Hom Q S) (f : Hom P Q) : Hom P S where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_translation x := by simp only [AlgHom.comp_apply, f.map_translation, g.map_translation]
  map_mode n x y := by simp only [AlgHom.comp_apply, f.map_mode, g.map_mode]

@[simp] theorem Hom.id_apply (P : TauCeti.PoissonVertexAlgebra R A) (x : A) :
    Hom.id P x = x := (rfl)

@[simp] theorem Hom.comp_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {S : TauCeti.PoissonVertexAlgebra R C}
    (g : Hom Q S) (f : Hom P Q) (x : A) : g.comp f x = g (f x) := (rfl)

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
