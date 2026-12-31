/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Hom

/-!
# Equivalences of Poisson vertex algebras

An equivalence `TauCeti.PoissonVertexAlgebra.Equiv P Q` is an algebra equivalence preserving
the translation and every nonnegative mode. This file builds one from a bijective homomorphism
(`Equiv.ofBijective`), shows that the inverse is again an equivalence (`Equiv.symm`), and
provides composition `Equiv.trans`, the identity `Equiv.refl`, the forgetful map `Equiv.toHom`
to homomorphisms, extensionality and the round-trip lemmas. Transport of a PVA along an algebra
equivalence produces such an equivalence, `transportEquiv`.
-/

/-!
Modified port of VOA/Maintained/Foundations/Commutative/PoissonVertexEquiv.lean
in jcguu95/Lean_VOA,
commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. The source authors are Fedor K. Popov
and Leonardo Rastelli. See their *Vertex Operator Algebras in Lean*, v1.1,
Definition 20.12, printed pages 1040–1041. This contribution was aided by Muse Spark
and Codex; Claude also assisted.
-/
public section

namespace TauCeti.PoissonVertexAlgebra
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {A B C : Type*} [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

/-- An algebra equivalence preserving translation and every vertex Poisson product. -/
structure Equiv (P : TauCeti.PoissonVertexAlgebra R A) (Q : TauCeti.PoissonVertexAlgebra R B) where
  /-- The underlying algebra equivalence. -/
  toAlgEquiv : A ≃ₐ[R] B
  /-- Preservation of the translation derivation. -/
  map_translation : ∀ x, toAlgEquiv (P.translation x) = Q.translation (toAlgEquiv x)
  /-- Preservation of every nonnegative mode. -/
  map_mode : ∀ n x y, toAlgEquiv (P.mode n x y) = Q.mode n (toAlgEquiv x) (toAlgEquiv y)

/-- A bijective genuine PVA homomorphism is a PVA equivalence. -/
def Equiv.ofBijective {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (f : Hom P Q)
    (hf : Function.Bijective f.toAlgHom) : Equiv P Q where
  toAlgEquiv := AlgEquiv.ofBijective f.toAlgHom hf
  map_translation := f.map_translation
  map_mode := f.map_mode

/-- The inverse preserves translation and all products as well. -/
def Equiv.symm {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) : Equiv Q P where
  toAlgEquiv := e.toAlgEquiv.symm
  map_translation y := by
    apply e.toAlgEquiv.injective
    rw [AlgEquiv.apply_symm_apply, e.map_translation, AlgEquiv.apply_symm_apply]
  map_mode n x y := by
    apply e.toAlgEquiv.injective
    rw [AlgEquiv.apply_symm_apply, e.map_mode, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

/-- Composition preserves the full PVA structure. -/
def Equiv.trans {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B}
    {S : TauCeti.PoissonVertexAlgebra R C} (e : Equiv P Q) (f : Equiv Q S) : Equiv P S where
  toAlgEquiv := e.toAlgEquiv.trans f.toAlgEquiv
  map_translation x := by
    simp only [AlgEquiv.trans_apply, e.map_translation, f.map_translation]
  map_mode n x y := by
    simp only [AlgEquiv.trans_apply, e.map_mode, f.map_mode]

instance {P : TauCeti.PoissonVertexAlgebra R A} {Q : TauCeti.PoissonVertexAlgebra R B} :
    CoeFun (Equiv P Q) (fun _ => A → B) := ⟨fun e => e.toAlgEquiv⟩

/-- A PVA equivalence preserves translation. -/
@[simp] theorem Equiv.map_translation_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) (x : A) :
    e (P.translation x) = Q.translation (e x) :=
  e.map_translation x

/-- A PVA equivalence preserves every nonnegative mode. -/
@[simp] theorem Equiv.map_mode_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) (n : ℕ) (x y : A) :
    e (P.mode n x y) = Q.mode n (e x) (e y) :=
  e.map_mode n x y

/-- The inverse equivalence acts by the inverse algebra equivalence. -/
theorem Equiv.symm_toAlgEquiv {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm :=
  (rfl)

/-- A PVA equivalence is determined by its underlying function. -/
@[ext] theorem Equiv.ext {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {e f : Equiv P Q}
    (h : ∀ x, e x = f x) : e = f := by
  cases e with
  | mk e eT eM =>
    cases f with
    | mk f fT fM =>
      have hef : e = f := AlgEquiv.ext h
      cases hef
      rfl

/-- Forget invertibility, retaining preservation of every PVA operation. -/
def Equiv.toHom {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) : Hom P Q where
  toAlgHom := e.toAlgEquiv.toAlgHom
  map_translation := e.map_translation
  map_mode := e.map_mode

/-- The identity PVA equivalence. -/
def Equiv.refl (P : TauCeti.PoissonVertexAlgebra R A) : Equiv P P where
  toAlgEquiv := AlgEquiv.refl
  map_translation _ := rfl
  map_mode _ _ _ := rfl

/-- The algebra homomorphism underlying the homomorphism of an equivalence. -/
theorem Equiv.toHom_toAlgHom {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) :
    e.toHom.toAlgHom = e.toAlgEquiv.toAlgHom :=
  (rfl)

/-- The function of the homomorphism underlying an equivalence. -/
@[simp] theorem Equiv.toHom_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) (x : A) : e.toHom x = e x := (rfl)

/-- A bijective homomorphism and its associated equivalence have the same function. -/
@[simp] theorem Equiv.ofBijective_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (f : Hom P Q)
    (hf : Function.Bijective f.toAlgHom) (x : A) : Equiv.ofBijective f hf x = f x := (rfl)

/-- Applying an equivalence and then its inverse is the identity. -/
@[simp] theorem Equiv.symm_apply_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) (x : A) : e.symm (e x) = x :=
  e.toAlgEquiv.symm_apply_apply x

/-- Applying the inverse and then the equivalence is the identity. -/
@[simp] theorem Equiv.apply_symm_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) (x : B) : e (e.symm x) = x :=
  e.toAlgEquiv.apply_symm_apply x

/-- Composition of equivalences acts by composition of their functions. -/
@[simp] theorem Equiv.trans_apply {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} {S : TauCeti.PoissonVertexAlgebra R C}
    (e : Equiv P Q) (f : Equiv Q S) (x : A) : e.trans f x = f (e x) := (rfl)

/-- The identity equivalence acts as the identity function. -/
@[simp] theorem Equiv.refl_apply (P : TauCeti.PoissonVertexAlgebra R A) (x : A) :
    Equiv.refl P x = x := (rfl)

/-- Inverting a PVA equivalence twice returns the original equivalence. -/
@[simp] theorem Equiv.symm_symm {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) : e.symm.symm = e := by
  apply Equiv.ext
  intro x
  rfl

/-- An equivalence followed by its inverse is the identity equivalence. -/
@[simp] theorem Equiv.self_trans_symm {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) :
    e.trans e.symm = Equiv.refl P := by
  apply Equiv.ext
  intro x
  exact e.symm_apply_apply x

/-- The inverse followed by the equivalence is the identity equivalence. -/
@[simp] theorem Equiv.symm_trans_self {P : TauCeti.PoissonVertexAlgebra R A}
    {Q : TauCeti.PoissonVertexAlgebra R B} (e : Equiv P Q) :
    e.symm.trans e = Equiv.refl Q := by
  apply Equiv.ext
  intro x
  exact e.apply_symm_apply x

end
end TauCeti.PoissonVertexAlgebra
