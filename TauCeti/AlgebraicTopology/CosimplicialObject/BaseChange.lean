/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CosimplicialObject.RelativeTensor

/-!
# Base change of cosimplicial modules

We construct the degreewise extension of scalars and its comparison map. A basis indexed
by pointed words that respects cofaces and contains the unit at the zero word makes the
comparison a quasi-isomorphism of unnormalized cochain complexes.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial TensorProduct

universe u v

namespace CategoryTheory.CosimplicialObject

variable {k : Type u} [CommRing k] {A B : CosimplicialObject (CommAlgCat.{v} k)}

/-- Underlying cosimplicial module of a cosimplicial algebra. -/
abbrev underlyingModule (B : CosimplicialObject (CommAlgCat.{v} k)) :
    CosimplicialObject (ModuleCat.{v} k) :=
  B ⋙ forget₂ _ (AlgCat.{v} k) ⋙ forget₂ _ (ModuleCat.{v} k)

/-- The scalar action on the target through the specified algebra maps. This is kept
explicit, since even an endomorphism need not give the usual action. -/
abbrev moduleVia (f : A ⟶ B) (i : SimplexCategory) :
    Module (A.obj i) (B.obj i) :=
  (f.app i).hom.toRingHom.toAlgebra.toModule

lemma isSemilinearOver_of_hom (f : A ⟶ B) :
    @IsSemilinearOver _ _ A B.underlyingModule (moduleVia f) := by
  intro i j g r x
  change B.obj i at x
  change (B.map g).hom ((f.app i).hom r * x) =
    (f.app j).hom ((A.map g).hom r) * (B.map g).hom x
  rw [map_mul]
  exact congrArg (· * (B.map g).hom x)
    (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (f.naturality g).symm) r)

namespace IsSemilinearOver

variable {X : CosimplicialObject (ModuleCat.{v} k)} [∀ i, Module (A.obj i) (X.obj i)]
  [∀ i, IsScalarTower k (A.obj i) (X.obj i)] (hX : A.IsSemilinearOver X) (f : A ⟶ B)

/-- Extension of scalars along a morphism of cosimplicial algebras, taken degreewise. -/
@[expose] def baseChange : CosimplicialObject (ModuleCat.{v} k) :=
  letI : ∀ i, Module (A.obj i) (B.underlyingModule.obj i) := moduleVia f
  hX.tensor (isSemilinearOver_of_hom f)

/-- The map from the original coefficients into their extension of scalars. -/
@[expose] def toBaseChange : X ⟶ hX.baseChange f :=
  letI : ∀ i, Module (A.obj i) (B.underlyingModule.obj i) := moduleVia f
  hX.tensorSection (isSemilinearOver_of_hom f) (fun i ↦ (1 : B.obj i))
    (fun _ _ g ↦ map_one (B.map g).hom)

lemma toBaseChange_app (i : SimplexCategory) (x : X.obj i) :
    letI := moduleVia f
    ((hX.toBaseChange f).app i).hom x = x ⊗ₜ[A.obj i] (1 : B.obj i) := rfl

/-- A basis by pointed words inducing the unit at zero gives descent for arbitrary
coefficients. Only compatibility with the injective coface maps is needed. -/
theorem quasiIso_toBaseChange {S : Type*} [Zero S]
    (b : ∀ n : ℕ, letI := moduleVia f
      Module.Basis (Fin (n + 1) → S) (A.obj ⦋n⦌) (B.obj ⦋n⦌))
    (hb : ∀ (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1) → S),
      (B.δ i).hom (b n a) = b (n + 1) (i.insertNth 0 a))
    (hzero : ∀ n, b n 0 = 1) :
    QuasiIso ((alternatingCofaceMapComplex _).map (hX.toBaseChange f)) := by
  let _ : ∀ i, Module (A.obj i) (B.underlyingModule.obj i) := moduleVia f
  exact hX.quasiIso_tensorSection (isSemilinearOver_of_hom f) b hb (fun i ↦ (1 : B.obj i))
    (fun _ _ g ↦ map_one (B.map g).hom) hzero

end IsSemilinearOver

end CategoryTheory.CosimplicialObject
