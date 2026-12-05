/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.SimpleModule.Rank
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.FGModuleCat.RepresentationFinite
import TauCeti.Algebra.Category.FGModuleCat.Residue.AdditiveGenerator
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.AdditiveGenerator
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory
import TauCeti.Data.ZMod.LocalRing
import TauCeti.RepresentationTheory.Quiver.Kronecker.Radical

/-!
# Tests: closure and additive generators of Krull-Schmidt categories

* For a left Artinian ring `B`, such as an Artin algebra, the additive closure `add B` of the
  regular module, the finitely generated projective modules, is Krull-Schmidt.
* For a prime `p`, `ℤ/pℤ ⊞ ℤ/p²ℤ` is an additive generator of `mod (ℤ/p²ℤ)`.
* For a semisimple ring, the biproduct of the simple modules, one from each isomorphism class, is
  an additive generator.
* The Kronecker algebra over a field has infinitely many indecomposable modules up to isomorphism
  and no additive generator.
* In the category of all vector spaces over a field, every indecomposable object is a direct summand
  of `k`, but `k` is not an additive generator. This category is not Krull-Schmidt, and there the
  indecomposable form of the definition is too weak.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995).
* H. Krause, *Krull-Schmidt categories and projective covers*, Expo. Math. 33 (2015), 535-549,
  §4.
-/

open CategoryTheory CategoryTheory.Limits IsLocalRing

namespace TauCeti

universe u

section Closure

variable (B : Type u) [Ring B] [IsArtinianRing B]

/-- For a left Artinian ring `B`, such as an Artin algebra, the additive closure `add B` of the
regular module, the finitely generated projective modules, is Krull-Schmidt. -/
example : IsKrullSchmidt (additiveClosure (FGModuleCat.of B B)).FullSubcategory := inferInstance

end Closure

section ZModPrimeSq

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ/pℤ ⊞ ℤ/p²ℤ` is an additive generator of `mod (ℤ/p²ℤ)`. -/
example : IsAdditiveGenerator (FGModuleCat.of (ZMod (p ^ 2)) (ZMod (p ^ 2)) ⊞
    residueFG (ZMod (p ^ 2))) :=
  isAdditiveGenerator_self_biprod_residueFG (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)

end ZModPrimeSq

section Semisimple

variable {A : Type u} [Ring A] [IsSemisimpleRing A]

/-- For a semisimple ring, such as a semisimple Artin algebra, the biproduct of the simple modules,
one from each isomorphism class, is an additive generator of `mod A`. -/
example {ι : Type} [Finite ι] (S : ι → FGModuleCat.{u} A)
    (hS : ∀ X : FGModuleCat.{u} A, IsSimpleModule A X → ∃ i, Nonempty (X ≅ S i)) :
    IsAdditiveGenerator (⨁ S) :=
  isAdditiveGenerator_biproduct S fun X hX ↦ hS X <|
    ((indecomposable_iff_isIndecomposableModule X.obj).1
      ((FGModuleCat.indecomposable_obj_iff X).2 hX)).isSimpleModule

end Semisimple

section Kronecker

variable (k : Type u) [Field k]

/-- The Kronecker algebra over a field has infinitely many indecomposable modules up to
isomorphism, and its module category `mod` has no additive generator. -/
example : ¬ IsRepresentationFinite.{u} (pathAlgebra k (Quiver.Kronecker (Fin 2))) ∧
    ¬ ∃ G : FGModuleCat.{u} (pathAlgebra k (Quiver.Kronecker (Fin 2))), IsAdditiveGenerator G := by
  have := IsArtinianRing.of_finite k (pathAlgebra k (Quiver.Kronecker (Fin 2)))
  exact ⟨not_isRepresentationFinite_kronecker, fun h ↦ not_isRepresentationFinite_kronecker
    (isRepresentationFinite_iff_exists_isAdditiveGenerator.2 h)⟩

end Kronecker

section VectorSpaces

variable (k : Type u) [Field k]

/-- In the category of all vector spaces over a field, which is not Krull-Schmidt, every
indecomposable object is a direct summand of `k`, but `k` is not an additive generator: an
infinite-dimensional space is not a direct summand of `kⁿ`. -/
example : (∀ X : ModuleCat.{u} k, Indecomposable X → Nonempty (Retract X (ModuleCat.of k k))) ∧
    ¬ IsAdditiveGenerator (ModuleCat.of k k) := by
  refine ⟨fun X hX ↦ ?_, fun h ↦ ?_⟩
  · have := ((indecomposable_iff_isIndecomposableModule X).1 hX).isSimpleModule
    have h1 := isSimpleModule_iff_finrank_eq_one.1 this
    have := Module.finite_of_finrank_pos (h1 ▸ zero_lt_one : 0 < Module.finrank k X)
    exact ⟨.ofIso (LinearEquiv.ofFinrankEq X k (by simp [h1])).toModuleIso⟩
  · obtain ⟨n, ⟨r⟩⟩ := isAdditiveGenerator_iff.1 h (ModuleCat.of k (ULift.{u} ℕ →₀ k))
    let i := r.i ≫ (ModuleCat.biproductIsoPi _).hom
    have hl : i ≫ (ModuleCat.biproductIsoPi _).inv ≫ r.r = 𝟙 _ := by simp [i]
    have hi : Function.Injective i.hom := fun x y hxy ↦ by
      have h1 := congrArg (fun f ↦ f.hom x) hl
      have h2 := congrArg (fun f ↦ f.hom y) hl
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        hxy] at h1 h2
      exact h1.symm.trans h2
    have := Module.Finite.of_injective i.hom hi
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ULift.{u} ℕ))
    exact not_finite (ULift.{u} ℕ)

end VectorSpaces

end TauCeti
