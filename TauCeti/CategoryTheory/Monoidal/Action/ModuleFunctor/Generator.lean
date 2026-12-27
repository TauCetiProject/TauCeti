/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Evaluation of transformations at a generator

Finite copowers detect natural transformations out of a functor that preserves finite
coproducts and takes the chosen covers to epimorphisms. Evaluation then gives a bound on
the dimension of the space of ordinary natural transformations and detects equality of
equivariant transformations of module functors.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*,
  Definitions 1.8.5, 1.8.6 and 7.12.2.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {M N : Type*} [Category* M] [Category* N] [HasFiniteCoproducts M]
  {F G : M ⥤ N} [PreservesFiniteCoproducts F]

/-- Evaluation at `P` is injective when every source object has a finite copower cover
whose image under `F` is an epimorphism. The index type can be empty. -/
theorem app_injective_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p)) :
    Function.Injective (fun τ : F ⟶ G => τ.app P) := by
  intro α β h
  change α.app P = β.app P at h
  ext X
  obtain ⟨n, p, hp⟩ := covers X
  let _ := hp
  apply (cancel_epi (F.map p)).mp
  rw [α.naturality, β.naturality]
  congr 1
  apply (isColimitOfPreserves F (coproductIsCoproduct (fun _ : Fin n => P))).hom_ext
  intro j
  change F.map (Sigma.ι (fun _ : Fin n => P) j.as) ≫ α.app _ =
    F.map (Sigma.ι (fun _ : Fin n => P) j.as) ≫ β.app _
  rw [α.naturality, β.naturality, h]

/-- Epimorphic finite copower covers suffice when `F` preserves epimorphisms. -/
theorem app_injective_of_epi_finite_copower_cover [F.PreservesEpimorphisms] (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi p) :
    Function.Injective (fun τ : F ⟶ G => τ.app P) := by
  apply app_injective_of_finite_copower_cover P
  intro X
  obtain ⟨n, p, hp⟩ := covers X
  let _ := hp
  exact ⟨n, p, inferInstance⟩

variable {k : Type*} [DivisionRing k] [Preadditive N] [Linear k N]

/-- Finite-dimensionality of the Hom space at a generator implies finite-dimensionality
of the space of natural transformations detected by evaluation there. -/
theorem finiteDimensional_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p))
    [FiniteDimensional k (F.obj P ⟶ G.obj P)] :
    FiniteDimensional k (F ⟶ G) :=
  FiniteDimensional.of_injective (appLinearMap (R := k) P)
    (app_injective_of_finite_copower_cover P covers)

/-- The dimension of the space of natural transformations is at most the dimension of
the Hom space at a generator whose finite copower covers are sent to epimorphisms. -/
theorem finrank_le_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X), Epi (F.map p))
    [FiniteDimensional k (F.obj P ⟶ G.obj P)] :
    Module.finrank k (F ⟶ G) ≤ Module.finrank k (F.obj P ⟶ G.obj P) :=
  LinearMap.finrank_le_finrank_of_injective (f := appLinearMap (R := k) P)
    (app_injective_of_finite_copower_cover P covers)

end CategoryTheory.NatTrans

namespace TauCeti.ModuleFunctor

open MonoidalCategory

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [Preadditive M] [Linear R M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [Preadditive N] [Linear R N] [MonoidalLeftAction C N]
  [HasFiniteCoproducts M] {F G : ModuleFunctor R C M N} [PreservesFiniteCoproducts F.toFunctor]

/-- Equivariant transformations agree if their components agree at a generator whose
finite copower covers are sent to epimorphisms by the source functor. -/
theorem hom_ext_of_finite_copower_cover (P : M)
    (covers : ∀ X : M, ∃ (n : ℕ) (p : (∐ fun _ : Fin n => P) ⟶ X),
      Epi (F.toFunctor.map p))
    {α β : F ⟶ G} (h : α.val.app P = β.val.app P) : α = β :=
  hom_ext (NatTrans.app_injective_of_finite_copower_cover P covers h)

end TauCeti.ModuleFunctor
