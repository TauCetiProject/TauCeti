/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.SymmetricSpectrum
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Monoid

/-!
# The Day square of a strong monoidal symmetric sequence

Multiplication identifies each shuffle summand with the output level. For the sphere at
level two, the empty set and the full set give one summand each, and the two singletons
give the two summands of bidegree `(1,1)`.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Sections 2.1–2.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory Limits
open scoped DayFunctor

namespace TauCeti.SymmetricSequence

open FiniteBijection

variable (X : SymmetricSequence.{u})

/-- Multiplication on the shuffle summand of the Day square is the monoidal comparison
followed by the action of the shuffle. -/
lemma shuffleCofan_inj_comp_mul [X.functor.LaxMonoidal] (m : ℕ) (S : Finset (Fin m)) :
    (DayFunctor.shuffleCofan X X (mk m)).inj S ≫
      (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m) =
        Functor.LaxMonoidal.μ X.functor (mk S.card) (mk Sᶜ.card) ≫
          X.functor.map (shuffle S) := by
  refine (congrArg (· ≫ (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))
    (DayFunctor.shuffleCofan_inj X X (mk m) S)).trans ?_
  rw [Category.assoc, NatTrans.naturality]
  exact DayFunctor.η_app_comp_mul_natTrans_app_assoc X _ _ _

/-- A shuffle summand maps isomorphically to the output level if the corresponding
monoidal comparison is invertible. -/
lemma isIso_shuffleCofan_inj_comp_mul [X.functor.LaxMonoidal] (m : ℕ) (S : Finset (Fin m))
    [IsIso (Functor.LaxMonoidal.μ X.functor (mk S.card) (mk Sᶜ.card))] :
    IsIso ((DayFunctor.shuffleCofan X X (mk m)).inj S ≫
      (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m)) := by
  rw [shuffleCofan_inj_comp_mul]
  infer_instance

variable [X.functor.Monoidal]

/-- Level `m` of the Day square is a wedge of copies of `Xₘ`, one for every subset
of the `m` coordinates, with each summand identified by multiplication. -/
noncomputable def daySquareLevelIso (m : ℕ) :
    (∐ fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) ≅ (X ⊗ X).functor.obj (mk m) :=
  Cofan.IsColimit.foldIso (DayFunctor.isColimitShuffleCofan X X (mk m))
    ((MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))
    (fun S ↦ isIso_shuffleCofan_inj_comp_mul X m S) (Equiv.refl _)

/-- In the wedge coordinates of `daySquareLevelIso`, the multiplication is the fold map. -/
@[reassoc (attr := simp)]
lemma ι_daySquareLevelIso_hom_mul (m : ℕ) (S : Finset (Fin m)) :
    Sigma.ι (fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) S ≫
        (daySquareLevelIso X m).hom ≫ (MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m) =
      𝟙 _ :=
  Cofan.IsColimit.ι_foldIso_hom_comp (DayFunctor.isColimitShuffleCofan X X (mk m))
    ((MonObj.mul : X ⊗ X ⟶ X).natTrans.app (mk m))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X m s) (Equiv.refl _) S

/-- A permutation transports the summand of `S` to that of its image and acts on the
corresponding copy by the original action of the symmetric sequence. -/
@[reassoc]
lemma ι_daySquareLevelIso_hom_map {m l : ℕ} (S : Finset (Fin m)) (τ : mk m ⟶ mk l) :
    Sigma.ι (fun _ : Finset (Fin m) ↦ X.functor.obj (mk m)) S ≫
        (daySquareLevelIso X m).hom ≫ (X ⊗ X).functor.map τ =
      X.functor.map τ ≫
        Sigma.ι (fun _ : Finset (Fin l) ↦ X.functor.obj (mk l)) (S.map τ.toEquiv.toEmbedding) ≫
          (daySquareLevelIso X l).hom := by
  let μ := (MonObj.mul : X ⊗ X ⟶ X).natTrans
  have ht := DayFunctor.shuffleCofan_inj_comp_map X X S τ
  rw [← blockImage_shuffle_comp S τ]
  exact Cofan.IsColimit.ι_foldIso_hom_naturality
    (DayFunctor.isColimitShuffleCofan X X (mk m)) (μ.app (mk m))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X m s) (Equiv.refl _)
    (DayFunctor.isColimitShuffleCofan X X (mk l)) (μ.app (mk l))
    (fun s ↦ isIso_shuffleCofan_inj_comp_mul X l s) (Equiv.refl _)
    (μ.naturality τ) ht

/-- The Day square of the sphere in degree `m` is a wedge of `2^m` copies of `Sᵐ`, in
particular four `2`-spheres in degree two. For the indexing by subsets and the permutation
action, use `daySquareLevelIso` and `ι_daySquareLevelIso_hom_map`. -/
noncomputable def sphereDaySquareLevelIso (m : ℕ) :
    (∐ fun _ : Fin (2 ^ m) ↦ PointedSSet.circle.smashPow (Fin m)) ≅
      (sphere ⊗ sphere).functor.obj (mk m) :=
  Sigma.reindex
    (Fintype.equivFinOfCardEq (α := Finset (Fin m)) (n := 2 ^ m) (by simp)).symm
    (fun _ : Finset (Fin m) ↦ PointedSSet.circle.smashPow (Fin m)) ≪≫
      daySquareLevelIso sphere m

/-- A numbered summand is the corresponding shuffle summand under the finite enumeration
of subsets. -/
@[reassoc]
lemma ι_sphereDaySquareLevelIso_hom (m : ℕ) (k : Fin (2 ^ m)) :
    Sigma.ι (fun _ : Fin (2 ^ m) ↦ PointedSSet.circle.smashPow (Fin m)) k ≫
        (sphereDaySquareLevelIso m).hom =
      Sigma.ι (fun _ : Finset (Fin m) ↦ PointedSSet.circle.smashPow (Fin m))
        ((Fintype.equivFinOfCardEq (α := Finset (Fin m)) (n := 2 ^ m) (by simp)).symm k) ≫
          (daySquareLevelIso sphere m).hom := by
  rw [sphereDaySquareLevelIso, Iso.trans_hom]
  exact Sigma.ι_reindex_hom_assoc
    (Fintype.equivFinOfCardEq (α := Finset (Fin m)) (n := 2 ^ m) (by simp)).symm
    (fun _ : Finset (Fin m) ↦ PointedSSet.circle.smashPow (Fin m)) k
    (daySquareLevelIso sphere m).hom

/-- Multiplication of the sphere sequence is the fold of its numbered summands. -/
@[reassoc (attr := simp)]
lemma ι_sphereDaySquareLevelIso_hom_mul (m : ℕ) (k : Fin (2 ^ m)) :
    Sigma.ι (fun _ : Fin (2 ^ m) ↦ PointedSSet.circle.smashPow (Fin m)) k ≫
        (sphereDaySquareLevelIso m).hom ≫ (MonObj.mul : sphere ⊗ sphere ⟶ sphere).natTrans.app
          (mk m) = 𝟙 _ := by
  rw [ι_sphereDaySquareLevelIso_hom_assoc]
  exact ι_daySquareLevelIso_hom_mul sphere m _

end TauCeti.SymmetricSequence
