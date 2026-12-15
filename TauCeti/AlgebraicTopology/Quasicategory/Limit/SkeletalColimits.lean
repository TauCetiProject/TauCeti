/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Colimits of bounded-dimensional simplicial diagrams

In a quasicategory with pushouts and coproducts indexed by `w`-small types, every diagram on a
finite-dimensional simplicial set whose simplices form a `w`-small type has a colimit. The
indexing universe `w` is independent of the target's universe.
The skeletal induction uses the pushout attaching all the cells of one dimension at once.
The comparison of colimits across that pushout and across coproducts of shapes follows
Lurie, *Higher Topos Theory*, Proposition 4.4.2.6.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X K : SSet.{u}}

variable
  (hpush : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ X), ∃ c, coslice.IsColimit q c)
  (hsum : ∀ (I : Type u) [Small.{w} I] (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X),
    ∃ c, coslice.IsColimit q c)

private lemma exists_isColimit_of_not_nonempty (p : K ⟶ X) (hK : ¬ K.Nonempty)
    (h₀ : ∀ (q : (∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})) ⟶ X),
      ∃ c, coslice.IsColimit q c) :
    ∃ c, coslice.IsColimit p c := by
  let A := ∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})
  let hA : IsInitial A := IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ PEmpty.elim i)
  let e : A ≅ K := hA.uniqueUpToIso (isInitialOfNotNonempty hK)
  exact (coslice.exists_isColimit_iff_of_isIso (p := p) e.hom (𝟙 X) (by rw [Category.comp_id])).1
    (h₀ (e.hom ≫ p))

namespace relativeCellComplexOfMono

variable {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ)

private lemma small_cell [Small.{w} (Σ m : ℕ, B _⦋m⦌)] : Small.{w} (Cell i n) :=
  small_of_injective (f := fun c : Cell i n ↦ (⟨n, c.simplex⟩ : Σ m : ℕ, B _⦋m⦌))
    (fun _ _ h ↦ Cell.ext (sigma_mk_injective (β := fun m : ℕ ↦ B _⦋m⦌) h))

private lemma small_sigmaBoundary [Small.{w} (Cell i n)] :
    Small.{w} (Σ m : ℕ, (sigmaBoundary i n) _⦋m⦌) := by
  have (m : ℕ) : Small.{w} ((sigmaBoundary i n) _⦋m⦌) := by
    let F (_ : Cell i n) : SSet.{u} := ∂Δ[n]
    have (c : Cell i n) : Small.{w} ((F c) _⦋m⦌) :=
      small_of_injective (stdSimplex.objEquiv.injective.comp Subtype.val_injective)
    exact small_map (sigmaObjIso F _ ≪≫ Types.coproductIso _).toEquiv
  infer_instance

private lemma hasDimensionLT_sigmaBoundary : HasDimensionLT (sigmaBoundary i n) n :=
  hasDimensionLT_of_isColimit (coproductIsCoproduct _)
    (fun _ ↦ inferInstanceAs (HasDimensionLT (∂Δ[n] : SSet) n))

end relativeCellComplexOfMono

variable [Quasicategory X]

private lemma exists_isColimit_sigmaStdSimplex (I : Type u)
    (h : ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X), ∃ c, coslice.IsColimit q c) (n : ℕ)
    (p : (∐ fun _ : I ↦ (Δ[n] : SSet.{u})) ⟶ X) :
    ∃ c, coslice.IsColimit p c := by
  cases n with
  | zero => exact h p
  | succ n =>
    let e := Sigma.mapIso fun _ : I ↦ join.stdSimplexIso.{u} n 0
    exact (coslice.exists_isColimit_iff_of_isIso (p := p) (q := e.hom ≫ p) e.hom (𝟙 X)
      (by rw [Category.comp_id])).1
      ((coslice.exists_isColimit_sigma_join_iff (K := fun _ : I ↦ Δ[n]) _).2 (h _))

open relativeCellComplexOfMono in
include hpush hsum in
/-- A restriction to any stage of the skeletal filtration of a `w`-small simplicial set has a
colimit if the target quasicategory has pushouts and `w`-small coproducts. -/
theorem exists_isColimit_skeleton [Small.{w} (Σ m : ℕ, K _⦋m⦌)] (n : ℕ) (p : K ⟶ X) :
    ∃ c, coslice.IsColimit ((K.skeleton n).ι ≫ p) c := by
  suffices h : ∀ (n : ℕ) (K : SSet.{u}) [Small.{w} (Σ m : ℕ, K _⦋m⦌)] (p : K ⟶ X),
      ∃ c, coslice.IsColimit ((skeletonOfMono ((⊥ : K.Subcomplex).ι) n).ι ≫ p) c by
    rw [← skeletonOfMono_bot_eq_skeleton]
    exact h n K p
  intro n
  induction n with
  | zero =>
    intro K _ p
    rw [skeletonOfMono_bot_eq_skeleton, skeleton_zero]
    exact exists_isColimit_of_not_nonempty _ Subcomplex.not_nonempty_bot (hsum PEmpty)
  | succ n ih =>
    intro K _ p
    let i := (⊥ : K.Subcomplex).ι
    let q := (skeletonOfMono i (n + 1)).ι ≫ p
    have := small_cell.{w} i n
    have hL : ∃ c, coslice.IsColimit (r i n ≫ q) c := by
      have he : r i n ≫ q = (skeletonOfMono i n).ι ≫ p := by
        simp only [q, r, Subcomplex.homOfLE_ι_assoc]
      rw [he]
      exact ih K p
    have hB : ∃ c, coslice.IsColimit (l i n ≫ b i n ≫ q) c := by
      have := small_sigmaBoundary.{w} i n
      have := hasDimensionLT_sigmaBoundary i n
      have h := ih (sigmaBoundary i n) (l i n ≫ b i n ≫ q)
      rw [skeletonOfMono_bot_eq_skeleton, skeleton_eq_top_of_hasDimensionLT] at h
      exact (coslice.exists_isColimit_iff_of_isIso (Subcomplex.topIso _).hom (𝟙 X)
        (by simp only [Subcomplex.topIso_hom, Category.comp_id])).1 h
    have hR : ∃ c, coslice.IsColimit (b i n ≫ q) c := by
      exact exists_isColimit_sigmaStdSimplex (Cell i n) (hsum _) n (b i n ≫ q)
    obtain ⟨cL, hcL⟩ := hL
    obtain ⟨cR, hcR⟩ := hR
    obtain ⟨cB, hcB⟩ := hB
    obtain ⟨F, hL, hR, hB⟩ := coslice.ComparisonSpan.exists_of_isColimit (isPushout i n) q cL cR hcB
    have : Mono (l i n) := inferInstanceAs (Mono (Limits.Sigma.map
      (fun (_ : Cell i n) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)))
    exact (F.exists_isColimit_iff (hL.symm ▸ hcL) (hR.symm ▸ hcR) (hB.symm ▸ hcB)).2
      (hpush F.pointSpan)

include hpush hsum in
/-- Pushouts and `w`-small coproducts suffice to construct the colimit of every
bounded-dimensional diagram on a `w`-small simplicial set. The case `n = 0` includes the
empty diagram. -/
theorem exists_isColimit_of_hasDimensionLT [Small.{w} (Σ m : ℕ, K _⦋m⦌)] (n : ℕ)
    [K.HasDimensionLT n] (p : K ⟶ X) :
    ∃ c, coslice.IsColimit p c := by
  have h := exists_isColimit_skeleton hpush hsum n p
  rw [skeleton_eq_top_of_hasDimensionLT] at h
  exact (coslice.exists_isColimit_iff_of_isIso (Subcomplex.topIso K).hom (𝟙 X)
    (by simp only [Subcomplex.topIso_hom, Category.comp_id])).1 h

end SSet
