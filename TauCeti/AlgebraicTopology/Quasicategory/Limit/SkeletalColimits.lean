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

variable [Quasicategory X]

private lemma exists_isColimit_sigmaStdSimplex (I : Type u)
    (h : ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X), ∃ c, coslice.IsColimit q c) (n : ℕ)
    (p : (∐ fun _ : I ↦ (Δ[n] : SSet.{u})) ⟶ X) :
    ∃ c, coslice.IsColimit p c := by
  cases n with
  | zero => exact h p
  | succ n =>
    let e := Sigma.mapIso fun _ : I ↦ join.stdSimplexIso.{u} n 0
    let q := e.hom ≫ p
    let v (_ : I) := join.inr (Δ[n] : SSet.{u}) Δ[0]
    have hm := coslice.rlp_map_sigmaMap v q fun i ↦ coslice.rlp_map_inr_stdSimplex_zero
      (Sigma.ι (fun _ : I ↦ (Δ[n] : SSet.{u}).join Δ[0]) i ≫ q)
    obtain ⟨c, hc⟩ := h (Limits.Sigma.map v ≫ q)
    obtain ⟨d, hd⟩ := exists_app_eq_of_rlp hm c
    have hd' := (isInitialVertex_app_iff_of_rlp_monomorphisms hm d).1
      (by rw [hd]; exact (coslice.isColimit_iff c).1 hc)
    exact (coslice.exists_isColimit_iff_of_isIso (p := p) (q := q) e.hom (𝟙 X)
      (by rw [Category.comp_id])).1 ⟨d, (coslice.isColimit_iff d).2 hd'⟩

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
    have : Small.{w} (Cell i n) := small_of_injective
      (f := fun c : Cell i n ↦ (⟨n, c.simplex⟩ : Σ m : ℕ, K _⦋m⦌))
      (fun _ _ h ↦ Cell.ext (sigma_mk_injective (β := fun m : ℕ ↦ K _⦋m⦌) h))
    have hL : ∃ c, coslice.IsColimit (r i n ≫ q) c := by
      have he : r i n ≫ q = (skeletonOfMono i n).ι ≫ p := by
        simp only [q, r, Subcomplex.homOfLE_ι_assoc]
      rw [he]
      exact ih K p
    have hB : ∃ c, coslice.IsColimit (l i n ≫ b i n ≫ q) c := by
      have (m : ℕ) : Small.{w} ((sigmaBoundary i n) _⦋m⦌) := by
        let F (_ : Cell i n) : SSet.{u} := ∂Δ[n]
        have (c : Cell i n) : Small.{w} ((F c) _⦋m⦌) :=
          small_of_injective (stdSimplex.objEquiv.injective.comp Subtype.val_injective)
        exact small_map (sigmaObjIso F _ ≪≫ Types.coproductIso _).toEquiv
      have : Small.{w} (Σ m : ℕ, (sigmaBoundary i n) _⦋m⦌) := inferInstance
      have : HasDimensionLT (sigmaBoundary i n) n :=
        hasDimensionLT_of_isColimit (coproductIsCoproduct _)
          (fun _ ↦ inferInstanceAs (HasDimensionLT (∂Δ[n] : SSet) n))
      have htop : skeletonOfMono ((⊥ : (sigmaBoundary i n).Subcomplex).ι) n = ⊤ :=
        (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2 fun _ hd x _ ↦ by
          rw [skeletonOfMono_bot_eq_skeleton]
          exact mem_skeleton _ x hd
      have h := ih (sigmaBoundary i n) (l i n ≫ b i n ≫ q)
      rw [htop] at h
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
  have hK : K.skeleton n = ⊤ := (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
    fun _ hi x _ ↦ K.mem_skeleton x hi
  have h := exists_isColimit_skeleton hpush hsum n p
  rw [hK] at h
  exact (coslice.exists_isColimit_iff_of_isIso (Subcomplex.topIso K).hom (𝟙 X)
    (by simp only [Subcomplex.topIso_hom, Category.comp_id])).1 h

end SSet
