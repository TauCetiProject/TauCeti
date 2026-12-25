/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence
import Mathlib.CategoryTheory.Adhesive.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MappingSpace
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Weak equivalences of simplicial sets are detected over simplices

A map `p : X ⟶ S` of simplicial sets is a weak equivalence, that is, its geometric realization is a
weak homotopy equivalence, as soon as its pullback `X ×_S Δ[n] ⟶ Δ[n]` along every simplex
`Δ[n] ⟶ S` of the base is one
(`SSet.modelCategoryQuillen.weakEquivalence_of_forall_pullback_stdSimplex`). No fibrancy condition
on `p` or `S` is needed. As `|Δ[n]|` is contractible, the hypothesis says that `X ×_S Δ[n]` has a
weakly contractible realization.

The proof builds `S` from its simplices. Pullback along `p` preserves the pushout squares which
attach a simplex along its boundary, because simplicial sets form an adhesive category. So by the
gluing lemma `SSet.modelCategoryQuillen.weakEquivalence_of_isPushout_of_isPushout` the pullback of
`p` to every finite simplicial set over `S` is a weak equivalence. Finally `S` is the filtered union
of its finite subcomplexes `A`, and `X` that of the preimages of the `A`, and weak equivalences are
stable under filtered colimits (`SSet.modelCategoryQuillen.weakEquivalence_of_isColimit`).

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section IV.5, for similar inductions over the simplices of the base.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial

universe u

namespace SSet.modelCategoryQuillen

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The base changes of `p` along `s : K ⟶ S` and along `u ≫ s : K' ⟶ S` form a pullback square over
`u : K' ⟶ K`. -/
private lemma isPullback_lift_snd {K' K : SSet.{u}} (u : K' ⟶ K) (s : K ⟶ S) {s' : K' ⟶ S}
    (h : u ≫ s = s') :
    IsPullback (pullback.lift (pullback.fst p s') (pullback.snd p s' ≫ u)
        (by rw [pullback.condition, Category.assoc, h]))
      (pullback.snd p s') (pullback.snd p s) u :=
  .of_right (by simpa [h] using IsPullback.of_hasPullback p s') (by simp) (.of_hasPullback p s)

/-- If the base changes of `p` along all simplices are weak equivalences, then so is its base change
along any map from a finite simplicial set. -/
private lemma weakEquivalence_snd_of_finite
    (hp : ∀ {n : ℕ} (σ : Δ[n] ⟶ S), WeakEquivalence (pullback.snd p σ)) (K : SSet.{u}) [K.Finite]
    (s : K ⟶ S) : WeakEquivalence (pullback.snd p s) := by
  induction K using induction_of_finite with
  | of_not_nonempty K hK =>
    have := isIso_of_isInitial
      (isInitialOfNotNonempty fun h ↦ hK (nonempty_of_hom (pullback.snd p s)))
      (isInitialOfNotNonempty hK) (pullback.snd p s)
    infer_instance
  | @of_isPushout n A K t i b sq hB hA =>
    have hs : ∂Δ[n].ι ≫ b ≫ s = t ≫ i ≫ s := by rw [← Category.assoc, ← sq.w, Category.assoc]
    have pt := isPullback_lift_snd (p := p) t (i ≫ s) rfl
    have pι := isPullback_lift_snd (p := p) ∂Δ[n].ι (b ≫ s) hs
    have pi := isPullback_lift_snd (p := p) i s rfl
    have pb := isPullback_lift_snd (p := p) b s rfl
    -- The base change of the pushout square along `p` is a pushout square.
    have sq' := (Adhesive.van_kampen' sq _ _ _ _ _ _ _ _ pt pι ⟨pi.w⟩ ⟨pb.w⟩
      ⟨by ext1 <;> simp [sq.w]⟩).2 ⟨pi, pb⟩
    have : Mono (pullback.lift (pullback.fst p (t ≫ i ≫ s)) (pullback.snd p (t ≫ i ≫ s) ≫ ∂Δ[n].ι)
        (by rw [pullback.condition, Category.assoc, hs])) :=
      (MorphismProperty.monomorphisms SSet.{u}).of_isPullback pι.flip
        (.infer_property _)
    have := hB (t ≫ i ≫ s)
    have := hA (i ≫ s)
    have := hp (b ≫ s)
    exact weakEquivalence_of_isPushout_of_isPushout sq'.flip sq.flip pι.w pb.w pi.w

/-- **Weak equivalences are detected over the simplices of the base.** A map `p : X ⟶ S` of
simplicial sets is a weak equivalence if its base change `X ×_S Δ[n] ⟶ Δ[n]` along every simplex
`σ : Δ[n] ⟶ S` is a weak equivalence. -/
theorem weakEquivalence_of_forall_pullback_stdSimplex (p : X ⟶ S)
    (hp : ∀ {n : ℕ} (σ : Δ[n] ⟶ S), WeakEquivalence (pullback.snd p σ)) : WeakEquivalence p := by
  -- `S` is the union of the directed family `A` of its finite subcomplexes, and `X` is the union of
  -- their preimages.
  let J := {A : S.Subcomplex // SSet.Finite A}
  let A : J →o S.Subcomplex := OrderHom.Subtype.val _
  let B : J →o X.Subcomplex := ⟨fun j ↦ Subfunctor.preimage (A j) p, fun i j h n x hx ↦ h n hx⟩
  have : IsDirectedOrder J := ⟨fun i j ↦ ⟨⟨i.val ⊔ j.val, by
    have := i.property
    have := j.property
    rw [sup_eq_iSup, finite_iSup_iff]
    rintro (_ | _) <;> assumption⟩, le_sup_left (a := i.val), le_sup_right (a := i.val)⟩⟩
  have : Nonempty J := ⟨⟨⊥, finite_of_hasDimensionLT _ 0 fun i hi ↦ absurd hi i.not_lt_zero⟩⟩
  have hA (n : SimplexCategoryᵒᵖ) (x : S.obj n) : ∃ j, x ∈ (A j).obj n :=
    ⟨⟨Subcomplex.ofSimplex x, inferInstance⟩, Subcomplex.mem_ofSimplex_obj x⟩
  have hA' : ⨆ j, A j = ⊤ := by
    ext n x
    simpa using hA n x
  have hB' : ⨆ j, B j = ⊤ := by
    ext n x
    obtain ⟨j, hj⟩ := hA n (p.app n x)
    simpa [Subfunctor.iSup_obj] using ⟨j, hj⟩
  let α : B.monotone.functor ⋙ Subcomplex.toSSetFunctor ⟶
      A.monotone.functor ⋙ Subcomplex.toSSetFunctor :=
    { app j := Subfunctor.fromPreimage (A j) p }
  have (j : J) : WeakEquivalence (α.app j) := by
    have : SSet.Finite (A j) := j.property
    have := weakEquivalence_snd_of_finite hp (A j) (A j).ι
    have : WeakEquivalence (Subfunctor.fromPreimage (A j) p) := by
      rw [← (Subfunctor.isPullback_fromPreimage (A j) p).isoPullback_hom_snd]
      infer_instance
    exact this
  exact weakEquivalence_of_isColimit (Subcomplex.isColimitιCocone hB')
    (Subcomplex.isColimitιCocone hA') α fun j ↦ (Subfunctor.fromPreimage_ι (A j) p).symm

end SSet.modelCategoryQuillen
