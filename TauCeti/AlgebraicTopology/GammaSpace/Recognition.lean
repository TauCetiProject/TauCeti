/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.GammaSet

/-!
# Recognition of discrete Γ-objects

The nullary and binary folds determine how a tuple of coordinates transforms under any
based map. Given Segal bijections, an identification of the singleton value with a
commutative monoid taking the binary fold to addition suffices: the nullary fold
automatically goes to zero. This yields an isomorphism of diagrams, applicable in
particular to the diagram of components of a special Γ-space.

## References

* G. Segal, *Categories and cohomology theories*, §1.
-/

@[expose] public section

universe u

open CategoryTheory

namespace TauCeti.GammaSet

open FinPointed

variable {b c : FinPointed.{0}}

/-- Send a subset to the non-basepoint and collapse its complement. -/
private def select (s : Finset (Fin b.len)) : b ⟶ mk 1 :=
  ⟨Fin.cases 0 (fun j ↦ if j ∈ s then 1 else 0), rfl⟩

/-- Separate one distinguished point from the subset to be folded. -/
private def separate (i : Fin b.len) (s : Finset (Fin b.len)) : b ⟶ mk 2 :=
  ⟨Fin.cases 0 (fun j ↦ if j = i then 1 else if j ∈ s then 2 else 0), rfl⟩

private lemma separate_fold (i : Fin b.len) (s : Finset (Fin b.len)) :
    separate i s ≫ fold (mk 2) = select (insert i s) := by
  ext j
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · rw [Hom.map_zero, Hom.map_zero]
  · simp only [comp_toFun, fold_toFun, select, separate, Fin.cases_succ, Finset.mem_insert]
    split <;> split <;> simp_all

private lemma separate_fst (i : Fin b.len) (s : Finset (Fin b.len)) :
    separate i s ≫ ρ 0 = ρ i := by
  ext j
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · rw [Hom.map_zero, Hom.map_zero]
  · simp only [comp_toFun, ρ_toFun, separate, Fin.cases_succ, Fin.succ_inj]
    split
    · simp
    · split <;> decide

private lemma separate_snd (i : Fin b.len) (s : Finset (Fin b.len)) (hi : i ∉ s) :
    separate i s ≫ ρ 1 = select s := by
  ext j
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · rw [Hom.map_zero, Hom.map_zero]
  · simp only [comp_toFun, ρ_toFun, select, separate, Fin.cases_succ]
    split
    · subst j
      rw [ite_eq_right hi]
      decide
    · split <;> decide

private lemma select_fiber (f : b ⟶ c) (i : Fin c.len) :
    select (f.fiber i).toFinset = f ≫ ρ i := by
  ext j
  rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
  · rw [Hom.map_zero, Hom.map_zero]
  · simp [comp_toFun, ρ_toFun, select]

variable (X : FinPointed.{0} ⥤ Type u) {A : Type u}

section Fold

variable [Add A] [Zero A] (e : X.obj (mk 1) → A)
  (hz : ∀ x : X.obj (mk 0), e (X.map (fold (mk 0)) x) = 0)
  (ha : ∀ x : X.obj (mk 2), e (X.map (fold (mk 2)) x) =
    e (X.map (ρ (n := mk 2) 0) x) + e (X.map (ρ (n := mk 2) 1) x))

include hz ha in
private lemma map_select (s : List (Fin b.len)) (hs : s.Nodup) (x : X.obj b) :
    e (X.map (select s.toFinset) x) = (s.map (fun i ↦ e (X.map (ρ i) x))).sum := by
  induction s with
  | nil =>
    let z : b ⟶ mk 0 := ⟨fun _ ↦ 0, rfl⟩
    have h : select (b := b) ∅ = z ≫ fold (mk 0) := by
      ext j
      rcases j.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
      · rw [Hom.map_zero, Hom.map_zero]
      · simp [comp_toFun, select, z, fold_toFun]
    rw [List.toFinset_nil, h, Functor.map_comp_apply, hz, List.map_nil, List.sum_nil]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp hs
    have h : i ∉ s.toFinset := by simpa using hi
    rw [List.toFinset_cons, ← separate_fold, Functor.map_comp_apply, ha,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, separate_fst, separate_snd i _ h,
      ih hs, List.map_cons, List.sum_cons]

include hz ha in
/-- Nullary and binary folds determine the effect of every map on every coordinate. -/
lemma fold_fiber (f : b ⟶ c) (x : X.obj b) (i : Fin c.len) :
    e (X.map (ρ i) (X.map f x)) = ((f.fiber i).map (fun j ↦ e (X.map (ρ j) x))).sum := by
  rw [← Functor.map_comp_apply, ← select_fiber, map_select X e hz ha _ (f.nodup_fiber i)]

end Fold

private lemma hom_ext_one {f g : mk 1 ⟶ b}
    (h : f.toFun 1 = g.toFun 1) : f = g := by
  ext i
  rcases i.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
  · rw [Hom.map_zero, Hom.map_zero]
  · rw [Fin.eq_zero i, Fin.succ_zero_eq_one, h]

private lemma map_fold_zero [AddZeroClass A] (e : X.obj (mk 1) → A)
    (ha : ∀ x : X.obj (mk 2), e (X.map (fold (mk 2)) x) =
      e (X.map (ρ (n := mk 2) 0) x) + e (X.map (ρ (n := mk 2) 1) x))
    (y : X.obj (mk 1)) (hy : e y = 0) (hs : Subsingleton (X.obj (mk 0))) (x : X.obj (mk 0)) :
    e (X.map (fold (mk 0)) x) = 0 := by
  let j : (mk 1 : FinPointed.{0}) ⟶ mk 2 := ⟨Fin.cases 0 (fun _ ↦ 1), rfl⟩
  let z : (mk 1 : FinPointed.{0}) ⟶ mk 0 := ⟨fun _ ↦ 0, rfl⟩
  have hj : j ≫ fold (mk 2) = 𝟙 _ := by
    apply hom_ext_one
    rw [comp_toFun, fold_toFun, id_toFun]
    change (if (1 : Fin 3) = 0 then (0 : Fin 2) else 1) = 1
    decide
  have h₀ : j ≫ ρ 0 = 𝟙 _ := by
    apply hom_ext_one
    simp only [comp_toFun, ρ_toFun, id_toFun, j]
    decide
  have h₁ : j ≫ ρ 1 = z ≫ fold (mk 0) := by
    apply hom_ext_one
    simp only [comp_toFun, ρ_toFun, fold_toFun, j, z]
    decide
  have hx : X.map z y = x := hs.elim _ _
  have h := ha (X.map j y)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hj, h₀, h₁,
    Functor.map_comp_apply, hx, X.map_id, types_id_apply, hy, zero_add] at h
  exact h.symm

variable [AddCommMonoid A] (e : X.obj (mk 1) ≃ A)
  (ha : ∀ x : X.obj (mk 2), e (X.map (fold (mk 2)) x) =
    e (X.map (ρ (n := mk 2) 0) x) + e (X.map (ρ (n := mk 2) 1) x))
  (hs : ∀ b : FinPointed.{0}, Function.Bijective
    (fun x : X.obj b ↦ fun i : Fin b.len ↦ X.map (ρ i) x))

/-- The projections identify a discrete diagram satisfying Segal bijectivity and the
binary fold law with the diagram of its commutative monoid. -/
noncomputable def segalIso : X ≅ diagram A :=
  NatIso.ofComponents (fun b ↦ ((Equiv.ofBijective _ (hs b)).trans
    (Equiv.arrowCongr (Equiv.refl _) e)).toIso) fun f ↦ by
      ext x
      funext i
      have h : Subsingleton (X.obj (mk 0)) :=
        ⟨fun _ _ ↦ (hs (mk 0)).injective (funext fun j ↦ Fin.elim0 j)⟩
      exact fold_fiber X e (map_fold_zero X e ha (e.symm 0) (e.apply_symm_apply 0) h) ha f x i

@[simp]
lemma segalIso_hom_app (b : FinPointed.{0}) (x : X.obj b) (i : Fin b.len) :
    (segalIso X e ha hs).hom.app b x i = e (X.map (ρ i) x) := rfl

end TauCeti.GammaSet
