/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.RealKTheory.Virtual.Sum
public import TauCeti.CategoryTheory.Category.Pointed.Fin

/-!
# Orthogonal families indexed by finite pointed sets

A based function sends a family to orthogonal sums along its non-basepoint fibers.
On the three operators of each morphism it acts by the very same sums. This gives
strict functoriality even though the usual binary direct sum of vector spaces
is associative only up to isometry.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace TauCeti.RealKTheory.Virtual

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open TauCeti FinPointed

namespace Fam

variable {b c d : FinPointed.{0}}

/-- Form the family of sums over the fibers of a based function. -/
def pushObj (f : b ⟶ c) (X : Fam E b.len) : Fam E c.len where
  x j := X.sum (f.fiber j).toFinset
  ortho i j hij := by
    have h : Disjoint (f.fiber i).toFinset (f.fiber j).toFinset :=
      Finset.disjoint_left.mpr fun _ hi hj ↦
        f.disjoint_fiber hij (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
    have ho (k) (hk : k ∈ (f.fiber i).toFinset) (l) (hl : l ∈ (f.fiber j).toFinset) :=
      X.ortho k l (fun e ↦ Finset.disjoint_left.mp h hk (e.symm ▸ hl))
    exact ⟨mul_sum_eq_zero (fun k hk l hl ↦ (ho k hk l hl).1),
      mul_sum_eq_zero (fun k hk l hl ↦ (ho k hk l hl).2)⟩

/-- Fiberwise orthogonal sum on the stabilization categories. -/
def push (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : b ⟶ c) : Fam E b.len ⥤ Fam E c.len where
  obj := pushObj f
  map g j := sumMap (f.fiber j).toFinset g
  map_id X := funext fun _ ↦ sumMap_id _ X
  map_comp g h := funext fun _ ↦ sumMap_comp _ g h

theorem push_continuous (f : b ⟶ c) (X Y : Fam E b.len) :
    Continuous fun g : X ⟶ Y ↦ (push E f).map g :=
  continuous_pi fun _ ↦ continuous_sumMap _ X Y

theorem ext {n : ℕ} {X Y : Fam E n} (hp : ∀ i, (X.x i).p = (Y.x i).p)
    (hq : ∀ i, (X.x i).q = (Y.x i).q) : X = Y := by
  cases X
  cases Y
  exact congrArg_fam (funext fun i ↦ Pair.ext (hp i) (hq i))
  where
    congrArg_fam {x y : Fin n → Pair E} {hx hy} (h : x = y) :
        Fam.mk x hx = Fam.mk y hy := by cases h; rfl

theorem hom_hext {n : ℕ} {X Y X' Y' : Fam E n} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hu : ∀ i, Emb.u (f i) = Emb.u (g i))
    (hv : ∀ i, Emb.v (f i) = Emb.v (g i)) (hw : ∀ i, Emb.w (f i) = Emb.w (g i)) :
    HEq f g := by
  subst X' Y'
  exact heq_of_eq (funext fun i ↦ Emb.ext (hu i) (hv i) (hw i))

private theorem sum_id {A : Type} [AddCommMonoid A] (x : Fin b.len → A) (j : Fin b.len) :
    ∑ i ∈ (Hom.fiber (𝟙 b) j).toFinset, x i = x j := by simp

private theorem sum_comp {A : Type} [AddCommMonoid A] (f : b ⟶ c) (g : c ⟶ d)
    (x : Fin b.len → A) (j : Fin d.len) :
    ∑ i ∈ ((f ≫ g).fiber j).toFinset, x i =
      ∑ k ∈ (g.fiber j).toFinset, ∑ i ∈ (f.fiber k).toFinset, x i := by
  simp only [List.sum_toFinset _ (Hom.nodup_fiber _ _)]
  rw [((perm_fiber_comp f g j).map x).sum_eq, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map]
  rfl

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

@[simp] theorem push_id (b : FinPointed.{0}) : push E (𝟙 b) = 𝟭 (Fam E b.len) := by
  have h (X : Fam E b.len) : (push E (𝟙 b)).obj X = X :=
    ext (sum_id (b := b) fun i ↦ (X.x i).p) (sum_id (b := b) fun i ↦ (X.x i).q)
  refine CategoryTheory.Functor.hext h fun X Y f ↦ hom_hext (h X) (h Y) ?_ ?_ ?_
  · exact sum_id (b := b) fun i ↦ Emb.u (f i)
  · exact sum_id (b := b) fun i ↦ Emb.v (f i)
  · exact sum_id (b := b) fun i ↦ Emb.w (f i)

theorem push_comp (f : b ⟶ c) (g : c ⟶ d) :
    push E (f ≫ g) = push E f ⋙ push E g := by
  have h (X : Fam E b.len) : (push E (f ≫ g)).obj X = (push E g).obj ((push E f).obj X) :=
    ext (sum_comp f g fun i ↦ (X.x i).p) (sum_comp f g fun i ↦ (X.x i).q)
  refine CategoryTheory.Functor.hext h fun X Y k ↦ hom_hext (h X) (h Y) ?_ ?_ ?_
  · exact sum_comp f g fun i ↦ Emb.u (k i)
  · exact sum_comp f g fun i ↦ Emb.v (k i)
  · exact sum_comp f g fun i ↦ Emb.w (k i)

/-- The inert projection followed by evaluation simply reads the indicated label. -/
theorem push_ρ (i : Fin b.len) :
    push E (ρ i) ⋙ evalOne E =
      forgetFam E b.len ⋙ CategoryTheory.Pi.eval (fun _ : Fin b.len ↦ Pair E) i := by
  have hs {A : Type} [AddCommMonoid A] (x : Fin b.len → A) :
      ∑ j ∈ ((ρ (n := b) i).fiber 0).toFinset, x j = x i := by simp
  have h (X : Fam E b.len) : (evalOne E).obj ((push E (ρ i)).obj X) = X.x i :=
    Pair.ext (hs fun j ↦ (X.x j).p) (hs fun j ↦ (X.x j).q)
  have he {A B A' B' : Pair E} (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'}
      (hu : Emb.u f = Emb.u g) (hv : Emb.v f = Emb.v g) (hw : Emb.w f = Emb.w g) :
      HEq f g := by
    subst A' B'
    exact heq_of_eq (Emb.ext hu hv hw)
  refine CategoryTheory.Functor.hext h fun X Y g ↦ he (h X) (h Y) ?_ ?_ ?_
  · exact hs fun j ↦ Emb.u (g j)
  · exact hs fun j ↦ Emb.v (g j)
  · exact hs fun j ↦ Emb.w (g j)

end Fam

end TauCeti.RealKTheory.Virtual
end
end
