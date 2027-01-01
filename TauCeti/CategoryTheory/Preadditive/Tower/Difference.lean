/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.CategoryTheory.Functor.ProZero
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# The product–difference map of a tower

Let `F : ℕᵒᵖ ⥤ C` be a tower `F₀ ← F₁ ← F₂ ← ⋯` in a preadditive category whose terms have a
product. The *product–difference map* is the endomorphism `1 - s` of `∏ₙ Fₙ`, where the `n`-th
component of `s` is the projection to `Fₙ₊₁` followed by the transition `Fₙ₊₁ ⟶ Fₙ`. Its kernel is
the limit of the tower. Its cokernel is what we call `lim¹` of the tower; this agrees with the first
right derived functor of `lim` in an abelian category with exact countable products, such as a
category of modules, but not in general (for instance for sheaves). Likewise, the derived limit of
a tower of complexes is the fibre of the same map only when the products used compute derived
products, as products in the derived category do. Under such hypotheses this presentation is what
the Milnor sequence, relating `lim` and `lim¹` of cohomology to the cohomology of a derived limit,
is built on.

For a pro-zero tower the product–difference map is an isomorphism: since every term `Fₙ` is killed
by some composite transition `Fₙ₊ₖ ⟶ Fₙ`, the formal inverse `∑ₖ sᵏ` has only finitely many nonzero
terms in each component. Hence the kernel and the cokernel of the product–difference map of a
pro-zero tower vanish, in every preadditive category with the relevant product; no exactness of
products is needed for this.

## Main declarations

* `CategoryTheory.Functor.towerDifference`: the product–difference map `1 - s` of a tower.
* `CategoryTheory.Functor.hasProduct_ofOpSequence_obj`: the product needed for the tower of a
  sequence of morphisms comes from the underlying family.
* `CategoryTheory.Functor.towerDifference_naturality`: it is natural in morphisms of towers.
* `CategoryTheory.Functor.exists_comp_towerDifference_eq`: if every morphism from `T` to a term
  lifts along the transitions from the index `k` on, the equation `x ≫ F.towerDifference = y` has a
  solution with prescribed component at `k`.
* `CategoryTheory.Functor.map_towerDifference_comp_piComparison`: an additive functor carries the
  product–difference map of a tower to the one of the image tower, through the comparison of the
  products.
* `CategoryTheory.Functor.isIso_towerDifference_of_map`: invertibility passes to any tower
  isomorphic to the image under an additive functor preserving the product.
* `CategoryTheory.Functor.coneOfTowerDifference`: a morphism into the product killed by the
  product–difference map is a cone over the tower.
* `CategoryTheory.Functor.isLimitConeOfTowerDifference`,
  `CategoryTheory.Functor.isLimitKernelForkOfIsLimit`: a kernel of the product–difference map is a
  limit of the tower, and a limit of the tower is a kernel of the product–difference map.
* `CategoryTheory.Limits.IsLimit.isIso_map_of_comp_eq_lift_π_app`: if `H` preserves the product
  and sends a cone `c` over the tower to a limit cone, then `H` inverts any factorization of
  `c.pt ⟶ ∏ₙ Fₙ` through a morphism `f` killed by the product–difference map with `H.map f`
  a monomorphism.
* `CategoryTheory.Functor.towerSum`: the finite sums `∑_{a ≤ k < b} πₖ ≫ (Fₖ ⟶ Fₙ)`, which the
  product–difference map telescopes (`CategoryTheory.Functor.towerDifference_comp_towerSum`).
* `CategoryTheory.Functor.IsProZero.isIso_towerDifference`: the product–difference map of a
  pro-zero tower is an isomorphism.

## References

* [Stacks: Derived Categories, Section 13.34, Tag 08TB](https://stacks.math.columbia.edu/tag/08TB)
* C. A. Weibel, *An introduction to homological algebra*, §3.5.
* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  Lemma 3.4 (pro-zero towers, in their almost form).
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The terms of the tower given by a sequence of morphisms `X (n + 1) ⟶ X n` have a product
when the family `X` has one. -/
instance hasProduct_ofOpSequence_obj {C : Type*} [Category* C] {X : ℕ → C}
    (f : ∀ n, X (n + 1) ⟶ X n) [h : HasProduct X] :
    HasProduct fun n : ℕ ↦ (ofOpSequence f).obj (op n) :=
  -- `(ofOpSequence f).obj (op n)` is `X n` by definition.
  h

section Difference

variable (F : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- The *product–difference map* `1 - s` of a tower `F₀ ← F₁ ← ⋯`: the endomorphism of `∏ₙ Fₙ` whose
`n`-th component is the projection to `Fₙ` minus the projection to `Fₙ₊₁` followed by the
transition `Fₙ₊₁ ⟶ Fₙ` (`towerDifference_π`). Its kernel is the limit of the tower
(`isLimitConeOfTowerDifference`). -/
def towerDifference : ∏ᶜ (fun n : ℕ ↦ F.obj (op n)) ⟶ ∏ᶜ (fun n : ℕ ↦ F.obj (op n)) :=
  Pi.lift fun n ↦ Pi.π _ n - Pi.π _ (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op

@[reassoc (attr := simp)]
lemma towerDifference_π (n : ℕ) :
    F.towerDifference ≫ Pi.π _ n =
      Pi.π _ n - Pi.π _ (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op := by
  simp [towerDifference]

/-- A morphism `ι` into `∏ₙ Fₙ` is killed by the product–difference map exactly when its components
are compatible with the transitions `Fₙ₊₁ ⟶ Fₙ`. -/
lemma comp_towerDifference_eq_zero_iff {X : C} (ι : X ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)) :
    ι ≫ F.towerDifference = 0 ↔
      ∀ n, ι ≫ Pi.π _ (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = ι ≫ Pi.π _ n := by
  refine ⟨fun h n ↦ ?_, fun h ↦ Pi.hom_ext _ _ fun n ↦ ?_⟩
  · have h' := h =≫ Pi.π _ n
    simp only [Category.assoc, towerDifference_π, Preadditive.comp_sub, zero_comp] at h'
    exact (sub_eq_zero.1 h').symm
  · simp [Preadditive.comp_sub, h n]

/-- Suppose that for all `r ≥ k` every morphism `T ⟶ Fᵣ` lifts along the transition `Fᵣ₊₁ ⟶ Fᵣ`.
Then for every `y : T ⟶ ∏ₙ Fₙ` and every `g : T ⟶ Fₖ` there is a morphism `x : T ⟶ ∏ₙ Fₙ` with
component `g` at `k` whose composite with the product–difference map is `y`. -/
theorem exists_comp_towerDifference_eq {T : C} (k : ℕ)
    (h : ∀ r, k ≤ r → Function.Surjective fun w : T ⟶ F.obj (op (r + 1)) ↦
      w ≫ F.map (homOfLE (Nat.le_add_right r 1)).op)
    (g : T ⟶ F.obj (op k)) (y : T ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)) :
    ∃ x : T ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n),
      x ≫ Pi.π _ k = g ∧ x ≫ F.towerDifference = y := by
  choose s hs using h
  dsimp only at hs
  -- Solve the equations for the components from `j` on, by descending induction on `j ≤ k`.
  suffices H : ∀ j ≤ k, ∃ x : ∀ n, T ⟶ F.obj (op n), x k = g ∧ ∀ n, j ≤ n →
      x n - x (n + 1) ≫ F.map (homOfLE (Nat.le_add_right n 1)).op = y ≫ Pi.π _ n by
    obtain ⟨x, hx, hxy⟩ := H 0 (Nat.zero_le _)
    exact ⟨Pi.lift x, by simp [hx], Pi.hom_ext _ _ fun n ↦ by
      simp [Preadditive.comp_sub, ← hxy n (Nat.zero_le _)]⟩
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    let z (n : ℕ) (hn : k ≤ n) : T ⟶ F.obj (op n) :=
      Nat.leRec (motive := fun n _ ↦ T ⟶ F.obj (op n)) g
        (fun r hr u ↦ s r hr (u - y ≫ Pi.π _ r)) hn
    have hz : z k le_rfl = g := Nat.leRec_self _ _
    have hz' (n : ℕ) (hn : k ≤ n) :
        z (n + 1) (hn.trans n.le_succ) = s n hn (z n hn - y ≫ Pi.π _ n) := Nat.leRec_succ _ _ hn
    refine ⟨fun n ↦ if hn : k ≤ n then z n hn else 0, by simp [hz], fun n hn ↦ ?_⟩
    simp only [dite_eq_left hn, dite_eq_left (hn.trans n.le_succ)]
    rw [hz' n hn, hs n hn, sub_sub_cancel]
  | of_succ j hj ih =>
    obtain ⟨x, hx, hxy⟩ := ih
    refine ⟨Function.update x j
      (y ≫ Pi.π _ j + x (j + 1) ≫ F.map (homOfLE (Nat.le_add_right j 1)).op),
      by rw [Function.update_of_ne (by lia), hx], fun n hn ↦ ?_⟩
    rcases hn.eq_or_lt with rfl | hn
    · rw [Function.update_self, Function.update_of_ne (by lia), add_sub_cancel_right]
    · rw [Function.update_of_ne (by lia), Function.update_of_ne (by lia), hxy n hn]

variable {F} in
/-- A morphism into `∏ₙ Fₙ` killed by the product–difference map is a cone over the tower, with the
components of the morphism as its projections. -/
@[simps pt]
abbrev coneOfTowerDifference {X : C} (ι : X ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n))
    (w : ι ≫ F.towerDifference = 0) : Cone F where
  pt := X
  π := NatTrans.ofOpSequence (fun n ↦ ι ≫ Pi.π _ n) fun n ↦ by
    simp [(F.comp_towerDifference_eq_zero_iff ι).1 w n]

@[simp]
lemma coneOfTowerDifference_π_app {X : C} (ι : X ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n))
    (w : ι ≫ F.towerDifference = 0) (n : ℕᵒᵖ) :
    (coneOfTowerDifference ι w).π.app n = ι ≫ Pi.π _ n.unop :=
  rfl

/-- The projections of a cone over a tower are killed by the product–difference map. -/
@[reassoc (attr := simp)]
lemma lift_π_app_towerDifference (c : Cone F) :
    Pi.lift (fun n : ℕ ↦ c.π.app (op n)) ≫ F.towerDifference = 0 :=
  (F.comp_towerDifference_eq_zero_iff _).2 fun n ↦ by simp

variable {F} in
/-- A kernel of the product–difference map is a limit of the tower: the limit of a tower is the
object of compatible families in the product of its terms. -/
def isLimitConeOfTowerDifference {c : KernelFork F.towerDifference} (hc : IsLimit c) :
    IsLimit (coneOfTowerDifference c.ι c.condition) where
  lift s := (KernelFork.IsLimit.lift' hc _ (F.lift_π_app_towerDifference s)).val
  fac s n := by
    rw [coneOfTowerDifference_π_app, ← Category.assoc,
      (KernelFork.IsLimit.lift' hc _ (F.lift_π_app_towerDifference s)).property, Pi.lift_comp_π]
  uniq s m hm := Fork.IsLimit.hom_ext hc <| by
    rw [(KernelFork.IsLimit.lift' hc _ (F.lift_π_app_towerDifference s)).property]
    exact Pi.hom_ext _ _ fun n ↦ by simpa using hm (op n)

variable {F} in
/-- A limit of a tower is a kernel of its product–difference map, through the morphism into the
product of the terms given by the limit projections. -/
def isLimitKernelForkOfIsLimit {c : Cone F} (hc : IsLimit c) :
    IsLimit (KernelFork.ofι _ (F.lift_π_app_towerDifference c)) :=
  KernelFork.IsLimit.ofι _ _ (fun k hk ↦ hc.lift (coneOfTowerDifference k hk))
    (fun k hk ↦ Pi.hom_ext _ _ fun n ↦ by
      rw [Category.assoc, Pi.lift_comp_π]
      exact hc.fac (coneOfTowerDifference k hk) (op n))
    (fun k hk m hm ↦ hc.hom_ext fun n ↦ by
      rw [hc.fac, coneOfTowerDifference_π_app, ← hm]
      simp)

end Difference

/-- The product–difference map is natural: a morphism of towers `α : F ⟶ G` induces a morphism
of the products of their terms that intertwines the two product–difference maps. -/
@[reassoc]
lemma towerDifference_naturality {F G : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun n : ℕ ↦ G.obj (op n)] (α : F ⟶ G) :
    F.towerDifference ≫ Limits.Pi.map (fun n ↦ α.app (op n)) =
      Limits.Pi.map (fun n ↦ α.app (op n)) ≫ G.towerDifference :=
  Pi.hom_ext _ _ fun n ↦ by simp [Preadditive.sub_comp, Preadditive.comp_sub]

attribute [local instance] Limits.hasProduct_comp

/-- An additive functor `H` carries the product–difference map of a tower `F` to the one of the
tower `F ⋙ H`, through the comparison morphism `H (∏ₙ Fₙ) ⟶ ∏ₙ H Fₙ`. -/
@[reassoc]
lemma map_towerDifference_comp_piComparison {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D)
    [H.Additive] (F : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun n : ℕ ↦ H.obj (F.obj (op n))] :
    H.map F.towerDifference ≫ piComparison H (fun n : ℕ ↦ F.obj (op n)) =
      piComparison H (fun n : ℕ ↦ F.obj (op n)) ≫ (F ⋙ H).towerDifference := by
  -- By definition `(F ⋙ H).obj (op n)` is `H.obj (F.obj (op n))`. Use a map `e` into the
  -- product of the composite family so that the projection lemmas match its target syntactically.
  suffices h : ∀ e : H.obj (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ (F ⋙ H).obj (op n),
      (∀ n, e ≫ Pi.π _ n = H.map (Pi.π _ n)) →
        H.map F.towerDifference ≫ e = e ≫ (F ⋙ H).towerDifference from
    h _ (piComparison_comp_π H _)
  refine fun e he ↦ Pi.hom_ext _ _ fun n ↦ ?_
  have hr : (e ≫ (F ⋙ H).towerDifference) ≫ Pi.π _ n =
      H.map (Pi.π _ n) - H.map (Pi.π _ (n + 1)) ≫
        (F ⋙ H).map (homOfLE (Nat.le_add_right n 1)).op := by
    rw [Category.assoc, towerDifference_π, Preadditive.comp_sub, he, ← Category.assoc, he]
  rw [hr, Category.assoc, he, ← H.map_comp, towerDifference_π]
  simp only [H.map_sub, H.map_comp, comp_map]

/-- An additive functor preserving the product of a tower carries invertibility of its
product–difference map to any tower isomorphic to the image tower. -/
theorem isIso_towerDifference_of_map {D : Type*} [Category* D] [Preadditive D]
    (H : C ⥤ D) [H.Additive] {F : ℕᵒᵖ ⥤ C} {G : ℕᵒᵖ ⥤ D}
    [HasProduct fun n : ℕ ↦ F.obj (op n)] [HasProduct fun n : ℕ ↦ G.obj (op n)]
    [PreservesLimit (Discrete.functor fun n : ℕ ↦ F.obj (op n)) H]
    (α : F ⋙ H ⟶ G) [IsIso α] (h : IsIso F.towerDifference) : IsIso G.towerDifference := by
  have : HasProduct fun n : ℕ ↦ H.obj (F.obj (op n)) :=
    HasLimit.mk ⟨_, isLimitOfHasProductOfPreservesLimit H fun n : ℕ ↦ F.obj (op n)⟩
  have : IsIso (F ⋙ H).towerDifference := by
    refine (isIso_comp_left_iff (piComparison H (fun n : ℕ ↦ F.obj (op n))) _).mp ?_
    rw [← map_towerDifference_comp_piComparison]
    infer_instance
  -- Pi.map_isIso assumes all products of this shape. Here only the two products exist.
  have : IsIso (Limits.Pi.map (fun n : ℕ ↦ α.app (op n))) := by
    unfold Limits.Pi.map
    apply isIso_limMap
  refine (isIso_comp_left_iff (Limits.Pi.map (fun n : ℕ ↦ α.app (op n))) _).mp ?_
  rw [← towerDifference_naturality]
  infer_instance

/-- Let `H` be a functor that preserves the product of the terms of a tower `F`, and let `c` be a
cone over `F` whose image under `H` is a limit. Let `φ` be a factorization, through a morphism `f`
killed by the product–difference map, of the morphism from the vertex of `c` to the product. If `H`
sends `f` to a monomorphism, then it sends `φ` to an isomorphism. -/
theorem _root_.CategoryTheory.Limits.IsLimit.isIso_map_of_comp_eq_lift_π_app {D : Type*}
    [Category* D] {H : C ⥤ D} {F : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [PreservesLimit (Discrete.functor fun n : ℕ ↦ F.obj (op n)) H] {c : Cone F}
    (hc : IsLimit (H.mapCone c)) {P : C} {φ : c.pt ⟶ P} {f : P ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n)}
    (hφ : φ ≫ f = Pi.lift fun n : ℕ ↦ c.π.app (op n)) (hf : f ≫ F.towerDifference = 0)
    [Mono (H.map f)] : IsIso (H.map φ) := by
  have hπ (n : ℕᵒᵖ) : φ ≫ f ≫ Pi.π _ n.unop = c.π.app n := by
    rw [← Category.assoc, hφ, Pi.lift_comp_π]
  -- `f` is a cone over the tower, so its image factors through the limit cone
  let s : H.obj P ⟶ H.obj c.pt := hc.lift (H.mapCone (coneOfTowerDifference f hf))
  have hs (n : ℕᵒᵖ) : s ≫ H.map (c.π.app n) = H.map (f ≫ Pi.π _ n.unop) :=
    hc.fac (H.mapCone (coneOfTowerDifference f hf)) n
  refine ⟨s, hc.hom_ext fun n ↦ ?_, (cancel_mono (H.map f)).1 ?_⟩
  · rw [Functor.mapCone_π_app, Category.assoc, hs, ← H.map_comp, hπ, Category.id_comp]
  · refine Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit H _) _ _ fun n ↦ ?_
    rw [fan_mk_proj]
    simp only [Category.assoc, ← H.map_comp, hπ (op n), hs (op n), Category.id_comp]

section Sum

variable (F : ℕᵒᵖ ⥤ C)

/-- The transition `Fₖ ⟶ Fₙ` of a tower when `n ≤ k` (`towerTransition_of_le`), and `0`
otherwise (`towerTransition_of_lt`). -/
def towerTransition (n k : ℕ) : F.obj (op k) ⟶ F.obj (op n) :=
  if h : n ≤ k then F.map (homOfLE h).op else 0

lemma towerTransition_of_le {n k : ℕ} (h : n ≤ k) :
    F.towerTransition n k = F.map (homOfLE h).op := by
  simp [towerTransition, h]

lemma towerTransition_of_lt {n k : ℕ} (h : k < n) : F.towerTransition n k = 0 := by
  simp [towerTransition, Nat.not_le.2 h]

/-- Composites of transitions are transitions. -/
lemma towerTransition_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    F.towerTransition m k ≫ F.towerTransition n m = F.towerTransition n k := by
  rw [towerTransition_of_le F hnm, towerTransition_of_le F hmk,
    towerTransition_of_le F (hnm.trans hmk), map_homOfLE_op_comp_map_homOfLE_op]

variable [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- The finite sum `∑_{a ≤ k < b} πₖ ≫ (Fₖ ⟶ Fₙ)` of components of `∏ₖ Fₖ` pushed down to `Fₙ`,
used for `n ≤ a`. The product–difference map telescopes it (`towerDifference_comp_towerSum`). -/
def towerSum (n a b : ℕ) : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n) :=
  ∑ k ∈ Finset.Ico a b, Pi.π _ k ≫ F.towerTransition n k

/-- The definition of `towerSum` as a finite sum. -/
lemma towerSum_eq_sum (n a b : ℕ) :
    F.towerSum n a b = ∑ k ∈ Finset.Ico a b, Pi.π _ k ≫ F.towerTransition n k :=
  (rfl)

/-- The empty sum `∑_{a ≤ k < a}` vanishes. -/
@[simp]
lemma towerSum_self (n a : ℕ) : F.towerSum n a a = 0 := by
  simp [towerSum]

/-- The product–difference map telescopes the sums `towerSum`. -/
@[reassoc]
lemma towerDifference_comp_towerSum {n a b : ℕ} (hna : n ≤ a) (hab : a ≤ b) :
    F.towerDifference ≫ F.towerSum n a b =
      Pi.π _ a ≫ F.towerTransition n a - Pi.π _ b ≫ F.towerTransition n b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hnb : n ≤ b := hna.trans hab
    rw [towerSum, Finset.sum_Ico_succ_top hab, ← towerSum, Preadditive.comp_add, ih,
      towerDifference_π_assoc, Preadditive.sub_comp, Category.assoc,
      ← towerTransition_of_le F (Nat.le_succ b), towerTransition_comp F hnb (Nat.le_succ b)]
    abel

/-- Adjacent ranges of summation combine. -/
lemma towerSum_add {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    F.towerSum n a b + F.towerSum n b c = F.towerSum n a c :=
  Finset.sum_Ico_consecutive _ hab hbc

/-- Pushing `towerSum` further down the tower. -/
lemma towerSum_comp {n m a b : ℕ} (hnm : n ≤ m) (hma : m ≤ a) :
    F.towerSum m a b ≫ F.towerTransition n m = F.towerSum n a b := by
  rw [towerSum, towerSum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Category.assoc, towerTransition_comp F hnm (hma.trans (Finset.mem_Ico.1 hk).1)]

/-- The one-term sum `∑_{n ≤ k < n + 1}` is the projection `πₙ`. -/
@[simp]
lemma towerSum_self_succ (n : ℕ) : F.towerSum n n (n + 1) = Pi.π _ n := by
  simp [towerSum, towerTransition_of_le F le_rfl]

/-- Splitting `∑_{n ≤ k < b}` at `n + 1` and at `a`. -/
lemma towerSum_sub_towerSum_comp {n a b : ℕ} (hna : n ≤ a) (hab : a ≤ b)
    (hnb : n + 1 ≤ b) :
    F.towerSum n n a - F.towerSum (n + 1) (n + 1) b ≫ F.map (homOfLE (Nat.le_succ n)).op =
      Pi.π _ n - F.towerSum a a b ≫ F.map (homOfLE hna).op := by
  have hsplit₁ := F.towerSum_add (n := n) (Nat.le_succ n) hnb
  have hsplit₂ := F.towerSum_add (n := n) hna hab
  rw [towerSum_self_succ, ← F.towerSum_comp (Nat.le_succ n) le_rfl,
    towerTransition_of_le F (Nat.le_succ n)] at hsplit₁
  rw [← F.towerSum_comp hna le_rfl, towerTransition_of_le F hna] at hsplit₂
  rw [sub_eq_sub_iff_add_eq_add, hsplit₁, ← hsplit₂]

variable {F} in
/-- `towerSum` is natural in morphisms of towers. -/
@[reassoc]
lemma towerSum_naturality {G : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ G.obj (op n)]
    (α : F ⟶ G) (n a b : ℕ) :
    Limits.Pi.map (fun n ↦ α.app (op n)) ≫ G.towerSum n a b =
      F.towerSum n a b ≫ α.app (op n) := by
  rw [towerSum, towerSum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hnk : n ≤ k
  · simp [towerTransition_of_le _ hnk]
  · simp [towerTransition_of_lt _ (Nat.lt_of_not_le hnk)]

end Sum

section ProZero

variable {F : ℕᵒᵖ ⥤ C}

/-- **Pro-zero towers have invertible product–difference map.** If every term of a tower is killed
by some composite transition, then `1 - s` is an isomorphism of `∏ₙ Fₙ`: its inverse is `∑ₖ sᵏ`,
whose `n`-th component is a finite sum because the composites `Fₙ₊ₖ ⟶ Fₙ` vanish for large `k`.
Consequently the kernel of the product–difference map, which is the limit of the tower, and its
cokernel, which is what we call `lim¹` of the tower, both vanish. -/
theorem IsProZero.isIso_towerDifference (hF : F.IsProZero)
    [HasProduct fun n : ℕ ↦ F.obj (op n)] : IsIso F.towerDifference := by
  -- Choose `N n ≥ n` with `F_{N n} ⟶ Fₙ` zero. Then every transition `Fₖ ⟶ Fₙ` with `N n ≤ k`
  -- vanishes, and the partial sums `∑_{n ≤ k < b} πₖ ≫ (Fₖ ⟶ Fₙ)` are constant for `N n ≤ b`.
  choose N hN hN0 using (isProZero_iff_forall_exists_le F).1 hF
  have ht (n k : ℕ) (hk : N n ≤ k) : F.towerTransition n k = 0 := by
    rw [← F.towerTransition_comp (hN n) hk, towerTransition_of_le F (hN n), hN0, comp_zero]
  have hS (n b : ℕ) (hb : N n ≤ b) : F.towerSum n n b = F.towerSum n n (N n) := by
    rw [← F.towerSum_add (hN n) hb, add_eq_left]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [ht n k (Finset.mem_Ico.1 hk).1, comp_zero]
  refine ⟨Pi.lift fun n ↦ F.towerSum n n (N n), Pi.hom_ext _ _ fun n ↦ ?_,
    Pi.hom_ext _ _ fun n ↦ ?_⟩
  · -- `(1 - s) ≫ ∑ₖ sᵏ` telescopes to `πₙ`.
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp,
      F.towerDifference_comp_towerSum le_rfl (hN n), ht n _ le_rfl, towerTransition_of_le F le_rfl]
    simp
  · -- Both partial sums are computed at a common large length `M`.
    set M := N n + N (n + 1)
    have := hN n
    have := hN (n + 1)
    simp only [Category.assoc, towerDifference_π, Preadditive.comp_sub, Pi.lift_comp_π_assoc,
      Pi.lift_comp_π, Category.id_comp]
    rw [← hS n M (by lia), ← hS (n + 1) M (by lia),
      F.towerSum_sub_towerSum_comp (by lia) le_rfl (by lia)]
    simp

end ProZero

end Functor

end CategoryTheory
