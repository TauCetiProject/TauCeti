/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-!
# Descent data on given fibre products

Let `F` be a pseudofunctor from `LocallyDiscrete Cᵒᵖ` to `Cat` and `f i : X i ⟶ S` a family of
morphisms. A descent datum along `f` in the sense of `CategoryTheory.Pseudofunctor.DescentData` has
a gluing morphism over every object with maps to `X i` and `X j` that agree in `S`. If
`a i j : Q i j ⟶ X i` and `b i j : Q i j ⟶ X j` form a fibre product, one gluing morphism
`φ i j : (a i j)^* M i ⟶ (b i j)^* M j` for each pair determines all the others. The cocycle
condition need only be checked on a fibre product `T i j k` of `Q i j` and `Q j k` over `X j`, and
the unit condition on the diagonal `e i : X i ⟶ Q i i`.

Mathlib's `Pseudofunctor.DescentData'` expresses this for chosen fibre products. Here `Q` and `T`
are any objects with pullback squares. For the action of a group `G` on a pseudo-torsor `P` over `S`
and the single morphism `P ⟶ S`, one can take `Q = G × P` and `T = G × G × P`, with the action and
the projection as the kernel pair, and a descent datum is then an equivariant structure on `M`.

## Main declarations

* `CategoryTheory.Pseudofunctor.DescentData.ofIsPullback`: the descent datum along `f` given by
  morphisms `(a i j)^* M i ⟶ (b i j)^* M j` satisfying the unit and cocycle conditions.
* `CategoryTheory.Pseudofunctor.DescentData.ofIsPullback_hom`: its gluing morphisms over the given
  fibre products are the given ones.
* `CategoryTheory.Pseudofunctor.DescentData.ofIsKernelPair`: the same construction for a constant
  family, given by one morphism with a given kernel pair.
-/

public section

open CategoryTheory Limits Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.DescentData

open LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {ι : Type*}
  {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {Q : ι → ι → C} {a : ∀ i j, Q i j ⟶ X i}
  {b : ∀ i j, Q i j ⟶ X j} (H : ∀ i j, IsPullback (a i j) (b i j) (f i) (f j))
  {T : ι → ι → ι → C} {d₁ : ∀ i j k, T i j k ⟶ Q i j} {d₂ : ∀ i j k, T i j k ⟶ Q j k}
  {d₀ : ∀ i j k, T i j k ⟶ Q i k}
  (hT : ∀ i j k, IsPullback (d₁ i j k) (d₂ i j k) (b i j) (a j k))
  (h₁ : ∀ i j k, d₁ i j k ≫ a i j = d₀ i j k ≫ a i k)
  (h₂ : ∀ i j k, d₂ i j k ≫ b j k = d₀ i j k ≫ b i k)
  {e : ∀ i, X i ⟶ Q i i} (ha : ∀ i, e i ≫ a i i = 𝟙 (X i)) (hb : ∀ i, e i ≫ b i i = 𝟙 (X i))
  {M : ∀ i, F.obj (.mk (op (X i)))}
  (φ : ∀ i j, (F.map (a i j).op.toLoc).toFunctor.obj (M i) ⟶
    (F.map (b i j).op.toLoc).toFunctor.obj (M j))
  (unit : ∀ i, pullHom (φ i i) (e i) (𝟙 (X i)) (𝟙 (X i)) (ha i) (hb i) = 𝟙 _)
  (cocycle : ∀ i j k,
    pullHom (φ i j) (d₁ i j k) (d₀ i j k ≫ a i k) (d₂ i j k ≫ a j k) (h₁ i j k) (hT i j k).w ≫
      pullHom (φ j k) (d₂ i j k) (d₂ i j k ≫ a j k) (d₀ i j k ≫ b i k) rfl (h₂ i j k) =
    pullHom (φ i k) (d₀ i j k) (d₀ i j k ≫ a i k) (d₀ i j k ≫ b i k) rfl rfl)

/-- The descent datum along a family `f i : X i ⟶ S` on objects `M i` over `X i` given by morphisms
`φ i j : (a i j)^* M i ⟶ (b i j)^* M j` on fibre products `Q i j` of `f i` and `f j`, when `φ`
satisfies the unit and cocycle conditions.

The object `T i j k` is the fibre product of `Q i j` and `Q j k` over `X j`, so that its points are
triples `(x, y, z)` of points of `X i`, `X j` and `X k` over the same point of `S`; the maps `d₁`,
`d₂` and `d₀` send this triple to `(x, y)`, `(y, z)` and `(x, z)`. The gluing morphism over
`g₁ : Z ⟶ X i` and `g₂ : Z ⟶ X j` is the restriction of `φ i j` along `(g₁, g₂) : Z ⟶ Q i j`. -/
@[expose, simps! obj]
noncomputable def ofIsPullback : F.DescentData f :=
  DescentData'.descentData (sq := fun i j ↦ (H i j).chosenPullback)
    (sq₃ := fun i j k ↦ (H i j).chosenPullback₃ (H j k) (H i k) (hT i j k) (h₁ i j k) (h₂ i j k))
    { obj := M
      hom := φ
      pullHom'_hom_self i :=
        (DescentData'.pullHom'_eq_pullHom (sq := fun i j ↦ (H i j).chosenPullback)
          (obj := M) (obj' := M) φ (f i) (i₁ := i) (i₂ := i)
          (𝟙 (X i)) (𝟙 (X i)) (e i) (Category.id_comp _) (Category.id_comp _) (ha i) (hb i)).trans
            (unit i)
      pullHom'_hom_comp i j k := by
        let c (i j k : ι) :=
          (H i j).chosenPullback₃ (H j k) (H i k) (hT i j k) (h₁ i j k) (h₂ i j k)
        have h₁₂ := DescentData'.pullHom'₁₂_eq_pullHom_of_chosenPullback₃ c φ i j k
        have h₂₃ := DescentData'.pullHom'₂₃_eq_pullHom_of_chosenPullback₃ c φ i j k
        have h₁₃ := DescentData'.pullHom'₁₃_eq_pullHom_of_chosenPullback₃ c φ i j k
        exact (congrArg₂ (· ≫ ·) h₁₂ h₂₃).trans ((cocycle i j k).trans h₁₃.symm) }

/-- The gluing morphisms of `ofIsPullback` over the given fibre products are the given
morphisms. -/
@[simp]
lemma ofIsPullback_hom (i j : ι) (q : Q i j ⟶ S) (hq : a i j ≫ f i = q) :
    (ofIsPullback H hT h₁ h₂ ha hb φ unit cocycle).hom q (a i j) (b i j) hq
      ((H i j).w.symm.trans hq) = φ i j := by
  subst hq
  exact DescentData'.pullHom'_p₁_p₂ (sq := fun i j ↦ (H i j).chosenPullback) φ i j

section KernelPair

variable {Y Q T : C} {p : Y ⟶ S} {a b : Q ⟶ Y} (H : IsKernelPair p a b) {d₁ d₂ d₀ : T ⟶ Q}
  (hT : IsPullback d₁ d₂ b a) {x y z : T ⟶ Y} (h₁a : d₁ ≫ a = x) (h₁b : d₁ ≫ b = y)
  (h₂a : d₂ ≫ a = y) (h₂b : d₂ ≫ b = z) (h₀a : d₀ ≫ a = x) (h₀b : d₀ ≫ b = z) {e : Y ⟶ Q}
  (ha : e ≫ a = 𝟙 Y) (hb : e ≫ b = 𝟙 Y) {M : F.obj (.mk (op Y))}
  (φ : (F.map a.op.toLoc).toFunctor.obj M ⟶ (F.map b.op.toLoc).toFunctor.obj M)
  (unit : pullHom φ e (𝟙 Y) (𝟙 Y) ha hb = 𝟙 _)
  (cocycle : pullHom φ d₁ x y h₁a h₁b ≫ pullHom φ d₂ y z h₂a h₂b = pullHom φ d₀ x z h₀a h₀b)

/-- The descent datum `ofIsPullback` along the constant family `p`, for a morphism `p` with kernel
pair `a` and `b`. For `ι = Unit` this is a descent datum along `p`. The maps `x`, `y` and `z` are
the three projections of the threefold fibre product `T`. -/
@[expose]
noncomputable def ofIsKernelPair : F.DescentData (fun _ : ι ↦ p) :=
  ofIsPullback (fun _ _ ↦ H) (fun _ _ _ ↦ hT) (fun _ _ _ ↦ h₁a.trans h₀a.symm)
    (fun _ _ _ ↦ h₂b.trans h₀b.symm) (fun _ ↦ ha) (fun _ ↦ hb) (M := fun _ ↦ M) (fun _ _ ↦ φ)
    (fun _ ↦ unit) fun _ _ _ ↦ by subst h₀a h₂a h₀b; exact cocycle

/-- The objects of `ofIsKernelPair` are the given one. -/
@[simp]
lemma ofIsKernelPair_obj (i : ι) :
    (ofIsKernelPair H hT h₁a h₁b h₂a h₂b h₀a h₀b ha hb φ unit cocycle).obj i = M :=
  (rfl)

/-- The gluing morphism of `ofIsKernelPair` over the kernel pair is the given one. -/
@[simp]
lemma ofIsKernelPair_hom (i j : ι) (q : Q ⟶ S) (hq : a ≫ p = q) :
    (ofIsKernelPair H hT h₁a h₁b h₂a h₂b h₀a h₀b ha hb φ unit cocycle).hom q (i₁ := i)
      (i₂ := j) a b hq (H.w.symm.trans hq) = φ :=
  ofIsPullback_hom (f := fun _ : ι ↦ p) (fun _ _ ↦ H) (fun _ _ _ ↦ hT) _ _ (fun _ ↦ ha)
    (fun _ ↦ hb) (M := fun _ ↦ M) (fun _ _ ↦ φ) (fun _ ↦ unit) _ i j q hq

end KernelPair

end CategoryTheory.Pseudofunctor.DescentData
