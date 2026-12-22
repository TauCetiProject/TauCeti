/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Basic
public import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.UniversalElement

/-!
# Corepresentability of linear functors on split semisimple categories

Let `S : ι → C` be a finite split simple family (`TauCeti.IsSplitSimpleFamily`) in an `R`-linear
category over a commutative ring `R`, and let `F : C ⥤ ModuleCat R` be an additive `R`-linear
functor whose values `F (S i)` on the members are finite free modules. Over a field this only asks
that these values be finite-dimensional. Then `F` is corepresentable. Neither an abelian structure
on `C` nor exactness of `F` is assumed.

The corepresenting object is explicit. Given finite bases `b i` of the modules `F (S i)`, indexed
by `κ i`, it is the biproduct `P` of the objects `S i` over the pairs `(i, l)` with `l : κ i`. The
universal element `x` of `F P` is the sum of the images of the vectors `b i l` under the summand
inclusions. Evaluation `f ↦ F.map f x` is a bijection from `P ⟶ Q` to `F Q` for every object `Q`.
Since every identity morphism is a finite sum of morphisms factoring through members of the
family, it suffices to check this when `Q` is a member
(`CategoryTheory.Functor.bijective_map_apply_of_sum_comp_eq_id`), where it says that every element
of `F (S i)` has unique coordinates in the basis `b i`.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.bijective_map_apply`: an element of `F P` which is universal for
  the members of a split simple family is universal for every object;
* `TauCeti.IsSplitSimpleFamily.bijective_map_sum_ι`: the element assembled from bases of the
  modules `F (S i)` is universal;
* `TauCeti.IsSplitSimpleFamily.exists_linearCoyoneda_iso`: `F` is isomorphic to
  `(linearCoyoneda R C).obj (op P)` for some object `P`;
* `TauCeti.IsSplitSimpleFamily.isCorepresentable`: the underlying functor to types is
  corepresentable, with no constraint on the universe of the values of `F`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8.
-/

public section

open CategoryTheory CategoryTheory.Limits Module Opposite

universe w v u

namespace TauCeti.IsSplitSimpleFamily

section Detection

variable {R : Type*} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
include hS

/-- If evaluation at `x : F.obj P` is a bijection `(P ⟶ S i) → F.obj (S i)` for every member `S i`
of a split simple family, then it is a bijection `(P ⟶ Q) → F.obj Q` for every object `Q`. The
functor `F` is only additive, and its values are modules over a ring `A` unrelated to the scalars
`R` of the family. -/
theorem bijective_map_apply {A : Type*} [Ring A] (F : C ⥤ ModuleCat.{w} A) [F.Additive] {P : C}
    (x : F.obj P) (hx : ∀ i, Function.Bijective fun f : P ⟶ S i ↦ F.map f x) (Q : C) :
    Function.Bijective fun f : P ⟶ Q ↦ F.map f x := by
  obtain ⟨K, _, m, p, q, hpq⟩ := hS.exists_sum_comp_eq_id Q
  exact F.bijective_map_apply_of_sum_comp_eq_id x p q hpq fun k ↦ hx (m k)

end Detection

variable {R : Type*} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
variable (F : C ⥤ ModuleCat.{w} R) [F.Additive] [F.Linear R]
include hS

/-- **The universal element of a linear functor on a split semisimple category.** Given finite
bases `b i` of the modules `F.obj (S i)`, evaluation at the sum of the images of all basis vectors
`b i l` in `F.obj (⨁ S i)`, with one summand `S i` for each `l`, is bijective. -/
theorem bijective_map_sum_ι {κ : ι → Type*} [Fintype (Σ i, κ i)]
    (b : ∀ i, Basis (κ i) R (F.obj (S i))) (Q : C) :
    Function.Bijective fun f : (⨁ fun j : Σ i, κ i ↦ S j.1) ⟶ Q ↦
      F.map f (∑ j, F.map (biproduct.ι (fun j : Σ i, κ i ↦ S j.1) j) (b j.1 j.2)) := by
  classical
  refine hS.bijective_map_apply F _ (fun i ↦ ?_) Q
  have hκ : Finite (κ i) := Finite.of_injective (Sigma.mk i) sigma_mk_injective
  have := Fintype.ofFinite (κ i)
  let X : (Σ i, κ i) → C := fun j ↦ S j.1
  -- Evaluation at the universal element is read off from the restrictions to the summands.
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ j, F.map (biproduct.ι X j) (b j.1 j.2) := ⟨_, rfl⟩
  have hmap (f : ⨁ X ⟶ S i) : F.map f x = ∑ j, F.map (biproduct.ι X j ≫ f) (b j.1 j.2) := by
    simp [hx]
  rw [← hx]
  -- Only the summands `S i` contribute, and there the restrictions are scalars.
  have hsum (f : ⨁ X ⟶ S i) (c : κ i → R) (hc : ∀ l, c l • 𝟙 (S i) = biproduct.ι X ⟨i, l⟩ ≫ f) :
      F.map f x = ∑ l, c l • b i l := by
    rw [hmap]
    refine (Fintype.sum_of_injective (Sigma.mk i) sigma_mk_injective _ _ ?_ fun l ↦ ?_).symm
    · rintro ⟨j, l⟩ hj
      have hji : j ≠ i := by
        rintro rfl
        exact hj ⟨l, rfl⟩
      simp [hS.homOrthogonal.eq_zero hji (biproduct.ι X ⟨j, l⟩ ≫ f)]
    · have hs : F.map (c l • 𝟙 (S i)) (b i l) = c l • b i l := by simp [F.map_smul]
      rw [hc] at hs
      exact hs.symm
  refine ⟨?_, fun y ↦ ?_⟩
  · refine (injective_iff_map_eq_zero
      (((ModuleCat.homLinearEquiv (S := R)).toLinearMap ∘ₗ F.mapLinearMap R).flip x :
        (⨁ X ⟶ S i) →ₗ[R] F.obj (S i))).2 fun f hf ↦ ?_
    choose c hc using fun l ↦ End.exists_smul_id_eq_of_surjective (hS.bijective_algebraMap i).2
      (biproduct.ι X ⟨i, l⟩ ≫ f)
    have h0 := Fintype.linearIndependent_iff.1 (b i).linearIndependent c
      ((hsum f c hc).symm.trans hf)
    refine biproduct.hom_ext' _ _ fun ⟨j, l⟩ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [← hc, h0]
    · simp [hS.homOrthogonal.eq_zero hji (biproduct.ι X ⟨j, l⟩ ≫ f)]
  · let p : ∀ j, κ j → (S j ⟶ S i) := Pi.single i fun l ↦ (b i).repr y l • 𝟙 (S i)
    exact ⟨biproduct.desc (f := X) fun j ↦ p j.1 j.2,
      (hsum _ ((b i).repr y) fun l ↦ by simp [p]).trans ((b i).sum_repr y)⟩

variable [Finite ι]

/-- **Corepresentability on split semisimple categories.** An additive `R`-linear functor whose
values on a finite split simple family are finite free modules is isomorphic to `Hom(P, -)` for
some object `P`. Over a field the values need only be finite-dimensional. -/
theorem exists_linearCoyoneda_iso (F : C ⥤ ModuleCat.{v} R) [F.Additive] [F.Linear R]
    [∀ i, Module.Free R (F.obj (S i))] [∀ i, Module.Finite R (F.obj (S i))] :
    ∃ P : C, Nonempty ((linearCoyoneda R C).obj (op P) ≅ F) := by
  have := Fintype.ofFinite ι
  let b (i : ι) := Module.Free.chooseBasis R (F.obj (S i))
  let x := ∑ j, F.map (biproduct.ι
    (fun j : Σ i, Module.Free.ChooseBasisIndex R (F.obj (S i)) ↦ S j.1) j) (b j.1 j.2)
  let e (Q : C) := LinearEquiv.ofBijective
    (((ModuleCat.homLinearEquiv (S := R)).toLinearMap ∘ₗ F.mapLinearMap R).flip x :
      (_ ⟶ Q) →ₗ[R] F.obj Q)
    (hS.bijective_map_sum_ι F b Q)
  refine ⟨_, ⟨NatIso.ofComponents (fun Q ↦ (e Q).toModuleIso) fun {Q Q'} g ↦ ?_⟩⟩
  ext f
  exact congr($(F.map_comp f g) x)

/-- The functor to types underlying an additive `R`-linear functor whose values on a finite split
simple family are finite free modules is corepresentable. -/
theorem isCorepresentable [∀ i, Module.Free R (F.obj (S i))]
    [∀ i, Module.Finite R (F.obj (S i))] : (F ⋙ forget (ModuleCat R)).IsCorepresentable := by
  have := Fintype.ofFinite ι
  let b (i : ι) := Module.Free.chooseBasis R (F.obj (S i))
  exact Functor.CorepresentableBy.isCorepresentable
    { homEquiv {Q} := Equiv.ofBijective _ (hS.bijective_map_sum_ι F b Q)
      homEquiv_comp g f := congr($(F.map_comp f g) _) }

end TauCeti.IsSplitSimpleFamily
