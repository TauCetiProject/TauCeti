/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.Category.CommAlgCat.Quotient
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.FittingIdeal.TensorProduct

/-!
# A criterion for corepresentability by a commutative algebra

Let `V` be a projective module over a commutative ring `R`, possibly of infinite rank, and let `X`
be a set. The functor that sends a commutative `R`-algebra `A` to the set of all functions
`X → A ⊗[R] V` is in general not corepresentable: already for `X` a point and `V` free of infinite
rank, `A ↦ A ⊗[R] V` does not commute with infinite products. This file shows that a subfunctor `F`
is corepresentable if

* it is *bounded*: for every `x` there is a finitely generated submodule `W` of `V` such that the
  values at `x` of all elements of `F(A)` lie in the image of `A ⊗[R] W`, for every `A`;
* it is *closed*: for every function `f : X → A ⊗[R] V`, the algebra maps `φ : A → B` for which
  `(φ ⊗ V) ∘ f` lies in `F(B)` are those for which `φ ⊗ V` kills a certain set of elements of
  `A ⊗[R] V`.

The corepresenting algebra is a quotient of a polynomial ring with finitely many variables for each
element of `X`.

## Main results

* `CategoryTheory.Functor.isCorepresentable_of_forall_mem_range_lTensor`: the criterion.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, Chapter 1, for closed subfunctors.
-/

public section

open CategoryTheory TensorProduct

universe u v w

namespace CategoryTheory.Functor

/-- A finitely generated submodule `W` of a projective module `V` has finitely many vectors and
functionals on `V` that reconstruct every tensor in the image of `M ⊗[R] W`, for every `M`. -/
private theorem exists_forall_sum_tensorComponent_tmul_eq {R : Type u} [CommRing R] {V : Type v}
    [AddCommGroup V] [Module R V] [Module.Projective R V] {W : Submodule R V} (hW : W.FG) :
    ∃ (n : ℕ) (v : Fin n → V) (c : Fin n → Module.Dual R V),
      ∀ {M : Type w} [AddCommGroup M] [Module R M] {z : M ⊗[R] V},
        z ∈ LinearMap.range (W.subtype.lTensor M) →
          ∑ j, LinearMap.tensorComponent (c j) z ⊗ₜ[R] v j = z := by
  have := Module.Finite.iff_fg.2 hW
  obtain ⟨n, c, v, h⟩ := W.subtype.exists_comp_comp_eq_self_of_projective
  have hv (d : W) : ∑ j, c d j • v (Pi.single j 1) = d := by
    simp_rw [← map_smul, ← _root_.map_sum, ← pi_eq_sum_univ']
    exact LinearMap.congr_fun h d
  refine ⟨n, fun j ↦ v (Pi.single j 1), fun j ↦ .proj j ∘ₗ c, ?_⟩
  rintro M _ _ _ ⟨t, rfl⟩
  induction t with
  | tmul m d =>
    simp only [LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul, smul_tmul, ← tmul_sum]
    exact congrArg _ (hv d)
  | add s t hs ht => simp only [_root_.map_add, add_tmul, Finset.sum_add_distrib, hs, ht]

/-- **A bounded closed functor of functions with values in `A ⊗[R] V` is corepresentable.** Let `V`
be a projective `R`-module, let `F` be a functor on commutative `R`-algebras, and let `ev` identify
the elements of `F(A)`, naturally in `A`, with certain functions from `X` to `A ⊗[R] V`. Suppose
that for every `x` the values at `x` of all elements of all `F(A)` lie in the image of
`A ⊗[R] W`, for a finitely generated submodule `W` of `V`. Suppose moreover that for every
`f : X → A ⊗[R] V` there is a subset `S` of `A ⊗[R] V` such that an algebra map `φ : A → B` carries
`f` to an element of `F(B)` exactly when `φ ⊗ V` kills `S`. Then `F` is corepresentable.

The projectivity of `V` cannot be dropped: the functor `A ↦ A ⊗[ℤ] ℤ/2` has the other properties,
for `X` a point, and it does not preserve the injectivity of `ℤ → ℚ`. -/
theorem isCorepresentable_of_forall_mem_range_lTensor {R : Type u} [CommRing R]
    {V : Type v} [AddCommGroup V] [Module R V] [Module.Projective R V] {X : Type u}
    (F : CommAlgCat.{u} R ⥤ Type w)
    (ev : ∀ A : CommAlgCat.{u} R, F.obj A → X → A ⊗[R] V)
    (hinj : ∀ A, Function.Injective (ev A))
    (hmap : ∀ ⦃A B : CommAlgCat.{u} R⦄ (φ : A ⟶ B) (a : F.obj A) (x : X),
      ev B (F.map φ a) x = φ.hom.toLinearMap.rTensor V (ev A a x))
    (hfg : ∀ x, ∃ W : Submodule R V, W.FG ∧ ∀ A a, ev A a x ∈ (W.subtype.lTensor A).range)
    (hclosed : ∀ (A : CommAlgCat.{u} R) (f : X → A ⊗[R] V), ∃ S : Set (A ⊗[R] V),
      ∀ ⦃B : CommAlgCat.{u} R⦄ (φ : A ⟶ B),
        (∃ b, ∀ x, ev B b x = φ.hom.toLinearMap.rTensor V (f x)) ↔
          ∀ s ∈ S, φ.hom.toLinearMap.rTensor V s = 0) :
    F.IsCorepresentable := by
  -- Finitely many coordinates `c` on `V` determine the possible values at a given `x`.
  have hcoord (x : X) : ∃ (n : ℕ) (v : Fin n → V) (c : Fin n → Module.Dual R V),
      ∀ A a, ∑ j, LinearMap.tensorComponent (c j) (ev A a x) ⊗ₜ[R] v j = ev A a x := by
    obtain ⟨W, hW, hev⟩ := hfg x
    obtain ⟨n, v, c, h⟩ := exists_forall_sum_tensorComponent_tmul_eq hW
    exact ⟨n, v, c, fun A a ↦ h (hev A a)⟩
  choose n v c hc using hcoord
  -- The generic values, over the polynomial ring in all these coordinates.
  let P : CommAlgCat.{u} R := .of R (MvPolynomial (Σ x, Fin (n x)) R)
  let Y (i : Σ x, Fin (n x)) : P := MvPolynomial.X i
  let f (x : X) : P ⊗[R] V := ∑ j, Y ⟨x, j⟩ ⊗ₜ[R] v x j
  let r (i : Σ x, Fin (n x)) : P := Y i - LinearMap.tensorComponent (c i.1 i.2) (f i.1)
  obtain ⟨S, hS⟩ := hclosed P f
  let I : Ideal P := (Submodule.span P S).minorsIdeal 1 ⊔ Ideal.span (Set.range r)
  -- A map kills `I` when it is the coordinate map of an element of `F`.
  have hI {B : CommAlgCat.{u} R} (φ : P ⟶ B) : I ≤ RingHom.ker (φ.hom : P →+* B) ↔
      ∃ b, (∀ x, ev B b x = φ.hom.toLinearMap.rTensor V (f x)) ∧
        ∀ i, φ.hom (Y i) = LinearMap.tensorComponent (c i.1 i.2) (ev B b i.1) := by
    rw [sup_le_iff, Submodule.minorsIdeal_one_span_le_ker_iff, ← hS φ, Ideal.span_le,
      Set.range_subset_iff, ← exists_and_right]
    refine exists_congr fun b ↦ and_congr_right fun hb ↦ forall_congr' fun i ↦ ?_
    simp [r, hb, sub_eq_zero]
  obtain ⟨u, hu, hu'⟩ := (hI (CommAlgCat.quotientMk I)).1 fun a ha ↦ by
    simpa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem] using ha
  -- The element `u` is universal.
  refine ⟨.of R (P ⧸ I), ⟨⟨fun {B} ↦ .ofBijective (fun g ↦ F.map g u)
    ⟨fun g g' h ↦ ?_, fun b ↦ ?_⟩, fun g f ↦ ConcreteCategory.congr_hom (F.map_comp f g) u⟩⟩⟩
  · rw [← cancel_epi (CommAlgCat.quotientMk I)]
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ ?_)
    have := congr(LinearMap.tensorComponent (c i.1 i.2) (ev B $h i.1))
    rwa [hmap, hmap, LinearMap.tensorComponent_rTensor, LinearMap.tensorComponent_rTensor,
      ← hu'] at this
  · let φ : P ⟶ B := CommAlgCat.ofHom
      (MvPolynomial.aeval fun i ↦ LinearMap.tensorComponent (c i.1 i.2) (ev B b i.1))
    have hX i : φ.hom (Y i) = LinearMap.tensorComponent (c i.1 i.2) (ev B b i.1) :=
      MvPolynomial.aeval_X _ i
    have hφ (x : X) : ev B b x = φ.hom.toLinearMap.rTensor V (f x) := by
      simp only [f, _root_.map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hX, hc]
    have hker := (hI φ).2 ⟨b, hφ, hX⟩
    obtain ⟨g, hg⟩ : ∃ g, CommAlgCat.quotientMk I ≫ g = φ :=
      ⟨_, CommAlgCat.quotientMk_comp_quotientLift φ fun a ha ↦ hker ha⟩
    refine ⟨g, hinj B (funext fun x ↦ ?_)⟩
    rw [hmap, hu, hφ, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← AlgHom.comp_toLinearMap,
      ← CommAlgCat.hom_comp, hg]

end CategoryTheory.Functor
