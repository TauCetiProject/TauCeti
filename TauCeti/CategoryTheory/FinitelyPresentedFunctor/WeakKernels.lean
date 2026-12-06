/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic

/-!
# The Freyd-Auslander criterion

Let `C` be a preadditive category with finite biproducts. The finitely presented functors
`Cᵒᵖ ⥤ AddCommGrpCat` (`TauCeti.isFinitelyPresentedFunctor C`, the category `mod C`) are closed
under kernels in the functor category exactly when `C` has weak kernels
(`TauCeti.hasWeakKernels_iff_isClosedUnderKernels`).

Since `mod C` already contains zero and is closed under cokernels and finite
products, Mathlib's instance for subcategories of abelian categories closed under kernels and
cokernels then makes `(isFinitelyPresentedFunctor C).FullSubcategory` abelian, with kernels and
cokernels computed in the functor category, whenever `C` has weak kernels. Abelian and
pretriangulated categories have weak kernels.

The proof goes through representable functors. If `C` has weak kernels, the kernel of any
morphism `(-, Z) ⟶ F` to a finitely presented functor `F` is the image of `(-, w)` for some
`w : W ⟶ Z`: if `F` is presented by `f : X ⟶ Y` and the morphism is `(-, u)` followed by the
projection `(-, Y) ⟶ F`, take for `w` a weak kernel of `[u, f] : Z ⊞ X ⟶ Y` followed by the
projection to `Z`. Applying this twice presents the kernel of a morphism of finitely presented
functors. Conversely, if the kernel of `(-, g)` is finitely presented, it is a quotient of some
representable `(-, X)`, and the corresponding morphism `X ⟶ Y` is a weak kernel of `g`.

## Main declarations

* `TauCeti.IsFinitelyPresentedFunctor.exists_exact_preadditiveYoneda_map`: with weak kernels,
  the kernel of a morphism from a representable functor to a finitely presented functor is the
  image of a representable functor.
* `TauCeti.IsFinitelyPresentedFunctor.of_isLimit_kernelFork`: with weak kernels, the kernel of a
  morphism of finitely presented functors is finitely presented.
* `TauCeti.hasWeakKernels_of_isClosedUnderKernels`: the converse.
* `TauCeti.hasWeakKernels_iff_isClosedUnderKernels`: the Freyd-Auslander criterion.
* `TauCeti.hasWeakKernels_of_hasKernels`: if `mod C` has kernels, however computed, then `C` has
  weak kernels.

## References

* M. Auslander, *Coherent functors*, Proceedings of the Conference on Categorical Algebra
  (La Jolla, 1965), Springer, 1966, 189-231.
* P. Freyd, *Representations in abelian categories*, Proceedings of the Conference on Categorical
  Algebra (La Jolla, 1965), Springer, 1966, 95-120.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}

section WeakKernels

variable [HasWeakKernels C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- If `C` has weak kernels, the kernel of a morphism `α : (-, Z) ⟶ F` to a finitely presented
functor is the image of `(-, w)` for some morphism `w : W ⟶ Z` of `C`. -/
theorem IsFinitelyPresentedFunctor.exists_exact_preadditiveYoneda_map
    (hF : IsFinitelyPresentedFunctor F) {Z : C} (α : preadditiveYoneda.obj Z ⟶ F) :
    ∃ (W : C) (w : W ⟶ Z) (h : preadditiveYoneda.map w ≫ α = 0),
      (ShortComplex.mk _ _ h).Exact := by
  obtain ⟨X, Y, f, p, hfp, hp, hS⟩ := (isFinitelyPresentedFunctor_iff_exists_single _).1 hF
  obtain ⟨u, rfl⟩ := exists_preadditiveYoneda_map_comp_eq p α
  rw [exact_preadditiveYoneda_map_iff] at hS
  -- `z : V ⟶ Z` is killed exactly when `z ≫ u = x ≫ f` for some `x`, that is, when
  -- `biprod.lift z (-x)` is killed by `[u, f] : Z ⊞ X ⟶ Y`; so `w` is a weak kernel of `[u, f]`
  -- followed by the first projection.
  have hk : weakKernel.ι (biprod.desc u f) ≫ biprod.fst ≫ u =
      (-(weakKernel.ι (biprod.desc u f) ≫ biprod.snd)) ≫ f := by
    have h : weakKernel.ι (biprod.desc u f) ≫ (biprod.fst ≫ u + biprod.snd ≫ f) = 0 := by
      simp [← biprod.desc_eq]
    simpa [eq_neg_iff_add_eq_zero] using h
  refine ⟨weakKernel (biprod.desc u f), weakKernel.ι (biprod.desc u f) ≫ biprod.fst, ?_, ?_⟩
  · simpa [hfp] using congrArg (preadditiveYoneda.map · ≫ p) hk
  · rw [exact_preadditiveYoneda_map_iff]
    intro V z hz
    obtain ⟨x, hx⟩ := hS (z ≫ u) hz
    have hzx : biprod.lift z (-x) ≫ biprod.desc u f = 0 := by
      simp [hx]
    exact ⟨weakKernel.lift _ _ hzx, by simp⟩

/-- If `C` has weak kernels, the kernel of a morphism of finitely presented functors is finitely
presented. -/
theorem IsFinitelyPresentedFunctor.of_isLimit_kernelFork {φ : F ⟶ G} {c : KernelFork φ}
    (hc : IsLimit c) (hF : IsFinitelyPresentedFunctor F) (hG : IsFinitelyPresentedFunctor G) :
    IsFinitelyPresentedFunctor c.pt := by
  obtain ⟨Y, p, hp⟩ :=
    (isFinitelyGeneratedFunctor_iff_exists_single _).1 hF.isFinitelyGeneratedFunctor
  -- `(-, w) ≫ p : (-, W) ⟶ F` has image the kernel of `φ`, so it factors through `c` by an
  -- epimorphism `r`; the kernel of `r` is then the image of some `(-, w')`.
  obtain ⟨W, w, hw, hwS⟩ := hG.exists_exact_preadditiveYoneda_map (p ≫ φ)
  obtain ⟨W', w', hw', hw'S⟩ :=
    hF.exists_exact_preadditiveYoneda_map (preadditiveYoneda.map w ≫ p)
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hc (preadditiveYoneda.map w ≫ p)
    (by rw [Category.assoc, hw])
  have hι : Mono c.ι := Fork.IsLimit.mono hc
  rw [exact_preadditiveYoneda_map_iff] at hwS hw'S
  refine (isFinitelyPresentedFunctor_iff_exists_single _).2 ⟨W', W, w', r,
    (cancel_mono c.ι).1 (by simp [hr, hw']), ?_, ?_⟩
  · -- Pointwise: lift `c.ι t` along `p` to some `y : V ⟶ Y`, which is killed by `p ≫ φ` and so
    -- factors as `x ≫ w`; then `r` sends `x` to `t`, as `c.ι` is injective.
    rw [NatTrans.epi_iff_epi_app]
    intro V
    rw [AddCommGrpCat.epi_iff_surjective]
    intro t
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective (p.app V)).1 inferInstance (c.ι.app V t)
    have hφ : (p ≫ φ).app V y = 0 :=
      (congrArg (φ.app V) hy).trans congr($(KernelFork.condition c).app V t)
    obtain ⟨x, rfl⟩ := hwS (V := V.unop) y hφ
    refine ⟨x, (AddCommGrpCat.mono_iff_injective (c.ι.app V)).1 inferInstance ?_⟩
    -- Both sides of `hr`, evaluated at `x`, unfold to `c.ι (r x)` and `p (x ≫ w)`.
    exact (congrArg (fun ψ ↦ ψ.app V x) hr).trans hy
  · rw [exact_preadditiveYoneda_map_iff]
    intro V x hx
    -- As above, `hr` evaluated at `x` says `c.ι (r x) = p (x ≫ w)`.
    exact hw'S x ((congrArg (fun ψ ↦ ψ.app (op V) x) hr).symm.trans
      ((congrArg (c.ι.app (op V)) hx).trans (map_zero _)))

/-- If `C` has weak kernels, the finitely presented functors are closed under kernels in the
functor category. -/
instance : (isFinitelyPresentedFunctor C).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨_, k, hk, hF, hG⟩
    exact IsFinitelyPresentedFunctor.of_isLimit_kernelFork hk hF hG

end WeakKernels

/-- If `C` has finite biproducts and the finitely presented functors are closed under kernels in
the functor category, then `C` has weak kernels: a weak kernel of `g : Y ⟶ Z` is given by a
representable functor mapping onto the kernel of `(-, g)`. -/
theorem hasWeakKernels_of_isClosedUnderKernels [HasFiniteBiproducts C]
    [(isFinitelyPresentedFunctor C).IsClosedUnderKernels] : HasWeakKernels C where
  hasWeakLimit {Y Z} g := by
    obtain ⟨X, q, hq⟩ := (isFinitelyGeneratedFunctor_iff_exists_single _).1
      ((isFinitelyPresentedFunctor C).prop_kernel (preadditiveYoneda.map g)
      (isFinitelyPresentedFunctor_preadditiveYoneda_obj Y)
      (isFinitelyPresentedFunctor_preadditiveYoneda_obj Z)).isFinitelyGeneratedFunctor
    obtain ⟨w, hw⟩ := preadditiveYoneda.map_surjective (q ≫ kernel.ι _)
    have hwg : w ≫ g = 0 := preadditiveYoneda.map_injective (by simp [hw])
    refine HasWeakLimit.mk ⟨KernelFork.ofι w hwg, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    -- `(-, s.ι)` factors through the kernel of `(-, g)`, and lifts along the epimorphism `q`.
    have hl := exists_preadditiveYoneda_map_comp_eq q
      (kernel.lift _ (preadditiveYoneda.map s.ι) (by simp [← Functor.map_comp]))
    refine ⟨hl.choose, preadditiveYoneda.map_injective ?_⟩
    simp [hw, reassoc_of% hl.choose_spec]

/-- If `C` has finite biproducts and `mod C` has kernels, then `C` has weak kernels: a weak kernel
of `g : Y ⟶ Z` is given by a representable functor mapping onto the kernel of `(-, g)` in
`mod C`. Unlike `hasWeakKernels_of_isClosedUnderKernels`, the kernels of `mod C` need not be
computed in the functor category. -/
theorem hasWeakKernels_of_hasKernels [HasFiniteBiproducts C]
    [HasKernels (isFinitelyPresentedFunctor C).FullSubcategory] : HasWeakKernels C where
  hasWeakLimit {Y Z} g := by
    let K := kernel (modYoneda.map g)
    obtain ⟨X, q, hq⟩ :=
      (isFinitelyGeneratedFunctor_iff_exists_single _).1 K.property.isFinitelyGeneratedFunctor
    obtain ⟨w, hw⟩ := modYoneda.map_surjective (ObjectProperty.homMk q ≫ kernel.ι _)
    have hwg : w ≫ g = 0 := modYoneda.map_injective (by
      rw [Functor.map_comp, hw, Category.assoc, kernel.condition, comp_zero, Functor.map_zero])
    refine HasWeakLimit.mk ⟨KernelFork.ofι w hwg, Fork.IsWeakLimit.mk' _ fun s ↦ ?_⟩
    -- `(-, s.ι)` factors through the kernel of `(-, g)` in `mod C`, and lifts along the
    -- epimorphism `q` of functors.
    have hs : modYoneda.map s.ι ≫ modYoneda.map g = 0 := by
      rw [← Functor.map_comp, KernelFork.condition, Functor.map_zero]
    have hu := exists_preadditiveYoneda_map_comp_eq q (kernel.lift _ _ hs).hom
    refine ⟨hu.choose, modYoneda.map_injective ?_⟩
    rw [Functor.map_comp, Fork.ι_ofι, hw, ← Category.assoc]
    refine Eq.trans ?_ (kernel.lift_ι _ _ hs)
    congr 1
    ext1
    exact hu.choose_spec

/-- **The Freyd-Auslander criterion.** A preadditive category `C` with finite biproducts has weak
kernels exactly when the finitely presented functors `Cᵒᵖ ⥤ AddCommGrpCat` are closed under
kernels in the functor category. This makes `mod C` an abelian category, with kernels and
cokernels computed in the functor category. -/
theorem hasWeakKernels_iff_isClosedUnderKernels [HasFiniteBiproducts C] :
    HasWeakKernels C ↔ (isFinitelyPresentedFunctor C).IsClosedUnderKernels :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ hasWeakKernels_of_isClosedUnderKernels⟩

-- With weak kernels, `mod C` is abelian by Mathlib's instance for full subcategories of abelian
-- categories containing zero and closed under kernels, cokernels and finite products.
noncomputable example [HasWeakKernels C] [HasFiniteBiproducts C] :
    Abelian (isFinitelyPresentedFunctor C).FullSubcategory :=
  inferInstance

end TauCeti
