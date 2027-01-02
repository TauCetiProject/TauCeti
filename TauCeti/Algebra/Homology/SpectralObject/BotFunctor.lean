/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.FilteredAbutment
public import TauCeti.CategoryTheory.Filtration.Image
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The functor `H^n(⊥ ≤ -)` of a spectral object

Let `X` be a spectral object in an abelian category, indexed by `EInt`. The objects `H^n(⊥ ≤ i)`
form a functor of `i` (`CategoryTheory.Abelian.SpectralObject.botFunctor`), whose value at `⊤` is
the abutment in degree `n`. The filtration of the abutment and the convergence bounds of `X` only
depend on these functors: the filtration is by the images of the maps to the value at `⊤`.

In practice `X` comes from a filtration of an object `P` by objects `Φ_i`, and `H^n(⊥ ≤ i)` is
identified with the value at `Φ_i` of some cohomology functor `H^n`. The results of this file
translate the filtration of the abutment and the convergence bounds through such an
identification. The filtered abutment becomes `H^n(P)`, filtered by the images of the maps
`H^n(Φ_i) ⟶ H^n(P)`
(`CategoryTheory.Abelian.SpectralObject.filteredAbutmentIsoOfCocone`), and the convergence bounds
become conditions on the objects `H^n(Φ_i)` and on these maps
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_cocone`).

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.botFunctor`: the functor `i ↦ H^n(⊥ ≤ i)`.
* `CategoryTheory.Abelian.SpectralObject.filteredAbutmentIndex`: the index `n - p + 1` whose image
  in the abutment is the step `p` of its decreasing filtration.
* `CategoryTheory.Abelian.SpectralObject.filteredAbutmentIsoOfCocone`: the filtered abutment as the
  image filtration of a cocone.

## Main results

* `CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_cocone`: convergence bounds read
  off a cocone.
* `CategoryTheory.Abelian.SpectralObject.isZero_H_of_epi_of_mono_botFunctor_map`: the vanishing of
  `H^n(i ≤ j)` read off the maps `H^m(⊥ ≤ i) ⟶ H^m(⊥ ≤ j)` for `m = n` and `m = n + 1`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows

variable {C : Type*} [Category* C] [Abelian C]

/-- The functor `i ↦ H^n(⊥ ≤ i)` of a spectral object indexed by `EInt`. -/
@[expose, implicit_reducible, simps]
def botFunctor (X : SpectralObject C EInt) (n : ℤ) : EInt ⥤ C where
  obj i := (X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i)))
  map f := (X.H n).map (twoδ₂Toδ₁ (homOfLE bot_le) f (homOfLE bot_le) (Subsingleton.elim _ _))
  map_id i := by
    rw [← (X.H n).map_id]
    congr 1
  map_comp f g := by
    rw [← (X.H n).map_comp]
    congr 1

/-- The index `n - p + 1` of the object `H^n(⊥ ≤ n - p + 1)` whose image in the abutment in degree
`n` is the step `p` of its decreasing filtration (`filteredAbutment`). -/
@[expose, implicit_reducible, simps obj]
def filteredAbutmentIndex (n : ℤ) : ℤᵒᵖ ⥤ EInt where
  obj p := (n - p.unop + 1 : ℤ)
  map f := homOfLE (WithBotTop.coe_le_coe.2 (by have := leOfHom f.unop; lia))

/-- The object `H^n(f)`, for `f : i ⟶ j`, vanishes when `H^n(⊥ ≤ i) ⟶ H^n(⊥ ≤ j)` is an epimorphism
and `H^{n+1}(⊥ ≤ i) ⟶ H^{n+1}(⊥ ≤ j)` a monomorphism: it sits between them in the long exact
sequence of `⊥ ≤ i ≤ j`. -/
theorem isZero_H_of_epi_of_mono_botFunctor_map (X : SpectralObject C EInt) {i j : EInt} (f : i ⟶ j)
    (n₀ n₁ : ℤ) (hn₁ : n₀ + 1 = n₁) [Epi ((X.botFunctor n₀).map f)]
    [Mono ((X.botFunctor n₁).map f)] : IsZero ((X.H n₀).obj (mk₁ f)) := by
  have h : homOfLE (bot_le : (⊥ : EInt) ≤ i) ≫ f = homOfLE bot_le := Subsingleton.elim _ _
  refine (X.exact₃ _ f _ h n₀ n₁ hn₁).isZero_of_both_zeros ?_ ?_
  · exact (cancel_epi ((X.botFunctor n₀).map f)).1
      (((X.sc₂ _ f _ h n₀).zero).trans comp_zero.symm)
  · exact (cancel_mono ((X.botFunctor n₁).map f)).1
      (((X.sc₁ _ f _ h n₀ n₁ hn₁).zero).trans zero_comp.symm)

variable {X : SpectralObject C EInt} {n : ℤ} {K : EInt ⥤ C} (e : X.botFunctor n ≅ K) (c : Cocone K)
  [IsIso (c.ι.app ⊤)]

/-- **The filtered abutment as an image filtration.** Let the functor `i ↦ H^n(⊥ ≤ i)` of a
spectral object be identified with `K`, and let `c` be a cocone on `K` whose leg at `⊤` is an
isomorphism. Then the filtered abutment in degree `n` is the point of `c`, filtered by the images
of the legs: the step `p` is the image of `K_{n-p+1}`. -/
noncomputable def filteredAbutmentIsoOfCocone :
    X.filteredAbutment n ≅ FilteredObject.ofCocone (c.whisker (filteredAbutmentIndex n)) :=
  FilteredObject.isoOfStep (e.app ⊤ ≪≫ asIso (c.ι.app ⊤)) fun p ↦ by
    have h : (X.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((n - p.unop + 1 : ℤ) : EInt)))
        (homOfLE le_top) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫ e.hom.app ⊤ ≫ c.ι.app ⊤ =
        e.hom.app _ ≫ c.ι.app ((n - p.unop + 1 : ℤ) : EInt) := by
      rw [← c.w (homOfLE (le_top : ((n - p.unop + 1 : ℤ) : EInt) ≤ ⊤))]
      exact e.hom.naturality_assoc (homOfLE le_top) _
    rw [← Subobject.exists_iso_map, filteredAbutment_step, Subobject.exists_obj_imageSubobject,
      FilteredObject.ofCocone_step]
    exact (congrArg (fun f ↦ imageSubobject f) h).trans
      (imageSubobject_comp_eq_of_epi (e.hom.app _) (c.ι.app _))

/-- On underlying objects, the identification `filteredAbutmentIsoOfCocone` is the identification
of `H^n(⊥ ≤ ⊤)` with `K.obj ⊤` followed by the leg of the cocone at `⊤`. -/
@[simp]
lemma filteredAbutmentIsoOfCocone_hom_hom :
    (filteredAbutmentIsoOfCocone e c).hom.hom = e.hom.app ⊤ ≫ c.ι.app ⊤ := by
  simp [filteredAbutmentIsoOfCocone]

include e in
/-- **Convergence bounds from a cocone.** Let the functors `i ↦ H^n(⊥ ≤ i)` and
`i ↦ H^{n+1}(⊥ ≤ i)` of a spectral object be identified with `K` and `K'`, and let `c` be a cocone
on `K` whose leg at `⊤` is an isomorphism. If `K_i` and `K'_i` vanish for every integer `i ≤ a` and
the leg of `c` at every integer `j ≥ b` is an isomorphism, then the spectral object has convergence
bounds `a, b` in degree `n`. -/
theorem HasConvergenceBounds.of_cocone {K' : EInt ⥤ C} (e' : X.botFunctor (n + 1) ≅ K') {a b : ℤ}
    (hK : ∀ i : ℤ, i ≤ a → IsZero (K.obj i)) (hK' : ∀ i : ℤ, i ≤ a → IsZero (K'.obj i))
    (hc : ∀ j : ℤ, b ≤ j → IsIso (c.ι.app j)) : X.HasConvergenceBounds n a b where
  isZero_H i hi := (hK i hi).of_iso (e.app _)
  isZero_H_add_one i hi := (hK' i hi).of_iso (e'.app _)
  isIso_H_map j hj := by
    have := hc j hj
    have h := c.w (homOfLE (le_top : (j : EInt) ≤ ⊤))
    have : IsIso (K.map (homOfLE (le_top : (j : EInt) ≤ ⊤))) := IsIso.of_isIso_fac_right h
    exact (NatIso.isIso_map_iff e (homOfLE (le_top : (j : EInt) ≤ ⊤))).2 this

end CategoryTheory.Abelian.SpectralObject
