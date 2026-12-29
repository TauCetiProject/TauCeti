/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.Algebra.Homology.Ext.Efface
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Effacing morphisms from an object placed in one degree

Let `P` and `T` be properties of objects of an abelian category `C`, with `T` closed under
isomorphisms and containing zero. Suppose that `P` effaces `Ext` with coefficients in `T`
(`CategoryTheory.ObjectProperty.EffacesExt`): every class in `Extⁿ⁺¹(X, Y)`, with `X` in `P` and `Y`
in `T`, pulls back to zero along an epimorphism `Z ⟶ X` from an object `Z` of `P`.

This file extends the property from `Ext` to the derived category `D(C)`, by induction on the number
of nonzero cohomology objects. Write `X[-m]` for `X` placed in degree `m`.

## Main results

* `CategoryTheory.ObjectProperty.EffacesExt.exists_epi_singleFunctor_map_comp_eq_zero`: let `K` be a
  bounded object of `D(C)` with cohomology in `T` and in degrees `< m`. Every morphism `X[-m] ⟶ K`
  with `X` in `P` vanishes after composition with `Z[-m] ⟶ X[-m]`, for some epimorphism `Z ⟶ X` from
  an object of `P`.
* `CategoryTheory.ObjectProperty.EffacesExt.exists_epi_homologyFunctor_map`: let `K` be a bounded
  object of `D(C)` with cohomology in `T` and in degrees `≤ m`. If `Hᵐ(K)` is a quotient of an
  object of `P`, then some morphism `Z[-m] ⟶ K` with `Z` in `P` is an epimorphism on `Hᵐ`.

## References

* [The Stacks Project, Tag 0F8E](https://stacks.math.columbia.edu/tag/0F8E), where the argument is
  carried out for vector bundles and quasi-coherent sheaves.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory Abelian

universe w w' v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace EffacesExt

variable [HasExt.{w} C] {P T : ObjectProperty C}

variable [HasDerivedCategory.{w'} C]

/-- The case of an object placed in one degree of
`EffacesExt.exists_epi_singleFunctor_map_comp_eq_zero`: a morphism `X[-m] ⟶ Y[-b]` with `b < m` is a
class of degree `m - b`. -/
private theorem exists_epi_singleFunctor_map_comp_eq_zero_of_single (h : P.EffacesExt T) {X Y : C}
    (hX : P X) (hY : T Y) {b m : ℤ} (hbm : b < m)
    (x : (singleFunctor C m).obj X ⟶ (singleFunctor C b).obj Y) :
    ∃ (Z : C) (f : Z ⟶ X), P Z ∧ Epi f ∧ (singleFunctor C m).map f ≫ x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = b + (n + 1 : ℕ) := ⟨(m - b - 1).toNat, by lia⟩
  -- Shifting by `m` turns `x` into a morphism `X[0] ⟶ Y[0]⟦n + 1⟧`.
  let m := b + (n + 1 : ℕ)
  let e₁ := (singleFunctors C).shiftIso m 0 m (add_zero m)
  let e₂ := (singleFunctors C).shiftIso m (-(n + 1 : ℕ)) b (by lia)
  let e₃ := (singleFunctors C).shiftIso (n + 1 : ℕ) (-(n + 1 : ℕ)) 0 (by lia)
  obtain ⟨y, hy⟩ := Ext.homEquiv.surjective
    (e₁.inv.app X ≫ x⟦m⟧' ≫ e₂.hom.app Y ≫ e₃.inv.app Y)
  obtain ⟨Z, f, hZ, hf, hfy⟩ := effacesExt_iff.1 h hX hY n y
  refine ⟨Z, f, hZ, hf, (shiftFunctor (DerivedCategory C) m).map_injective ?_⟩
  have h₀ : (singleFunctor C 0).map f ≫ e₁.inv.app X ≫ x⟦m⟧' ≫ e₂.hom.app Y ≫ e₃.inv.app Y = 0 := by
    have := congrArg Ext.hom hfy
    rwa [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.zero_hom, Ext.hom, hy] at this
  have h₁ := e₁.inv.naturality_assoc f (x⟦m⟧' ≫ e₂.hom.app Y ≫ e₃.inv.app Y)
  rw [← cancel_mono (e₂.hom.app Y ≫ e₃.inv.app Y), ← cancel_epi (e₁.inv.app Z), Functor.map_comp,
    Functor.map_zero, zero_comp, comp_zero, Category.assoc]
  exact h₁.symm.trans h₀

variable [T.IsClosedUnderIsomorphisms] [T.ContainsZero]

/-- **Effacement in the derived category.** Suppose that `P` effaces `Ext` with coefficients in
`T`. Let `K` be an object of `D(C)` with cohomology in `T`, concentrated in finitely many degrees,
all of them `< m`. Then every morphism to `K` from an object `X` of `P` placed in degree `m`
vanishes on some object `Z` of `P` with an epimorphism `Z ⟶ X`. -/
theorem exists_epi_singleFunctor_map_comp_eq_zero (h : P.EffacesExt T) {K : DerivedCategory C}
    (hK : homologyIn T K) {a n m : ℤ} [K.IsGE a] [K.IsLE n] (hnm : n < m) {X : C} (hX : P X)
    (x : (singleFunctor C m).obj X ⟶ K) :
    ∃ (Z : C) (f : Z ⟶ X), P Z ∧ Epi f ∧ (singleFunctor C m).map f ≫ x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n < a + k := ⟨(n + 1 - a).toNat, by lia⟩
  induction k generalizing a K X with
  | zero => exact ⟨X, 𝟙 X, hX, inferInstance,
      (TStructure.t.isZero K n a (by simpa using hk)).eq_of_tgt _ _⟩
  | succ k ih =>
    by_cases han : n < a
    · exact ih (a := a) hK hX x (by lia)
    -- First kill the image of `x` in the truncation `τ_{≥ a + 1} K`.
    obtain ⟨Z₁, f₁, hZ₁, _, h₁⟩ := ih (K := (TStructure.t.truncGE (a + 1)).obj K) (a := a + 1)
      (homologyIn_truncGE_obj hK _) hX (x ≫ (TStructure.t.truncGEπ (a + 1)).app K)
      (by push_cast at hk; lia)
    -- What remains is a morphism to the lowest cohomology object of `K`.
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _
      (TStructure.t.triangleLTGE_distinguished (a + 1) K) ((singleFunctor C m).map f₁ ≫ x)
      ((Category.assoc _ _ _).trans h₁)
    let e := isoSingleFunctorHomology ((TStructure.t.truncLT (a + 1)).obj K) a
    obtain ⟨Z, f, hZ, _, h₂⟩ := h.exists_epi_singleFunctor_map_comp_eq_zero_of_single hZ₁
      ((homologyIn_iff _).1 (homologyIn_truncLE_obj hK a) a) (show a < m by lia) (y ≫ e.hom)
    refine ⟨Z, f ≫ f₁, hZ, epi_comp _ _, ?_⟩
    rw [Functor.map_comp, Category.assoc, hy, ← Category.assoc,
      (cancel_mono e.hom).1 ((Category.assoc _ _ _).trans (h₂.trans zero_comp.symm)), zero_comp]

/-- **Generating the top cohomology.** Suppose that `P` effaces `Ext` with coefficients in `T`. Let
`K` be an object of `D(C)` with cohomology in `T`, concentrated in finitely many degrees, all of
them `≤ m`. If `Hᵐ(K)` is a quotient of an object of `P`, then there is a morphism to `K` from an
object of `P` placed in degree `m` which is an epimorphism on `Hᵐ`. -/
theorem exists_epi_homologyFunctor_map (h : P.EffacesExt T) {K : DerivedCategory C}
    (hK : homologyIn T K) {a m : ℤ} [K.IsGE a] [K.IsLE m] {X : C} (hX : P X)
    (p : X ⟶ (homologyFunctor C m).obj K) [Epi p] :
    ∃ (Z : C) (φ : (singleFunctor C m).obj Z ⟶ K), P Z ∧ Epi ((homologyFunctor C m).map φ) := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by lia⟩
  let H := homologyFunctor C (l + 1)
  have := isIso_homologyFunctor_map_truncGEπ_app K (le_refl (l + 1))
  let e := isoSingleFunctorHomology ((TStructure.t.truncGE (l + 1)).obj K) (l + 1)
  let q : X ⟶ H.obj ((TStructure.t.truncGE (l + 1)).obj K) :=
    p ≫ H.map ((TStructure.t.truncGEπ (l + 1)).app K)
  -- The obstruction to lifting `q` to `K` is a morphism to `(τ_{≤ l} K)⟦1⟧`.
  let L := (TStructure.t.truncLT (l + 1)).obj K
  have hL : homologyIn T L := homologyIn_truncLE_obj hK l
  have := TStructure.t.isLE_shift L l 1 (l - 1)
  have := TStructure.t.isGE_shift L a 1 (a - 1)
  obtain ⟨Z, f, hZ, _, hf⟩ := h.exists_epi_singleFunctor_map_comp_eq_zero
    ((homologyIn T).le_shift (1 : ℤ) L hL) (a := a - 1)
    (show l - 1 < l + 1 by lia) hX
    ((singleFunctor C (l + 1)).map q ≫ e.inv ≫ (TStructure.t.truncGEδLT (l + 1)).app K)
  obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₃ _ (TStructure.t.triangleLTGE_distinguished (l + 1) K)
    ((singleFunctor C (l + 1)).map f ≫ (singleFunctor C (l + 1)).map q ≫ e.inv)
    ((Category.assoc _ _ _).trans ((congrArg _ (Category.assoc _ _ _)).trans hf))
  have hφ' : H.map φ ≫ H.map ((TStructure.t.truncGEπ (l + 1)).app K) =
      H.map ((singleFunctor C (l + 1)).map (f ≫ q)) ≫ H.map e.inv := by
    rw [← H.map_comp, ← H.map_comp, (singleFunctor C (l + 1)).map_comp]
    exact congrArg H.map (hφ.symm.trans (Category.assoc _ _ _).symm)
  have : Epi (H.map ((singleFunctor C (l + 1)).map (f ≫ q))) :=
    ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (singleFunctorCompHomologyFunctorIso C (l + 1))).app (Arrow.mk (f ≫ q)))).2
      (inferInstanceAs (Epi (f ≫ p ≫ H.map _)))
  refine ⟨Z, φ, hZ, ?_⟩
  have : Epi (H.map φ ≫ H.map ((TStructure.t.truncGEπ (l + 1)).app K)) := by
    rw [hφ']
    infer_instance
  exact (epi_comp_iff_of_isIso _ _).1 this

end EffacesExt

end CategoryTheory.ObjectProperty
