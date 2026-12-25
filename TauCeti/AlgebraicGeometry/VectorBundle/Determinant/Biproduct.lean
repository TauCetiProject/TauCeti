/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.LocallyConstantRank

/-!
# The determinant of a finite direct sum of vector bundles

The determinant of a finite direct sum of finite locally free sheaves is the tensor product of
their determinants: in the Picard group, `[det (E₁ ⊕ ⋯ ⊕ Eₙ)] = [det E₁] ⋯ [det Eₙ]`. The proof
is an induction on the number of summands, splitting off the first summand by the split short
exact sequence `0 → E₁ → E₁ ⊕ ⋯ ⊕ Eₙ → E₂ ⊕ ⋯ ⊕ Eₙ → 0` and applying the multiplicativity of the
determinant on extensions (`TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_shortExact`).
In particular the zero sheaf has trivial determinant.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_eq_one_of_isZero`: the zero sheaf has trivial
  determinant;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_of_iso_biproduct`: a finite locally free sheaf
  whose underlying sheaf of modules is a direct sum of a finite family of finite locally free
  sheaves `E₁, …, Eₙ` has determinant class `[det E₁] ⋯ [det Eₙ]`;
* `TauCeti.AlgebraicGeometry.LineBundleClass.mk_det_biproduct`: the same for the direct sum taken
  in the category of finite locally free sheaves.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16(d)
* [The Stacks Project, Tag 0FJB](https://stacks.math.columbia.edu/tag/0FJB)
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}}

/-- **The zero sheaf has trivial determinant.** If the underlying sheaf of modules of a finite
locally free sheaf `E` is zero, then `det E` is the trivial line-bundle class. -/
theorem mk_det_eq_one_of_isZero {E : FiniteLocallyFreeSheaf X} (hE : IsZero E.obj) :
    mk (det E) = 1 := by
  have h : (ShortComplex.mk (𝟙 E.obj) (𝟙 E.obj) (hE.eq_of_src _ _)).ShortExact :=
    ⟨ShortComplex.exact_of_isZero_X₂ _ hE⟩
  simpa using mk_det_of_shortExact h

/-- The case of `mk_det_of_iso_biproduct` with summands indexed by `Fin n`, proved by induction
on `n`. -/
private theorem mk_det_of_iso_biproduct_fin {n : ℕ} (F : Fin n → FiniteLocallyFreeSheaf X)
    {E : FiniteLocallyFreeSheaf X} (e : E.obj ≅ ⨁ fun i ↦ (F i).obj) :
    mk (det E) = ∏ i, mk (det (F i)) := by
  induction n generalizing E with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine mk_det_eq_one_of_isZero (IsZero.of_iso ?_ e)
    exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0)
  | succ n ih =>
    -- Split off the first summand: `0 → F 0 → E → F 1 ⊕ ⋯ ⊕ F n → 0` is split exact.
    let G : FiniteLocallyFreeSheaf X := ⨁ fun i : Fin n ↦ F i.succ
    let eG : G.obj ≅ ⨁ fun i : Fin n ↦ (F i.succ).obj :=
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapBiproduct _
    let p : (⨁ fun i ↦ (F i).obj) ⟶ ⨁ fun i : Fin n ↦ (F i.succ).obj :=
      biproduct.lift fun i ↦ biproduct.π _ i.succ
    let q : (⨁ fun i : Fin n ↦ (F i.succ).obj) ⟶ ⨁ fun i ↦ (F i).obj :=
      biproduct.desc fun i ↦ biproduct.ι (fun i ↦ (F i).obj) i.succ
    have hιp : biproduct.ι (fun i ↦ (F i).obj) 0 ≫ p = 0 :=
      biproduct.hom_ext _ _ fun i ↦ by
        simp [p, biproduct.ι_π_ne _ (Fin.succ_ne_zero i).symm]
    have hqp : q ≫ p = 𝟙 _ :=
      biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ by
        simp only [q, p, biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, biproduct.ι_π,
          Category.comp_id, Fin.succ_inj]
    have htotal : biproduct.π (fun i ↦ (F i).obj) 0 ≫ biproduct.ι (fun i ↦ (F i).obj) 0 + p ≫ q =
        𝟙 _ := by
      rw [← biproduct.total, Fin.sum_univ_succ, biproduct.lift_desc]
    let S := ShortComplex.mk (biproduct.ι (fun i ↦ (F i).obj) 0 ≫ e.inv) (e.hom ≫ p ≫ eG.inv)
      (by simp [reassoc_of% hιp])
    have hS : S.ShortExact := ShortComplex.Splitting.shortExact
      { r := e.hom ≫ biproduct.π _ 0
        s := eG.hom ≫ q ≫ e.inv
        f_r := by simp [S]
        s_g := by simp [S, reassoc_of% hqp]
        id := by
          simpa [S, Preadditive.comp_add, Preadditive.add_comp] using
            congrArg (fun φ ↦ e.hom ≫ φ ≫ e.inv) htotal }
    rw [mk_det_of_shortExact hS, ih _ eG, Fin.prod_univ_succ]

/-- **The determinant of a direct sum is the product of the determinants.** If the underlying
sheaf of modules of a finite locally free sheaf `E` is the direct sum of a finite family `F` of
finite locally free sheaves, then `[det E] = ∏ j, [det (F j)]` in the Picard group. -/
theorem mk_det_of_iso_biproduct {J : Type*} [Fintype J] (F : J → FiniteLocallyFreeSheaf X)
    {E : FiniteLocallyFreeSheaf X} (e : E.obj ≅ ⨁ fun j ↦ (F j).obj) :
    mk (det E) = ∏ j, mk (det (F j)) := by
  let σ := Fintype.equivFin J
  rw [mk_det_of_iso_biproduct_fin (fun i ↦ F (σ.symm i))
    (e ≪≫ biproduct.whiskerEquiv σ fun j ↦ eqToIso (by rw [Equiv.symm_apply_apply]))]
  exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl

/-- **The determinant of a finite direct sum of vector bundles.** For a finite family `F` of
finite locally free sheaves, `[det (⨁ F)] = ∏ i, [det (F i)]` in the Picard group. -/
@[simp]
theorem mk_det_biproduct {J : Type*} [Fintype J] (F : J → FiniteLocallyFreeSheaf X) :
    mk (det (⨁ F)) = ∏ j, mk (det (F j)) :=
  mk_det_of_iso_biproduct F ((Scheme.Modules.isFiniteLocallyFree X).ι.mapBiproduct F)

end TauCeti.AlgebraicGeometry.LineBundleClass
