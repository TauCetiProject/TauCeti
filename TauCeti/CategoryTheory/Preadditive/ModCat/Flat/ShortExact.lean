/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits

/-!
# Flatness in short exact sequences of modules over preadditive categories

If the last term of a short exact sequence is flat, the first term is flat if and only if
the middle term is flat. This is the equational form of Mitchell's Corollary 10.4b for
contravariant functors, using the flatness criterion of Oberst and Röhrl's Theorem 3.2 (4).
The argument works in independent object, morphism and value universes.

In the same way, for an exact sequence `X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` with `X₃` flat and a left ideal `I`
of `C`, the image of `X₁` meets `I · X₂` exactly in the image of `I · X₁`
(`CategoryTheory.ShortComplex.Exact.modCat_range_inf_smul_eq`). This is a categorical form of the
formula `K ∩ F𝔄 = K𝔄` in Lam's Proposition (4.14), stated there for a flat quotient `F ⧸ K` of a
flat module `F`; the formula only needs flatness of the quotient.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, Corollary 10.4b.
* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  Theorem 3.2.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  (4.14), p. 126.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

section

variable {S : ShortComplex (ModCat.{w} C)}
  (hinj : ∀ X : C, Function.Injective (S.f.hom.app (op X)))
  (hsurj : ∀ X : C, Function.Surjective (S.g.hom.app (op X)))
  (hex : ∀ X : C, Function.Exact (S.f.hom.app (op X)) (S.g.hom.app (op X)))

include hsurj hex in
/-- A relation in `X₂` whose image in the flat module `X₃` vanishes differs from a trivial relation
of `X₂` by elements coming from `X₁`. -/
private theorem exists_isTrivialRelation_of_flat_quotient [S.X₃.Flat] {X : C} {n : ℕ}
    {Y : Fin n → C} (β : ∀ j, X ⟶ Y j) (y : ∀ j, S.X₂.obj.obj (op (Y j)))
    (h : ∑ j, S.X₃.obj.map (β j).op (S.g.hom.app (op (Y j)) (y j)) = 0) :
    ∃ (y' : ∀ j, S.X₂.obj.obj (op (Y j))) (a : ∀ j, S.X₁.obj.obj (op (Y j))),
      S.X₂.IsTrivialRelation β y' ∧ ∀ j, S.f.hom.app (op (Y j)) (a j) = y j - y' j := by
  obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp (Flat.isTrivialRelation β _ h)
  choose lift hlift using fun i ↦ hsurj (Z i) (z i)
  let y' (j : Fin n) := ∑ i, S.X₂.obj.map (α i j).op (lift i)
  -- Removing the lifted trivial relation leaves a relation in the kernel.
  have hker (j : Fin n) : S.g.hom.app (op (Y j)) (y j - y' j) = 0 := by
    simp only [map_sub, y', map_sum, S.g.hom.naturality_apply, hlift, hy j, sub_self]
  choose a ha using fun j ↦ (hex (Y j) _).1 (hker j)
  exact ⟨y', a, isTrivialRelation_def.mpr ⟨m, Z, lift, α, fun _ ↦ rfl, hα⟩, ha⟩

include hinj hsurj hex in
private theorem flat_middle [S.X₁.Flat] [S.X₃.Flat] : S.X₂.Flat where
  isTrivialRelation {X n Y} β y h := by
    have hquot : ∑ j, S.X₃.obj.map (β j).op (S.g.hom.app (op (Y j)) (y j)) = 0 := by
      simpa only [map_sum, S.g.hom.naturality_apply, map_zero] using
        congrArg (S.g.hom.app (op X)) h
    obtain ⟨y', a, h', ha⟩ := exists_isTrivialRelation_of_flat_quotient hsurj hex β y hquot
    obtain ⟨m, Z, lift, α, hy', hα⟩ := isTrivialRelation_def.mp h'
    have hrel : ∑ j, S.X₁.obj.map (β j).op (a j) = 0 := by
      apply hinj X
      simp only [map_sum, S.f.hom.naturality_apply, ha, map_sub, Finset.sum_sub_distrib,
        h, h'.sum_eq_zero, sub_self, map_zero]
    obtain ⟨m', Z', a', α', ha', hα'⟩ :=
      isTrivialRelation_def.mp (Flat.isTrivialRelation β a hrel)
    let Witness := Σ W : C, S.X₂.obj.obj (op W) × (∀ j, Y j ⟶ W)
    let fromKernel (i : Fin m') : Witness := ⟨Z' i, S.f.hom.app (op (Z' i)) (a' i), α' i⟩
    let fromQuotient (i : Fin m) : Witness := ⟨Z i, lift i, α i⟩
    let witnesses := Fin.append fromKernel fromQuotient
    let eval (j : Fin n) (d : Witness) := S.X₂.obj.map (d.2.2 j).op d.2.1
    let annihilates (d : Witness) := ∑ j, β j ≫ d.2.2 j = 0
    refine isTrivialRelation_def.mpr
      ⟨m' + m, fun i ↦ (witnesses i).1, fun i ↦ (witnesses i).2.1,
        fun i ↦ (witnesses i).2.2, ?_, ?_⟩
    · intro j
      have hsum : y j - y' j = ∑ i, eval j (fromKernel i) := by
        simpa only [ha j, map_sum, S.f.hom.naturality_apply] using
          congrArg (S.f.hom.app (op (Y j))) (ha' j)
      calc
        y j = (∑ i, eval j (fromKernel i)) + ∑ i, eval j (fromQuotient i) :=
          (sub_eq_iff_eq_add.mp hsum).trans (congrArg (_ + ·) (hy' j))
        _ = ∑ i, eval j (witnesses i) := by
          simp only [Fin.sum_univ_add, witnesses, Fin.append_left, Fin.append_right]
    · refine Fin.addCases (motive := fun i ↦ annihilates (witnesses i)) ?_ ?_
      · simpa only [witnesses, Fin.append_left] using hα'
      · simpa only [witnesses, Fin.append_right] using hα

include hinj hsurj hex in
private theorem flat_left [S.X₂.Flat] [S.X₃.Flat] : S.X₁.Flat where
  isTrivialRelation {X n Y} β y h := by
    have hmid : ∑ j, S.X₂.obj.map (β j).op (S.f.hom.app (op (Y j)) (y j)) = 0 := by
      simpa only [map_sum, S.f.hom.naturality_apply, map_zero] using
        congrArg (S.f.hom.app (op X)) h
    obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp (Flat.isTrivialRelation β _ hmid)
    -- The images of the middle-term witnesses satisfy all the rows of α in the quotient.
    have hquot (j : Fin n) : ∑ i, S.X₃.obj.map (α i j).op (S.g.hom.app (op (Z i)) (z i)) = 0 := by
      simpa only [map_sum, S.g.hom.naturality_apply, (hex (Y j)).apply_apply_eq_zero] using
        (congrArg (S.g.hom.app (op (Y j))) (hy j)).symm
    obtain ⟨k, W, t, γ, hz, hγ⟩ :=
      Flat.exists_factorization_of_sum_eq_zero (fun j i ↦ α i j) _ hquot
    choose lift hlift using fun l ↦ hsurj (W l) (t l)
    let z' (i : Fin m) := ∑ l, S.X₂.obj.map (γ l i).op (lift l)
    have hzero (j : Fin n) : ∑ i, S.X₂.obj.map (α i j).op (z' i) = 0 :=
      (isTrivialRelation_def.mpr ⟨k, W, lift, γ, fun _ ↦ rfl, hγ j⟩ :
        S.X₂.IsTrivialRelation (fun i ↦ α i j) z').sum_eq_zero
    have hker (i : Fin m) : S.g.hom.app (op (Z i)) (z i - z' i) = 0 := by
      simp only [map_sub, z', map_sum, S.g.hom.naturality_apply, hlift, hz i, sub_self]
    choose a ha using fun i ↦ (hex (Z i) _).1 (hker i)
    refine isTrivialRelation_def.mpr ⟨m, Z, a, α, fun j ↦ hinj (Y j) ?_, hα⟩
    simp only [map_sum, S.f.hom.naturality_apply, ha, map_sub, Finset.sum_sub_distrib,
      hzero j, sub_zero, hy j]

end

/-- An exact sequence of modules is exact at every object. -/
private theorem function_exact_hom_app {S : ShortComplex (ModCat.{w} C)} (hS : S.Exact) (X : C) :
    Function.Exact (S.f.hom.app (op X)) (S.g.hom.app (op X)) :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (hS.map
    ((additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)))

/-- In a short exact sequence of modules over a preadditive category, if the last term is flat,
the middle term is flat if and only if the first term is flat. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.modCat_flat_iff
    {S : ShortComplex (ModCat.{w} C)} (hS : S.ShortExact) [S.X₃.Flat] : S.X₂.Flat ↔ S.X₁.Flat := by
  have h (X : C) := hS.map_of_exact
    ((additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X))
  have hinj (X : C) : Function.Injective (S.f.hom.app (op X)) :=
    (AddCommGrpCat.mono_iff_injective _).1 (h X).mono_f
  have hsurj (X : C) : Function.Surjective (S.g.hom.app (op X)) :=
    (AddCommGrpCat.epi_iff_surjective _).1 (h X).epi_g
  have hex := function_exact_hom_app hS.exact
  exact ⟨fun _ ↦ flat_left hinj hsurj hex, fun _ ↦ flat_middle hinj hsurj hex⟩

/-- **Ideal multiples and flat quotients.** Let `X₁ ⟶ X₂ ⟶ X₃` be exact, with `X₂ ⟶ X₃` an
epimorphism and `X₃` flat. For every left ideal `I` of `C`, the elements of the image of `X₁`
that lie in `I · X₂` are exactly the images of the elements of `I · X₁`. -/
theorem _root_.CategoryTheory.ShortComplex.Exact.modCat_range_inf_smul_eq
    {S : ShortComplex (ModCat.{w} C)} (hS : S.Exact) [Epi S.g] [S.X₃.Flat]
    (I : LeftMorphismIdeal C) :
    Submodule.range S.f ⊓ I.smul S.X₂ = Submodule.range ((I.smul S.X₁).ι ≫ S.f) := by
  refine le_antisymm ?_ (le_inf (Submodule.range_comp_le _ _) (I.range_smul_ι_comp_le S.f))
  have hex := function_exact_hom_app hS
  rintro ⟨X⟩ x ⟨hfx, hx⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_range _).1 hfx
  obtain ⟨n, Y, f, y, hf, hy⟩ := (I.mem_smul_iff_exists_sum S.X₂).1 hx
  let β (j : Fin n) : X ⟶ (Y j).unop := (f j).unop
  -- The images of the `y j` in the flat module `X₃` satisfy a relation.
  have hrel : ∑ j, S.X₃.obj.map (β j).op (S.g.hom.app (Y j) (y j)) = 0 := by
    rw [← map_relation_sum S.g β y]
    exact hy.symm ▸ (hex _).apply_apply_eq_zero a
  obtain ⟨y', b, h', hb⟩ := exists_isTrivialRelation_of_flat_quotient
    (fun X ↦ surjective_hom_app_of_epi S.g (op X)) hex β y hrel
  let c : (I.smul S.X₁).toModCat.obj.obj (op X) :=
    ⟨∑ j, S.X₁.obj.map (f j) (b j), (I.mem_smul_iff_exists_sum S.X₁).2 ⟨n, Y, f, b, hf, rfl⟩⟩
  refine (Submodule.mem_range _).2 ⟨c, (Submodule.ι_comp_hom_app_apply _ _ _ c).trans ?_⟩
  simp only [c, map_sum, S.f.hom.naturality_apply, hb, map_sub, Finset.sum_sub_distrib, hy]
  rw [show ∑ j, S.X₂.obj.map (f j) (y' j) = 0 from h'.sum_eq_zero, sub_zero]

end TauCeti.ModCat
