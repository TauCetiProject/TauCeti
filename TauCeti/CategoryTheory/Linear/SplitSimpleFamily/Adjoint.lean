/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily

/-!
# Right adjoints of functors out of a category with a finite split simple family

Let `S : ι → C` be a split simple family in an `R`-linear category, with `ι` finite, and let
`F : C ⥤ D` be an `R`-linear functor such that the modules `F.obj (S i) ⟶ Y` are free of finite
rank. Then `F` has a right adjoint. The proof represents the morphisms from the values of `F` to `Y`
by the biproduct of one copy of `S i` for each element of a basis of `F.obj (S i) ⟶ Y`: by
`TauCeti.IsSplitSimpleFamily.bijective_map_comp` the universal property only has to be checked on
the members of the family.

No abelian structure is needed. The hypothesis on `F.obj (S i) ⟶ Y` holds whenever `D` has a split
simple family too, by `TauCeti.IsSplitSimpleFamily.moduleFree_hom` and
`TauCeti.IsSplitSimpleFamily.moduleFinite_hom`. For right exact functors between finite abelian
linear categories over a field see
`TauCeti.IsFiniteLinear.isLeftAdjoint_of_preservesFiniteColimits`.

## Main declarations

* `TauCeti.IsSplitSimpleFamily.isLeftAdjoint`: existence of the right adjoint.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §1.8
-/

public section

open CategoryTheory CategoryTheory.Limits Module

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [HasFiniteBiproducts C] {ι : Type*} {S : ι → C} (hS : IsSplitSimpleFamily R S)
  {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
include hS

variable [Linear R D] [F.Linear R] [Finite ι]

/-- If the modules `F.obj (S i) ⟶ Y` are free of finite rank, there is a morphism `ε : F.obj X ⟶ Y`
that induces bijections on the morphisms from the members of the family. -/
private theorem exists_bijective_map_comp (Y : D) [∀ i, Module.Free R (F.obj (S i) ⟶ Y)]
    [∀ i, Module.Finite R (F.obj (S i) ⟶ Y)] :
    ∃ (X : C) (ε : F.obj X ⟶ Y), ∀ i, Function.Bijective fun g : S i ⟶ X ↦ F.map g ≫ ε := by
  classical
  let κ (i : ι) := Free.ChooseBasisIndex R (F.obj (S i) ⟶ Y)
  let b (i : ι) : Basis (κ i) R (F.obj (S i) ⟶ Y) := Free.chooseBasis R _
  have := Fintype.ofFinite ι
  let P (a : Σ i, κ i) : C := S a.1
  let ε : F.obj (⨁ P) ⟶ Y := ∑ a, F.map (biproduct.π P a) ≫ b a.1 a.2
  -- The value of the map on a combination of the inclusions of the copies of `S i`.
  have hval (i : ι) (c : κ i → R) :
      F.map (∑ j, c j • biproduct.ι P ⟨i, j⟩) ≫ ε = ∑ j, c j • b i j := by
    have hι (a : Σ i, κ i) : F.map (biproduct.ι P a) ≫ ε = b a.1 a.2 := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single a (fun a' _ ha ↦ ?_) (by simp),
        ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
      rw [← F.map_comp_assoc, biproduct.ι_π_ne _ ha.symm, F.map_zero, zero_comp]
    simp only [F.map_sum, F.map_smul, Preadditive.sum_comp, Linear.smul_comp, hι]
  -- Every morphism from `S i` is such a combination.
  have hcomb (i : ι) (g : S i ⟶ ⨁ P) : ∃ c : κ i → R, ∑ j, c j • biproduct.ι P ⟨i, j⟩ = g := by
    let c (j : κ i) : R :=
      homPairingOfBijective (hS.bijective_algebraMap i) _ g (biproduct.π P ⟨i, j⟩)
    have hc (j : κ i) : g ≫ biproduct.π P ⟨i, j⟩ = c j • 𝟙 (S i) :=
      (homPairingOfBijective_smul_id _ _).symm
    refine ⟨c, ?_⟩
    conv_rhs => rw [← Category.comp_id g, ← biproduct.total, Preadditive.comp_sum,
      Fintype.sum_sigma]
    rw [Fintype.sum_eq_single i fun i' hi ↦ Finset.sum_eq_zero fun j _ ↦ ?_]
    · simp [reassoc_of% hc, P]
    · rw [← Category.assoc, hS.homOrthogonal.eq_zero hi.symm (g ≫ biproduct.π P ⟨i', j⟩), zero_comp]
  refine ⟨⨁ P, ε, fun i ↦ ⟨fun g g' h ↦ ?_, fun t ↦ ⟨_, (hval i _).trans ((b i).sum_repr t)⟩⟩⟩
  obtain ⟨c, rfl⟩ := hcomb i g
  obtain ⟨c', rfl⟩ := hcomb i g'
  simp only [hval] at h
  rw [funext (Fintype.linearIndependent_iffₛ.1 (b i).linearIndependent c c' h)]

/-- **Existence of a right adjoint.** An `R`-linear functor `F` out of a category with a finite
split simple family `S` has a right adjoint if the modules `F.obj (S i) ⟶ Y` are free of finite
rank. -/
theorem isLeftAdjoint [∀ i Y, Module.Free R (F.obj (S i) ⟶ Y)]
    [∀ i Y, Module.Finite R (F.obj (S i) ⟶ Y)] : F.IsLeftAdjoint := by
  choose G ε hε using fun Y ↦ hS.exists_bijective_map_comp F Y
  let e (X : C) (Y : D) : (X ⟶ G Y) ≃ (F.obj X ⟶ Y) :=
    Equiv.ofBijective (fun g ↦ F.map g ≫ ε Y) (hS.bijective_map_comp F (ε Y) (hε Y) X)
  exact (Adjunction.adjunctionOfEquivRight (G_obj := G) (fun X Y ↦ (e X Y).symm)
    (fun X' X Y f g ↦ by
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, F.map_comp, Category.assoc]
      exact congrArg _ (Equiv.apply_symm_apply (e X Y) g).symm)).isLeftAdjoint

end TauCeti.IsSplitSimpleFamily
