/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Algebra.Homology.MixedComplex.Basic

/-!
# The negative cyclic complex of a mixed complex

For a mixed complex `(M, b, B)` and a formal variable `u` of homological degree `-2`, the
negative cyclic complex is `CC⁻(M) = (M⟦u⟧, b + u B)`: its term in degree `n` is the product
`∏_{i ≥ 0} M_{n + 2 i}`, the coefficient of `u ^ i` lying in `M_{n + 2 i}`. On a family
`(x_i)_i` the differential has `u ^ i`-coefficient `b x_i + B x_{i - 1}` (and `b x_0` for
`i = 0`). It squares to zero because `b² = 0`, `b B + B b = 0` and `B² = 0`. Its homology is the
negative cyclic homology `HC⁻_n(M)`.

The totalisation is a product, not a direct sum: for the mixed complex with `M_n = k` in every
degree and `b = B = 0`, the degree-zero term is `∏_{i ≥ 0} k`, which contains the family with
every coefficient `1`. A morphism of mixed complexes acts coefficientwise, since it commutes with
`b` and `B`; this makes `CC⁻` a functor.

The `(b, u B)` bicomplex is not a double complex in Mathlib's sense (its operators anticommute,
and the column of `u ^ i` is `M` shifted by `2 i`), so the product total complex
`HomologicalComplex₂.totalProduct` is not used; the product is formed directly in each degree.

## Main definitions

* `TauCeti.MixedComplex.negativeCyclic`: the negative cyclic complex `CC⁻(M)`, a chain complex
  indexed by `ℤ`, in a preadditive category with products indexed by `ℕ`.
* `TauCeti.MixedComplex.negativeCyclicMap`: the chain map induced by a morphism of mixed
  complexes.
* `TauCeti.MixedComplex.negativeCyclicFunctor`: `CC⁻` as a functor to chain complexes.

## Main results

* `TauCeti.MixedComplex.negativeCyclic_d_π_zero`,
  `TauCeti.MixedComplex.negativeCyclic_d_π_succ`: the coefficients of the differential.
* `TauCeti.MixedComplex.negativeCyclicMap_f_π`: the coefficients of an induced map.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Definition, p. 568.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 4.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `b B + B b = 0` with the indices given by equations: for `j = i - 1`, `j' = i + 1` and
`k = i`, the composite `b ≫ B` from `M_i` to `M_k` through `M_j` is minus `B ≫ b` through
`M_{j'}`. -/
lemma d_B_add_B_d_of_eq (M : MixedComplex C) {i j j' k : ℤ} (hj : j = i - 1)
    (hj' : j' = i + 1) (hk : k = i) :
    M.complex.d i j ≫ M.B j k + M.B i j' ≫ M.complex.d j' k = 0 := by
  subst hj hj' hk
  exact M.d_B_add_B_d _

variable [HasProductsOfShape ℕ C] (M : MixedComplex C)

/-- The term `∏_{i ≥ 0} M_{n + 2 i}` of the negative cyclic complex in degree `n`. -/
noncomputable abbrev negativeCyclicX (n : ℤ) : C :=
  ∏ᶜ fun i : ℕ ↦ M.complex.X (n + 2 * i)

/-- The `u ^ i`-coefficient of the differential `b + u B` from degree `n` to degree `m`:
`b x_0` for `i = 0` and `b x_i + B x_{i - 1}` for `i ≥ 1`. -/
noncomputable def negativeCyclicDCoeff (n m : ℤ) :
    (i : ℕ) → (M.negativeCyclicX n ⟶ M.complex.X (m + 2 * i))
  | 0 => Pi.π _ 0 ≫ M.complex.d _ _
  | i + 1 => Pi.π _ (i + 1) ≫ M.complex.d _ _ + Pi.π _ i ≫ M.B _ _

/-- The **negative cyclic complex** `CC⁻(M) = (M⟦u⟧, b + u B)` of a mixed complex, with `u` of
degree `-2`: the product totalisation `∏_{i ≥ 0} M_{n + 2 i}` in degree `n` (Loday and Quillen,
Definition, p. 568). -/
noncomputable def negativeCyclic : ChainComplex C ℤ where
  X := M.negativeCyclicX
  d n m := Pi.lift (M.negativeCyclicDCoeff n m)
  shape n m h := by
    simp only [ComplexShape.down_Rel] at h
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i
    · rw [Pi.lift_comp_π, zero_comp, negativeCyclicDCoeff,
        M.complex.shape _ _ (by simp only [ComplexShape.down_Rel]; omega), comp_zero]
    · rw [Pi.lift_comp_π, zero_comp, negativeCyclicDCoeff,
        M.complex.shape _ _ (by simp only [ComplexShape.down_Rel]; omega),
        M.shape_B _ _ (by omega), comp_zero, comp_zero, add_zero]
  d_comp_d' n m l hnm hml := by
    simp only [ComplexShape.down_Rel] at hnm hml
    subst hnm hml
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | _ | i <;>
      simp only [negativeCyclicDCoeff, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Preadditive.comp_add,
        Preadditive.add_comp, Category.assoc, HomologicalComplex.d_comp_d, B_B, comp_zero,
        zero_comp, zero_add, add_zero]
    all_goals
      rw [← Preadditive.comp_add, add_comm (M.B _ _ ≫ _), M.d_B_add_B_d_of_eq ?_ ?_ ?_,
        comp_zero] <;> omega

/-- The term of `CC⁻(M)` in degree `n` is `∏_{i ≥ 0} M_{n + 2 i}`. -/
lemma negativeCyclic_X (n : ℤ) :
    M.negativeCyclic.X n = ∏ᶜ fun i : ℕ ↦ M.complex.X (n + 2 * i) :=
  (rfl)

/-- The `u ^ 0`-coefficient of the differential of `CC⁻(M)` is `b x_0`. -/
@[simp, reassoc]
lemma negativeCyclic_d_π_zero (n m : ℤ) :
    M.negativeCyclic.d n m ≫
        (Pi.π (fun i : ℕ ↦ M.complex.X (m + 2 * i)) 0 : M.negativeCyclic.X m ⟶ _) =
      Pi.π (fun i : ℕ ↦ M.complex.X (n + 2 * i)) 0 ≫ M.complex.d _ _ :=
  Pi.lift_comp_π _ _

/-- The `u ^ (i + 1)`-coefficient of the differential of `CC⁻(M)` is `b x_{i + 1} + B x_i`. -/
@[simp, reassoc]
lemma negativeCyclic_d_π_succ (n m : ℤ) (i : ℕ) :
    M.negativeCyclic.d n m ≫
        (Pi.π (fun i : ℕ ↦ M.complex.X (m + 2 * i)) (i + 1) : M.negativeCyclic.X m ⟶ _) =
      Pi.π (fun i : ℕ ↦ M.complex.X (n + 2 * i)) (i + 1) ≫ M.complex.d _ _ +
        Pi.π (fun i : ℕ ↦ M.complex.X (n + 2 * i)) i ≫ M.B _ _ :=
  Pi.lift_comp_π _ _

variable {M} {N P : MixedComplex C}

/-- The chain map `CC⁻(M) ⟶ CC⁻(N)` induced by a morphism of mixed complexes, acting on each
coefficient. -/
noncomputable def negativeCyclicMap (f : M ⟶ N) : M.negativeCyclic ⟶ N.negativeCyclic where
  f n := Limits.Pi.map fun i : ℕ ↦ f.hom.f (n + 2 * i)
  comm' n m _ := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rcases i with _ | i
    · simp [negativeCyclic, negativeCyclicDCoeff]
    · simp [negativeCyclic, negativeCyclicDCoeff, Preadditive.add_comp, Preadditive.comp_add]

/-- The coefficients of the chain map induced by a morphism of mixed complexes. -/
@[simp, reassoc]
lemma negativeCyclicMap_f_π (f : M ⟶ N) (n : ℤ) (i : ℕ) :
    (negativeCyclicMap f).f n ≫
        (Pi.π (fun i : ℕ ↦ N.complex.X (n + 2 * i)) i : N.negativeCyclic.X n ⟶ _) =
      Pi.π (fun i : ℕ ↦ M.complex.X (n + 2 * i)) i ≫ f.hom.f (n + 2 * i) :=
  Limits.Pi.map_π (fun i : ℕ ↦ f.hom.f (n + 2 * i)) i

/-- The identity of a mixed complex induces the identity of `CC⁻`. -/
@[simp]
lemma negativeCyclicMap_id : negativeCyclicMap (𝟙 M) = 𝟙 M.negativeCyclic := by
  ext n : 1
  exact Limits.Pi.map_id

/-- `CC⁻` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma negativeCyclicMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    negativeCyclicMap (f ≫ g) = negativeCyclicMap f ≫ negativeCyclicMap g := by
  ext n : 1
  exact (Limits.Pi.map_comp_map (fun i : ℕ ↦ f.hom.f (n + 2 * i))
    fun i ↦ g.hom.f (n + 2 * i)).symm

variable (C) in
/-- The negative cyclic complex as a functor from mixed complexes to chain complexes. -/
@[simps]
noncomputable def negativeCyclicFunctor : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.negativeCyclic
  map f := negativeCyclicMap f

end MixedComplex

end TauCeti
