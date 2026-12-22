/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ClebschGordan
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The Clebsch–Gordan rule for `SL₂`

Over a field of characteristic zero, the tensor product of the representations `R_a` and `R_b` of
`SL₂` on the binary forms of degrees `a` and `b` is the direct sum of the `R_c` for
`c = a + b, a + b - 2, …, |a - b|`, each once. The isomorphism is in the monoidal category
`TauCeti.FGComoduleCat` of finite-dimensional comodules over the coordinate Hopf algebra of `SL₂`.

The exact sequence `0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0` of
`TauCeti.SpecialLinear.exact_binaryFormsDetMul_binaryFormsMul` splits, because `SL₂` is linearly
reductive in characteristic zero. The rule follows by induction, starting from `R_0 ⊗ R_b ≅ R_b` and
`R_a ⊗ R_0 ≅ R_a`.

## Main results

* `TauCeti.SpecialLinear.nonempty_tensor_binaryForms_succ_iso_biprod`:
  `R_(a+1) ⊗ R_(b+1) ≅ (R_a ⊗ R_b) ⊕ R_(a+b+2)`.
* `TauCeti.SpecialLinear.nonempty_tensor_binaryForms_iso_biproduct`: the Clebsch–Gordan rule.

## References

* W. Fulton, J. Harris, *Representation Theory*, Section 11.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] polynomialComodule Comodule.tensor

/-- The binary forms of degree `d` as an object of the category of finite-dimensional
representations of `SL₂`. -/
private noncomputable abbrev binaryFormsObj (d : ℕ) :
    FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2) :=
  FGComoduleCat.of (binaryForms k d)

variable {k} in
/-- A bijective morphism of representations is an isomorphism. -/
private noncomputable def isoOfBijective
    {M N : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)}
    (f : Comodule.Hom k (coordinateHopfAlgebra k 2) M N) (hf : Function.Bijective f) : M ≅ N :=
  FGComoduleCat.isoOfLinearEquiv (LinearEquiv.ofBijective f.toLinearMap hf) f.map_coact

/-- A surjective linear map between spaces of the same finite dimension is bijective. -/
private theorem bijective_of_surjective_of_finrank_eq {U W : Type*} [AddCommMonoid U] [Module k U]
    [Module.Finite k U] [AddCommMonoid W] [Module k W] [Module.Finite k W] {f : U →ₗ[k] W}
    (hf : Function.Surjective f) (h : Module.finrank k U = Module.finrank k W) :
    Function.Bijective f := by
  let _ : AddCommGroup U := Module.addCommMonoidToAddCommGroup k
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mpr hf, hf⟩

/-- When one of the degrees is zero, multiplication of binary forms is an isomorphism. -/
private theorem binaryFormsMul_bijective {a b : ℕ} (h : a = 0 ∨ b = 0) :
    Function.Bijective (binaryFormsMul k a b) := by
  have hs : Function.Surjective (binaryFormsMul k a b).toLinearMap := binaryFormsMul_surjective
  refine bijective_of_surjective_of_finrank_eq k hs ?_
  rw [Module.finrank_tensorProduct, finrank_binaryForms, finrank_binaryForms, finrank_binaryForms]
  rcases h with rfl | rfl <;> simp

variable [CharZero k]

/-- **The Clebsch–Gordan sequence splits in characteristic zero**:
`R_(a+1) ⊗ R_(b+1) ≅ (R_a ⊗ R_b) ⊕ R_(a+b+2)` as representations of `SL₂`. -/
theorem nonempty_tensor_binaryForms_succ_iso_biprod (a b : ℕ) :
    Nonempty ((FGComoduleCat.of (binaryForms k (a + 1)) ⊗ FGComoduleCat.of (binaryForms k (b + 1)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≅
      (FGComoduleCat.of (binaryForms k a) ⊗ FGComoduleCat.of (binaryForms k b)) ⊞
        FGComoduleCat.of (binaryForms k (a + 1 + (b + 1)))) := by
  let f : binaryFormsObj k a ⊗ binaryFormsObj k b ⟶
      binaryFormsObj k (a + 1) ⊗ binaryFormsObj k (b + 1) := ⟨binaryFormsDetMul k a b⟩
  let g : binaryFormsObj k (a + 1) ⊗ binaryFormsObj k (b + 1) ⟶
      binaryFormsObj k (a + 1 + (b + 1)) := ⟨binaryFormsMul k (a + 1) (b + 1)⟩
  have hex : Function.Exact f g := exact_binaryFormsDetMul_binaryFormsMul
  let S : ShortComplex (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
    ShortComplex.mk f g <| ConcreteCategory.hom_ext _ _ fun t ↦ by
      rw [ConcreteCategory.comp_apply]
      exact (binaryFormsMul_binaryFormsDetMul t).trans
        (FGComoduleCat.zero_apply (M := binaryFormsObj k a ⊗ binaryFormsObj k b)
          (N := binaryFormsObj k (a + 1 + (b + 1))) t).symm
  have hf : Mono S.f := ConcreteCategory.mono_of_injective f binaryFormsDetMul_injective
  have hg : Epi S.g := ConcreteCategory.epi_of_surjective g binaryFormsMul_surjective
  have hS : S.ShortExact := by
    refine { exact := ?_ }
    rw [← ShortComplex.exact_map_iff_of_faithful S
      (forget₂ (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) (ModuleCat.{u} k)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact hex
  obtain ⟨s⟩ := S.nonempty_splitting_of_isCompletelyReducible hS
    (((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2)).isCompletelyReducible)
  exact ⟨s.isoBinaryBiproduct⟩

/-- **The Clebsch–Gordan rule for `SL₂`.** Over a field of characteristic zero, the tensor product
of the binary forms of degrees `a` and `b` is, as a representation of `SL₂`, the direct sum of the
binary forms of degrees `a + b, a + b - 2, …, |a - b|`, each once. -/
theorem nonempty_tensor_binaryForms_iso_biproduct (a b : ℕ) :
    Nonempty ((FGComoduleCat.of (binaryForms k a) ⊗ FGComoduleCat.of (binaryForms k b) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≅
      ⨁ fun c : Fin (min a b + 1) ↦ FGComoduleCat.of (binaryForms k (a + b - 2 * (c : ℕ)))) := by
  -- When the smaller degree is zero there is one summand.
  have hzero {a b : ℕ} (h : a = 0 ∨ b = 0) :
      Nonempty (binaryFormsObj k a ⊗ binaryFormsObj k b ≅
        ⨁ fun c : Fin (min a b + 1) ↦ binaryFormsObj k (a + b - 2 * (c : ℕ))) := by
    have hmin : min a b = 0 := by omega
    rw [hmin]
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact ⟨isoOfBijective (M := binaryFormsObj k a ⊗ binaryFormsObj k b)
        (N := binaryFormsObj k (a + b)) (binaryFormsMul k a b) (binaryFormsMul_bijective k h) ≪≫
      eqToIso (congrArg (binaryFormsObj k) (by
        have := (default : Fin (0 + 1)).isLt
        omega)) ≪≫
      (biproductUniqueIso fun c : Fin (0 + 1) ↦ binaryFormsObj k (a + b - 2 * (c : ℕ))).symm⟩
  induction a generalizing b with
  | zero => exact hzero (.inl rfl)
  | succ a ih =>
    cases b with
    | zero => exact hzero (.inr rfl)
    | succ b =>
      obtain ⟨e⟩ := ih b
      obtain ⟨s⟩ := nonempty_tensor_binaryForms_succ_iso_biprod k a b
      rw [Nat.succ_min_succ]
      let F : Option (Fin (min a b + 1)) → FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)
        | none => binaryFormsObj k (a + 1 + (b + 1))
        | some c => binaryFormsObj k (a + b - 2 * (c : ℕ))
      refine ⟨s ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ biprod.braiding _ _ ≪≫
        (biproductOptionIso F).symm ≪≫ (biproduct.whiskerEquiv (finSuccEquiv _) fun c ↦ ?_).symm⟩
      refine Fin.cases ?_ (fun c ↦ ?_) c
      · exact Iso.refl _
      · refine eqToIso ?_
        rw [finSuccEquiv_succ]
        exact congrArg (binaryFormsObj k) (by rw [Fin.val_succ]; omega)

end TauCeti.SpecialLinear
