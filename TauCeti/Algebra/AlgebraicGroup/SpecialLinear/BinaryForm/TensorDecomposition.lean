/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.ClebschGordan
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LinearlyReductive
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The Clebsch–Gordan rule for `SL₂`

Over a field of characteristic zero, the tensor product of the representations `R_a` and `R_b` of
`SL₂` on the binary forms of degrees `a` and `b` is the direct sum of the `R_c` for
`c = a + b, a + b - 2, …, |a - b|`, each once. The isomorphism is in the monoidal category
`TauCeti.FGComoduleCat` of finite-dimensional comodules over the coordinate Hopf algebra of `SL₂`.

The exact sequence `0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0` of
`TauCeti.SpecialLinear.exact_binaryFormsDetMulHom_binaryFormsMulHom` splits, because `SL₂` is
linearly reductive in characteristic zero. The rule follows by induction, starting from
`R_0 ⊗ R_b ≅ R_b` and `R_a ⊗ R_0 ≅ R_a`.

## Main definitions

* `TauCeti.SpecialLinear.binaryFormsMulIso`: the isomorphism `R_a ⊗ R_b ≅ R_(a+b)` if `a = 0` or
  `b = 0`, by multiplication.
* `TauCeti.SpecialLinear.binaryFormsShortComplex`: the sequence above as a short complex.

## Main results

* `TauCeti.SpecialLinear.binaryFormsShortComplex_shortExact`: it is short exact, over every
  commutative Noetherian ring.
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

attribute [local instance] polynomialComodule Comodule.tensor

section CommRing

variable (R : Type u) [CommRing R]

/-- The binary forms of degree `d` as an object of the category of finitely generated
representations of `SL₂`. -/
private noncomputable abbrev binaryFormsObj (d : ℕ) :
    FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2) :=
  FGComoduleCat.of (binaryForms R d)

/-- If one of the degrees `a` and `b` is zero, then multiplication is an isomorphism
`R_a ⊗ R_b ≅ R_(a+b)` of representations of `SL₂`, over every commutative ring. -/
noncomputable def binaryFormsMulIso {a b : ℕ} (h : a = 0 ∨ b = 0) :
    (FGComoduleCat.of (binaryForms R a) ⊗ FGComoduleCat.of (binaryForms R b) :
      FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) ≅
      FGComoduleCat.of (binaryForms R (a + b)) :=
  -- The comodule underlying the categorical tensor product is the tensor product of the underlying
  -- comodules, by definition.
  FGComoduleCat.isoOfBijective (M := binaryFormsObj R a ⊗ binaryFormsObj R b)
    (N := binaryFormsObj R (a + b)) (binaryFormsMulHom R a b) (binaryFormsMulHom_bijective h)

/-- The isomorphism `TauCeti.SpecialLinear.binaryFormsMulIso` is multiplication of binary forms. -/
@[simp]
theorem binaryFormsMulIso_hom {a b : ℕ} (h : a = 0 ∨ b = 0) :
    (binaryFormsMulIso R h).hom = FGComoduleCat.ofHom (binaryFormsMulHom R a b) :=
  FGComoduleCat.isoOfBijective_hom _ _

/-- The sequence `R_a ⊗ R_b ⟶ R_(a+1) ⊗ R_(b+1) ⟶ R_(a+b+2)` of representations of `SL₂`, given by
the determinant and by multiplication. -/
@[expose, simps]
noncomputable def binaryFormsShortComplex (a b : ℕ) :
    ShortComplex (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) where
  X₁ := FGComoduleCat.of (binaryForms R a) ⊗ FGComoduleCat.of (binaryForms R b)
  X₂ := FGComoduleCat.of (binaryForms R (a + 1)) ⊗ FGComoduleCat.of (binaryForms R (b + 1))
  X₃ := FGComoduleCat.of (binaryForms R (a + 1 + (b + 1)))
  f := FGComoduleCat.ofHom (binaryFormsDetMulHom R a b)
  g := FGComoduleCat.ofHom (binaryFormsMulHom R (a + 1) (b + 1))
  zero := ConcreteCategory.hom_ext _ _ fun t ↦ by
    rw [ConcreteCategory.comp_apply, FGComoduleCat.ofHom_apply, FGComoduleCat.ofHom_apply]
    exact (binaryFormsMulHom_binaryFormsDetMulHom_apply_eq_zero t).trans
      (FGComoduleCat.zero_apply (M := binaryFormsObj R a ⊗ binaryFormsObj R b)
        (N := binaryFormsObj R (a + 1 + (b + 1))) t).symm

/-- The sequence `0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0` of representations of `SL₂` is
exact, over every commutative Noetherian ring. The proof uses the kernels in the category of finite
representations, which are available over a Noetherian ring. The maps are exact over every
commutative ring, by `TauCeti.SpecialLinear.exact_binaryFormsDetMulHom_binaryFormsMulHom`. -/
theorem binaryFormsShortComplex_shortExact [IsNoetherianRing R] (a b : ℕ) :
    (binaryFormsShortComplex R a b).ShortExact := by
  -- `FGComoduleCat.ofHom f` applies as `f`, by definition.
  have : Mono (binaryFormsShortComplex R a b).f :=
    ConcreteCategory.mono_of_injective (FGComoduleCat.ofHom (binaryFormsDetMulHom R a b))
      binaryFormsDetMulHom_injective
  have : Epi (binaryFormsShortComplex R a b).g :=
    ConcreteCategory.epi_of_surjective (FGComoduleCat.ofHom (binaryFormsMulHom R (a + 1) (b + 1)))
      binaryFormsMulHom_surjective
  refine { exact := ?_ }
  rw [← ShortComplex.exact_map_iff_of_faithful _
    (forget₂ (FGComoduleCat.{u, u, u} R (coordinateHopfAlgebra R 2)) (ModuleCat.{u} R)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact exact_binaryFormsDetMulHom_binaryFormsMulHom

end CommRing

variable (k : Type u) [Field k] [CharZero k]

/-- In characteristic zero, `R_(a+1) ⊗ R_(b+1)` is isomorphic to `(R_a ⊗ R_b) ⊕ R_(a+b+2)` as a
representation of `SL₂`. -/
theorem nonempty_tensor_binaryForms_succ_iso_biprod (a b : ℕ) :
    Nonempty ((FGComoduleCat.of (binaryForms k (a + 1)) ⊗ FGComoduleCat.of (binaryForms k (b + 1)) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ≅
      (FGComoduleCat.of (binaryForms k a) ⊗ FGComoduleCat.of (binaryForms k b)) ⊞
        FGComoduleCat.of (binaryForms k (a + 1 + (b + 1)))) := by
  obtain ⟨s⟩ := (binaryFormsShortComplex k a b).nonempty_splitting_of_isCompletelyReducible
    (binaryFormsShortComplex_shortExact k a b)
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
    exact ⟨binaryFormsMulIso k h ≪≫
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
