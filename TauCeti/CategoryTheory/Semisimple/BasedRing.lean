/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.RingTheory.BasedRing.Basic

/-!
# The Grothendieck ring of a fusion category is a fusion ring

The Grothendieck ring of a fusion category, with the basis of simple classes, is a unital based ring
in the sense of `Module.Basis.IsBasedRing`: the unit is the class of the tensor unit, the structure
constants are multiplicities, and the duality of simple classes reverses products and detects the
tensor unit. Its Frobenius–Perron character and Frobenius–Perron dimension as a fusion ring are
those of the category, so results on fusion rings apply to the Frobenius–Perron dimensions of simple
objects.

## Main results

* `TauCeti.SplitK0.isBasedRing_simpleBasis`: the Grothendieck ring is a unital based ring.
* `TauCeti.SplitK0.frobeniusPerronChar_isBasedRing_simpleBasis`: the two Frobenius–Perron characters
  agree.
* `TauCeti.SplitK0.globalDim_isBasedRing_simpleBasis`: the two Frobenius–Perron dimensions agree.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs **205**, AMS (2015), Chapter 4.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.SplitK0

universe w w' v u

variable (k : Type w') [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C]

include k in
/-- The Grothendieck ring of a fusion category is a unital based ring, with basis the simple
classes, unit index the class of the tensor unit, and the duality of simple classes. -/
theorem isBasedRing_simpleBasis :
    (simpleBasis C).IsBasedRing (SimpleClasses.classOf (𝟙_ C)) SimpleClasses.dual := by
  classical
  have hunit (S T : SimpleClasses C) :
      (simpleBasis C).repr (simpleBasis C S * simpleBasis C T) (SimpleClasses.classOf (𝟙_ C)) =
        if S = T.dual then 1 else 0 := by
    rw [simpleBasis_repr_simpleBasis_mul_simpleBasis_eq_fusionCoeff k, fusionCoeff_classOf_unit]
    exact Nat.cast_ite _ _ _
  have hdual (x : SplitK0 C) (S : SimpleClasses C) :
      (simpleBasis C).repr (dual x) S.dual = (simpleBasis C).repr x S := by
    have h := (simpleBasis C).ext
      (f₁ := (simpleBasis C).coord S.dual ∘ₗ (dual : SplitK0 C →+ SplitK0 C).toIntLinearMap)
      (f₂ := (simpleBasis C).coord S) fun T ↦ by
        rw [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, dual_simpleBasis,
          Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        simp only [SimpleClasses.dual_involutive.injective.eq_iff]
    simpa using LinearMap.congr_fun h x
  refine ⟨one_eq_simpleBasis.symm, simpleBasis_repr_simpleBasis_mul_simpleBasis_nonneg,
    fun S T U ↦ ?_, fun S ↦ ?_, fun S T hT ↦ ?_⟩
  · rw [← dual_simpleBasis, ← dual_simpleBasis, ← dual_mul, hdual]
  · rw [hunit, SimpleClasses.dual_dual, ite_eq_left rfl]
  · rw [hunit, ite_eq_right]
    rintro rfl
    exact hT T.dual_dual.symm

/-- The Frobenius–Perron character of the Grothendieck ring of a fusion category, as a fusion ring,
is the Frobenius–Perron character of the category. -/
theorem frobeniusPerronChar_isBasedRing_simpleBasis [Finite (SimpleClasses C)] :
    (isBasedRing_simpleBasis k C).frobeniusPerronChar = frobeniusPerronChar k C :=
  eq_frobeniusPerronChar k (isBasedRing_simpleBasis k C).frobeniusPerronChar_nonneg

/-- The Frobenius–Perron dimension of the Grothendieck ring of a fusion category, as a fusion ring,
is the Frobenius–Perron dimension of the category. -/
theorem globalDim_isBasedRing_simpleBasis [Fintype (SimpleClasses C)] :
    (isBasedRing_simpleBasis k C).globalDim = frobeniusPerronGlobalDim k C := by
  rw [Module.Basis.IsBasedRing.globalDim_def, frobeniusPerronGlobalDim_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [frobeniusPerronChar_isBasedRing_simpleBasis k C, simpleBasis_apply, frobeniusPerronChar_of]

end TauCeti.SplitK0
