/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Morphisms between bounded complexes of finite modules

Let `R` be a commutative ring and let `C` and `D` be complexes of `R`-modules for any complex
shape. If only finitely many terms of `C` are nonzero, every term of `C` is a finite module and
every term of `D` is a noetherian module, then the chain maps `C ⟶ D` form a noetherian
`R`-module (`HomologicalComplex.isNoetherian_hom`): a chain map is determined by its components
in the finitely many degrees where `C` is nonzero, and each component lies in the noetherian
module `C_i →ₗ[R] D_i`. The morphisms in the homotopy category form a quotient of the chain
maps, so they are noetherian as well (`HomotopyCategory.isNoetherian_hom`).

Over a noetherian ring this says that the chain and homotopy endomorphism algebras of a bounded
complex of finite modules are finite algebras. For instance, over a complete noetherian local
ring with finite residue field they are then complete with finite quotients modulo the powers of
the maximal ideal, which is what makes the factorial powers `t ^ n !` of an endomorphism converge
to an idempotent.

Both finiteness conditions are needed. Over a field `K`, the complex with `K` in every degree and
zero differentials has the infinite product `∏ K` as its chain endomorphisms, and the complex `V`
in degree `0`, with `V` infinite-dimensional, has `Module.End K V` as its endomorphisms.
-/

public section

open CategoryTheory Limits

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}

namespace HomologicalComplex

/-- If only finitely many terms of `C` are nonzero, the terms of `C` are finite modules and the
terms of `D` are noetherian modules, then the chain maps `C ⟶ D` form a noetherian module. -/
theorem isNoetherian_hom {C D : HomologicalComplex (ModuleCat R) c}
    [∀ i, Module.Finite R (C.X i)] [∀ i, IsNoetherian R (D.X i)]
    (hC : {i | ¬IsZero (C.X i)}.Finite) : IsNoetherian R (C ⟶ D) := by
  -- The components in the degrees where `C` is nonzero determine a chain map.
  let φ : (C ⟶ D) →ₗ[R] ∀ i : hC.toFinset, C.X i →ₗ[R] D.X i :=
    { toFun f i := (f.f i).hom
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine isNoetherian_of_injective φ fun f g hfg ↦ hom_ext _ _ fun i ↦ ?_
  by_cases hi : IsZero (C.X i)
  · exact hi.eq_of_src _ _
  · exact ModuleCat.hom_ext (congrFun hfg ⟨i, hC.mem_toFinset.2 hi⟩)

end HomologicalComplex

namespace HomotopyCategory

/-- If only finitely many terms of `C` are nonzero, the terms of `C` are finite modules and the
terms of `D` are noetherian modules, then the morphisms from `C` to `D` in the homotopy category
form a noetherian module. -/
theorem isNoetherian_hom {C D : HomologicalComplex (ModuleCat R) c}
    [∀ i, Module.Finite R (C.X i)] [∀ i, IsNoetherian R (D.X i)]
    (hC : {i | ¬IsZero (C.X i)}.Finite) :
    IsNoetherian R ((quotient (ModuleCat R) c).obj C ⟶ (quotient (ModuleCat R) c).obj D) :=
  have := HomologicalComplex.isNoetherian_hom (D := D) hC
  isNoetherian_of_surjective ((quotient (ModuleCat R) c).mapLinearMap R)
    (LinearMap.range_eq_top.2 (quotient (ModuleCat R) c).map_surjective)

end HomotopyCategory
