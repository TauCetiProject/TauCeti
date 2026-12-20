/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
public import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple

/-!
# Restriction of injective comodules

A bijective `(g ⊗ f) ∘ Δ` identifies the restriction of a cofree comodule with a cofree
comodule. This gives a retract description for restricted injectives and, over a semisimple
ring, preservation of injectivity. For a bialgebra `D`, the restriction has no positive-degree
Hochschild cohomology over a commutative ring.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.12 and I.5.13.
-/

public section
open CategoryTheory Limits
open scoped TensorProduct
attribute [local instance] TauCeti.Comodule.cofree

namespace TauCeti.ComoduleCat

universe u v w y z

section

variable {k : Type u} [CommSemiring k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable {D : Type w} [AddCommMonoid D] [Module k D] [Coalgebra k D]
variable {W : Type z} [AddCommMonoid W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}

/-- If `(g ⊗ f) ∘ Δ` is bijective, the restriction along `f` of an injective `C`-comodule `V`
is a retract of the cofree `D`-comodule on `V ⊗ W`. -/
noncomputable def corestrictRetractCofree
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y z} k C) [Injective V] :
    Retract ((corestrict f).obj V) (cofree k D (V ⊗[k] W)) := by
  let r := retractCofree.{u, v, max w y z} V
  let F := corestrict.{u, v, w, max v w y z} f
  letI := Comodule.Corestrict (M := V ⊗[k] C) f
  let φ : F.obj (cofree k C V) ⟶ cofree k D (V ⊗[k] W) :=
    ofHom (R := k) (C := D) (Comodule.corestrictCofreeHom V f g)
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    (Comodule.corestrictCofreeHom_bijective V f g h)
  exact (r.map F).trans (Retract.ofIso (asIso φ))

@[simp]
theorem corestrictRetractCofree_i
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y z} k C) [Injective V] :
    letI := Comodule.Corestrict (M := V ⊗[k] C) f
    let F := corestrict.{u, v, w, max v w y z} f
    let η : V ⟶ cofree k C V :=
      ofHom (R := k) (C := C) (Comodule.Hom.cofreeUnit (R := k) (C := C) V)
    let φ : F.obj (cofree k C V) ⟶ cofree k D (V ⊗[k] W) :=
      ofHom (R := k) (C := D) (Comodule.corestrictCofreeHom V f g)
    (corestrictRetractCofree.{u, v, w, y, z} h V).i = F.map η ≫ φ := by
  dsimp only
  rw [← retractCofree_i.{u, v, max w y z} V]
  rfl

end

variable {k : Type u} [CommRing k]
variable {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable {W : Type z} [AddCommMonoid W] [Module k W] {g : C →ₗ[k] W}
variable {D' : Type w} [AddCommMonoid D'] [Module k D'] [Coalgebra k D'] {f' : C →ₗc[k] D'}

/-- If `(g ⊗ f') ∘ Δ : C → W ⊗ D'` is bijective and the base ring is semisimple,
restriction along `f'` preserves injective comodules. -/
theorem preservesInjectiveObjects_corestrict_of_bijective [IsSemisimpleRing k]
    (h : Function.Bijective (TensorProduct.map g (f' : C →ₗ[k] D') ∘ₗ Coalgebra.comul)) :
    (corestrict.{u, v, w, max v w y z} f').PreservesInjectiveObjects where
  injective_obj {V} _ := by
    let : AddCommGroup D' := Module.addCommMonoidToAddCommGroup k
    have : Module.Projective k D' := Module.projective_of_isSemisimpleRing k D'
    have : Module.Flat k D' := Module.Flat.of_projective
    have : Injective (cofree k D' (ModuleCat.of k (V ⊗[k] W))) :=
      Injective.injective_of_adjoint (cofreeAdjunction.{u, w, max v y z} k D')
        (ModuleCat.of k (V ⊗[k] W))
    exact (corestrictRetractCofree.{u, v, w, y, z} h V).injective

end TauCeti.ComoduleCat

namespace TauCeti.Comodule.Cohomology

universe u v w y z

/-- Let `(g ⊗ f) ∘ Δ : C → W ⊗ D` be bijective. An injective `C`-comodule has no Hochschild
cohomology over `D` in positive degree. -/
theorem isZero_cohomology_succ_corestrict_of_bijective {k : Type u} [CommRing k] {C : Type v}
    [AddCommMonoid C] [Module k C] [Coalgebra k C] {D : Type w} [Semiring D] [Bialgebra k D]
    {W : Type z} [AddCommMonoid W] [Module k W] {f : C →ₗc[k] D} {g : C →ₗ[k] W}
    (h : Function.Bijective (TensorProduct.map g (f : C →ₗ[k] D) ∘ₗ Coalgebra.comul))
    (V : ComoduleCat.{u, v, max v w y z} k C) [Injective V] (n : ℕ) :
    IsZero (cohomology.{u, w, max v w y z} k D ((ComoduleCat.corestrict f).obj V) (n + 1)) := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  exact isZero_cohomology_succ_retract_cofree.{u, w, max v y z} k D
    ((ComoduleCat.corestrict f).obj V) (V ⊗[k] W)
    (ComoduleCat.corestrictRetractCofree.{u, v, w, y, z} h V) n

end TauCeti.Comodule.Cohomology
