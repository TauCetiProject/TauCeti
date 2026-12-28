/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Free.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

/-!
# The free comodule of rank one

Let `D` be a coalgebra over `R` which is finite and projective as a module. The free `D`-comodule on
the module `R` is finitely generated. This file bundles it as an object of the category of finitely
generated comodules, and shows that every finitely generated `D`-comodule is a quotient of a finite
direct sum of copies of it.

## Main declarations

* `TauCeti.FGComoduleCat.freeOne`: the free comodule of rank one.
* `TauCeti.FGComoduleCat.exists_biproduct_freeOne_surjective`: covers by its finite direct sums.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, comodules and modules over the dual algebra.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v

attribute [local instance] Comodule.free

variable (R : Type u) [CommSemiring R] (D : Type v) [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [Module.Finite R D] [Module.Projective R D] in
/-- The free comodule of rank one over a finite projective coalgebra `D`, as an object of
`FGComoduleCat`. It is the free comodule on the module `R`, and its underlying module is isomorphic
to the dual of `D`. -/
noncomputable abbrev freeOne : FGComoduleCat.{u, v, max u v} R D :=
  of (WithConv (Module.Dual R D) ⊗[R] R)

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [Module.Finite R D] [Module.Projective R D]

/-- Every finitely generated comodule over a finite projective coalgebra is a quotient of a finite
direct sum of copies of the free comodule of rank one. -/
theorem exists_biproduct_freeOne_surjective (V : FGComoduleCat.{u, v, max u v} R D) :
    ∃ (n : ℕ) (p : (⨁ fun _ : Fin n ↦ freeOne R D) ⟶ V), Function.Surjective p := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let g (i : Fin n) : freeOne R D ⟶ V :=
    ofHom (Comodule.Hom.freeLift (LinearMap.toSpanSingleton R V (s i)))
  have hg (i : Fin n) : biproduct.desc g (biproduct.ι (fun _ ↦ freeOne R D) i (1 ⊗ₜ 1)) = s i := by
    rw [← ConcreteCategory.comp_apply, biproduct.ι_desc]
    exact (Comodule.Hom.freeLift_one_tmul _ _).trans (one_smul R (s i))
  refine ⟨n, biproduct.desc g, (LinearMap.range_eq_top (f := (biproduct.desc g).hom.toLinearMap)).mp
    (top_le_iff.mp ?_)⟩
  rw [← hs, Submodule.span_le]
  exact Set.range_subset_iff.mpr fun i ↦ ⟨_, hg i⟩

end TauCeti.FGComoduleCat
