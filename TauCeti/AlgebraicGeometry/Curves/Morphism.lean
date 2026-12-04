/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Dominant morphisms of proper integral curves

A dominant map of proper integral curves is finite. Its generic fiber is supported
at the generic point, and each other fiber is a proper closed subset of the source curve.

## References

* [Stacks Project, Tag 0CCL](https://stacks.math.columbia.edu/tag/0AYU).
* Adapted from QPainleve (Apache-2.0),
  [Curves/Morphism](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Curves/Morphism.lean).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {C D : Scheme.{u}}
  [C.Over (Spec (.of k))] [D.Over (Spec (.of k))] [C.IsCurveOver k] [D.IsCurveOver k]

/-- A dominant morphism of proper integral curves over a field is finite. -/
theorem isFinite_of_isDominant_of_isCurveOver (g : C ⟶ D)
    [g.IsOver (Spec (.of k))] [IsDominant g] : IsFinite g := by
  have : IsProper (g ≫ D ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : IsProper g := .of_comp g (D ↘ Spec (.of k))
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  have hC := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le
  have hD := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := D) k).le
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g fun y ↦ by
    by_cases hy : y = genericPoint D
    · subst y
      refine (Set.finite_singleton (genericPoint C)).subset fun x hx ↦ ?_
      by_contra hx'
      have hclosed := g.isClosedMap {x}
        (TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hC hx')
      have hxg : g x = genericPoint D := Set.mem_singleton_iff.mp hx
      rw [Set.image_singleton, hxg] at hclosed
      have h := genericPoint_closure D
      rw [hclosed.closure_eq] at h
      have : Nontrivial D := Scheme.IsCurveOver.nontrivial k D
      exact not_subsingleton D
        (Set.subsingleton_univ_iff.mp (h ▸ Set.subsingleton_singleton))
    · have hclosed := TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hD hy
      exact TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hC
        (hclosed.preimage g.continuous)
        (fun hx ↦ hy ((Set.mem_singleton_iff.mp hx).symm.trans g.genericPoint_eq_of_isDominant))
  exact .of_isProper_of_locallyQuasiFinite g

end AlgebraicGeometry.Scheme.Hom
