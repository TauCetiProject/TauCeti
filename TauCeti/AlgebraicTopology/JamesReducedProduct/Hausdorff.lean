/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap
public import TauCeti.Topology.Separation.CompletelyRegular

/-!
# The James reduced product is Hausdorff

The James reduced product `J X` of a completely regular `T₁` space `(X, x₀)` is Hausdorff
(`TauCeti.JamesReducedProduct.instT2Space`). This covers every metric space and every Hausdorff
CW complex, which is normal (`TauCeti.instNormalSpaceOfCWComplexUniv`). Hausdorffness is part of
what a CW structure on `J X` requires.

The topology of `J X` is a final topology, so its points are separated by mapping them into a
Hausdorff space.

* For a space `Y` whose basepoint is the zero set of a continuous function `u : Y → ℝ≥0` and whose
  reduced suspension is Hausdorff, such as a finite-dimensional real vector space with the norm, the
  James map `J Y → Ωᴹ(ΣY)` is injective (`TauCeti.JamesReducedProduct.jamesMap_injective`) and its
  target is Hausdorff.
* Two reduced words of `J X` use finitely many letters. Since `X` is completely regular, there is a
  continuous map `g : X → ℝⁿ` sending the basepoint to `0` that is injective on these letters and
  the basepoint (`Set.Finite.exists_continuousMap_injOn`), and `J g : J X → J(ℝⁿ)` keeps the two
  words apart (`TauCeti.JamesReducedProduct.injOn_map`).

The basepoint need not be the zero set of a continuous function on `X` itself.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
-/

public section

noncomputable section

open Set

universe u

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- **The James reduced product of a completely regular `T₁` space is Hausdorff**; in particular
the James reduced product of a metric space or of a Hausdorff CW complex is Hausdorff. -/
instance instT2Space [T35Space X] : T2Space (JamesReducedProduct X x₀) where
  t2 w w' hne := by
    classical
    -- The basepoint and the letters of the two words.
    let s : Set X := insert x₀ (Subtype.val ''
      {a | a ∈ (freeMonoidEquiv X x₀ w).toList ++ (freeMonoidEquiv X x₀ w').toList})
    have hs : s.Finite := ((List.finite_toSet _).image _).insert x₀
    obtain ⟨ι, _, g, hg₀, hg⟩ := hs.exists_continuousMap_injOn x₀
    -- The James map of `ι → ℝ`, with the norm as times of the meridians, is injective.
    let J := jamesMap (x₀ := (0 : ι → ℝ)) ⟨fun y => ‖y‖₊, continuous_nnNorm⟩ fun _ => nnNorm_eq_zero
    have hmem (v : JamesReducedProduct X x₀) (hv : ∀ a ∈ (freeMonoidEquiv X x₀ v).toList,
        a ∈ (freeMonoidEquiv X x₀ w).toList ++ (freeMonoidEquiv X x₀ w').toList) :
        v ∈ {v | ∀ a ∈ (freeMonoidEquiv X x₀ v).toList, (a : X) ∈ s} :=
      fun a ha => mem_insert_of_mem _ ⟨a, hv a ha, rfl⟩
    refine separated_by_continuous (f := fun v => J (map g hg₀ v))
      (J.continuous.comp (map g hg₀).continuous) fun h => hne ?_
    exact injOn_map g hg₀ (mem_insert x₀ _) hg (hmem w fun a ha => List.mem_append_left _ ha)
      (hmem w' fun a ha => List.mem_append_right _ ha) (jamesMap_injective _ _ h)

end JamesReducedProduct

end TauCeti
