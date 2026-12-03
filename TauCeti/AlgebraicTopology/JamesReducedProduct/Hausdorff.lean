/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.AlgebraicTopology.JamesReducedProduct.JamesMap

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
  the basepoint, and `J g : J X → J(ℝⁿ)` keeps the two words apart
  (`TauCeti.JamesReducedProduct.injOn_map`).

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

/-- A finite subset `s` of a completely regular `T₁` space is mapped injectively into a finite
power of `ℝ` by a continuous map sending a chosen point `x₀` to `0`: a coordinate for each ordered
pair of distinct points of `s`, separating them. -/
private theorem exists_continuousMap_injOn [T35Space X] {s : Set X} (hs : s.Finite) :
    ∃ (ι : Type u) (_ : Fintype ι) (g : C(X, ι → ℝ)), g x₀ = 0 ∧ InjOn g s := by
  have hT : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}.Finite :=
    (hs.prod hs).subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hsep (p : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}) :
      ∃ f : X → unitInterval, Continuous f ∧ f p.val.1 = 0 ∧ EqOn f 1 {p.val.2} :=
    CompletelyRegularSpace.completely_regular _ _ isClosed_singleton p.property.2.2
  choose f hf hf₀ hf₁ using hsep
  refine ⟨_, hT.fintype, ⟨fun x p => (f p x : ℝ) - f p x₀, by fun_prop⟩, funext fun p => sub_self _,
    fun a ha b hb hab => by_contra fun hne => ?_⟩
  let p : {p : X × X | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2} := ⟨(a, b), ha, hb, hne⟩
  have h : (f p a : ℝ) - f p x₀ = f p b - f p x₀ := congrFun hab p
  rw [sub_left_inj, hf₀ p, hf₁ p rfl] at h
  simp at h

/-- **The James reduced product of a completely regular `T₁` space is Hausdorff**; in particular
the James reduced product of a metric space or of a Hausdorff CW complex is Hausdorff. -/
instance instT2Space [T35Space X] : T2Space (JamesReducedProduct X x₀) where
  t2 w w' hne := by
    classical
    -- The basepoint and the letters of the two words.
    let s : Set X := insert x₀ (Subtype.val ''
      {a | a ∈ (freeMonoidEquiv X x₀ w).toList ++ (freeMonoidEquiv X x₀ w').toList})
    have hs : s.Finite := ((List.finite_toSet _).image _).insert x₀
    obtain ⟨ι, _, g, hg₀, hg⟩ := exists_continuousMap_injOn (x₀ := x₀) hs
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
