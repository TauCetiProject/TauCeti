/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Involution
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.LinearAlgebra.Eigenspace.Smul
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The even-to-odd part of an odd partial linear map

Let `D : E →ₗ.[𝕜] E` be a partial linear map and `Γ` a continuous linear involution of `E`
which `D` anticommutes with, in the sense that `(Γ x, -Γ y)` lies on the graph of `D` whenever
`(x, y)` does. Write `E⁺` and `E⁻` for the `1`- and `-1`-eigenspaces of `Γ`. Then `Γ` preserves
the domain of `D` and `D Γ = -Γ D` there, so `D` maps `dom D ∩ E⁺` into `E⁻`. This restriction,
the *even-to-odd part* `D⁺`, is the operator whose index is computed in index theory when `D` is
a graded Dirac-type operator, such as the operator `[[0, P*], [P, 0]]` of an elliptic operator
`P` graded by `1 ⊕ -1`, or a graded tensor product of two such operators.

On the graph space of `D` (`LinearPMap.graphSpace`), `(x, y) ↦ (Γ x, -Γ y)` is a continuous
linear involution (`LinearPMap.graphSpaceGrading`), and the bounded realization `D.graphSnd` of
`D` anticommutes with it and with `Γ`. The even-to-odd part is the restriction of `D.graphSnd`
from the `1`-eigenspace of the graph-space grading, which is `dom D ∩ E⁺` with the graph norm, to
`E⁻` (`LinearPMap.evenToOddPart`). Since splitting by the two involutions conjugates `D.graphSnd`
to the product of its even-to-odd and odd-to-even parts, `D⁺` is Fredholm whenever `D.graphSnd`
is (`LinearPMap.isFredholm_evenToOddPart`), and its kernel is identified, through the first
projection, with the even part `ker D ∩ E⁺` of the kernel of `D`
(`LinearPMap.kerEvenToOddPartEquiv`).

For self-adjoint `D` on a Hilbert space the cokernel of `D⁺` is the odd part of the kernel, which
gives the index formula `index D⁺ = dim (ker D ∩ E⁺) - dim (ker D ∩ E⁻)`; this is in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.EvenToOdd`.

## Main declarations

* `LinearPMap.graphSpaceGrading`: the grading `(x, y) ↦ (Γ x, -Γ y)` of the graph space, with
  `LinearPMap.graphSpaceGrading_involutive` and
  `LinearPMap.graphSnd_comp_graphSpaceGrading`: `D.graphSnd` anticommutes with the gradings.
* `LinearPMap.evenToOddPart`: the even-to-odd part `D⁺ : dom D ∩ E⁺ → E⁻`.
* `LinearPMap.isFredholm_evenToOddPart`: `D⁺` is Fredholm when `D.graphSnd` is.
* `LinearPMap.map_ker_evenToOddPart` and `LinearPMap.kerEvenToOddPartEquiv`: the kernel of
  `D⁺` is `ker D ∩ E⁺`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (the even-to-odd part of the graded product operator).
-/

public section

open Module Module.End

namespace LinearPMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {D : E →ₗ.[𝕜] E} {Γ : E →L[𝕜] E}

/-! ### The grading of the graph space -/

section Grading

variable (hΓ : ∀ x y, (x, y) ∈ D.graph → (Γ x, -Γ y) ∈ D.graph)

/-- The map `(x, y) ↦ (Γ x, -Γ y)` of the graph space of `D`, for an operator `Γ` which `D`
anticommutes with, in the sense that `(Γ x, -Γ y)` lies on the graph of `D` whenever `(x, y)`
does. It is an involution when `Γ` is (`LinearPMap.graphSpaceGrading_involutive`). -/
def graphSpaceGrading : D.graphSpace →L[𝕜] D.graphSpace :=
  (((WithLp.prodContinuousLinearEquiv 2 𝕜 E E).symm : E × E →L[𝕜] WithLp 2 (E × E)) ∘L
      (Γ ∘L D.graphFst).prod ((-Γ) ∘L D.graphSnd)).codRestrict D.graphSpace fun z ↦ by
    simpa [graphFst_apply, graphSnd_apply] using hΓ _ _ ((D.mem_graphSpace_iff).1 z.property)

/-- The graph-space grading is computed coordinatewise. -/
@[simp]
theorem coe_graphSpaceGrading (z : D.graphSpace) :
    (graphSpaceGrading hΓ z : WithLp 2 (E × E)) =
      WithLp.toLp 2 (Γ (z : WithLp 2 (E × E)).fst, -Γ (z : WithLp 2 (E × E)).snd) := by
  simp [graphSpaceGrading, graphFst_apply, graphSnd_apply]

theorem graphFst_graphSpaceGrading (z : D.graphSpace) :
    D.graphFst (graphSpaceGrading hΓ z) = Γ (D.graphFst z) := by
  simp [graphFst_apply, coe_graphSpaceGrading]

theorem graphSnd_graphSpaceGrading (z : D.graphSpace) :
    D.graphSnd (graphSpaceGrading hΓ z) = -Γ (D.graphSnd z) := by
  simp [graphSnd_apply, coe_graphSpaceGrading]

/-- The graph-space grading of an involution is an involution. -/
theorem graphSpaceGrading_involutive (hΓinv : Function.Involutive Γ) :
    Function.Involutive (graphSpaceGrading hΓ) := fun z ↦
  D.graphFst_injective <| by rw [graphFst_graphSpaceGrading, graphFst_graphSpaceGrading, hΓinv]

/-- The bounded realization `D.graphSnd` anticommutes with the gradings:
`D.graphSnd ∘ Γ_G = -Γ ∘ D.graphSnd`. -/
theorem graphSnd_comp_graphSpaceGrading :
    D.graphSnd.comp (graphSpaceGrading hΓ) = (-Γ).comp D.graphSnd :=
  ContinuousLinearMap.ext fun z ↦ by
    simp only [ContinuousLinearMap.comp_apply, graphSnd_graphSpaceGrading,
      _root_.neg_apply]

include hΓ in
/-- An operator anticommuting with `Γ` has `Γ`-invariant domain. -/
theorem apply_mem_domain_of_anticommute {x : E} (hx : x ∈ D.domain) : Γ x ∈ D.domain :=
  mem_domain_of_mem_graph (hΓ x (D ⟨x, hx⟩) (D.mem_graph ⟨x, hx⟩))

/-- An operator anticommuting with `Γ` satisfies `D (Γ x) = -Γ (D x)` on its domain. -/
theorem apply_apply_eq_neg_apply_apply (x : D.domain) :
    D ⟨Γ x, apply_mem_domain_of_anticommute hΓ x.property⟩ = -Γ (D x) :=
  ((image_iff _).2 (hΓ x (D x) (D.mem_graph x))).symm

include hΓ in
/-- An operator anticommuting with `Γ` has `Γ`-invariant kernel. -/
theorem apply_mem_ker_of_anticommute {x : E} (hx : x ∈ D.ker) : Γ x ∈ D.ker := by
  rw [mem_ker_iff_mem_graph] at hx ⊢
  simpa using hΓ x 0 hx

/-! ### The even-to-odd part -/

/-- The `1`-eigenspace of `-Γ` is the `-1`-eigenspace of `Γ`. -/
private theorem eigenspace_neg_one_eq :
    eigenspace ((-Γ : E →L[𝕜] E) : End 𝕜 E) 1 = eigenspace (Γ : End 𝕜 E) (-1) := by
  rw [ContinuousLinearMap.toLinearMap_neg, eigenspace_neg]

/-- **The even-to-odd part** `D⁺` of an operator `D` anticommuting with `Γ`: the restriction of
`D`, as the bounded operator `D.graphSnd` on its graph space, to the `1`-eigenspace of the graph
space grading, which is `dom D ∩ E⁺` with the graph norm, with values in the `-1`-eigenspace `E⁻`
of `Γ`. -/
def evenToOddPart :
    eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1 →L[𝕜] eigenspace (Γ : End 𝕜 E) (-1) :=
  D.graphSnd.restrict fun z hz ↦ by
    rw [← eigenspace_neg_one_eq]
    exact mapsTo_genEigenspace_of_comp (D.graphSnd : D.graphSpace →ₗ[𝕜] E)
      congr(ContinuousLinearMap.toLinearMap $((graphSnd_comp_graphSpaceGrading hΓ).symm)) 1 1 hz

@[simp]
theorem coe_evenToOddPart_apply (z : eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1) :
    (evenToOddPart hΓ z : E) = D.graphSnd z :=
  ContinuousLinearMap.coe_restrict_apply _ z

/-- The even-to-odd part is the restriction `D.graphSnd.restrictEigenspace` of `D.graphSnd` to the
`1`-eigenspaces of the graph-space grading and of `-Γ`, read in the `-1`-eigenspace of `Γ`. -/
private theorem evenToOddPart_eq :
    evenToOddPart hΓ = (ContinuousLinearEquiv.ofEq _ _ (eigenspace_neg_one_eq (Γ := Γ)) :
        _ →L[𝕜] _).comp (D.graphSnd.restrictEigenspace (graphSnd_comp_graphSpaceGrading hΓ) 1) :=
  ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
    -- `ContinuousLinearEquiv.ofEq` does not change the underlying vector. Stated for arbitrary
    -- submodules, this is checked without unfolding the two eigenspaces.
    have hofEq (p q : Submodule 𝕜 E) (h : p = q) (y : p) :
        ((ContinuousLinearEquiv.ofEq p q h y : q) : E) = y :=
      rfl
    rw [coe_evenToOddPart_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hofEq, ContinuousLinearMap.coe_restrictEigenspace_apply]

/-- A vector `x` of `dom D ∩ E⁺` gives a vector `(x, D x)` of the `1`-eigenspace of the
graph-space grading. -/
theorem toGraphSpace_mem_eigenspace_one (x : D.domain) (hx : (x : E) ∈ eigenspace (Γ : End 𝕜 E) 1) :
    D.toGraphSpace x ∈ eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1 := by
  rw [mem_eigenspace_iff, one_smul]
  refine D.graphFst_injective ?_
  rw [ContinuousLinearMap.coe_coe, graphFst_graphSpaceGrading, graphFst_toGraphSpace]
  simpa using hx

/-- The first projection maps the kernel of the even-to-odd part onto the even part `ker D ∩ E⁺`
of the kernel of `D`. -/
theorem map_ker_evenToOddPart :
    (evenToOddPart hΓ).ker.map
        ((D.graphFst : D.graphSpace →ₗ[𝕜] E) ∘ₗ
          (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1).subtype) =
      D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1 := by
  ext x
  refine ⟨?_, fun ⟨hker, hx⟩ ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz : D.graphSnd z = 0 := by
      simpa using congrArg (fun y : eigenspace (Γ : End 𝕜 E) (-1) ↦ (y : E)) hz
    refine ⟨(D.graphSnd_apply_eq_zero_iff z).1 hz, ?_⟩
    have h := congrArg D.graphFst (mem_eigenspace_iff.1 z.property)
    rw [one_smul, ContinuousLinearMap.coe_coe, graphFst_graphSpaceGrading] at h
    simpa [mem_eigenspace_iff] using h
  · obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hker
    refine ⟨⟨D.toGraphSpace y, toGraphSpace_mem_eigenspace_one hΓ y hx⟩, ?_, by simp⟩
    exact Subtype.ext (by simpa using hy)

/-- **The kernel of the even-to-odd part** is the even part `ker D ∩ E⁺` of the kernel of `D`,
through the first projection `(x, D x) ↦ x`. -/
noncomputable def kerEvenToOddPartEquiv :
    (evenToOddPart hΓ).ker ≃ₗ[𝕜] ↥(D.ker ⊓ eigenspace (Γ : End 𝕜 E) 1) :=
  (Submodule.equivMapOfInjective
      ((D.graphFst : D.graphSpace →ₗ[𝕜] E) ∘ₗ
        (eigenspace (graphSpaceGrading hΓ : End 𝕜 D.graphSpace) 1).subtype)
      (D.graphFst_injective.comp Subtype.val_injective) (evenToOddPart hΓ).ker).trans
    (LinearEquiv.ofEq _ _ (map_ker_evenToOddPart hΓ))

@[simp]
theorem coe_kerEvenToOddPartEquiv_apply (z : (evenToOddPart hΓ).ker) :
    (kerEvenToOddPartEquiv hΓ z : E) = D.graphFst (z : D.graphSpace) := by
  simp [kerEvenToOddPartEquiv]

/-- **The even-to-odd part is Fredholm** when the bounded realization `D.graphSnd` of `D` on its
graph space is. -/
theorem isFredholm_evenToOddPart [NeZero (2 : 𝕜)] (hΓinv : Function.Involutive Γ)
    (hF : D.graphSnd.IsFredholm) : (evenToOddPart hΓ).IsFredholm :=
  evenToOddPart_eq hΓ ▸ (hF.restrictEigenspace_one (graphSpaceGrading_involutive hΓ hΓinv)
    (fun x ↦ by simp [hΓinv x]) (graphSnd_comp_graphSpaceGrading hΓ)).equiv_comp _

end Grading

end LinearPMap
