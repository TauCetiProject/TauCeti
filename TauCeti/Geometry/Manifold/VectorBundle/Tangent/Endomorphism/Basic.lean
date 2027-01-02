/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Fibrewise operations on tangent endomorphisms

Reading an endomorphism of a tangent space in a trivialization of the tangent bundle is
conjugation by a linear isomorphism of that tangent space with the model space. So a binary
operation on endomorphisms of the model space that commutes with such conjugations, as algebraic
expressions in endomorphisms do, can be applied in every tangent fibre, and its regularity on
sections of `End(TM)` is read off its regularity on the model space.

The preferred trivialization of `End(TM)` at `p` is the identity over `p` itself, so an
endomorphism of the tangent space at `p` is its own coordinate expression.

## Main results

* `TauCeti.Manifold.symmL_trivializationAt_endomorphism_self`: the inverse of the preferred
  trivialization of `End(TM)` at `p` is the identity over `p`.
* `TauCeti.Manifold.contMDiffAt_endomorphism_const_iff`: a family of endomorphisms of one tangent
  space is `Cⁿ` in `End(TM)` exactly when it is `Cⁿ` as a map into the endomorphisms of the model
  space.
* `ContMDiffAt.comp₂_hom_bundle`: a binary operation on endomorphisms that commutes with
  conjugation, applied fibrewise to two `Cⁿ` families of tangent endomorphisms, is `Cⁿ` where the
  operation is.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {𝕜 V H X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 V H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- In the preferred trivialization of `End(TX)` at `p`, an endomorphism of the tangent space at `p`
itself is its own coordinate expression. -/
theorem symmL_trivializationAt_endomorphism_self (p : X) (L : V →L[𝕜] V) :
    (trivializationAt (V →L[𝕜] V)
      (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p).symmL 𝕜 p L = L := by
  have hp := FiberBundle.mem_baseSet_trivializationAt (V →L[𝕜] V)
    (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p
  have hL : (trivializationAt (V →L[𝕜] V)
      (fun y : X ↦ TangentSpace I y →L[𝕜] TangentSpace I y) p).continuousLinearMapAt 𝕜 p L =
        L :=
    (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hp L).trans
      (by rw [hom_trivializationAt_apply]; exact inCoordinates_tangentSpace_self p p L)
  exact (congrArg _ hL.symm).trans (Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hp L)

/-- **Tangent endomorphisms at a fixed point.** A family of endomorphisms of one tangent space
`T_x X` is `Cⁿ` as a family of points of the total space of `End(TX)` exactly when it is `Cⁿ` as a
map into the normed space `V →L[𝕜] V`, which is the space of endomorphisms of `T_x X` by
definition. -/
theorem contMDiffAt_endomorphism_const_iff {EP HP P : Type*} [NormedAddCommGroup EP]
    [NormedSpace 𝕜 EP] [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P]
    [ChartedSpace HP P] {n : WithTop ℕ∞} {x : X} {f : P → V →L[𝕜] V} {q : P} :
    ContMDiffAt IP (I.prod 𝓘(𝕜, V →L[𝕜] V)) n (fun q ↦ TotalSpace.mk' (V →L[𝕜] V)
      (E := fun x : X ↦ TangentSpace I x →L[𝕜] TangentSpace I x) x (f q)) q ↔
      ContMDiffAt IP 𝓘(𝕜, V →L[𝕜] V) n f q := by
  have h (q' : P) : ContinuousLinearMap.inCoordinates V (TangentSpace I) V (TangentSpace I)
      x x x x (f q') = f q' :=
    inCoordinates_tangentSpace_self (I := I) (I' := I) x x (f q')
  exact ⟨fun hf ↦ ((contMDiffAt_hom_bundle _).1 hf).2.congr_of_eventuallyEq
      (.of_forall fun q' ↦ (h q').symm),
    fun hf ↦ (contMDiffAt_hom_bundle _).2
      ⟨contMDiffAt_const, hf.congr_of_eventuallyEq (.of_forall h)⟩⟩

end TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {n : WithTop ℕ∞} {f : P → M}
  {A B : (q : P) → TangentSpace I (f q) →L[ℝ] TangentSpace I (f q)} {q₀ : P}

/-- **Regularity of fibrewise binary operations on tangent endomorphisms.** Let `g` be a binary
operation on `E →L[ℝ] E`, applied in every tangent fibre, that commutes with conjugation by every
identification `L` of a tangent space with `E`, as algebraic expressions in endomorphisms do. For
two families `A` and `B` of tangent endomorphisms along a map `f`, both `Cⁿ` at `q₀` as sections of
`End(TM)`, the family `g (A q, B q)` is `Cⁿ` at `q₀` when `g` is `Cⁿ` at every conjugate of
`(A q₀, B q₀)` by such an `L`: reading a fibre endomorphism in a trivialization of the tangent
bundle is such a conjugation. -/
theorem ContMDiffAt.comp₂_hom_bundle {g : (E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E}
    (hg : ∀ L : TangentSpace I (f q₀) ≃L[ℝ] E,
      ContDiffAt ℝ n g (L.conjContinuousAlgEquiv (A q₀), L.conjContinuousAlgEquiv (B q₀)))
    (hgL : ∀ (x : M) (L : TangentSpace I x ≃L[ℝ] E)
      (a b : TangentSpace I x →L[ℝ] TangentSpace I x),
      L.conjContinuousAlgEquiv (g (a, b)) =
        g (L.conjContinuousAlgEquiv a, L.conjContinuousAlgEquiv b))
    (hf : ContMDiffAt IP I n f q₀)
    (hA : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (A q)) q₀)
    (hB : ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (B q)) q₀) :
    ContMDiffAt IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (g (A q, B q))) q₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hf, ?_⟩
  let e := trivializationAt E (TangentSpace I) (f q₀)
  -- Reading a fibre endomorphism in the trivialization at `f q₀` is conjugation by an algebra
  -- isomorphism.
  have hconj {x : M} (hx : x ∈ e.baseSet) (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) (f q₀) x (f q₀) x C =
        (e.continuousLinearEquivAt ℝ x hx).conjContinuousAlgEquiv C :=
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx C
  have hx₀ : f q₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) (f q₀)
  have hinner :=
    ((contMDiffAt_hom_bundle _).1 hA).2.prodMk_space ((contMDiffAt_hom_bundle _).1 hB).2
  refine (ContDiffAt.comp_contMDiffAt (g := g) (x := q₀) ?_ hinner).congr_of_eventuallyEq ?_
  · simp only [hconj hx₀]
    exact hg (e.continuousLinearEquivAt ℝ (f q₀) hx₀)
  filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)] with q hq
  simp only [Function.comp_apply, hconj hq]
  exact (hconj hq (g (A q, B q))).trans (hgL _ (e.continuousLinearEquivAt ℝ (f q) hq) (A q) (B q))
