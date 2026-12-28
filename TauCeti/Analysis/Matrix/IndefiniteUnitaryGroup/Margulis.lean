/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProperAction
import TauCeti.Topology.Algebra.Group.SmallElements
import TauCeti.Topology.MetricSpace.Margulis

/-!
# Zassenhaus neighbourhoods and the Margulis lemma for `PU(1, q)`

Over `𝕜 = ℝ` or `ℂ`, the projective indefinite unitary group `PU(p, q)` embeds in the linear
automorphisms of the matrix algebra by its conjugation representation
(`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isClosedEmbedding_innerAut`). Reading these
automorphisms as matrices in the basis of matrix units, Zassenhaus's theorem gives `PU(p, q)` a
*Zassenhaus neighbourhood* `U` of the identity: for every discrete subgroup `Δ`, the elements of
`Δ` lying in `U` generate a nilpotent group (`exists_mem_nhds_one_isNilpotent_closure`).

For `p = Fin 1`, `PU(1, q)` acts transitively by isometries on the ball with its invariant metric,
the complex (or real) hyperbolic space `TauCeti.HyperbolicBall 𝕜 q`, and the orbit map of the
centre is proper. The covering argument `TauCeti.margulis_lemma_of_isCompact` then gives **the
Margulis lemma** (`margulis_lemma`): there are `ε > 0` and `m` such that for every discrete
subgroup `Δ` of `PU(1, q)` and every point `x` of the ball, the elements of `Δ` moving `x` a
distance less than `ε` generate a group with a nilpotent subgroup of index at most `m`.

The bound on the index cannot be replaced by nilpotency: the symmetric group on three letters,
acting on `ℂ²` through its two-dimensional irreducible representation, is a finite subgroup of the
stabilizer of the centre of the ball in `PU(1, 2)`, all of whose elements fix the centre, and it is
not nilpotent.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `exists_mem_nhds_one_isNilpotent_closure`: `PU(p, q)` has a Zassenhaus neighbourhood.
* `margulis_lemma`: the Margulis lemma for discrete subgroups of `PU(1, q)` acting on the ball.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik 68, Springer,
  1972, Chapter VIII.
* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space forms
  of finite volume*, in *Perspectives in Analysis, Geometry, and Topology*, Progr. Math. 296,
  Birkhäuser, 2012, §1.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), §2.
-/

public section

open Metric MulAction Topology

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜]

section Zassenhaus

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- **Zassenhaus neighbourhoods in `PU(p, q)`.** The identity of `PU(p, q)` has a neighbourhood
`U` such that for every discrete subgroup `Δ` of `PU(p, q)`, the elements of `Δ` lying in `U`
generate a nilpotent group. -/
theorem exists_mem_nhds_one_isNilpotent_closure :
    ∃ U ∈ 𝓝 (1 : ProjectiveIndefiniteUnitaryGroup p q 𝕜),
      ∀ Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup p q 𝕜), DiscreteTopology Δ →
        Group.IsNilpotent (Subgroup.closure ((Δ : Set _) ∩ U)) := by
  -- The conjugation representation, as matrices in the basis of matrix units.
  let b := Matrix.stdBasis 𝕜 (p ⊕ q) (p ⊕ q)
  let ρ : ProjectiveIndefiniteUnitaryGroup p q 𝕜 →*
      Matrix ((p ⊕ q) × (p ⊕ q)) ((p ⊕ q) × (p ⊕ q)) 𝕜 :=
    { toFun γ := LinearMap.toMatrixAlgEquiv b (innerAut γ).toLinearMap
      map_one' := by simp
      map_mul' γ δ := by
        rw [map_mul, ← map_mul (LinearMap.toMatrixAlgEquiv b)]
        refine congrArg _ (LinearMap.ext fun X ↦ ?_)
        simp only [AlgEquiv.toLinearMap_apply, AlgEquiv.mul_apply, mul_apply_eq_comp] }
  -- The defining equation of the structure `ρ` above.
  have hρ_apply (γ : ProjectiveIndefiniteUnitaryGroup p q 𝕜) :
      ρ γ = LinearMap.toMatrixAlgEquiv b (innerAut γ).toLinearMap :=
    rfl
  have hρc : Continuous ρ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [hρ_apply, LinearMap.toMatrixAlgEquiv_apply, AlgEquiv.toLinearMap_apply,
      ← Module.Basis.coord_apply]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      ((continuous_apply (b j)).comp continuous_innerAut)
  -- Reading a matrix back as a linear map is continuous, and recovers the conjugation.
  let d : Matrix ((p ⊕ q) × (p ⊕ q)) ((p ⊕ q) × (p ⊕ q)) 𝕜 →
      Matrix (p ⊕ q) (p ⊕ q) 𝕜 → Matrix (p ⊕ q) (p ⊕ q) 𝕜 :=
    fun A ↦ Matrix.toLinAlgEquiv b A
  have hdc : Continuous d := continuous_pi fun X ↦
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.applyₗ X).comp (Matrix.toLinAlgEquiv b).toLinearMap)
  have hdρ : d ∘ ρ = fun γ ↦ ⇑(innerAut γ) := by
    ext γ X : 2
    simp only [Function.comp_apply, d, hρ_apply, Matrix.toLinAlgEquiv_toMatrixAlgEquiv,
      AlgEquiv.toLinearMap_apply]
  have hρ : Topology.IsInducing ρ :=
    .of_comp hρc hdc (hdρ ▸ isClosedEmbedding_innerAut.isInducing)
  let _ : NormedRing (Matrix ((p ⊕ q) × (p ⊕ q)) ((p ⊕ q) × (p ⊕ q)) 𝕜) :=
    Matrix.linftyOpNormedRing
  exact ρ.exists_mem_nhds_one_isNilpotent_closure hρ

end Zassenhaus

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **The Margulis lemma for complex hyperbolic space.** There are `ε > 0` and `m` such that, for
every discrete subgroup `Δ` of `PU(1, q)` and every point `x` of the ball with its invariant metric,
the subgroup generated by the elements of `Δ` that move `x` a distance less than `ε` has a nilpotent
subgroup of finite index at most `m`. -/
theorem margulis_lemma :
    ∃ ε > 0, ∃ m : ℕ, ∀ Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜),
      DiscreteTopology Δ → ∀ x : HyperbolicBall 𝕜 q,
        ∃ N : Subgroup (Subgroup.closure {γ | γ ∈ Δ ∧ dist (γ • x) x < ε}),
          Group.IsNilpotent N ∧ N.FiniteIndex ∧ N.index ≤ m := by
  obtain ⟨U, hU, hZ⟩ := exists_mem_nhds_one_isNilpotent_closure (p := Fin 1) (q := q) (𝕜 := 𝕜)
  let x₀ : HyperbolicBall 𝕜 q := ⟨indefiniteUnitaryGroup.origin⟩
  -- The orbit map of the centre is proper, so bounded displacements form a compact set.
  have hproper : IsProperMap fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦ γ • x₀ := by
    convert HyperbolicBall.homeomorphBall.symm.isProperMap.comp isProperMap_smul_origin
      using 1
    ext γ : 2
    simp [x₀]
  refine TauCeti.margulis_lemma_of_isCompact hU hZ (x₀ := x₀) ?_
  exact hproper.isCompact_preimage (isCompact_closedBall x₀ 1)

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
