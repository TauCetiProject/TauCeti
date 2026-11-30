/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.QuasiIso

/-!
# Brown's theorem for every Brown model

Let `p : E → B` be a continuous map and `b` a point of `B`. A Brown model `M` at `b`
(`TauCeti.BrownModel`) is a semi-free twisting cocycle `m` over the chains `C_*(Ω_b B)` on the
Moore loops at `b` with a quasi-isomorphism `g : K_m → C_*(P_b B)` onto the chains on the Moore
paths from `b`. Its fibration comparison (`TauCeti.BrownModel.fibrationComparison`)

`Ψ_M : C_*(F'_b) ⊗_{C_*(Ω_b B)} K_m → C_*(E')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

goes from the twisted complex of `m` with coefficients in the DG local system of `p` to the chains
on the total space of the Moore-path replacement of `p`. This file shows that whether `Ψ_M` is a
quasi-isomorphism does not depend on the Brown model.

Two Brown models `M` and `M'` at `b` are homologous: a continuation cocycle `ν` from `M` to `M'`
induces a homotopy equivalence `Φ` of their twisted complexes, and a homotopy `k`, given on the
generators, joins the comparison `g` of `M` to `g' ∘ ν`
(`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`). Pairing coefficients with `k`, after
the Koszul sign, is then a chain homotopy from `Ψ_{M'} ∘ Φ` to `Ψ_M`
(`TauCeti.BrownModel.exists_rowFiniteHomologous_fibrationComparison_sub_eq`): the fibration
comparisons of two Brown models agree, up to homotopy, along the homotopy equivalence of their
twisted complexes. Since `Φ` is a homotopy equivalence, `Ψ_M` is a quasi-isomorphism as soon as
`Ψ_{M'}` is one
(`exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel`, in the
namespace `TauCeti.BrownModel`).

Brown's theorem holds for Brown's model of a CW complex
(`TauCeti.exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq`). Hence it
holds for every Brown model of a space carrying a CW structure through `b`
(`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`), whatever
its generators, even when they are not the cells of a CW structure: the twisted complex of every
Brown model with coefficients in `C_*(F'_b)` computes the homology of `E`.

## Main results

* `TauCeti.BrownModel.exists_rowFiniteHomologous_fibrationComparison_sub_eq`: the fibration
  comparisons of two Brown models are chain homotopic along the continuation between them.
* `BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel`:
  the fibration comparison of a Brown model is a quasi-isomorphism when that of another Brown model
  at the same point is.
* `TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`: Brown's
  theorem for every Brown model of a space with a CW structure through the base point.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3 and §7.2
  (Theorem 7.2.1).
-/

public section

noncomputable section

namespace TauCeti

open MooreReplacement

namespace BrownModel

universe u uP

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H : Type*}
  {R : Type*} [CommRing R] {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ}

/-- **The fibration comparisons of two Brown models are chain homotopic.** For Brown models `M`
and `M'` at `b` and a map `p : E → B`, there are a homology `η` between their cocycles and a map
`K`, of degree `-1`, from the coefficient vectors of `M` to the chains on the total space of the
Moore-path replacement of `p`, such that `Ψ_M - Ψ_{M'} ∘ Φ = ∂ K + K D`, where `Φ` is the
continuation map of `η` on coefficients in the DG local system of `p` and `D` the twisted
differential of `M`. -/
theorem exists_rowFiniteHomologous_fibrationComparison_sub_eq (M : BrownModel B b H R P ind)
    (M' : BrownModel B b H R Q indQ) (p : C(E, B)) :
    ∃ (η : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle)
      (K : (P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) →ₗ[R]
        cubicalChainModule (MooreReplacement p) H R),
      ∀ u, M.fibrationComparison p u - M'.fibrationComparison p (η.ν.coefficientMap u) =
        cubicalChainModuleDifferential (MooreReplacement p) H R (K u) +
          K (M.cocycle.coefficientDifferential
            (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u) := by
  obtain ⟨η, k, -, hk⟩ := M.exists_rowFiniteHomologous_homotopy M'
  refine ⟨η, coefficientPairing k (Fiber.appendFromMap p b) ∘ₗ Finsupp.mapRange.linearMap
    ((InternalGrading.ofDecomposition
      (cubicalChainModuleGrading (Fiber p b) (MooreLoopSpace B b) R)).koszulTwist 1), fun u ↦ ?_⟩
  rw [fibrationComparison_def, fibrationComparison_def,
    coefficientPairing_coefficientMap _ _ Fiber.appendFromMap_op_smul]
  exact coefficientPairing_sub_coefficientPairing M.cocycle hk Fiber.appendFromMap_op_smul u

/-- **Brown's theorem does not depend on the Brown model.** If every relative cycle of the
fibration comparison of a Brown model `M'` at `b` is a relative boundary, then so is every
relative cycle `(u, w)` of the fibration comparison of any other Brown model `M` at `b`, with
`D u = 0` and `Ψ_M u = ∂ w`. -/
theorem exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ) {p : C(E, B)}
    (hM' : ∀ u w, M'.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0 →
      M'.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w →
      ∃ u' w', M'.cocycle.coefficientDifferential
          (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
        M'.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R w' =
          w)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hw : M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w) :
    ∃ u' w', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R w' =
        w := by
  obtain ⟨η, K, hK⟩ := M.exists_rowFiniteHomologous_fibrationComparison_sub_eq M' p
  set hF := cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R
  -- `Ψ_M` is homotopic to `Ψ_{M'} ∘ Φ`, and `Φ` is a homotopy equivalence.
  refine exists_differential_eq_and_add_eq_of_homotopy (f₂ := M'.fibrationComparison p ∘ₗ
      η.ν.coefficientMap) hK (fun u w hu hw ↦ ?_) u w hu hw
  have hP (x : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) := by
    have h := η.homP.coefficientHomotopy_differential hF x
    simp only [RowFiniteContinuationCocycle.coefficientMap_comp,
      RowFiniteContinuationCocycle.coefficientMap_refl, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h.symm
  have hQ (y : Q →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R) := by
    have h := η.homQ.coefficientHomotopy_differential hF y
    simp only [RowFiniteContinuationCocycle.coefficientMap_comp,
      RowFiniteContinuationCocycle.coefficientMap_refl, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h.symm
  exact exists_differential_eq_and_comp_add_eq
    (fun x ↦ (η.ν.coefficientMap_differential hF x).symm)
    (M'.fibrationComparison_coefficientDifferential p)
    (exists_differential_eq_and_add_eq_of_homotopyInverse
      (fun x ↦ (η.ν.coefficientMap_differential hF x).symm)
      (fun y ↦ (η.ν'.coefficientMap_differential hF y).symm) hP hQ)
    hM' u w hu hw

end BrownModel

open Topology Topology.RelCWComplex

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} {C : Set B}
  [CWComplex C] {H : Type*} {R : Type} [CommRing R] {P : Type} {ind : P → ℤ}

/-- **Brown's theorem for every Brown model.** Let `C ⊆ B` be a CW complex containing the path
component of `b`, with Moore paths `τ` from `b` to the centres of its cells, and `p : E → B` a map
whose Moore-path replacement has its end points in `C`. For every Brown model `M` at `b`, the
fibration comparison of `M` is a quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0`
and `Ψ_M u = ∂ w`, is a relative boundary `(D u', Ψ_M u' + ∂ w')`. So the twisted complex of `M`
with coefficients in the DG local system of `p` computes the homology of the total space. -/
theorem BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq
    (M : BrownModel B b H R P ind)
    (τ : ∀ (n : ℕ) (j : cell C n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ C)
    {p : C(E, B)} (hpC : Set.range (endpoint p) ⊆ C)
    (u : P →₀ cubicalChainModule (Fiber p b) (MooreLoopSpace B b) R)
    (w : cubicalChainModule (MooreReplacement p) H R)
    (hu : M.cocycle.coefficientDifferential
      (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u = 0)
    (hw : M.fibrationComparison p u = cubicalChainModuleDifferential (MooreReplacement p) H R w) :
    ∃ u' w', M.cocycle.coefficientDifferential
        (cubicalChainModule_isDGRightModule (Fiber p b) (MooreLoopSpace B b) R) u' = u ∧
      M.fibrationComparison p u' + cubicalChainModuleDifferential (MooreReplacement p) H R w' =
        w :=
  -- Compare with Brown's model of `C`, whose generators are the cells of `C`.
  M.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq_of_brownModel
    (brownModel H R τ hC) (fun _ _ hu hw ↦
      exists_coefficientDifferential_eq_and_brownModel_fibrationComparison_add_eq τ hC p hpC hu hw)
    u w hu hw

end TauCeti
