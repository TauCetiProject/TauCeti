/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.LinearAlgebra.Pi
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity

/-!
# The global Raviart–Thomas space and its conformity in `H(div)`

On a simplicial mesh `M` of `ℝᵈ`, `d ≥ 1`, the global Raviart–Thomas space
`TauCeti.SimplicialMesh.rtFamilies` consists of the families `v` of polynomial fields, one field
`v i ∈ RT_k` per cell, whose normal components agree from both sides of every interior facet. A
family of polynomials is recorded rather than a function on the mesh region, since the field itself
has two values on an interior facet when its tangential component jumps.

The space is conforming in `H(div)`
(`TauCeti.SimplicialMesh.hasWeakDivergenceOn_of_mem_rtFamilies`): a field equal to `v i` on each
cell has a weak divergence on the open mesh domain, and it is the broken divergence, equal to the
polynomial `div (v i)` on each cell. So these fields serve as discrete fluxes in mixed methods for
diffusion problems, with the divergence computed cell by cell. In dimension one the members of the
space are the continuous piecewise polynomials of degree at most `k + 1`, and the statement is their
conformity in `H¹`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, (51.21), p. 387.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {k : ℕ}
  {v : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}

/-- The global Raviart–Thomas space of a mesh: the families of one field of `RT_k` per cell whose
normal components agree on every facet shared by two cells. -/
def rtFamilies (k : ℕ) : Submodule ℝ (Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ) where
  carrier := {v | (∀ i, v i ∈ raviartThomas (Fin d) ℝ k) ∧ ∀ i a j, M.neighbor i a = some j →
    ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      normalComp (v i) ((M.cell i).facetNormal a) x = normalComp (v j) ((M.cell i).facetNormal a) x}
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ _ _ _ _ _ ↦ rfl⟩
  add_mem' hv hw := ⟨fun i ↦ add_mem (hv.1 i) (hw.1 i), fun i a j hj x hx ↦ by
    simp only [Pi.add_apply, normalComp_add, hv.2 i a j hj x hx, hw.2 i a j hj x hx]⟩
  smul_mem' c _ hv := ⟨fun i ↦ Submodule.smul_mem _ c (hv.1 i), fun i a j hj x hx ↦ by
    simp only [Pi.smul_apply, normalComp_smul, hv.2 i a j hj x hx]⟩

/-- A family of polynomial fields lies in the global Raviart–Thomas space iff each field lies in
`RT_k` and the normal components agree on every facet shared by two cells. -/
theorem mem_rtFamilies_iff :
    v ∈ M.rtFamilies k ↔ (∀ i, v i ∈ raviartThomas (Fin d) ℝ k) ∧
      ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
        normalComp (v i) ((M.cell i).facetNormal a) x =
          normalComp (v j) ((M.cell i).facetNormal a) x :=
  (Iff.rfl)

/-- The global Raviart–Thomas space is finite-dimensional. -/
instance : FiniteDimensional ℝ (M.rtFamilies k) := by
  have : FiniteDimensional ℝ (Submodule.pi Set.univ fun _ : Fin M.numCells ↦
      raviartThomas (Fin d) ℝ k) := Module.Finite.equiv (Submodule.piEquiv _).symm
  have hle : M.rtFamilies k ≤ Submodule.pi Set.univ fun _ ↦ raviartThomas (Fin d) ℝ k :=
    fun _ hv i _ ↦ (M.mem_rtFamilies_iff.1 hv).1 i
  exact Submodule.finiteDimensional_of_le hle

/-- **The global Raviart–Thomas space is conforming in `H(div)`.** Let `v` be a member of the
global Raviart–Thomas space of a mesh of `ℝᵈ`, `d ≥ 1`. If the field `g` equals `v i` and the
function `h` equals the polynomial `div (v i)` almost everywhere on each open cell `i`, then `h` is
the weak divergence of `g` on the open mesh domain. -/
theorem hasWeakDivergenceOn_of_mem_rtFamilies (hv : v ∈ M.rtFamilies k)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).cellOpen,
      ∀ l, g x l = polynomialEvalₗ (Fin d) (v i l) x)
    (hh : ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).cellOpen,
      h x = polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) :
    HasWeakDivergenceOn volume M.domainOpens g h := by
  -- The field of the polynomials `v i`, its smoothness and its classical divergence.
  let w (i : Fin M.numCells) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v i l) x
  have hw (i) : ContDiff ℝ 1 (w i) := contDiff_euclidean.2 fun l ↦ (v i l).contDiff_polynomialEvalₗ
  have hdiv (i) (x) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (w i) x) =
      polynomialEvalₗ (Fin d) (polyDivergence (v i)) x := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ), polyDivergence_apply,
      map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : fderiv ℝ (polynomialEvalₗ (Fin d) (v i l)) x = _ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp x
        ((hw i).differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [← fderiv_polynomialEvalₗ_single, hl]
    simp [EuclideanSpace.inner_single_left]
  have hnormal (i) (n x : EuclideanSpace ℝ (Fin d)) : ⟪w i x, n⟫ = normalComp (v i) n x := by
    simp [w, normalComp_def, PiLp.inner_apply]
  refine M.hasWeakDivergenceOn_of_inner_facetNormal_eq (w := w) (fun i x _ ↦ (hw i).contDiffAt)
    (fun i a j hj x hx ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_
  · rw [hnormal, hnormal]
    exact (M.mem_rtFamilies_iff.1 hv).2 i a j hj x hx
  · filter_upwards [hg i] with x hx
    exact PiLp.ext hx
  · filter_upwards [hh i] with x hx
    rw [hx, hdiv]

end SimplicialMesh

end TauCeti
