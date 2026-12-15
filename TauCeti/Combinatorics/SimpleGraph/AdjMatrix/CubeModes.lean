/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BoxProd
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# 3D Kronecker-sum cube modes

Defines the three axis operators on `(V × W) × U`, proves pairwise commutativity
`[axisX A, axisY B] = [axisX A, axisZ C] = [axisY B, axisZ C] = 0`, shows that the product
mode `(v ⊗ w) ⊗ u` of vectors scaled by `A`, `B`, `C` (by `lamA`, `lamB`, `lamC`) is scaled by
`lamA + lamB + lamC`,
and identifies the adjacency matrix of the iterated box product `(G □ H) □ K` with
`Matrix.cubeHamiltonian (G.adjMatrix R) (H.adjMatrix R) (K.adjMatrix R)` via
`SimpleGraph.adjMatrix_boxProd`.

## Main results

* `Matrix.axisX`, `Matrix.axisY`, `Matrix.axisZ`: axis operators on `(V × W) × U`.
* `Matrix.cubeHamiltonian`: 3D Kronecker-sum operator.
* `Matrix.commute_axisX_axisY`, `Matrix.commute_axisX_axisZ`, `Matrix.commute_axisY_axisZ`.
* `Matrix.cubeMode`: product mode `(v ⊗ w) ⊗ u`.
* `Matrix.cubeHamiltonian_mulVec_cubeMode`: additive scaling on product modes.
* `SimpleGraph.adjMatrix_boxProd_boxProd`: `A((G □ H) □ K) = cubeHamiltonian A(G) A(H) A(K)`.
* `SimpleGraph.adjMatrix_boxProd_boxProd_mulVec_cubeMode`: additive scaling on `(G □ H) □ K`.

The scaling identities say nothing about whether the product mode is nonzero, so they are
eigenvector statements only when it is (for instance, over a ring without zero divisors and
nonzero factors).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §1.4.6, p. 10.
* `TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BoxProd` (`SimpleGraph.adjMatrix_boxProd`).
* `TauCeti.LinearAlgebra.Matrix.Kronecker.Basic` (`Matrix.kronecker_mulVec_mul`,
  `Matrix.commute_kronecker_one_one_kronecker`).
-/

public section

open scoped Kronecker

namespace Matrix

variable {V W U R : Type*}

/-! ## Axis operators and commutativity -/

/-- X-axis operator `A ⊗ I ⊗ I` on `(V × W) × U`. -/
def axisX [DecidableEq W] [DecidableEq U] [Zero R] [One R] [Mul R] (A : Matrix V V R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  (A ⊗ₖ (1 : Matrix W W R)) ⊗ₖ (1 : Matrix U U R)

/-- Y-axis operator `I ⊗ B ⊗ I` on `(V × W) × U`. -/
def axisY [DecidableEq V] [DecidableEq U] [Zero R] [One R] [Mul R] (B : Matrix W W R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  ((1 : Matrix V V R) ⊗ₖ B) ⊗ₖ (1 : Matrix U U R)

/-- Z-axis operator `I ⊗ I ⊗ C` on `(V × W) × U`. -/
def axisZ [DecidableEq V] [DecidableEq W] [Zero R] [One R] [Mul R] (C : Matrix U U R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  (1 : Matrix (V × W) (V × W) R) ⊗ₖ C

/-- 3D Kronecker-sum Hamiltonian `axisX A + axisY B + axisZ C`. -/
def cubeHamiltonian [DecidableEq V] [DecidableEq W] [DecidableEq U]
    [Zero R] [One R] [Mul R] [Add R]
    (A : Matrix V V R) (B : Matrix W W R) (C : Matrix U U R) :
    Matrix ((V × W) × U) ((V × W) × U) R :=
  axisX (W := W) (U := U) A + axisY (V := V) (U := U) B + axisZ (V := V) (W := W) C

/-- Distinct axes commute: `axisX A` and `axisY B` commute. -/
theorem commute_axisX_axisY [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (B : Matrix W W R) :
    Commute (axisX (W := W) (U := U) A) (axisY (V := V) (U := U) B) := by
  simp only [axisX, axisY, Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-- Distinct axes commute: `axisX A` and `axisZ C` commute. -/
theorem commute_axisX_axisZ [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (C : Matrix U U R) :
    Commute (axisX (W := W) (U := U) A) (axisZ (V := V) (W := W) C) :=
  commute_kronecker_one_one_kronecker (A ⊗ₖ (1 : Matrix W W R)) C

/-- Distinct axes commute: `axisY B` and `axisZ C` commute. -/
theorem commute_axisY_axisZ [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (B : Matrix W W R) (C : Matrix U U R) :
    Commute (axisY (V := V) (U := U) B) (axisZ (V := V) (W := W) C) :=
  commute_kronecker_one_one_kronecker ((1 : Matrix V V R) ⊗ₖ B) C

/-! ## Product modes and additive scaling -/

/-- Pure tensor product vector `(v ⊗ w) ⊗ u` on `(V × W) × U`. -/
def cubeMode [Mul R] (v : V → R) (w : W → R) (u : U → R) : (V × W) × U → R :=
  fun p ↦ (v p.1.1 * w p.1.2) * u p.2

/-- Additive scaling of the 3D Kronecker-sum Hamiltonian on product modes: if `A`, `B`, `C`
scale `v`, `w`, `u` by `λA`, `λB`, `λC`, then
`(A ⊗ I ⊗ I + I ⊗ B ⊗ I + I ⊗ I ⊗ C) (v ⊗ w ⊗ u) = (λA + λB + λC) (v ⊗ w ⊗ u)`. -/
theorem cubeHamiltonian_mulVec_cubeMode
    [Fintype V] [Fintype W] [Fintype U]
    [DecidableEq V] [DecidableEq W] [DecidableEq U] [CommSemiring R]
    (A : Matrix V V R) (B : Matrix W W R) (C : Matrix U U R)
    (v : V → R) (w : W → R) (u : U → R) (lamA lamB lamC : R)
    (hA : A *ᵥ v = lamA • v) (hB : B *ᵥ w = lamB • w) (hC : C *ᵥ u = lamC • u) :
    cubeHamiltonian A B C *ᵥ cubeMode v w u = (lamA + lamB + lamC) • cubeMode v w u := by
  funext p
  simp only [cubeHamiltonian, add_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx : (axisX (W := W) (U := U) A *ᵥ cubeMode v w u) p = lamA * cubeMode v w u p := by
    unfold axisX cubeMode
    rw [kronecker_mulVec_mul (A ⊗ₖ (1 : Matrix W W R)) (1 : Matrix U U R)
      (fun q : V × W ↦ v q.1 * w q.2) u,
      kronecker_mulVec_mul A (1 : Matrix W W R) v w, hA, one_mulVec, one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : (axisY (V := V) (U := U) B *ᵥ cubeMode v w u) p = lamB * cubeMode v w u p := by
    unfold axisY cubeMode
    rw [kronecker_mulVec_mul ((1 : Matrix V V R) ⊗ₖ B) (1 : Matrix U U R)
      (fun q : V × W ↦ v q.1 * w q.2) u,
      kronecker_mulVec_mul (1 : Matrix V V R) B v w, hB, one_mulVec, one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hz : (axisZ (V := V) (W := W) C *ᵥ cubeMode v w u) p = lamC * cubeMode v w u p := by
    unfold axisZ cubeMode
    rw [kronecker_mulVec_mul (1 : Matrix (V × W) (V × W) R) C
      (fun q : V × W ↦ v q.1 * w q.2) u, one_mulVec, hC]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hx, hy, hz]
  ring

end Matrix

namespace SimpleGraph

open Matrix
open scoped Kronecker

variable {V W U : Type*}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

/-- The adjacency matrix of the iterated 3D box product `(G □ H) □ K` equals
`Matrix.cubeHamiltonian (G.adjMatrix R) (H.adjMatrix R) (K.adjMatrix R)`. -/
theorem adjMatrix_boxProd_boxProd [DecidableEq V] [DecidableEq W] [DecidableEq U]
    [DecidableRel ((G □ H) □ K).Adj] (R : Type*) [NonAssocSemiring R] :
    ((G □ H) □ K).adjMatrix R =
      Matrix.cubeHamiltonian (G.adjMatrix R) (H.adjMatrix R) (K.adjMatrix R) := by
  classical
  rw [adjMatrix_boxProd (G := G □ H) (H := K) R, adjMatrix_boxProd (G := G) (H := H) R]
  simp only [Matrix.cubeHamiltonian, Matrix.axisX, Matrix.axisY, Matrix.axisZ,
    Matrix.add_kronecker]

/-- If the adjacency matrices of `G`, `H`, `K` scale `v`, `w`, `u` by `λG`, `λH`, `λK`, then
the adjacency matrix of `(G □ H) □ K` scales the product mode by `λG + λH + λK`. -/
theorem adjMatrix_boxProd_boxProd_mulVec_cubeMode
    [Fintype V] [Fintype W] [Fintype U]
    [DecidableRel ((G □ H) □ K).Adj]
    {R : Type*} [CommSemiring R]
    (v : V → R) (w : W → R) (u : U → R) (lamG lamH lamK : R)
    (hG : G.adjMatrix R *ᵥ v = lamG • v)
    (hH : H.adjMatrix R *ᵥ w = lamH • w)
    (hK : K.adjMatrix R *ᵥ u = lamK • u) :
    ((G □ H) □ K).adjMatrix R *ᵥ Matrix.cubeMode v w u =
      (lamG + lamH + lamK) • Matrix.cubeMode v w u := by
  classical
  rw [adjMatrix_boxProd_boxProd (G := G) (H := H) (K := K) R]
  exact Matrix.cubeHamiltonian_mulVec_cubeMode
    (G.adjMatrix R) (H.adjMatrix R) (K.adjMatrix R) v w u lamG lamH lamK hG hH hK

end SimpleGraph
