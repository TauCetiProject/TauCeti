/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BoxProd
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Prod

/-!
# Open cube modes via iterated box products

Defines the open 3D cube `P_N □ P_N □ P_N` (`openCubeGraph`), its real adjacency matrix
(`openCubeAdj`), and the product sine modes (`cubeSinVec`). Proves that `cubeSinVec N i j k`
(whose components are `sin (π * m * (x + 1) / (N + 1))` for every index `m : ℕ`, vanishing when
any index is `0` or `N + 1`) satisfies the eigenvalue equation of `openCubeAdj N` with eigenvalue
`2 cos(π i / (N + 1)) + 2 cos(π j / (N + 1)) + 2 cos(π k / (N + 1))`, and at `N = 4` the
fundamental mode `(1, 1, 1)` has eigenvalue `3 φ`.

## Main results

* `TauCeti.openCubeGraph` : the iterated box product `(P_N □ P_N) □ P_N`.
* `TauCeti.openCubeAdj` : its real adjacency matrix.
* `TauCeti.cubeSinVec` : the 3D product sine mode.
* `TauCeti.openCubeAdj_mulVec_cubeSinVec` : eigenvector equation on the open cube.
* `TauCeti.openCubeAdj_four_mulVec_cubeSinVec_one` : fundamental mode at `N = 4` has
  eigenvalue `3 φ`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  §1.4.4, §1.4.6.
-/

public section

open Matrix Real SimpleGraph

namespace TauCeti

/-- The open cube `P_N □ P_N □ P_N` on `(Fin N × Fin N) × Fin N`. -/
abbrev openCubeGraph (N : ℕ) : SimpleGraph ((Fin N × Fin N) × Fin N) :=
  boxProd (boxProd (pathGraph N) (pathGraph N)) (pathGraph N)

/-- The real adjacency matrix of the open cube, with Tau Ceti's decidability instance for `□`. -/
noncomputable def openCubeAdj (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin N) ((Fin N × Fin N) × Fin N) ℝ :=
  (openCubeGraph N).adjMatrix ℝ

theorem openCubeAdj_def (N : ℕ) : openCubeAdj N = (openCubeGraph N).adjMatrix ℝ := by
  rw [openCubeAdj]

@[simp]
theorem openCubeAdj_apply (N : ℕ) (x y : (Fin N × Fin N) × Fin N) :
    openCubeAdj N x y = if (openCubeGraph N).Adj x y then 1 else 0 := by
  simp [openCubeAdj_def, adjMatrix_apply]

/-- The product sine vector `x ↦ pathSinVec N i x₁ · pathSinVec N j x₂ · pathSinVec N k x₃`. -/
noncomputable def cubeSinVec (N i j k : ℕ) (x : (Fin N × Fin N) × Fin N) : ℝ :=
  pathSinVec N i x.1.1 * pathSinVec N j x.1.2 * pathSinVec N k x.2

@[simp]
theorem cubeSinVec_apply (N i j k : ℕ) (x : (Fin N × Fin N) × Fin N) :
    cubeSinVec N i j k x = pathSinVec N i x.1.1 * pathSinVec N j x.1.2 * pathSinVec N k x.2 := by
  rw [cubeSinVec]

/-- `cubeSinVec N i j k` (with sine components at every index `i, j, k : ℕ`, vanishing when any
index is `0` or `N + 1`) satisfies the `openCubeAdj N` eigenvalue equation with eigenvalue equal
to the sum of the three path eigenvalues. -/
theorem openCubeAdj_mulVec_cubeSinVec (N i j k : ℕ) :
    openCubeAdj N *ᵥ cubeSinVec N i j k =
      (2 * cos (π * i / (N + 1)) + 2 * cos (π * j / (N + 1)) +
        2 * cos (π * k / (N + 1))) • cubeSinVec N i j k := by
  have h12 : (boxProd (pathGraph N) (pathGraph N)).adjMatrix ℝ *ᵥ
      (fun y : Fin N × Fin N => pathSinVec N i y.1 * pathSinVec N j y.2) =
      (2 * cos (π * i / (N + 1)) + 2 * cos (π * j / (N + 1))) •
        (fun y : Fin N × Fin N => pathSinVec N i y.1 * pathSinVec N j y.2) :=
    adjMatrix_boxProd_mulVec ℝ
      (adjMatrix_pathGraph_mulVec_pathSinVec N i)
      (adjMatrix_pathGraph_mulVec_pathSinVec N j)
  have hvec : (fun x : (Fin N × Fin N) × Fin N =>
      (fun y : Fin N × Fin N => pathSinVec N i y.1 * pathSinVec N j y.2) x.1 *
        pathSinVec N k x.2) = cubeSinVec N i j k := by
    ext x
    simp [cubeSinVec_apply]
  have h123 := adjMatrix_boxProd_mulVec ℝ h12 (adjMatrix_pathGraph_mulVec_pathSinVec N k)
  rw [openCubeAdj_def, ← hvec]
  exact h123

/-- At `N = 4` the fundamental mode of the open cube has eigenvalue `3 φ`. -/
theorem openCubeAdj_four_mulVec_cubeSinVec_one :
    openCubeAdj 4 *ᵥ cubeSinVec 4 1 1 1 = (3 * goldenRatio) • cubeSinVec 4 1 1 1 := by
  rw [openCubeAdj_mulVec_cubeSinVec]
  congr 1
  rw [goldenRatio]
  norm_num [cos_pi_div_five]
  ring

end TauCeti
