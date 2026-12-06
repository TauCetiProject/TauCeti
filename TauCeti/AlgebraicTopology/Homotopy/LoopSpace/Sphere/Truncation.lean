/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Truncation
public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic

/-!
# The chains on the loops of a sphere, and the stupid truncation

Let `Sⁿ`, `n ≥ 2`, be the unit sphere of an `(n + 1)`-dimensional real normed space, with a base
point `x`, and let `C_*(ΩSⁿ; k)` be the normalized cubical chains on its Moore loops at `x`, the DG
algebra `TauCeti.loopChainAlgebra` with `C_j` in cohomological degree `-j`. Its homology is `k` in
every degree divisible by `n - 1` (`TauCeti.singularHomologyMooreLoopSpaceSphereIso`), so for
nontrivial `k` it has nonzero chains in each of these degrees
(`TauCeti.cubicalChainGrading_mooreLoopSpace_sphere_ne_bot`): it is not concentrated in finitely
many degrees.

Consequently the two truncations of a DG local system behave differently. The canonical truncation
`τ^{≤ m}`, which keeps the elements of degree below `m` and the cycles of degree `m`, is a sub-DG
module of every DG module over `C_*(ΩSⁿ)` (`TauCeti.DGRightModuleCat.truncLESubmodule`). The stupid
truncation `σ^{≥ m}`, which keeps the elements of cohomological degree at least `m`, that is of
homological degree at most `-m`, is a subcomplex
(`TauCeti.DGRightModuleCat.differential_mem_stupidTruncGESubmodule`), but for `C_*(ΩSⁿ)` acting on
itself and every `m ≤ 0` it is not a sub-DG module
(`TauCeti.not_forall_op_smul_mem_stupidTruncGESubmodule_loopChain_sphere`): the unit lies in it, and
its product with a nonzero chain of homological degree `j (n - 1) > -m` is that chain. For `S³`,
whose loop homology is `ℤ` in every even degree, and homological degree at most `0` or `1`, the
nonzero chains of degree `2` already leave the truncation. This is why DG local systems
with homology bounded below are reached from arbitrary ones through the canonical truncations,
in the passage of Barraud, Damian, Humilière and Oancea from their Theorem K to their
Corollary 4.17.

## Main results

* `TauCeti.cubicalChainGrading_mooreLoopSpace_sphere_ne_bot`: the chains on the loops of `Sⁿ` are
  nonzero in every degree divisible by `n - 1`.
* `TauCeti.not_forall_op_smul_mem_stupidTruncGESubmodule_loopChain_sphere`: the stupid truncations
  of `C_*(ΩSⁿ)` acting on itself are not sub-DG modules.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951)
  (the homology of the loops of a sphere).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §1.2 (truncations).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem K and Corollary 4.17.
-/

public section

open CategoryTheory Limits DirectSum MulOpposite Metric Module

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
  (hn : 2 ≤ n) (x : sphere (0 : E) 1) (k : Type u) [CommRing k] [Nontrivial k]

include hE hn

/-- **The chains on the loops of a sphere are nonzero in every degree divisible by `n - 1`.** For
the unit sphere `Sⁿ`, `n ≥ 2`, of an `(n + 1)`-dimensional real normed space and nontrivial
coefficients `k`, the normalized cubical chains on the Moore loops at any point have a nonzero
element of cohomological degree `-j (n - 1)` for every `j`: their homology in that degree is `k`. -/
theorem cubicalChainGrading_mooreLoopSpace_sphere_ne_bot (j : ℕ) :
    cubicalChainGrading (MooreLoopSpace (sphere (0 : E) 1) x) k (-((j * (n - 1) : ℕ) : ℤ)) ≠
      ⊥ := by
  intro hbot
  -- Every chain of dimension `j (n - 1)` vanishes, since its image in the algebra does.
  have : Subsingleton (NormalizedCubicalChain (MooreLoopSpace (sphere (0 : E) 1) x) k
      (j * (n - 1))) := by
    refine ⟨fun y y' ↦ DirectSum.of_injective (β := fun i ↦
      NormalizedCubicalChain (MooreLoopSpace (sphere (0 : E) 1) x) k i) (j * (n - 1)) ?_⟩
    have hy := cubicalChainLof_mem _ k y
    have hy' := cubicalChainLof_mem _ k y'
    rw [hbot, Submodule.mem_bot] at hy hy'
    exact hy.trans hy'.symm
  -- So the cubical homology in that degree vanishes, while it is isomorphic to `k`.
  have hzero : IsZero (((normalizedCubicalChainComplex k).obj
      (TopCat.of (MooreLoopSpace (sphere (0 : E) 1) x))).homology (j * (n - 1))) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of k (NormalizedCubicalChain (MooreLoopSpace (sphere (0 : E) 1) x) k
        (j * (n - 1)))))
  have hk := (hzero.of_iso ((singularHomologyMooreLoopSpaceSphereIso hE hn x k j).symm ≪≫
    singularCubicalHomologyIso k _ _))
  exact not_subsingleton k (ModuleCat.isZero_iff_subsingleton.1 hk)

/-- **The stupid truncations of the chains on the loops of a sphere are not sub-DG modules.** For
the unit sphere `Sⁿ`, `n ≥ 2`, of an `(n + 1)`-dimensional real normed space, nontrivial
coefficients `k` and `m ≤ 0`, the elements of `C_*(ΩSⁿ; k)` of cohomological degree at least `m`
(homological degree at most `-m`) are not stable under right multiplication by `C_*(ΩSⁿ; k)`: the
chains do not vanish in the degrees `-j (n - 1) < m`
(`TauCeti.cubicalChainGrading_mooreLoopSpace_sphere_ne_bot`). They do form a subcomplex
(`TauCeti.DGRightModuleCat.differential_mem_stupidTruncGESubmodule`). -/
theorem not_forall_op_smul_mem_stupidTruncGESubmodule_loopChain_sphere {m : ℤ} (hm : m ≤ 0) :
    ¬ ∀ (a : loopChainAlgebra (sphere (0 : E) 1) x k)
      (y : DGRightModuleCat.of (loopChain_isDGAlgebra (sphere (0 : E) 1) x k).isDGRightModule),
      y ∈ DGRightModuleCat.stupidTruncGESubmodule
          (DGRightModuleCat.of (loopChain_isDGAlgebra (sphere (0 : E) 1) x k).isDGRightModule) m →
        op a • y ∈ DGRightModuleCat.stupidTruncGESubmodule
          (DGRightModuleCat.of
            (loopChain_isDGAlgebra (sphere (0 : E) 1) x k).isDGRightModule) m := by
  rw [DGRightModuleCat.forall_op_smul_mem_stupidTruncGESubmodule_iff _ hm]
  intro H
  -- The degree `-j (n - 1)` lies below `m` once `j > -m`, since `n - 1 ≥ 1`.
  refine cubicalChainGrading_mooreLoopSpace_sphere_ne_bot hE hn x k ((-m).toNat + 1) (H _ ?_)
  have : (-m).toNat + 1 ≤ ((-m).toNat + 1) * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end TauCeti
