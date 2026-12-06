/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# Checks of the kernel of the direct map of the constant loops on spheres

Let `Q` be a path-connected space with a point `x`, `𝓛₀Q` its contractible free loops,
`i_Q : Q → 𝓛₀Q` the constant loops and `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of
the constant loop at `x`. Barraud, Damian, Humilière and Oancea detect closed characteristics on
the cotangent bundle of `Q` through the kernel of the direct map
`i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)`, here computed by Brown models. This file checks the first
two cases of their Proposition 5.11 for `i_{Q*}` on spheres.

* **`S²`**: `π₂(S²) ≅ ℤ` is nontrivial, so the kernel of `i_{S²*}` in degree zero contains a copy
  of `ℤ` (`TauCeti.BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero`).
  With ordinary coefficients `i_{S²*}` is injective, so this kernel comes from the coefficients.
* **`Sⁿ⁺³`**: the homotopy groups `π₂, …, π_{n+2}` of `Sⁿ⁺³` vanish and `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, so
  the kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` is `ℤ`
  (`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`).
  It contains a class killed by no nonzero integer.
* **`S³`**: for `n = 0`, the kernel of `i_{S³*}` in degree `-1` is `H₁(Ω²S³; ℤ) ≅ π₃(S³) ≅ ℤ`. It
  contains a class killed by no nonzero integer, in particular not by `2`. This is the class
  through which the cotangent criterion of Barraud, Damian, Humilière and Oancea detects closed
  characteristics on hypersurfaces of `T*S³`, including those bounding a tube around the graph of
  a nowhere-vanishing one-form, which misses the zero section.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9 and the remark after it,
  and Proposition 5.11.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module HomologicalComplex
open scoped Topology Topology.Homotopy

namespace TauCeti

namespace Examples.ConstantLoopKernel

/-- The unit sphere of a Euclidean space of dimension at least two is path connected. -/
private theorem pathConnectedSpace_sphere (n : ℕ) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
  isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega) 0 zero_le_one

attribute [local instance] pathConnectedSpace_sphere

variable {H : Type*} {P S : Type} {ind : P → ℤ} {indS : S → ℤ}

/-! ### The two-sphere: an infinite cyclic subgroup in degree zero -/

section TwoSphere

variable (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  (M : BrownModel (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x H ℤ P ind)
  (N : BrownModel (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (constContractibleLoop x) H ℤ S indS)
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom
    (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (constContractibleLoop x)) H ℤ}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading (MoorePathFrom
    (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (constContractibleLoop x))
      H ℤ (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential (MoorePathFrom
      (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (constContractibleLoop x))
        H ℤ (k y) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
          (constContractibleLoop x) ℤ)
        (𝒜 := cubicalChainGrading (MooreLoopSpace
          (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
            (constContractibleLoop x)) ℤ) k
        ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination (loopChainAlgebra
        (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (constContractibleLoop x)
          ℤ) N.comparison (ν.ν y))
include hk_mem hk

/-- **On `S²` the kernel of `i_{S²*}` contains `ℤ` in degree zero**: for every continuation cocycle
`ν` lifting the constant loops of `S²` up to a homotopy `k`, the direct map `i_{S²*}` kills a class
of `H⁰(S²; i_{S²}^* 𝓕)` that no nonzero integer kills. -/
example : ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0).hom z =
        0 ∧ Function.Injective fun d : ℤ ↦ d • z := by
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  obtain ⟨f, hf, hf0⟩ :=
    BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero _ x M N ν hk_mem hk
  have hf1 (d : ℤ) : f d = d • f 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  exact ⟨f 1, hf0 1, fun d d' h ↦ hf ((hf1 d).trans (h.trans (hf1 d').symm))⟩

end TwoSphere

/-! ### Spheres of dimension at least three: the kernel is `ℤ` -/

section Sphere

variable (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1)
  {M : BrownModel (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1) x H ℤ P ind}
  {N : BrownModel (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1))
    (constContractibleLoop x) H ℤ S indS}
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom
    (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1)) (constContractibleLoop x))
      H ℤ}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading (MoorePathFrom
    (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1)) (constContractibleLoop x))
      H ℤ (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential (MoorePathFrom
      (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1))
        (constContractibleLoop x)) H ℤ (k y) +
      rowFiniteSignedMap (R := ℤ)
        (A := loopChainAlgebra (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1))
          (constContractibleLoop x) ℤ)
        (𝒜 := cubicalChainGrading (MooreLoopSpace
          (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1))
            (constContractibleLoop x)) ℤ) k
        ((M.cocycle.map (loopChainMap ℤ constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap ℤ (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination (loopChainAlgebra
        (contractibleLoops (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1))
          (constContractibleLoop x) ℤ) N.comparison (ν.ν y))
include hk_mem hk

omit hk_mem hk in
/-- The homotopy groups `π₂, …, π_{n+2}` of `Sⁿ⁺³` vanish. -/
private theorem subsingleton_homotopyGroup_sphere (j : ℕ) (hj : j ≤ n) :
    Subsingleton (π_ (j + 2) (sphere (0 : EuclideanSpace ℝ (Fin (n + 4))) 1) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := n + 3) finrank_euclideanSpace_fin
    (by simp; omega) x

/-- **The kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` is `ℤ`**: it is `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, for every
continuation cocycle `ν` lifting the constant loops up to a homotopy. -/
private def kernelAddEquivInt :
    ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) ≃+ ℤ :=
  (BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk n
    (subsingleton_homotopyGroup_sphere n x)).symm.trans
      (homotopyGroupSphereAddEquivOfFinrankEq (n := n + 1) finrank_euclideanSpace_fin x)

/-- **On `Sⁿ⁺³` the kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` is `ℤ`**, for every continuation
cocycle `ν` lifting the constant loops up to a homotopy. For `n = 0` this is
`H₁(Ω²S³; ℤ) ≅ π₃(S³) ≅ ℤ`. -/
example :
    Nonempty (↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) ≃+ ℤ) :=
  ⟨kernelAddEquivInt n x ν hk_mem hk⟩

/-- **On `Sⁿ⁺³` the kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` contains a class killed by no
nonzero integer**: the class corresponding to a generator of `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, for every
continuation cocycle `ν` lifting the constant loops up to a homotopy. For `n = 0` it is a generator
of `H₁(Ω²S³; ℤ) ≅ π₃(S³)`, and the kernel of `i_{S³*}` is not `2`-torsion, as the third case of
Proposition 5.11 predicts for `d = 2`. -/
theorem exists_homologyMap_directMap_constContractibleLoop_sphere_eq_zero_and_injective_smul :
    ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))).hom z = 0 ∧ Function.Injective fun d : ℤ ↦ d • z := by
  -- The inverse of `kernelAddEquivInt`, followed by the inclusion of the kernel, is injective and
  -- sends `d` to `d` times the class of the generator.
  let i := homologyMap (ν.directMap (fibrationLocalSystem ℤ
    (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-(n + 1 : ℕ))
  let φ : ℤ →+ _ := (kernel.ι i).hom.toAddMonoidHom.comp
    (kernelAddEquivInt n x ν hk_mem hk).symm.toAddMonoidHom
  have hφ (d : ℤ) : φ d = d • φ 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have hinj : Function.Injective φ :=
    ((ModuleCat.mono_iff_injective _).1 inferInstance).comp (AddEquiv.injective _)
  exact ⟨φ 1, kernel.condition_apply i _, fun d d' h ↦
    hinj ((hφ d).trans (h.trans (hφ d').symm))⟩

end Sphere

end Examples.ConstantLoopKernel

end TauCeti
