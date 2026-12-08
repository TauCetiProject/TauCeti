/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Examples.AlgebraicTopology.Homotopy.MooreSpace

import TauCeti.Geometry.Sphere.Connected

/-!
# Checks of the kernel of the direct map of the constant loops on spheres and on `M(ℤ/3, 2)`

Let `Q` be a path-connected space with a point `x`, `𝓛₀Q` its contractible free loops,
`i_Q : Q → 𝓛₀Q` the constant loops and `𝓕 = C_*(Ω𝓛₀Q)` the DG local system of the inclusion of
the constant loop at `x`. Barraud, Damian, Humilière and Oancea detect closed characteristics on
the cotangent bundle of `Q` through the kernel of the direct map
`i_{Q*} : H(Q; i_Q^* 𝓕) → H(𝓛₀Q; 𝓕)`, here computed by Brown models. This file checks the first
two cases of their Proposition 5.11 for `i_{Q*}` on spheres, and the size of the kernel in degree
zero on `S²` and on the Moore space `M(ℤ/3, 2)`.

* **`S²`**: `π₂(S²) ≅ ℤ` is nontrivial, so the kernel of `i_{S²*}` in degree zero contains a copy
  of `ℤ` (`TauCeti.BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero`).
  With ordinary coefficients `i_{S²*}` is injective, so this kernel comes from the coefficients.
  It is the kernel of the augmentation `ℤ[π₂(S²)] = ℤ[ℤ] → ℤ`, free of countably infinite rank
  (`rank_kernel_homologyMap_directMap_constContractibleLoop_sphere_two_zero`).
* **`Sⁿ⁺³`**: the homotopy groups `π₂, …, π_{n+2}` of `Sⁿ⁺³` vanish and `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, so
  the kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` is `ℤ`
  (`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv`).
  It contains a class killed by no nonzero integer.
* **`S³`**: for `n = 0`, the kernel of `i_{S³*}` in degree `-1` is `H₁(Ω²S³; ℤ) ≅ π₃(S³) ≅ ℤ`. It
  contains a class killed by no nonzero integer, in particular not by `2`. This is the class
  through which the cotangent criterion of Barraud, Damian, Humilière and Oancea detects closed
  characteristics on hypersurfaces of `T*S³`, including those bounding a tube around the graph of
  a nowhere-vanishing one-form, which misses the zero section.
* **`M(ℤ/3, 2)`**: `π₂(M(ℤ/3, 2)) ≅ ℤ/3`, so the double loop space has three path components and
  the kernel of `i_{Q*}` in degree zero, with coefficients in `ℤ/2`, is two-dimensional
  (`finrank_kernel_homologyMap_directMap_constContractibleLoop_mooreSpace_zero`).
  Since `π₂ ≅ ℤ/3 ≠ 0`, the homotopy-group hypothesis of Theorem 5.15 of Barraud, Damian,
  Humilière and Oancea holds here. Squaring is onto every `π_ℓ(M(ℤ/3, 2))`
  (`TauCeti.Examples.MooreSpace.surjective_sq_homotopyGroup_mooreSpace`), so `π_ℓ ⊗ ℤ/2 = 0` for
  all `ℓ ≥ 2` and the hypothesis `π_ℓ ⊗ ℤ/2 ≠ 0` of their Theorem C fails.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.9 and the remark after it,
  and Proposition 5.11, Theorems 5.15 and C.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Module HomologicalComplex
open scoped Cardinal Topology Topology.Homotopy

namespace TauCeti

namespace Examples.ConstantLoopKernel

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
theorem exists_homologyMap_directMap_constContractibleLoop_sphere_two_eq_zero_and_injective_smul :
    ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0).hom z =
        0 ∧ Function.Injective fun d : ℤ ↦ d • z := by
  have := nontrivial_homotopyGroup_sphere (n := 0) finrank_euclideanSpace_fin x
  obtain ⟨f, hf, hf0⟩ :=
    BrownModel.exists_injective_homologyMap_directMap_constContractibleLoop_zero _ x M N ν hk_mem hk
  exact ⟨f 1, hf0 1, fun d d' h ↦
    hf ((f.toAddMonoidHom.apply_int _ d).trans (h.trans (f.toAddMonoidHom.apply_int _ d').symm))⟩

/-- **On `S²` the kernel of `i_{S²*}` in degree zero is free of countably infinite rank**: it is the
kernel of the augmentation `ℤ[π₂(S²)] → ℤ`, with `π₂(S²) ≅ ℤ`, so it has a basis indexed by the
nonzero integers, for every continuation cocycle `ν` lifting the constant loops up to a
homotopy. Its freeness is
`TauCeti.BrownModel.free_kernel_homologyMap_directMap_constContractibleLoop_zero`. -/
theorem rank_kernel_homologyMap_directMap_constContractibleLoop_sphere_two_zero :
    Module.rank ℤ ↥(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) =
        ℵ₀ := by
  rw [BrownModel.rank_kernel_homologyMap_directMap_constContractibleLoop_zero _ x M N ν hk_mem hk]
  have hπ : Cardinal.mk (π_ 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) = ℵ₀ :=
    (Cardinal.mk_congr (Additive.ofMul.trans
      (homotopyGroupSphereAddEquivOfFinrankEq (n := 0) finrank_euclideanSpace_fin x).toEquiv)).trans
      Cardinal.mk_int
  have := Cardinal.infinite_iff.2 hπ.ge
  -- The nontrivial elements are the complement of `{1}` in a countably infinite set.
  exact (Cardinal.mk_compl_of_infinite {1}
    (by rw [Cardinal.mk_singleton, hπ]; exact Cardinal.one_lt_aleph0)).trans hπ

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

/-- **The kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` is `ℤ`**: it is `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, for every
continuation cocycle `ν` lifting the constant loops up to a homotopy, since the homotopy groups
`π₂, …, π_{n+2}` of `Sⁿ⁺³` vanish. For `n = 0` this is `H₁(Ω²S³; ℤ) ≅ π₃(S³) ≅ ℤ`. -/
def kernelHomologyMapDirectMapConstContractibleLoopSphereAddEquivInt :
    ↑(kernel (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))) : ModuleCat.{0} ℤ) ≃+ ℤ :=
  (BrownModel.kernelHomologyMapDirectMapConstContractibleLoopAddEquiv ν hk_mem hk n
    fun _ hj ↦ subsingleton_homotopyGroup_sphere_of_lt (n := n + 3) finrank_euclideanSpace_fin
      (by simp; omega) x).symm.trans
      (homotopyGroupSphereAddEquivOfFinrankEq (n := n + 1) finrank_euclideanSpace_fin x)

/-- **On `Sⁿ⁺³` the kernel of `i_{Sⁿ⁺³*}` in degree `-(n + 1)` contains a class killed by no
nonzero integer**: the class corresponding to a generator of `π_{n+3}(Sⁿ⁺³) ≅ ℤ`, for every
continuation cocycle `ν` lifting the constant loops up to a homotopy. For `n = 0` it is a generator
of `H₁(Ω²S³; ℤ) ≅ π₃(S³)`, and the kernel of `i_{S³*}` is not `2`-torsion, as the third case of
Proposition 5.11 predicts for `d = 2`. -/
theorem exists_homologyMap_directMap_constContractibleLoop_sphere_eq_zero_and_injective_smul :
    ∃ z, (homologyMap (ν.directMap (fibrationLocalSystem ℤ
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x)))
        (-(n + 1 : ℕ))).hom z = 0 ∧ Function.Injective fun d : ℤ ↦ d • z := by
  -- The inverse of `kernelHomologyMapDirectMapConstContractibleLoopSphereAddEquivInt`, followed
  -- by the inclusion of the kernel, is injective and sends `d` to `d` times the class of the
  -- generator.
  let i := homologyMap (ν.directMap (fibrationLocalSystem ℤ
    (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) (-(n + 1 : ℕ))
  let φ : ℤ →+ _ := (kernel.ι i).hom.toAddMonoidHom.comp
    (kernelHomologyMapDirectMapConstContractibleLoopSphereAddEquivInt n x ν hk_mem
      hk).symm.toAddMonoidHom
  have hinj : Function.Injective φ :=
    ((ModuleCat.mono_iff_injective _).1 inferInstance).comp (AddEquiv.injective _)
  exact ⟨φ 1, kernel.condition_apply i _, fun d d' h ↦
    hinj ((φ.apply_int _ d).trans (h.trans (φ.apply_int _ d').symm))⟩

end Sphere

/-! ### `M(ℤ/3, 2)`: a two-dimensional mod-two kernel in degree zero -/

section MooreSpace

open Examples.MooreSpace

attribute [local instance] simplyConnectedSpace_mooreSpace

variable (x : mooreSpace) (M : BrownModel mooreSpace x H (ZMod 2) P ind)
  (N : BrownModel (contractibleLoops mooreSpace) (constContractibleLoop x) H (ZMod 2) S indS)
  (ν : RowFiniteContinuationCocycle
    (M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)) N.cocycle)
  {k : P → cubicalChainModule (MoorePathFrom (contractibleLoops mooreSpace)
    (constContractibleLoop x)) H (ZMod 2)}
  (hk_mem : ∀ y, k y ∈ cubicalChainModuleGrading (MoorePathFrom (contractibleLoops mooreSpace)
    (constContractibleLoop x)) H (ZMod 2) (-ind y - 1))
  (hk : ∀ y, cubicalChainModuleDifferential (MoorePathFrom (contractibleLoops mooreSpace)
        (constContractibleLoop x)) H (ZMod 2) (k y) +
      rowFiniteSignedMap (R := ZMod 2)
        (A := loopChainAlgebra (contractibleLoops mooreSpace) (constContractibleLoop x) (ZMod 2))
        (𝒜 := cubicalChainGrading (MooreLoopSpace (contractibleLoops mooreSpace)
          (constContractibleLoop x)) (ZMod 2)) k
        ((M.cocycle.map (loopChainMap (ZMod 2) constContractibleLoop rfl)).m y) =
    cubicalChainModuleLinearMap (ZMod 2) (MoorePathFrom.map constContractibleLoop rfl)
        (M.comparison y) -
      Finsupp.linearCombination (loopChainAlgebra (contractibleLoops mooreSpace)
        (constContractibleLoop x) (ZMod 2)) N.comparison (ν.ν y))
include hk_mem hk

/-- **On `M(ℤ/3, 2)` the mod-two kernel of `i_{Q*}` in degree zero is two-dimensional**, for every
continuation cocycle `ν` lifting the constant loops up to a homotopy. The double loop space has
`π₀ = π₂(M(ℤ/3, 2)) ≅ ℤ/3`, three components, so the augmentation
`H₀(Ω²M(ℤ/3, 2); ℤ/2) = (ℤ/2)³ → ℤ/2` has a two-dimensional kernel. Squaring is onto every higher
homotopy group of `M(ℤ/3, 2)`
(`TauCeti.Examples.MooreSpace.surjective_sq_homotopyGroup_mooreSpace`), so the hypothesis
`π_ℓ ⊗ ℤ/2 ≠ 0` of Theorem C of Barraud–Damian–Humilière–Oancea fails, while the hypothesis
`π₂ ≠ 0` of their Theorem 5.15 holds and this kernel is the one its proof uses. -/
theorem finrank_kernel_homologyMap_directMap_constContractibleLoop_mooreSpace_zero :
    Module.finrank (ZMod 2) ↥(kernel (homologyMap (ν.directMap (fibrationLocalSystem (ZMod 2)
      (ContinuousMap.const Unit (constContractibleLoop x)) (constContractibleLoop x))) 0)) = 2 := by
  rw [BrownModel.finrank_kernel_homologyMap_directMap_constContractibleLoop_zero _ x M N ν hk_mem
    hk, Nat.card_congr (Additive.ofMul.trans (homotopyGroupTwoAddEquiv x).toEquiv), Nat.card_zmod]

end MooreSpace

end Examples.ConstantLoopKernel

end TauCeti
