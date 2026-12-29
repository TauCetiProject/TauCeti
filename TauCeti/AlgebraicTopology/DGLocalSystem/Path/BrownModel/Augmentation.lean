/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Basic

/-!
# Augmentations in a Brown model, and the cocycle with one generator of index zero

Let `M` be a Brown model of the chains `C_*(P_b B; R)` on the based path space of `B`, over the
chains `C_*(Ω_b B; R)` on the Moore loops at `b` (`TauCeti.BrownModel`), with cocycle `m`, and let
`ε` be the augmentation of the loop chains. If `M` has exactly one generator `q` of index `0`, then
`ε(m_{x,q}) = 0` for every generator `x`
(`TauCeti.BrownModel.loopChainAugmentation_cocycle_m_eq_zero_of_unique_index_zero`).

So a twisting cocycle with one generator of index `0` and an entry `m_{x,q}` of nonzero augmentation
is not the cocycle of a Brown model. This detects a wrong choice of signs in the cocycle of a Morse
function with one minimum `q`: the two trajectories from a critical point of index `1` to `q` have
to carry opposite coefficients.

The proof compares augmentations. For every Brown model, the augmentation of the image of `u` under
the comparison `g` is `ε(g(u)) = ∑_x ε(u_x) ε(g(x))`
(`TauCeti.BrownModel.cubicalChainModuleAugmentation_linearCombination_comparison`), and the based
path space is nonempty, so some cycle `u` has `ε(g(u)) = 1`
(`TauCeti.BrownModel.exists_differential_eq_zero_and_augmentation_eq_one`). Here the generators of
nonzero index go to chains of augmentation zero, so `ε(g(u)) = ε(u_q) ε(g(q))` and `ε(g(q))` is a
unit. The row of `x` goes to a boundary, so `ε(m_{x,q}) ε(g(q)) = 0`.

## Main results

* `TauCeti.BrownModel.cubicalChainModuleAugmentation_linearCombination_comparison`:
  `ε(g(u)) = ∑_x ε(u_x) ε(g(x))`, where `g` is the comparison of a Brown model.
* `TauCeti.BrownModel.exists_differential_eq_zero_and_augmentation_eq_one`: a Brown model has a
  cycle whose image has augmentation `1`.
* `TauCeti.BrownModel.loopChainAugmentation_cocycle_m_eq_zero_of_unique_index_zero`: the entries of
  the cocycle ending at the only generator of index `0` have augmentation zero.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

noncomputable section

open Finsupp

namespace TauCeti

namespace BrownModel

variable {B : Type*} [TopologicalSpace B] {b : B} {H : Type*} {R : Type*} [CommRing R]
  {P : Type*} {ind : P → ℤ}

/-- The augmentation of the image of a vector under the comparison of a Brown model, in terms of the
augmentations of its coefficients and of the images of the generators:
`ε(g(u)) = ∑_x ε(u_x) ε(g(x))`. -/
theorem cubicalChainModuleAugmentation_linearCombination_comparison (M : BrownModel B b H R P ind)
    (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison u) =
      u.sum fun x a ↦ loopChainAugmentation B b R a *
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) := by
  simp only [linearCombination_apply, map_finsuppSum, pathFromChainAugmentation_smul]

/-- **A Brown model has a cycle whose image has augmentation `1`.** It is a lift of the point chain
of the constant path, which the comparison reaches up to a boundary since it is a
quasi-isomorphism. -/
theorem exists_differential_eq_zero_and_augmentation_eq_one (M : BrownModel B b H R P ind) :
    ∃ u, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0 ∧
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison u) = 1 := by
  obtain ⟨u, w, hu, hw⟩ := M.exists_differential_eq_and_linearCombination_add_eq 0
    (cubicalChainModulePoint (MoorePathFrom B b) H R (MoorePathFrom.refl B b)) (map_zero _)
    (by rw [map_zero, cubicalChainModuleDifferential_cubicalChainModulePoint])
  refine ⟨u, hu, ?_⟩
  have h := congrArg (cubicalChainModuleAugmentation (MoorePathFrom B b) H R) hw
  rwa [map_add, cubicalChainModuleAugmentation_differential, add_zero,
    cubicalChainModuleAugmentation_cubicalChainModulePoint] at h

/-- When `q` is the only generator of index `0`, the augmentation of the image of `u` in the chains
on the based path space is the product of the augmentations of the coefficient of `q` in `u` and of
the image of `q`: the other generators go to chains of nonzero degree. -/
private theorem augmentation_linearCombination_comparison_of_unique_index_zero
    (M : BrownModel B b H R P ind) {q : P} (huniq : ∀ x, ind x = 0 → x = q)
    (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison u) =
      loopChainAugmentation B b R (u q) *
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison q) := by
  rw [cubicalChainModuleAugmentation_linearCombination_comparison]
  exact Finsupp.sum_eq_single q (fun x _ hx ↦ by
    rw [cubicalChainModuleAugmentation_eq_zero_of_mem (neg_ne_zero.2 fun h ↦ hx (huniq x h))
      (M.comparison_mem x), mul_zero]) fun _ ↦ by rw [map_zero, zero_mul]

/-- **The entries of the cocycle of a Brown model ending at the only generator of index `0` have
augmentation zero.** Let `M` be a Brown model with cocycle `m`, and `q` a generator such that every
generator of index `0` is `q`. Then `ε(m_{x,q}) = 0` for every generator `x`, where `ε` is the
augmentation of the loop chains. -/
theorem loopChainAugmentation_cocycle_m_eq_zero_of_unique_index_zero
    (M : BrownModel B b H R P ind) {q : P} (huniq : ∀ x, ind x = 0 → x = q) (x : P) :
    loopChainAugmentation B b R (M.cocycle.m x q) = 0 := by
  -- Some vector goes to a chain of augmentation `1`, so the image of `q` has unit augmentation.
  obtain ⟨u, -, hu⟩ := M.exists_differential_eq_zero_and_augmentation_eq_one
  rw [M.augmentation_linearCombination_comparison_of_unique_index_zero huniq] at hu
  -- The row of `x` goes to a boundary, which has augmentation zero.
  have hx := congrArg (cubicalChainModuleAugmentation (MoorePathFrom B b) H R)
    (M.linearCombination_comparison_m x)
  rw [M.augmentation_linearCombination_comparison_of_unique_index_zero huniq,
    cubicalChainModuleAugmentation_differential] at hx
  exact (IsUnit.of_mul_eq_one_right _ hu).mul_left_eq_zero.1 hx

end BrownModel

end TauCeti
