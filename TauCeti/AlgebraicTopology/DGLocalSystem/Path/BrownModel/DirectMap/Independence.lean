/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation

/-!
# Brown's isomorphism does not depend on the Brown model

Let `m` be a twisting cocycle over the chains on the Moore loops of `(B, b)`, and `p : E → B` a map.
A Brown model `M` with cocycle `m` identifies the homology of the twisted complex of `m` with
coefficients in the DG local system `C_*(F'_p)` with the homology of the total space `E`
(`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq`). The twisted complex depends on `m` only, but
the isomorphism is built from the comparison `g_M : K_m → C_*(P_b B)` of the model. This file shows
how far it depends on it.

The identity of `m` is a continuation cocycle over the identity of `B` between any two Brown models
`M` and `N` with cocycle `m`. If `g_M` and `g_N` have the same augmentations on the generators of
index zero, its direct map corresponds to the identity of `E` under the two isomorphisms, which are
therefore equal (`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq`).

In general the two augmentations differ by a unit of the ground ring `R`
(`TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`). So when `1` is the only
unit of `R`, for instance for `R = ZMod 2`, and the generators have nonnegative indices, the
isomorphism depends on the cocycle only (`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq`).
This applies to the Barraud–Cornea cocycles of Morse functions, which are cocycles of many Brown
models: one for each choice of chains on the Latour cells.

## Main results

* `TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`: the augmentations of the
  comparisons of two Brown models with the same cocycle, on the generators of index zero, differ by
  a unit of the ground ring.
* `TauCeti.BrownModel.augmentation_comparison_eq_of_cocycle_eq`: over a ring whose only unit is `1`,
  the comparisons of two Brown models with the same cocycle have the same augmentations on the
  generators of index zero.
* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq`: two Brown models with
  the same cocycle and the same augmentations give the same isomorphism.
* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq`: over a ring whose only unit is `1`, two
  Brown models with the same cocycle give the same isomorphism.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Finsupp

namespace TauCeti

namespace BrownModel

section Augmentation

universe u

variable {B : Type u} [TopologicalSpace B] {b : B} {H : Type*} {R : Type u} [CommRing R]
  {P : Type u} {ind : P → ℤ}

/-- **The augmentations of Brown models with the same cocycle differ by a unit.** Let `M` and `N` be
Brown models at `b` with equal cocycles, whose generators have nonnegative indices. Then there is a
unit `u` of the ground ring such that `ε(g_N(x)) = u ε(g_M(x))` on every generator `x` of index
zero. -/
theorem exists_units_augmentation_comparison_eq_mul {M N : BrownModel B b H R P ind}
    (h : M.cocycle = N.cocycle) (hind : ∀ x, 0 ≤ ind x) :
    ∃ u : Rˣ, ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (N.comparison x) =
        u * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) := by
  obtain ⟨ν, -, -, -, hν, -⟩ := exists_rowFiniteContinuationCocycle_map_homotopy_id.{_, 0} M
  -- The rows of `ν` are those of the identity.
  have hν' (O : BrownModel B b H R P ind) (y : P) :
      linearCombination (loopChainAlgebra B b R) O.comparison (ν.ν y) = O.comparison y := by
    rw [hν, RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul]
  -- So `ν` multiplies the augmentations by a scalar `r` from `M` to `N`, and by a scalar `s` from
  -- `N` to `M`, and these are inverse to each other.
  obtain ⟨r, hr, -⟩ := M.existsUnique_augmentation_eq_mul (N.copy _ h.symm) hind ν
  obtain ⟨s, hs, -⟩ := (N.copy _ h.symm).existsUnique_augmentation_eq_mul M hind ν
  have hsr : s * r = 1 :=
    (M.existsUnique_augmentation_eq_mul M hind ν).unique
      (fun y hy ↦ by rw [hs y hy, mul_assoc, ← hr y hy, hν'])
      (fun y _ ↦ by rw [hν', one_mul])
  refine ⟨⟨r, s, (mul_comm r s).trans hsr, hsr⟩, fun x hx ↦ ?_⟩
  have := hr x hx
  rwa [hν'] at this

/-- **Brown models with the same cocycle have the same augmentations**, over a commutative ring
whose only unit is `1`, such as `ZMod 2`. Let `M` and `N` be Brown models at `b` with equal
cocycles, whose generators have nonnegative indices. Then the comparisons of `M` and `N` have the
same augmentation on every generator of index zero. Over a general ring they differ by a unit
(`TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`). -/
theorem augmentation_comparison_eq_of_cocycle_eq [Subsingleton Rˣ] {M N : BrownModel B b H R P ind}
    (h : M.cocycle = N.cocycle) (hind : ∀ x, 0 ≤ ind x) {x : P} (hx : ind x = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (N.comparison x) := by
  obtain ⟨u, hu⟩ := exists_units_augmentation_comparison_eq_mul h hind
  rw [hu x hx, Subsingleton.elim u 1, Units.val_one, one_mul]

end Augmentation

section FibrationHomologyIso

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H : Type*} {R : Type}
  [CommRing R] {P : Type} {ind : P → ℤ}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {M N : BrownModel B b H R P ind}

/-- **Brown's isomorphism depends on the comparison of the model only through its augmentations.**
Let `M` and `N` be Brown models at `b` with the same cocycle `m`, whose comparisons have the same
augmentations on the generators of index zero. For every map `p : E → B` whose fibration comparisons
to the chains on `E` are quasi-isomorphisms, `M` and `N` give the same isomorphism from the homology
of the twisted complex of `m` with coefficients in `C_*(F'_p)` to the homology of `E`. -/
theorem fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq (hM : M.cocycle = m)
    (hN : N.cocycle = m)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R (N.comparison x))
    (p : C(E, B)) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq hM p n = fibrationHomologyIsoOfCocycleEq hN p n := by
  subst hM
  obtain ⟨ν, -, -, -, hν, hdirect⟩ := M.exists_rowFiniteContinuationCocycle_map_homotopy_id
  -- The identity of the cocycle is a continuation cocycle from `M` to `N` over the identity of `B`,
  -- so its direct map corresponds to the identity of `E`.
  have h := homologyMap_directMap_fibrationHomologyIsoOfCocycleEq_hom_of_augmentation_eq rfl hN ν
    (fun x hx ↦ by
      rw [hε x hx, hν, RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul])
    (.id E) (p := p) (p' := p) (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp]) n
  rw [fibrationLocalSystemSquareMap_id_id, hdirect, homologyMap_id, Category.id_comp,
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, homologyMap_id, Category.comp_id] at h
  exact Iso.ext h.symm

/-- **Brown's isomorphism depends on the cocycle only**, over a commutative ring whose only unit is
`1`, such as `ZMod 2`. Let `M` and `N` be Brown models at `b` with the same cocycle `m`, whose
generators have nonnegative indices, as for the critical points of a Morse function. For every map
`p : E → B` whose fibration comparisons to the chains on `E` are quasi-isomorphisms, `M` and `N`
give the same isomorphism from the homology of the twisted complex of `m` with coefficients in
`C_*(F'_p)` to the homology of `E`. -/
theorem fibrationHomologyIsoOfCocycleEq_eq [Subsingleton Rˣ] (hM : M.cocycle = m)
    (hN : N.cocycle = m) (hind : ∀ x, 0 ≤ ind x) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq hM p n = fibrationHomologyIsoOfCocycleEq hN p n :=
  fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq hM hN
    (fun _ ↦ augmentation_comparison_eq_of_cocycle_eq (hM.trans hN.symm) hind) p n

end FibrationHomologyIso

end BrownModel

end TauCeti
