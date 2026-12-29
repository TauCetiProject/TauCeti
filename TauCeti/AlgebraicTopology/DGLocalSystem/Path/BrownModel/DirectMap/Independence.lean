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

When the generators have nonnegative indices, the two augmentations differ by a unit of the ground
ring `R` (`TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`). So when moreover `1` is
the only unit of `R`, for instance for `R = ZMod 2`, the isomorphism depends on the cocycle only
(`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq`). None of this depends on the phantom
parameters of the two models, which need not agree: moving a model to another phantom parameter
(`TauCeti.BrownModel.changePhantom`) does not change its isomorphism
(`TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_changePhantom`).
This applies to the Barraud–Cornea cocycles of Morse functions, which are cocycles of many Brown
models: one for each choice of chains on the Latour cells.

## Main results

* `TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_changePhantom` and
  `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_changePhantom`: Brown's theorem does not
  depend on the phantom parameter.
* `TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`: when the generators have
  nonnegative indices, the augmentations of the comparisons of two Brown models with the same
  cocycle, on the generators of index zero, differ by a unit of the ground ring.
* `TauCeti.BrownModel.augmentation_comparison_eq_of_cocycle_eq`: over a ring whose only unit is `1`,
  when the generators have nonnegative indices, the comparisons of two Brown models with the same
  cocycle have the same augmentations on the generators of index zero.
* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq`: two Brown models with
  the same cocycle and the same augmentations give the same isomorphism.
* `TauCeti.BrownModel.fibrationHomologyIsoOfCocycleEq_eq`: over a ring whose only unit is `1`, when
  the generators have nonnegative indices, two Brown models with the same cocycle give the same
  isomorphism.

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

/-! ### Changing the phantom parameter -/

section ChangePhantom

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H H' : Type*}
  {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- The change of phantom monoid sends a homogeneous chain to itself. -/
private theorem cubicalChainModulePhantomEquiv_lof {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    (c : NormalizedCubicalChain Y R n) :
    cubicalChainModulePhantomEquiv Y H' H R (cubicalChainModuleLof Y H' R n c) =
      cubicalChainModuleLof Y H R n c := by
  rw [cubicalChainModulePhantomEquiv_apply, cubicalChainModuleLinearMap_lof,
    NormalizedCubicalChain.map_id, LinearMap.id_apply]

variable {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}

/-- The fibration comparison of a Brown model moved to the phantom parameter `H`, with its cocycle
replaced by an equal one, is that of the model followed by the change of phantom monoid. -/
private theorem fibrationComparison_copy_changePhantom (M : BrownModel B b H' R P ind)
    (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m) (p : C(E, B))
    (u : P →₀ cubicalChainModule (MooreReplacement.Fiber p b) (MooreLoopSpace B b) R) :
    ((M.changePhantom H).copy m hM').fibrationComparison p u =
      cubicalChainModulePhantomEquiv (MooreReplacement p) H' H R
        ((M.copy m hM).fibrationComparison p u) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single x σ =>
    rw [fibrationComparison_single, fibrationComparison_single, copy_comparison, copy_comparison,
      changePhantom_comparison, cubicalChainModuleLeftPhantomEquiv_apply]
    refine (cubicalChainModuleEquiv (MooreReplacement p) H R).injective ?_
    rw [cubicalChainModuleEquiv_cubicalChainPairing, cubicalChainModulePhantomEquiv_apply,
      cubicalChainModulePhantomEquiv_apply, cubicalChainModuleEquiv_linearMap,
      cubicalChainModuleEquiv_linearMap, cubicalChainModuleEquiv_cubicalChainPairing,
      cubicalChainSumMap_id, cubicalChainSumMap_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The fibration comparison to the chains on `E` does not change when the Brown model is moved to
another phantom parameter. Both models are copied to the cocycle `m`, so that the two cochain maps
have the same source. -/
private theorem projFibrationComparisonCochainMap_copy_changePhantom
    (M : BrownModel B b H' R P ind) (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m)
    (p : C(E, B)) :
    ((M.changePhantom H).copy m hM').projFibrationComparisonCochainMap p =
      (M.copy m hM).projFibrationComparisonCochainMap p := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  by_cases hi : ∃ n, ComplexShape.embeddingDownNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    refine (ModuleCat.mono_iff_injective (((normalizedCubicalChainComplex R).obj
      (TopCat.of E)).extendXIso ComplexShape.embeddingDownNat hn).hom).1 inferInstance
        (cubicalChainModuleLof_injective (G := H) n ?_)
    -- Both sides are push-forwards of the fibration comparisons, which differ by the change of
    -- phantom monoid.
    refine (projFibrationComparisonCochainMap_f_apply _ p hn x).trans <| Eq.trans ?_ <|
      (congrArg (cubicalChainModulePhantomEquiv E H' H R)
        (projFibrationComparisonCochainMap_f_apply (M.copy m hM) p hn x).symm).trans
          (cubicalChainModulePhantomEquiv_lof _)
    rw [fibrationComparison_copy_changePhantom M hM hM', cubicalChainModulePhantomEquiv_apply,
      cubicalChainModuleLinearMap_linearMap, cubicalChainModulePhantomEquiv_apply,
      cubicalChainModuleLinearMap_linearMap, ContinuousMap.comp_id, ContinuousMap.id_comp]
    rfl
  · exact (isZero_extend_X _ _ i fun n h ↦ hi ⟨n, h⟩).eq_of_tgt _ _

/-- **Brown's theorem survives a change of phantom parameter**: if the fibration comparison of a
Brown model `M` to the chains on the total space of `p : E → B` is a quasi-isomorphism, so is that
of `M` moved to any other phantom parameter (`TauCeti.BrownModel.changePhantom`). -/
theorem quasiIso_projFibrationComparisonCochainMap_changePhantom (M : BrownModel B b H' R P ind)
    (p : C(E, B)) [QuasiIso (M.projFibrationComparisonCochainMap p)] :
    QuasiIso ((M.changePhantom H).projFibrationComparisonCochainMap p) := by
  have : QuasiIso (((M.changePhantom H).copy M.cocycle
      (changePhantom_cocycle M)).projFibrationComparisonCochainMap p) := by
    rw [projFibrationComparisonCochainMap_copy_changePhantom M rfl]
    -- The copy of `M` with its own cocycle is `M` up to unfolding.
    exact ‹QuasiIso (M.projFibrationComparisonCochainMap p)›
  rwa [copy_eq] at this

/-- **Brown's isomorphism does not depend on the phantom parameter**: a Brown model `M` with cocycle
`m` and the model moved to another phantom parameter (`TauCeti.BrownModel.changePhantom`) give the
same isomorphism from the homology of the twisted complex of `m` with coefficients in `C_*(F'_p)` to
the homology of `E`. -/
theorem fibrationHomologyIsoOfCocycleEq_changePhantom (M : BrownModel B b H' R P ind)
    (hM : M.cocycle = m) (hM' : (M.changePhantom H).cocycle = m) (p : C(E, B))
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso ((M.changePhantom H).projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq hM' p n = fibrationHomologyIsoOfCocycleEq hM p n := by
  have : QuasiIso ((M.copy m hM).projFibrationComparisonCochainMap p) := by
    rw [copy_eq]
    infer_instance
  have : QuasiIso (((M.changePhantom H).copy m hM').projFibrationComparisonCochainMap p) := by
    rw [copy_eq]
    infer_instance
  rw [← fibrationHomologyIso_copy hM', ← fibrationHomologyIso_copy hM]
  exact Iso.ext <| by
    rw [fibrationHomologyIso_hom, fibrationHomologyIso_hom,
      projFibrationComparisonCochainMap_copy_changePhantom M hM hM']
    rfl

end ChangePhantom

section Augmentation

universe u

variable {B : Type u} [TopologicalSpace B] {b : B} {H H' : Type*} {R : Type u} [CommRing R]
  {P : Type u} {ind : P → ℤ}

/-- **The augmentations of Brown models with the same cocycle differ by a unit.** Let `M` and `N` be
Brown models at `b`, with any phantom parameters, with equal cocycles, whose generators have
nonnegative indices. Then there is a unit `u` of the ground ring such that `ε(g_N(x)) = u ε(g_M(x))`
on every generator `x` of index zero. -/
theorem exists_units_augmentation_comparison_eq_mul {M : BrownModel B b H R P ind}
    {N : BrownModel B b H' R P ind} (h : M.cocycle = N.cocycle) (hind : ∀ x, 0 ≤ ind x) :
    ∃ u : Rˣ, ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H' R (N.comparison x) =
        u * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) := by
  -- Move `N` to the phantom parameter of `M`, which keeps the augmentations of its comparison.
  suffices ∃ u : Rˣ, ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R ((N.changePhantom H).comparison x) =
        u * cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) by
    simpa only [changePhantom_comparison, cubicalChainModuleLeftPhantomEquiv_apply,
      cubicalChainModulePhantomEquiv_apply, cubicalChainModuleAugmentation_linearMap] using this
  replace h : M.cocycle = (N.changePhantom H).cocycle := h.trans (changePhantom_cocycle N).symm
  generalize N.changePhantom H = N at h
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
whose only unit is `1`, such as `ZMod 2`. Let `M` and `N` be Brown models at `b`, with any phantom
parameters, with equal cocycles, whose generators have nonnegative indices. Then the comparisons
of `M` and `N` have the same augmentation on every generator of index zero. Over a general ring they
differ by a unit (`TauCeti.BrownModel.exists_units_augmentation_comparison_eq_mul`). -/
theorem augmentation_comparison_eq_of_cocycle_eq [Subsingleton Rˣ] {M : BrownModel B b H R P ind}
    {N : BrownModel B b H' R P ind} (h : M.cocycle = N.cocycle) (hind : ∀ x, 0 ≤ ind x) {x : P}
    (hx : ind x = 0) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
      cubicalChainModuleAugmentation (MoorePathFrom B b) H' R (N.comparison x) := by
  obtain ⟨u, hu⟩ := exists_units_augmentation_comparison_eq_mul h hind
  rw [hu x hx, Subsingleton.elim u 1, Units.val_one, one_mul]

end Augmentation

section FibrationHomologyIso

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {b : B} {H H' : Type*} {R : Type}
  [CommRing R] {P : Type} {ind : P → ℤ}
  {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind}
  {M : BrownModel B b H R P ind} {N : BrownModel B b H' R P ind}

/-- **Brown's isomorphism depends on the comparison of the model only through its augmentations.**
Let `M` and `N` be Brown models at `b`, with any phantom parameters, with the same cocycle `m`,
whose comparisons have the same augmentations on the generators of index zero. For every map
`p : E → B` whose fibration comparisons to the chains on `E` are quasi-isomorphisms, `M` and `N`
give the same isomorphism from the homology of the twisted complex of `m` with coefficients in
`C_*(F'_p)` to the homology of `E`. -/
theorem fibrationHomologyIsoOfCocycleEq_eq_of_augmentation_eq (hM : M.cocycle = m)
    (hN : N.cocycle = m)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H' R (N.comparison x))
    (p : C(E, B)) [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p)] (n : ℕ) :
    fibrationHomologyIsoOfCocycleEq hM p n = fibrationHomologyIsoOfCocycleEq hN p n := by
  -- Move `N` to the phantom parameter of `M`, which changes neither the isomorphism nor the
  -- augmentations of its comparison.
  have := quasiIso_projFibrationComparisonCochainMap_changePhantom (H := H) N p
  rw [← fibrationHomologyIsoOfCocycleEq_changePhantom (H := H) N hN
    ((changePhantom_cocycle N).trans hN)]
  subst hM
  obtain ⟨ν, -, -, -, hν, hdirect⟩ := M.exists_rowFiniteContinuationCocycle_map_homotopy_id
  -- The identity of the cocycle is a continuation cocycle from `M` to `N` over the identity of `B`,
  -- so its direct map corresponds to the identity of `E`.
  have h := homologyMap_directMap_fibrationHomologyIsoOfCocycleEq_hom_of_augmentation_eq rfl
    ((changePhantom_cocycle N).trans hN) ν
    (fun x hx ↦ by
      rw [hε x hx, hν, RowFiniteContinuationCocycle.refl_ν, linearCombination_single, one_smul,
        changePhantom_comparison, cubicalChainModuleLeftPhantomEquiv_apply,
        cubicalChainModulePhantomEquiv_apply, cubicalChainModuleAugmentation_linearMap])
    (.id E) (p := p) (p' := p) (by rw [ContinuousMap.comp_id, ContinuousMap.id_comp]) n
  rw [fibrationLocalSystemSquareMap_id_id, hdirect, homologyMap_id, Category.id_comp,
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, homologyMap_id, Category.comp_id] at h
  exact Iso.ext h.symm

/-- **Brown's isomorphism depends on the cocycle only**, over a commutative ring whose only unit is
`1`, such as `ZMod 2`. Let `M` and `N` be Brown models at `b`, with any phantom parameters, with the
same cocycle `m`, whose generators have nonnegative indices, as for the critical points of a Morse
function. For every map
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
