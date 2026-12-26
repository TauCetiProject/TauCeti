/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.LongestElement
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Symmetrizer
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.TwoRho
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.WeightForm.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# The coweight representing twice the Weyl vector in finite type

For a finite-type Cartan datum, the sum of the positive roots and the sum of the weighted
positive coroots have the same integral coordinates in the families `αᵢ` and `dᵢ hᵢ`.
Thus the second sum is the unique coweight satisfying `CartanDatum.IsTwoRho`. This gives
a canonical parameter for the pivotal element `K_(-2ρ)` of the quantized enveloping algebra,
even when there are central directions or the Weyl vector itself is not integral.

* `IsFiniteType.twoRho_eq_sum` computes the coweight for any extension of the symmetrizer.
* `IsFiniteType.form_twoWeylVector` identifies its pairing with the exponent in the
  quantum dimension, independently of the choice of form on the central directions.
* `IsFiniteType.longestElement_twoRho` and `Hom.map_twoRho` describe the sign change
  under the longest element and compatibility with change of root datum.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  [Fintype ι] [DecidableEq ι]

namespace IsFiniteType

variable (hD : D.IsFiniteType) {d : hD.toRealisation.idx → ℕ}

/-- A root `β` and its weighted coroot `d_β β^∨` have the same coefficients on the simple
roots and the simple toral directions, respectively. -/
theorem exists_linearCombination_root_simpleTorus (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) (j : hD.toRealisation.idx) :
    ∃ c : ι →₀ ℤ, Finsupp.linearCombination ℤ D.root c = hD.toRootPairing.root j ∧
      Finsupp.linearCombination ℤ D.simpleTorus c = d j • hD.toRootPairing.coroot j := by
  induction j using hD.base.induction_simple_reflect with
  | h₁ j hj =>
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hj
    refine ⟨Finsupp.single i 1, ?_, ?_⟩
    · simp
    · rw [hs]
      simp [simpleTorus_def]
  | h₂ j k ih hk =>
    obtain ⟨i, rfl⟩ := hD.mem_support_base_iff.mp hk
    obtain ⟨c, hc, hc'⟩ := ih
    refine ⟨D.rootLatticeReflection i c, ?_, ?_⟩
    · rw [RootPairing.root_reflectionPerm, toRootPairing_reflection_baseIdx, ← hc,
        D.reflection_linearCombination_root, rootLatticeReflection_apply]
    · rw [hd.apply_reflectionPerm, RootPairing.coroot_reflectionPerm,
        toRootPairing_coreflection_baseIdx, ← map_nsmul, ← hc']
      rw [coreflection_apply, pairing_root_linearCombination_eq_symmetrizer_mul,
        pairing_linearCombination_root_coroot, mul_smul, smul_comm]
      simp [rootLatticeReflection_apply, simpleTorus_def]

private theorem exists_linearCombination_twoWeylVector (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    ∃ c : ι →₀ ℤ, Finsupp.linearCombination ℤ D.root c = twoWeylVector hD.toRootPairing hD.base ∧
      Finsupp.linearCombination ℤ D.simpleTorus c =
        ∑ j ∈ posRootsFinset hD.toRootPairing hD.base, d j • hD.toRootPairing.coroot j := by
  choose c hc hc' using hD.exists_linearCombination_root_simpleTorus hd hs
  exact ⟨∑ j ∈ posRootsFinset hD.toRootPairing hD.base, c j, by simp [hc, twoWeylVector_def],
    by simp [hc']⟩

/-- The weighted sum of the positive coroots represents `2ρ`. -/
theorem isTwoRho_sum (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    D.IsTwoRho (∑ j ∈ posRootsFinset hD.toRootPairing hD.base,
      d j • hD.toRootPairing.coroot j) := by
  obtain ⟨c, hc, hc'⟩ := hD.exists_linearCombination_twoWeylVector hd hs
  rw [← hc', isTwoRho_linearCombination_simpleTorus_iff, hc]
  intro i
  simpa [RootPairing.coroot'] using
    coroot'_twoWeylVector hD.toRootPairing hD.base (hD.baseIdx_mem_support i)

include hD in
/-- In finite type there is exactly one representative of `2ρ` in the lattice generated
by the simple toral directions. -/
theorem existsUnique_isTwoRho : ∃! y, D.IsTwoRho y := by
  obtain ⟨d, hd, hs⟩ := hD.exists_isSymmetrizer
  refine ⟨_, hD.isTwoRho_sum hd hs, fun y hy => ?_⟩
  exact hy.eq_of_det_ne_zero (D.isFiniteType_iff.mp hD).det_ne_zero (hD.isTwoRho_sum hd hs)

/-- The canonical coweight representing `2ρ` for a finite-type datum. -/
noncomputable def twoRho : Y := hD.existsUnique_isTwoRho.exists.choose

@[simp]
theorem isTwoRho_twoRho : D.IsTwoRho hD.twoRho :=
  hD.existsUnique_isTwoRho.exists.choose_spec

/-- The span and simple-root pairing conditions characterize the canonical coweight. -/
theorem isTwoRho_iff_eq_twoRho {y : Y} : D.IsTwoRho y ↔ y = hD.twoRho :=
  ⟨fun hy => hD.existsUnique_isTwoRho.unique hy hD.isTwoRho_twoRho,
    fun h => h.symm ▸ hD.isTwoRho_twoRho⟩

/-- The canonical representative is the sum `∑_{β > 0} d_β β^∨`. -/
theorem twoRho_eq_sum (hd : hD.toRootPairing.IsSymmetrizer d)
    (hs : ∀ i, d (hD.baseIdx i) = D.symmetrizer i) :
    hD.twoRho = ∑ j ∈ posRootsFinset hD.toRootPairing hD.base, d j • hD.toRootPairing.coroot j :=
  (hD.isTwoRho_iff_eq_twoRho.mp (hD.isTwoRho_sum hd hs)).symm

/-- The pairing with the canonical coweight computes `(2ρ, x)` in any weight form. -/
theorem form_twoWeylVector (B : D.WeightForm) (x : X) :
    B.form (twoWeylVector hD.toRootPairing hD.base) x = B.scale * D.pairing x hD.twoRho := by
  obtain ⟨d, hd, hs⟩ := hD.exists_isSymmetrizer
  obtain ⟨c, hc, hc'⟩ := hD.exists_linearCombination_twoWeylVector hd hs
  rw [← hc, hD.twoRho_eq_sum hd hs, ← hc']
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
    map_zsmul, LinearMap.smul_apply, B.form_root, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The longest element negates the pivotal coweight. -/
@[simp]
theorem longestElement_twoRho : (hD.longestElement : Y ≃ₗ[ℤ] Y) hD.twoRho = -hD.twoRho := by
  rw [← neg_eq_iff_eq_neg, ← hD.isTwoRho_iff_eq_twoRho, isTwoRho_iff]
  constructor
  · apply Submodule.neg_mem
    refine (Submodule.image_span_subset (hD.longestElement : Y ≃ₗ[ℤ] Y).toLinearMap
      (Set.range D.simpleTorus) _).mpr ?_ ⟨_, hD.isTwoRho_twoRho.mem_span_simpleTorus, rfl⟩
    rintro _ ⟨i, rfl⟩
    simpa [simpleTorus_def] using Submodule.neg_mem _ (Submodule.subset_span (R := ℤ)
      (Set.mem_range_self (f := D.simpleTorus) (hD.opposition i)))
  · intro i
    have h := D.pairing_weightAction hD.longestElement (D.root (hD.opposition i)) hD.twoRho
    simpa [hD.isTwoRho_twoRho] using h

end IsFiniteType

variable {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {D' : CartanDatum ι X' Y'}

/-- A morphism of Cartan data preserves finite type. -/
theorem Hom.isFiniteType (f : D.Hom D') (hD : D.IsFiniteType) : D'.IsFiniteType := by
  rw [isFiniteType_iff, f.cartan_eq]
  exact D.isFiniteType_iff.mp hD

/-- A morphism of Cartan data carries the canonical coweight to the canonical coweight.
Thus the pivotal exponent is unchanged on pulling back weights. -/
@[simp]
theorem Hom.map_twoRho (f : D.Hom D') (hD : D.IsFiniteType) :
    f.toLinearMap hD.twoRho = (f.isFiniteType hD).twoRho := by
  rw [← (f.isFiniteType hD).isTwoRho_iff_eq_twoRho, isTwoRho_iff]
  refine ⟨?_, fun i => by rw [f.pairing_root_map, hD.isTwoRho_twoRho.pairing_root,
    f.symmetrizer_eq]⟩
  refine (Submodule.image_span_subset f.toLinearMap (Set.range D.simpleTorus) _).mpr ?_
    ⟨_, hD.isTwoRho_twoRho.mem_span_simpleTorus, rfl⟩
  rintro _ ⟨i, rfl⟩
  rw [f.map_simpleTorus]
  exact Submodule.subset_span (Set.mem_range_self i)

end TauCeti.CartanDatum
