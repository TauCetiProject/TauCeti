/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Tower
public import TauCeti.LowDimTopology.Heegaard.Summand
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# The `ε`-class summands of `HF⁺` and the bottoms of their towers

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose combinatorial minus differential squares to zero. Its generators fall into `ε`-classes
(`TauCeti.HeegaardRegionSystem.EpsilonClass`), the classes of generators joined by domains; on an
actual diagram these are the spin^c structures represented by generators. The differentials count
domains, so they commute with the projection of a chain onto the generators of one class
(`TauCeti.HeegaardRegionSystem.epsilonProjection`). This file passes the splitting of the complexes
along `ε`-classes to the homologies `HF^∞` and `HF⁺`, and restricts the tower of
`TauCeti.LowDimTopology.Heegaard.Flavor.Tower` to one class: for a rational homology sphere, the
correction term `d(Y, s)` is the bottom of the tower in the summand of `s`, not in all of `HF⁺`.

* **Projections.** The projection onto the summand of a class `c` preserves `CF⁻`, so it induces a
  projection of `CF⁺ = CF^∞ ⧸ CF⁻` (`TauCeti.HeegaardRegionSystem.plusEpsilonProjection`), and both
  commute with the differentials. They induce projections of `HF^∞` and `HF⁺`
  (`TauCeti.HeegaardRegionSystem.infinityHomologyProjection`,
  `TauCeti.HeegaardRegionSystem.plusHomologyProjection`), compatible with `HF^∞ → HF⁺`. The
  projections of `HF⁺` are idempotent, pairwise orthogonal, add up to the identity, and preserve
  degrees for every Maslov grading.
* **The summands of `HF⁺`.** The summand `HF⁺(c)` of `c` is the image of its projection
  (`TauCeti.HeegaardRegionSystem.plusHomologySummand`), the classes of the cycles of `CF⁺`
  supported on `c`, and `HF⁺` is the internal direct sum of these summands
  (`TauCeti.HeegaardRegionSystem.isInternal_plusHomologySummand`).
* **The tower of one class.** The degrees of the nonzero homogeneous classes of `HF⁺(c)` in the
  image of `HF^∞` form the set `IsMaslovGrading.epsilonTowerDegrees`. These sets exhaust the tower
  degrees of `HF⁺` (`IsMaslovGrading.iUnion_epsilonTowerDegrees`). A nonempty one has a least
  element, the bottom `IsMaslovGrading.epsilonTowerBottom` of the tower of `c`, from which the
  degrees continue upwards in steps of two (`IsMaslovGrading.add_two_mem_epsilonTowerDegrees`). The
  bottom of the tower of `HF⁺` is the least of these bottoms
  (`IsMaslovGrading.towerBottom_le_epsilonTowerBottom`,
  `IsMaslovGrading.exists_epsilonTowerBottom_eq_towerBottom`).
* **Bounds and examples.** A nonzero class of `HF⁺(c)` of degree `q` has `q = gr(x) + 2 (k + 1)`
  for a generator `x` of `c` and some `k : ℕ`. When the minus differential vanishes, the bottom of
  the tower of `c` is therefore `gr(x₀) + 2` for a generator `x₀` of least grading in `c`
  (`IsMaslovGrading.epsilonTowerBottom_eq_of_minusDifferential_eq_zero`), and the bottom of the
  tower of `HF⁺` is `gr(x₀) + 2` for a generator `x₀` of least grading
  (`IsMaslovGrading.towerBottom_eq_of_minusDifferential_eq_zero`). For the genus-one diagrams of
  lens spaces, whose `ε`-classes have one generator each, this is in
  `TauCeti.LowDimTopology.Heegaard.LensSpace.Tower`.

A Maslov grading is determined only up to a constant on each `ε`-class, and shifting it shifts the
bottom of every tower by that constant (`IsMaslovGrading.epsilonTowerBottom_add_const`), so the
values here are relative; the absolute grading that normalizes them is not part of this file. The
conventions for `CF⁺` are those of `TauCeti.LowDimTopology.Heegaard.Flavor.Tower`: the least degree
of the tower of `c` in the convention of Ozsváth and Szabó is `epsilonTowerBottom - 2`. As there,
the complexes count domains, and `∂⁻ ∘ ∂⁻ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.plusEpsilonProjection`: the projection of `CF⁺` onto the summand
  of a class.
* `TauCeti.HeegaardRegionSystem.infinityHomologyProjection`,
  `TauCeti.HeegaardRegionSystem.plusHomologyProjection`: the projections of `HF^∞` and `HF⁺`.
* `TauCeti.HeegaardRegionSystem.plusHomologySummand`: the summand `HF⁺(c)` of `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees`: the degrees of the tower in
  `HF⁺(c)`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom`: the least of these degrees.

## Main results

* `TauCeti.HeegaardRegionSystem.isInternal_plusHomologySummand`: `HF⁺` is the internal direct sum
  of its summands over the `ε`-classes.
* `TauCeti.HeegaardRegionSystem.infinityToPlus_infinityHomologyProjection`: the projections
  commute with `HF^∞ → HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusHomologyProjection`: the
  projections of `HF⁺` preserve degrees.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.iUnion_epsilonTowerDegrees`: the towers of the
  classes make up the tower of `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerDegrees_nonempty_iff`: the tower of
  `c` is nonempty exactly when the image of `HF^∞` meets `HF⁺(c)`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_epsilonTowerBottom`: the bottom of the
  tower of `c` is its least degree.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_epsilonTowerBottom_eq_towerBottom`: the
  bottom of the tower of `HF⁺` is the bottom of the tower of some class.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom_eq_of_minusDifferential_eq_zero`
  and `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_eq_of_minusDifferential_eq_zero`:
  the bottoms of the tower of a class and of `HF⁺` when the minus differential vanishes.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the splitting
  `CF^∞(Y) = ⊕_s CF^∞(Y, s)` along spin^c structures, and its flavors).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term `d(Y, s)` as the least grading of the image of `HF^∞(Y, s)` in `HF⁺(Y, s)`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint} [DecidableEq H.EpsilonClass]

section Chains

/-- The projection of `CF^∞` onto the summand of an `ε`-class preserves `CF⁻`. -/
theorem epsilonProjection_mem_minusLattice {c : H.EpsilonClass}
    {v : H.Generator →₀ (ZMod 2)[T;T⁻¹]} (hv : v ∈ H.minusLattice) :
    H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c v ∈ H.minusLattice := by
  rw [mem_minusLattice_iff] at hv ⊢
  intro x
  rw [epsilonProjection_apply, Finsupp.filter_apply]
  split_ifs
  · exact hv x
  · exact ⟨0, map_zero _⟩

/-- The projection of `CF^∞` onto the summand of an `ε`-class preserves degrees. -/
theorem epsilonProjection_mem_infinityGradedPiece {gr : H.Generator → ℚ} {c : H.EpsilonClass}
    {q : ℚ} {v : H.Generator →₀ (ZMod 2)[T;T⁻¹]} (hv : v ∈ H.infinityGradedPiece gr q) :
    H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c v ∈ H.infinityGradedPiece gr q := by
  rw [mem_infinityGradedPiece_iff] at hv ⊢
  intro x k hk
  rw [epsilonProjection_apply, Finsupp.filter_apply] at hk
  split_ifs at hk
  · exact hv x k hk
  · simp at hk

variable (H) in
/-- The projection of `CF⁺ = CF^∞ ⧸ CF⁻` onto the summand of the `ε`-class `c`, induced by that of
`CF^∞`. -/
noncomputable def plusEpsilonProjection (c : H.EpsilonClass) :
    ((H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) →ₗ[(ZMod 2)[X]]
      (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice :=
  H.minusLattice.mapQ H.minusLattice (H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c)
    fun _ hv => epsilonProjection_mem_minusLattice hv

/-- The projection of `CF⁺` sends the class of a chain to the class of its projection. -/
@[simp]
theorem plusEpsilonProjection_mk (c : H.EpsilonClass) (v : H.Generator →₀ (ZMod 2)[T;T⁻¹]) :
    H.plusEpsilonProjection c (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c v) :=
  Submodule.mapQ_apply _ _ _ v

/-- The projections of `CF⁺` are idempotent. -/
@[simp]
theorem plusEpsilonProjection_plusEpsilonProjection (c : H.EpsilonClass)
    (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
    H.plusEpsilonProjection c (H.plusEpsilonProjection c w) = H.plusEpsilonProjection c w := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [plusEpsilonProjection_mk, plusEpsilonProjection_mk, epsilonProjection_epsilonProjection]

/-- The projections of `CF⁺` onto the summands of distinct classes are orthogonal. -/
theorem plusEpsilonProjection_plusEpsilonProjection_of_ne {c d : H.EpsilonClass} (h : c ≠ d)
    (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
    H.plusEpsilonProjection c (H.plusEpsilonProjection d w) = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [plusEpsilonProjection_mk, plusEpsilonProjection_mk,
    epsilonProjection_epsilonProjection_of_ne h, Submodule.Quotient.mk_zero]

/-- The projections of `CF⁺` add up to the identity. -/
theorem sum_plusEpsilonProjection [Fintype H.EpsilonClass]
    (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
    ∑ c, H.plusEpsilonProjection c w = w := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp_rw [plusEpsilonProjection_mk, ← Submodule.mkQ_apply, ← map_sum,
    sum_epsilonProjection (S := (ZMod 2)[X])]

end Chains

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ}

section Differentials

/-- The projection of `CF^∞` onto the summand of an `ε`-class commutes with the infinity
differential. -/
theorem epsilonProjection_comp_infinityDifferential (c : H.EpsilonClass) :
    H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c ∘ₗ
        (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] =
      (H.infinityDifferential χ).restrictScalars (ZMod 2)[X] ∘ₗ
        H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c :=
  LinearMap.ext fun v => by simp [infinityDifferential_filter]

/-- The projection of `CF⁺` onto the summand of an `ε`-class commutes with the plus
differential. -/
theorem plusEpsilonProjection_comp_plusDifferential (c : H.EpsilonClass) :
    H.plusEpsilonProjection c ∘ₗ H.plusDifferential χ =
      H.plusDifferential χ ∘ₗ H.plusEpsilonProjection c := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp [infinityDifferential_filter]

end Differentials

section Homology

variable (hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0)

/-- The projection of `HF^∞` onto the summand of the `ε`-class `c`, induced by the projection of
`CF^∞`. -/
noncomputable def infinityHomologyProjection (c : H.EpsilonClass) :
    H.infinityHomology χ hd →ₗ[(ZMod 2)[X]] H.infinityHomology χ hd :=
  LinearMap.homologyMap (H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c)
    (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
    (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
    (epsilonProjection_comp_infinityDifferential c)

/-- The projection of `HF⁺` onto the summand of the `ε`-class `c`, induced by the projection of
`CF⁺`. -/
noncomputable def plusHomologyProjection (c : H.EpsilonClass) :
    H.plusHomology χ hd →ₗ[(ZMod 2)[X]] H.plusHomology χ hd :=
  LinearMap.homologyMap (H.plusEpsilonProjection c) (plusDifferential_comp_self_eq_zero hd)
    (plusDifferential_comp_self_eq_zero hd) (plusEpsilonProjection_comp_plusDifferential c)

/-- The projection of `HF^∞` sends the class of a cycle to the class of its projection. -/
@[simp]
theorem infinityHomologyProjection_mk (c : H.EpsilonClass)
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityHomologyProjection hd c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c z,
        LinearMap.map_mem_ker_of_comp_eq _ (epsilonProjection_comp_infinityDifferential c)
          z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- The projection of `HF^∞` sends the class of a cycle to the class of its projection, stated on
`LinearMap.homologyπ`. -/
theorem infinityHomologyProjection_homologyπ (c : H.EpsilonClass)
    (z : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])) :
    H.infinityHomologyProjection hd c (((H.infinityDifferential χ).restrictScalars
        (ZMod 2)[X]).homologyπ (restrictScalars_infinityDifferential_comp_self_eq_zero hd) z) =
      ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]).homologyπ
        (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
        ⟨H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c z, LinearMap.map_mem_ker_of_comp_eq _
          (epsilonProjection_comp_infinityDifferential c) z.property⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ z.property

/-- The projection of `HF⁺` sends the class of a cycle to the class of its projection. -/
@[simp]
theorem plusHomologyProjection_mk (c : H.EpsilonClass) (z : LinearMap.ker (H.plusDifferential χ)) :
    H.plusHomologyProjection hd c (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨H.plusEpsilonProjection c z, LinearMap.map_mem_ker_of_comp_eq _
        (plusEpsilonProjection_comp_plusDifferential c) z.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ z

/-- The projection of `HF⁺` sends the class of a cycle to the class of its projection, stated on
`LinearMap.homologyπ`. -/
theorem plusHomologyProjection_homologyπ (c : H.EpsilonClass)
    (z : LinearMap.ker (H.plusDifferential χ)) :
    H.plusHomologyProjection hd c ((H.plusDifferential χ).homologyπ
        (plusDifferential_comp_self_eq_zero hd) z) =
      (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd)
        ⟨H.plusEpsilonProjection c z, LinearMap.map_mem_ker_of_comp_eq _
          (plusEpsilonProjection_comp_plusDifferential c) z.property⟩ :=
  LinearMap.homologyMap_homologyπ _ _ _ _ z.property

/-- **The projections commute with `HF^∞ → HF⁺`.** -/
theorem infinityToPlus_infinityHomologyProjection (c : H.EpsilonClass)
    (b : H.infinityHomology χ hd) :
    H.infinityToPlus hd (H.infinityHomologyProjection hd c b) =
      H.plusHomologyProjection hd c (H.infinityToPlus hd b) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [infinityHomologyProjection_mk, infinityToPlus_mk, infinityToPlus_mk,
    plusHomologyProjection_mk]
  exact congrArg _ (Subtype.ext (plusEpsilonProjection_mk c _).symm)

/-- The projections of `HF⁺` are idempotent. -/
@[simp]
theorem plusHomologyProjection_plusHomologyProjection (c : H.EpsilonClass)
    (y : H.plusHomology χ hd) :
    H.plusHomologyProjection hd c (H.plusHomologyProjection hd c y) =
      H.plusHomologyProjection hd c y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [plusHomologyProjection, LinearMap.homologyMap_mk]
  exact congrArg _ (Subtype.ext (plusEpsilonProjection_plusEpsilonProjection c _))

/-- The projections of `HF⁺` onto the summands of distinct classes are orthogonal. -/
theorem plusHomologyProjection_plusHomologyProjection_of_ne {c d : H.EpsilonClass} (h : c ≠ d)
    (y : H.plusHomology χ hd) :
    H.plusHomologyProjection hd c (H.plusHomologyProjection hd d y) = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [plusHomologyProjection, LinearMap.homologyMap_mk]
  rw [← Submodule.Quotient.mk_zero]
  exact congrArg _ (Subtype.ext (plusEpsilonProjection_plusEpsilonProjection_of_ne h _))

/-- The projections of `HF⁺` add up to the identity. -/
theorem sum_plusHomologyProjection [Fintype H.EpsilonClass] (y : H.plusHomology χ hd) :
    ∑ c, H.plusHomologyProjection hd c y = y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  simp only [plusHomologyProjection, LinearMap.homologyMap_mk]
  simp_rw [← Submodule.mkQ_apply, ← map_sum]
  exact congrArg _ (Subtype.ext (by
    simp only [Submodule.coe_sum, sum_plusEpsilonProjection]))

/-- The **summand `HF⁺(c)` of `HF⁺`** of the `ε`-class `c`: the image of the projection onto it,
which consists of the classes of the cycles of `CF⁺` supported on `c`. For an actual diagram and
the spin^c structure `s` of `c`, it is `HF⁺(Y, s)`. -/
noncomputable def plusHomologySummand (c : H.EpsilonClass) :
    Submodule (ZMod 2)[X] (H.plusHomology χ hd) :=
  LinearMap.range (H.plusHomologyProjection hd c)

variable {hd}

/-- A class lies in the summand of `c` exactly when the projection onto it fixes the class. -/
theorem mem_plusHomologySummand_iff {c : H.EpsilonClass} {y : H.plusHomology χ hd} :
    y ∈ H.plusHomologySummand hd c ↔ H.plusHomologyProjection hd c y = y :=
  ⟨by rintro ⟨y, rfl⟩; exact plusHomologyProjection_plusHomologyProjection hd c y,
    fun h => ⟨y, h⟩⟩

/-- The class of a cycle of `CF⁺` supported on `c` lies in the summand of `c`. -/
theorem homologyπ_mem_plusHomologySummand {c : H.EpsilonClass}
    {z : LinearMap.ker (H.plusDifferential χ)} (hz : H.plusEpsilonProjection c z = z) :
    (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) z ∈
      H.plusHomologySummand hd c :=
  mem_plusHomologySummand_iff.mpr <| by
    rw [plusHomologyProjection_homologyπ]
    exact congrArg _ (Subtype.ext hz)

/-- A class lies in the summand of `c` exactly when it is the class of a cycle of `CF⁺` supported
on `c`. -/
theorem mem_plusHomologySummand_iff_exists {c : H.EpsilonClass} {y : H.plusHomology χ hd} :
    y ∈ H.plusHomologySummand hd c ↔ ∃ z : LinearMap.ker (H.plusDifferential χ),
      H.plusEpsilonProjection c z = z ∧
        (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) z = y := by
  refine ⟨fun hy => ?_, fun ⟨z, hz, hzy⟩ => hzy ▸ homologyπ_mem_plusHomologySummand hz⟩
  obtain ⟨z, rfl⟩ := (H.plusDifferential χ).homologyπ_surjective _ y
  refine ⟨⟨H.plusEpsilonProjection c z, LinearMap.map_mem_ker_of_comp_eq _
    (plusEpsilonProjection_comp_plusDifferential c) z.property⟩,
    plusEpsilonProjection_plusEpsilonProjection c z, ?_⟩
  rw [← plusHomologyProjection_homologyπ hd, mem_plusHomologySummand_iff.mp hy]

variable (hd) in
/-- **The splitting of `HF⁺` along `ε`-classes.** `HF⁺` is the internal direct sum of its summands
over the `ε`-classes, as the projections onto them are orthogonal idempotents adding up to the
identity. -/
theorem isInternal_plusHomologySummand : DirectSum.IsInternal (H.plusHomologySummand hd) := by
  have := Fintype.ofFinite H.EpsilonClass
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun c => ?_) ?_
  · -- The projection onto `c` fixes its summand and kills the summands of the other classes.
    refine Submodule.disjoint_def.mpr fun y hyc hy => ?_
    have hle : ⨆ (d) (_ : d ≠ c), H.plusHomologySummand hd d ≤
        LinearMap.ker (H.plusHomologyProjection hd c) :=
      iSup₂_le fun d hd' => by
        rintro _ ⟨y', rfl⟩
        exact plusHomologyProjection_plusHomologyProjection_of_ne hd (Ne.symm hd') y'
    rw [← mem_plusHomologySummand_iff.mp hyc]
    exact hle hy
  · refine eq_top_iff.mpr fun y _ => ?_
    rw [← sum_plusHomologyProjection hd y]
    exact Submodule.sum_mem _ fun c _ => Submodule.mem_iSup_of_mem c ⟨y, rfl⟩

end Homology

namespace IsMaslovGrading

variable {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

section Grading

/-- **The projections of `HF⁺` preserve degrees**: the projection of `CF^∞` onto the summand of a
class preserves degrees. -/
theorem isHomogeneous_plusHomologyProjection (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) :
    LinearMap.IsHomogeneous (H.plusHomologyProjection hd c) (h.plusHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨w, hw, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
    obtain ⟨v, hv, hvw⟩ := mem_plusGrading_piece_iff.mp hw
    rw [add_zero, plusHomologyProjection_homologyπ]
    refine h.mem_plusHomologyGrading_piece_iff.mpr ⟨_, ?_, rfl⟩
    rw [Subtype.coe_mk, ← hvw, plusEpsilonProjection_mk]
    exact mk_mem_plusGrading_piece (epsilonProjection_mem_infinityGradedPiece hv)

/-- The summands of `HF⁺` are homogeneous submodules. -/
theorem isHomogeneous_plusHomologySummand (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) :
    DirectSum.SetLike.IsHomogeneous (h.plusHomologyGrading hd).piece
      (H.plusHomologySummand hd c) :=
  (h.isHomogeneous_plusHomologyProjection c).isHomogeneous_range

/-- **The degrees of `HF⁺(c)` are bounded below by the generators of `c`.** A nonzero class of the
summand of `c` of degree `q` has `q = gr(x) + 2 (k + 1)` for a generator `x` of `c` and some
`k : ℕ`: it is the class of the projection onto `c` of a chain of `CF^∞` of degree `q`, which is
not in `CF⁻` and so has a nonzero term `U ^ j x` with `j < 0` and `x` in `c`. -/
theorem exists_eq_add_two_mul_of_mem_plusHomologySummand (h : H.IsMaslovGrading χ gr)
    {c : H.EpsilonClass} {q : ℚ} {y : H.plusHomology χ hd}
    (hy : y ∈ (h.plusHomologyGrading hd).piece q) (hyc : y ∈ H.plusHomologySummand hd c)
    (hy0 : y ≠ 0) : ∃ x, H.epsilonClass x = c ∧ ∃ k : ℕ, q = gr x + 2 * (k + 1) := by
  obtain ⟨w, hw, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
  obtain ⟨v, hv, hvw⟩ := mem_plusGrading_piece_iff.mp hw
  set v' := H.epsilonProjection (ZMod 2)[X] (ZMod 2)[T;T⁻¹] c v
  -- The projection `v'` does not lie in `CF⁻`, since the class of its image in `CF⁺` is `y ≠ 0`.
  have hv'0 : v' ∉ H.minusLattice := fun hm => hy0 <| by
    rw [← mem_plusHomologySummand_iff.mp hyc, plusHomologyProjection_homologyπ,
      LinearMap.homologyπ_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, Subtype.coe_mk, ← hvw, plusEpsilonProjection_mk, eq_comm]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hm
  obtain ⟨x, hx, k, hk⟩ :=
    exists_eq_add_two_mul_of_notMem_minusLattice (epsilonProjection_mem_infinityGradedPiece hv) hv'0
  -- A generator on which the projection onto `c` does not vanish lies in `c`.
  refine ⟨x, ?_, k, hk⟩
  by_contra hxc
  simp [hxc] at hx

end Grading

section Tower

variable (hd) in
/-- The **degrees of the tower of the `ε`-class `c`**: the degrees `q` of the nonzero homogeneous
classes of the summand `HF⁺(c)` which lie in the image of `HF^∞ → HF⁺`. -/
def epsilonTowerDegrees (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) : Set ℚ :=
  {q | ∃ y ∈ (h.plusHomologyGrading hd).piece q,
    y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ∈ H.plusHomologySummand hd c ∧ y ≠ 0}

/-- A degree `q` is a tower degree of `c` exactly when some nonzero class of `HF⁺(c)` of degree
`q` lies in the image of `HF^∞`. -/
theorem mem_epsilonTowerDegrees_iff (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass} {q : ℚ} :
    q ∈ h.epsilonTowerDegrees hd c ↔ ∃ y ∈ (h.plusHomologyGrading hd).piece q,
      y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ∈ H.plusHomologySummand hd c ∧ y ≠ 0 :=
  Iff.rfl

/-- The tower degrees of a class are tower degrees of `HF⁺`. -/
theorem epsilonTowerDegrees_subset_towerDegrees (h : H.IsMaslovGrading χ gr)
    (c : H.EpsilonClass) : h.epsilonTowerDegrees hd c ⊆ h.towerDegrees hd :=
  fun _ ⟨y, hyq, hy, _, hy0⟩ => h.mem_towerDegrees_iff.mpr ⟨y, hyq, hy, hy0⟩

/-- **The towers of the `ε`-classes make up the tower of `HF⁺`.** A nonzero homogeneous class in
the image of `HF^∞` has a nonzero projection onto some summand, which is homogeneous of the same
degree and again in the image of `HF^∞`. -/
theorem iUnion_epsilonTowerDegrees (h : H.IsMaslovGrading χ gr) :
    ⋃ c, h.epsilonTowerDegrees hd c = h.towerDegrees hd := by
  have := Fintype.ofFinite H.EpsilonClass
  refine (Set.iUnion_subset h.epsilonTowerDegrees_subset_towerDegrees).antisymm ?_
  intro q hq
  obtain ⟨y, hyq, ⟨b, rfl⟩, hy0⟩ := h.mem_towerDegrees_iff.mp hq
  obtain ⟨c, hc⟩ : ∃ c, H.plusHomologyProjection hd c (H.infinityToPlus hd b) ≠ 0 := by
    by_contra! hc
    exact hy0 (by
      rw [← sum_plusHomologyProjection hd (H.infinityToPlus hd b)]
      exact Finset.sum_eq_zero fun c _ => hc c)
  refine Set.mem_iUnion.mpr ⟨c, _, ?_, ⟨_, infinityToPlus_infinityHomologyProjection hd c b⟩,
    ⟨_, rfl⟩, hc⟩
  simpa using (h.isHomogeneous_plusHomologyProjection c).map_mem hyq

/-- The tower degrees of `c` are nonempty exactly when the image of `HF^∞` meets `HF⁺(c)`: the
intersection is a homogeneous submodule, so a nonzero element of it has a nonzero homogeneous
component in it. -/
theorem epsilonTowerDegrees_nonempty_iff (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) :
    (h.epsilonTowerDegrees hd c).Nonempty ↔
      LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c ≠ ⊥ := by
  refine ⟨fun ⟨_, _, _, hy, hyc, hy0⟩ hbot =>
    hy0 ((Submodule.mem_bot _).mp (hbot ▸ Submodule.mem_inf.mpr ⟨hy, hyc⟩)), fun hne => ?_⟩
  have hsub : ¬((LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c :
      Submodule (ZMod 2)[X] (H.plusHomology χ hd)) : Set (H.plusHomology χ hd)) ⊆
      (⊥ : Submodule (ZMod 2)[X] (H.plusHomology χ hd)) :=
    fun hs => hne (eq_bot_iff.mpr hs)
  have hhom : DirectSum.SetLike.IsHomogeneous (h.plusHomologyGrading hd).piece
      (LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c) :=
    fun i _ hm => ⟨h.isHomogeneous_infinityToPlus.isHomogeneous_range i hm.1,
      h.isHomogeneous_plusHomologySummand c i hm.2⟩
  obtain ⟨q, y, hyq, ⟨hy, hyc⟩, hy0⟩ :=
    DirectSum.SetLike.IsHomogeneous.exists_mem_notMem_of_not_subset hhom hsub
  exact ⟨q, y, hyq, hy, hyc, by simpa using hy0⟩

/-- **A nonempty set of tower degrees of a class has a least element.** -/
theorem exists_isLeast_epsilonTowerDegrees (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    (hne : (h.epsilonTowerDegrees hd c).Nonempty) : ∃ q, IsLeast (h.epsilonTowerDegrees hd c) q :=
  h.exists_isLeast_of_subset_towerDegrees (h.epsilonTowerDegrees_subset_towerDegrees c) hne

variable (hd) in
/-- The **bottom of the tower of the `ε`-class `c`**: the least degree of a nonzero homogeneous
class of `HF⁺(c)` in the image of `HF^∞ → HF⁺` (`isLeast_epsilonTowerBottom`). When there is no
such class, the value is `0`.

For a rational homology sphere and the spin^c structure `s` of `c`, the correction term `d(Y, s)`
of Ozsváth and Szabó is `epsilonTowerBottom - 2` for the absolute grading; that normalization is
not part of this definition. -/
noncomputable def epsilonTowerBottom (h : H.IsMaslovGrading χ gr) (c : H.EpsilonClass) : ℚ :=
  open Classical in
  if hne : (h.epsilonTowerDegrees hd c).Nonempty then
    (h.exists_isLeast_epsilonTowerDegrees hne).choose
  else 0

/-- **The bottom of the tower of `c` is its least tower degree**, when the image of `HF^∞` meets
`HF⁺(c)`. -/
theorem isLeast_epsilonTowerBottom (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    (hne : (h.epsilonTowerDegrees hd c).Nonempty) :
    IsLeast (h.epsilonTowerDegrees hd c) (h.epsilonTowerBottom hd c) := by
  rw [epsilonTowerBottom, dite_eq_left hne]
  exact (h.exists_isLeast_epsilonTowerDegrees hne).choose_spec

/-- The bottom of the tower of `c` is at most every tower degree of `c`. -/
theorem epsilonTowerBottom_le (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass} {q : ℚ}
    (hq : q ∈ h.epsilonTowerDegrees hd c) : h.epsilonTowerBottom hd c ≤ q :=
  (h.isLeast_epsilonTowerBottom ⟨q, hq⟩).2 hq

/-- The bottom of the tower of `c` is its least tower degree, whenever there is one. -/
theorem epsilonTowerBottom_eq_of_isLeast (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    {q : ℚ} (hq : IsLeast (h.epsilonTowerDegrees hd c) q) : h.epsilonTowerBottom hd c = q :=
  (h.isLeast_epsilonTowerBottom ⟨q, hq.1⟩).unique hq

/-- If the image of `HF^∞` does not meet `HF⁺(c)`, the bottom of the tower of `c` is `0` by
convention. -/
theorem epsilonTowerBottom_eq_zero_of_inf_eq_bot (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    (h0 : LinearMap.range (H.infinityToPlus hd) ⊓ H.plusHomologySummand hd c = ⊥) :
    h.epsilonTowerBottom hd c = 0 := by
  rw [epsilonTowerBottom,
    dite_eq_right (by rw [h.epsilonTowerDegrees_nonempty_iff, not_not]; exact h0)]

/-- The bottom of the tower of `HF⁺` is at most the bottom of the tower of each class. -/
theorem towerBottom_le_epsilonTowerBottom (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    (hne : (h.epsilonTowerDegrees hd c).Nonempty) :
    h.towerBottom hd ≤ h.epsilonTowerBottom hd c :=
  h.towerBottom_le <|
    h.epsilonTowerDegrees_subset_towerDegrees c (h.isLeast_epsilonTowerBottom hne).1

/-- **The bottom of the tower of `HF⁺` is the least of the bottoms of the classes**: it is the
bottom of the tower of some class. -/
theorem exists_epsilonTowerBottom_eq_towerBottom (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) :
    ∃ c, (h.epsilonTowerDegrees hd c).Nonempty ∧ h.epsilonTowerBottom hd c = h.towerBottom hd := by
  have hl := h.isLeast_towerBottom hne
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp ((h.iUnion_epsilonTowerDegrees (hd := hd)).symm ▸ hl.1)
  exact ⟨c, ⟨_, hc⟩, h.epsilonTowerBottom_eq_of_isLeast
    ⟨hc, fun q hq => hl.2 (h.epsilonTowerDegrees_subset_towerDegrees c hq)⟩⟩

/-- **The tower degrees of a class go up in steps of two**: if `q` is a tower degree of `c`, so is
`q + 2`. -/
theorem add_two_mem_epsilonTowerDegrees (h : H.IsMaslovGrading χ gr) {c : H.EpsilonClass}
    {q : ℚ} (hq : q ∈ h.epsilonTowerDegrees hd c) : q + 2 ∈ h.epsilonTowerDegrees hd c := by
  -- A nonzero class `y` of `HF⁺(c)` of degree `q` in the image of `HF^∞` is `U` times a class `y'`
  -- of the image; projecting `y'` onto the summand of `c` keeps it in the image, and the component
  -- of degree `q + 2` of the projection lies in the image and in `HF⁺(c)`, and `U` times it is `y`.
  obtain ⟨y, hyq, ⟨b, rfl⟩, hyc, hy0⟩ := hq
  obtain ⟨b', hb'⟩ := exists_X_smul_infinityToPlus_eq hd b
  -- The projection `b''` of `b'` onto the summand of `c` still has `U • b'' = b` in `HF⁺`.
  set b'' := H.infinityHomologyProjection hd c b'
  have hb'' : (X : (ZMod 2)[X]) • H.infinityToPlus hd b'' = H.infinityToPlus hd b := by
    rw [infinityToPlus_infinityHomologyProjection, ← map_smul, hb',
      mem_plusHomologySummand_iff.mp hyc]
  -- Multiplication by `U` is homogeneous of degree `-2` as a `ZMod 2`-linear map.
  let U : H.plusHomology χ hd →ₗ[ZMod 2] H.plusHomology χ hd :=
    DistribSMul.toLinearMap (ZMod 2) _ (X : (ZMod 2)[X])
  have hU : LinearMap.IsHomogeneous U (h.plusHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece (-2) :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy => by
      simpa [U, sub_eq_add_neg] using h.X_smul_mem_plusHomologyGrading_piece hy
  set y'' := DirectSum.decompose (h.plusHomologyGrading hd).piece (H.infinityToPlus hd b'') (q + 2)
  have hUy'' : (X : (ZMod 2)[X]) • (y'' : H.plusHomology χ hd) = H.infinityToPlus hd b := by
    have := hU.map_decompose (q + 2) (H.infinityToPlus hd b'')
    simp only [U, DistribSMul.toLinearMap_apply, hb''] at this
    rw [this, add_neg_cancel_right, DirectSum.decompose_of_mem_same _ hyq]
  refine ⟨y'', y''.property,
    h.isHomogeneous_infinityToPlus.isHomogeneous_range (q + 2) ⟨b'', rfl⟩,
    h.isHomogeneous_plusHomologySummand c (q + 2)
      ⟨_, (infinityToPlus_infinityHomologyProjection hd c b').symm⟩, fun h0 => hy0 ?_⟩
  rw [← hUy'', h0, smul_zero]

/-- The tower of `c` contains every degree `epsilonTowerBottom + 2 k`. -/
theorem epsilonTowerBottom_add_two_mul_mem_epsilonTowerDegrees (h : H.IsMaslovGrading χ gr)
    {c : H.EpsilonClass} (hne : (h.epsilonTowerDegrees hd c).Nonempty) (k : ℕ) :
    h.epsilonTowerBottom hd c + 2 * k ∈ h.epsilonTowerDegrees hd c := by
  induction k with
  | zero => simpa using (h.isLeast_epsilonTowerBottom hne).1
  | succ k ih =>
    push_cast
    simpa [mul_add, add_assoc] using h.add_two_mem_epsilonTowerDegrees ih

/-- **Shifting the grading by `a` shifts the tower degrees of each class by `a`.** -/
theorem mem_epsilonTowerDegrees_add_const_iff (h : H.IsMaslovGrading χ gr) (a : ℚ)
    {c : H.EpsilonClass} {q : ℚ} :
    q ∈ (h.add_const a).epsilonTowerDegrees hd c ↔ q - a ∈ h.epsilonTowerDegrees hd c := by
  rw [mem_epsilonTowerDegrees_iff, mem_epsilonTowerDegrees_iff, plusHomologyGrading_add_const,
    InternalGrading.shift_piece, ← sub_eq_add_neg]

/-- **Shifting the grading by `a` shifts the bottom of the tower of each class by `a`**, when the
image of `HF^∞` meets its summand. -/
theorem epsilonTowerBottom_add_const (h : H.IsMaslovGrading χ gr) (a : ℚ) {c : H.EpsilonClass}
    (hne : (h.epsilonTowerDegrees hd c).Nonempty) :
    (h.add_const a).epsilonTowerBottom hd c = h.epsilonTowerBottom hd c + a := by
  have hl := h.isLeast_epsilonTowerBottom hne
  refine (h.add_const a).epsilonTowerBottom_eq_of_isLeast ⟨?_, fun q hq => ?_⟩
  · rw [mem_epsilonTowerDegrees_add_const_iff, add_sub_cancel_right]
    exact hl.1
  · have := hl.2 ((h.mem_epsilonTowerDegrees_add_const_iff a).mp hq)
    linarith

/-- **The tower of a class when the minus differential vanishes** starts at `gr(x₀) + 2`, for a
generator `x₀` of least grading in the class. Every chain of `CF⁺` is then a cycle coming from
`CF^∞`, and the class of `U⁻¹ x₀` is a nonzero class of degree `gr(x₀) + 2` in the summand `HF⁺(c)`
of the class `c` of `x₀`, the least possible degree of a nonzero class of this summand. -/
theorem isLeast_epsilonTowerDegrees_of_minusDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator}
    (hx₀ : ∀ x, H.epsilonClass x = H.epsilonClass x₀ → gr x₀ ≤ gr x) :
    IsLeast (h.epsilonTowerDegrees hd (H.epsilonClass x₀)) (gr x₀ + 2) := by
  have hinf := infinityDifferential_eq_zero_of_minusDifferential_eq_zero h₀
  have hplus (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
      H.plusDifferential χ w = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp [plusDifferential_mk, hinf]
  -- The class of `U⁻¹ x₀`, a cycle of `CF⁺` of degree `gr(x₀) + 2` supported on the class of `x₀`.
  let z : LinearMap.ker (H.plusDifferential χ) :=
    ⟨Submodule.Quotient.mk (Finsupp.single x₀ (T (-1))), hplus _⟩
  have hz : (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) z ≠ 0 := by
    rw [Ne, LinearMap.homologyπ_eq_zero_iff]
    rintro ⟨w, hw⟩
    rw [hplus w, eq_comm, Submodule.Quotient.mk_eq_zero, mem_minusLattice_iff] at hw
    exact T_notMem_range_toLaurent (n := -1) (by norm_num)
      (by simpa only [Finsupp.single_eq_same] using hw x₀)
  have hzc : H.plusEpsilonProjection (H.epsilonClass x₀) z = z := by
    simp only [z, plusEpsilonProjection_mk, epsilonProjection_apply]
    rw [Finsupp.filter_single_of_pos (p := fun x => H.epsilonClass x = H.epsilonClass x₀) rfl]
  refine ⟨⟨_, ?_, infinityToPlus_surjective_of_minusDifferential_eq_zero hd h₀ _,
    homologyπ_mem_plusHomologySummand hzc, hz⟩, fun q hq => ?_⟩
  · refine h.mem_plusHomologyGrading_piece_iff.mpr ⟨z, mk_mem_plusGrading_piece ?_, rfl⟩
    convert single_T_mem_infinityGradedPiece (gr := gr) x₀ (-1) using 2
    push_cast
    ring
  · obtain ⟨y, hy, -, hyc, hy0⟩ := hq
    obtain ⟨x, hx, k, rfl⟩ := h.exists_eq_add_two_mul_of_mem_plusHomologySummand hy hyc hy0
    have := hx₀ x hx
    have : (0 : ℚ) ≤ k := k.cast_nonneg
    linarith

/-- **The bottom of the tower of a class when the minus differential vanishes** is `gr(x₀) + 2`,
for a generator `x₀` of least grading in the class. -/
theorem epsilonTowerBottom_eq_of_minusDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator}
    (hx₀ : ∀ x, H.epsilonClass x = H.epsilonClass x₀ → gr x₀ ≤ gr x) :
    h.epsilonTowerBottom hd (H.epsilonClass x₀) = gr x₀ + 2 :=
  h.epsilonTowerBottom_eq_of_isLeast <|
    h.isLeast_epsilonTowerDegrees_of_minusDifferential_eq_zero h₀ hx₀

omit [DecidableEq H.EpsilonClass] in
/-- **The bottom of the tower when the minus differential vanishes** is `gr(x₀) + 2`, for a
generator `x₀` of least grading: this degree is the bottom of the tower of the class of `x₀`, and
no nonzero class of `HF⁺` has a smaller degree. -/
theorem towerBottom_eq_of_minusDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    h.towerBottom hd = gr x₀ + 2 := by
  classical
  refine h.towerBottom_eq_of_isLeast ⟨h.epsilonTowerDegrees_subset_towerDegrees _
    (h.isLeast_epsilonTowerDegrees_of_minusDifferential_eq_zero h₀ fun x _ => hx₀ x).1,
    fun q hq => ?_⟩
  obtain ⟨y, hy, -, hy0⟩ := h.mem_towerDegrees_iff.mp hq
  obtain ⟨x, k, rfl⟩ := h.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece hy hy0
  have := hx₀ x
  have : (0 : ℚ) ≤ k := k.cast_nonneg
  linarith

end Tower

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
