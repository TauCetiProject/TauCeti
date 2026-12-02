/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# The graded flavor homologies and the bottom of the tower in `HF⁺`

Let `H` be a Heegaard diagram, given by its region incidence data `TauCeti.HeegaardRegionSystem`,
whose combinatorial minus differential squares to zero, and let `gr` be a Maslov grading of its
generators (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`). The chain groups of `CF⁻`, `CF^∞` and
`CF⁺` are graded by `gr`, with `U ^ k x` in degree `gr(x) - 2 k`, and their differentials have
degree `-1` (`TauCeti.LowDimTopology.Heegaard.Grading`). This file grades their homologies and
locates the bottom of the image of `HF^∞` in `HF⁺`.

* **Graded homologies.** `HF⁻`, `HF^∞` and `HF⁺` are graded by `ℚ`
  (`IsMaslovGrading.minusHomologyGrading`, `IsMaslovGrading.infinityHomologyGrading`,
  `IsMaslovGrading.plusHomologyGrading`): a class has degree `q` when it is the class of a cycle of
  degree `q`. In each of them `U` lowers the degree by two, and the maps `HF⁻ → HF^∞ → HF⁺` have
  degree `0` (`IsMaslovGrading.isHomogeneous_minusToInfinity`,
  `IsMaslovGrading.isHomogeneous_infinityToPlus`).
* **`HF⁺` is bounded below.** A nonzero chain of `CF⁺ = CF^∞ ⧸ CF⁻` involves some `U ^ k x` with
  `k < 0`, of degree `gr(x) - 2 k ≥ gr(x) + 2`. So the degree of a nonzero homogeneous class of
  `HF⁺` is `gr(x) + 2 (k + 1)` for some generator `x` and some `k : ℕ`
  (`IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece`).
* **The bottom of the tower.** The degrees of the nonzero homogeneous classes in the image of
  `HF^∞ → HF⁺` form the set `IsMaslovGrading.towerDegrees`. It is nonempty exactly when the image
  is nonzero (`IsMaslovGrading.towerDegrees_nonempty_iff`), that is when `HF⁻` has positive rank
  over `(ZMod 2)[U]` (`TauCeti.HeegaardRegionSystem.range_infinityToPlus_eq_bot_iff`). Since
  these degrees lie in finitely many progressions `gr(x) + 2 ℕ` bounded below, a nonempty set of
  them has a least element
  (`IsMaslovGrading.exists_isLeast_towerDegrees`); this least degree is
  `IsMaslovGrading.towerBottom` (`IsMaslovGrading.isLeast_towerBottom`). As the image is
  `U`-divisible, the degrees continue upwards in steps of two from there
  (`IsMaslovGrading.add_two_mem_towerDegrees`).
* **Dependence on the grading.** A Maslov grading is determined only up to a constant on each
  class of generators joined by domains. Shifting it by `c` shifts the grading of `HF⁺`, and with it
  the bottom of the tower, by `c` (`IsMaslovGrading.towerBottom_add_const`). Fixing the bottom is
  therefore the normalization of an absolute grading, not a consequence of the relative one.
* **Zero differential.** When the minus differential vanishes, `HF⁺` is all of `CF⁺` and lies in
  the image of `HF^∞`, so the bottom is `gr(x₀) + 2` for a generator `x₀` of least grading
  (`IsMaslovGrading.towerBottom_eq_of_minusDifferential_eq_zero`). This applies to the genus-one
  diagrams of the lens spaces `L(p, q)`, on which every function of the generators is a Maslov
  grading (`TauCeti.HeegaardRegionSystem.isMaslovGrading_lensSpace`,
  `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`), and in particular to the diagram of
  `S³ = L(1, 1)` with its single generator.

## Conventions

Our `CF⁻` is spanned by the chains `U ^ k x` with `k ≥ 0`, so `CF⁺` is spanned by the classes of
the `U ^ k x` with `k < 0`, the lowest for each `x` being `U⁻¹ x`, of degree `gr(x) + 2`.
Ozsváth and Szabó take the quotient of `CF^∞` by the chains with `k > 0` instead, in which `x`
itself has degree `gr(x)`. Multiplication by `U` is a chain
isomorphism of `CF^∞` carrying our `CF⁻` onto theirs, so it identifies our `HF⁺` with theirs,
lowering every degree by two (this identification is not formalized here). Hence the least
degree of the tower in their convention is `IsMaslovGrading.towerBottom - 2`. For the diagram of
`S³` with its generator in degree `0`, the normalization of `HF̂(S³)`, this least degree is `0`.

The correction term `d(Y, s)` of a rational homology sphere is the least degree of the image of
`HF^∞(Y, s)` in `HF⁺(Y, s)` for the absolute grading. Here the image of `HF^∞` in `HF⁺` is taken
over all the generators at once, so for a diagram with several `ε`-classes
(`TauCeti.HeegaardRegionSystem.EpsilonClass`) `IsMaslovGrading.towerBottom` is the least of the
bottoms over these classes; and the grading `gr` is an arbitrary Maslov grading, so the
normalization of the absolute grading is not part of this file. As in
`TauCeti.LowDimTopology.Heegaard.Flavor.Homology`, the complexes count domains, and
`∂⁻ ∘ ∂⁻ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.minusHomologyGrading`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.infinityHomologyGrading`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.plusHomologyGrading`: the gradings of `HF⁻`,
  `HF^∞` and `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees`: the degrees of the nonzero
  homogeneous classes in the image of `HF^∞` in `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom`: the least of these degrees.

## Main results

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusToInfinity` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityToPlus`: the maps
  `HF⁻ → HF^∞ → HF⁺` have degree `0`.
* `IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece`: the degrees of the
  nonzero homogeneous classes of `HF⁺`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_nonempty_iff`: the tower degrees are
  nonempty exactly when the image of `HF^∞` in `HF⁺` is nonzero.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_towerBottom`: the bottom of the tower is
  the least tower degree.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.add_two_mem_towerDegrees`: the tower degrees go up
  in steps of two.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_add_const`: shifting the grading by `c`
  shifts the bottom of the tower by `c`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_eq_of_minusDifferential_eq_zero` and
  `TauCeti.HeegaardRegionSystem.towerBottom_lensSpace`: the bottom of the tower when the minus
  differential vanishes, and for the genus-one diagrams of lens spaces.

## References

* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least grading of the image of `HF^∞` in `HF⁺`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes `CF^∞`, `CF⁻`,
  `CF⁺` and the notation `[x, i]`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

namespace IsMaslovGrading

section HomologyGrading

/-- The minus differential has degree `-1` for the grading
`TauCeti.HeegaardRegionSystem.minusGrading` of `CF⁻`. -/
private theorem isHomogeneous_minusDifferential_minusGrading (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.minusDifferential χ) (H.minusGrading gr).piece
      (H.minusGrading gr).piece (-1) := by
  rw [minusGrading_piece]
  exact h.isHomogeneous_minusDifferential

/-- The infinity differential, as a `(ZMod 2)[X]`-linear map, has degree `-1` for the grading
`TauCeti.HeegaardRegionSystem.infinityGrading` of `CF^∞`. -/
private theorem isHomogeneous_restrictScalars_infinityDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])
      (H.infinityGrading gr).piece (H.infinityGrading gr).piece (-1) := by
  rw [infinityGrading_piece]
  exact LinearMap.isHomogeneous_def.2 fun _ _ hc => by
    rw [LinearMap.restrictScalars_apply]
    exact h.isHomogeneous_infinityDifferential.map_mem hc

variable (hd) in
/-- The **grading of `HF⁻`** by a Maslov grading `gr`: its piece of degree `q` consists of the
classes of cycles of `CF⁻` of degree `q`, in which `U ^ k x` has degree `gr(x) - 2 k`. -/
noncomputable def minusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.minusHomology χ hd) ℚ :=
  (H.minusGrading gr).homology h.isHomogeneous_minusDifferential_minusGrading hd

variable (hd) in
/-- The **grading of `HF^∞`** by a Maslov grading `gr`: its piece of degree `q` consists of the
classes of cycles of `CF^∞` of degree `q`, in which `U ^ k x` has degree `gr(x) - 2 k` for every
integer `k`. -/
noncomputable def infinityHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.infinityHomology χ hd) ℚ :=
  (H.infinityGrading gr).homology h.isHomogeneous_restrictScalars_infinityDifferential
    (restrictScalars_infinityDifferential_comp_self_eq_zero hd)

variable (hd) in
/-- The **grading of `HF⁺`** by a Maslov grading `gr`: its piece of degree `q` consists of the
classes of cycles of `CF⁺ = CF^∞ ⧸ CF⁻` of degree `q`, in which the class of `U ^ k x`, `k < 0`,
has degree `gr(x) - 2 k`. -/
noncomputable def plusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.plusHomology χ hd) ℚ :=
  (H.plusGrading gr).homology h.isHomogeneous_plusDifferential
    (plusDifferential_comp_self_eq_zero hd)

/-- A class of `HF⁻` has degree `q` exactly when it is the class of a cycle of degree `q`. -/
theorem mem_minusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} :
    y ∈ (h.minusHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.minusDifferential χ),
        (c : H.Generator →₀ (ZMod 2)[X]) ∈ H.minusGradedPiece gr q ∧
          (H.minusDifferential χ).homologyπ hd c = y := by
  rw [minusHomologyGrading, InternalGrading.mem_homology_piece_iff, minusGrading_piece]

/-- A class of `HF^∞` has degree `q` exactly when it is the class of a cycle of degree `q`. -/
theorem mem_infinityHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.infinityHomology χ hd} :
    y ∈ (h.infinityHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]),
        (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) ∈ H.infinityGradedPiece gr q ∧
          ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]).homologyπ
            (restrictScalars_infinityDifferential_comp_self_eq_zero hd) c = y := by
  rw [infinityHomologyGrading, InternalGrading.mem_homology_piece_iff, infinityGrading_piece]

/-- A class of `HF⁺` has degree `q` exactly when it is the class of a cycle of degree `q`. -/
theorem mem_plusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} :
    y ∈ (h.plusHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.plusDifferential χ),
        (c : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) ∈ (H.plusGrading gr).piece q ∧
          (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) c = y := by
  rw [plusHomologyGrading, InternalGrading.mem_homology_piece_iff]

/-- **`U` lowers the degree of `HF⁻` by two.** -/
theorem X_smul_mem_minusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} (hy : y ∈ (h.minusHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.minusHomologyGrading hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [minusGrading_piece] at hc ⊢
  simpa [sub_eq_add_neg] using X_smul_mem_minusGradedPiece hc

/-- **`U` lowers the degree of `HF^∞` by two.** -/
theorem X_smul_mem_infinityHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.infinityHomology χ hd} (hy : y ∈ (h.infinityHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.infinityHomologyGrading hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [infinityGrading_piece] at hc ⊢
  simpa [sub_eq_add_neg] using X_smul_mem_infinityGradedPiece hc

/-- **`U` lowers the degree of `HF⁺` by two.** -/
theorem X_smul_mem_plusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.plusHomologyGrading hd).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  simpa [sub_eq_add_neg] using X_smul_mem_plusGrading_piece hc

/-- **The map `HF⁻ → HF^∞` has degree `0`**: the inclusion `CF⁻ → CF^∞` preserves degrees. -/
theorem isHomogeneous_minusToInfinity (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.minusToInfinity hd) (h.minusHomologyGrading hd).piece
      (h.infinityHomologyGrading hd).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨c, hc, rfl⟩ := h.mem_minusHomologyGrading_piece_iff.mp hy
    rw [LinearMap.homologyπ_apply, minusToInfinity_mk, add_zero]
    have hc' := isHomogeneous_mapRange_toLaurent.map_mem hc
    rw [add_zero] at hc'
    exact h.mem_infinityHomologyGrading_piece_iff.mpr
      ⟨⟨_, LinearMap.map_mem_ker_of_comp_eq _ (H.mapRange_linearMap_comp_minusDifferential χ)
        c.property⟩, hc', LinearMap.homologyπ_apply _ _ _⟩

/-- **The map `HF^∞ → HF⁺` has degree `0`**: the quotient map `CF^∞ → CF⁺` preserves degrees. -/
theorem isHomogeneous_infinityToPlus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.infinityToPlus hd) (h.infinityHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hy => by
    obtain ⟨c, hc, rfl⟩ := h.mem_infinityHomologyGrading_piece_iff.mp hy
    rw [LinearMap.homologyπ_apply, infinityToPlus_mk, add_zero]
    exact h.mem_plusHomologyGrading_piece_iff.mpr
      ⟨⟨Submodule.Quotient.mk (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]),
        LinearMap.map_mem_ker_of_comp_eq _ (H.mkQ_comp_infinityDifferential χ) c.property⟩,
        mk_mem_plusGrading_piece hc, LinearMap.homologyπ_apply _ _ _⟩

/-- **Shifting the grading by `c` shifts the grading of `HF⁺` by `c`**: the grading of `HF⁺` for
`gr + c` is the shift by `-c` of the one for `gr`, whose degree-`q` piece is the degree-`(q - c)`
piece. -/
theorem plusHomologyGrading_add_const (h : H.IsMaslovGrading χ gr) (c : ℚ) :
    (h.add_const c).plusHomologyGrading hd = (h.plusHomologyGrading hd).shift (-c) := by
  refine InternalGrading.ext fun q => Submodule.ext fun y => ?_
  rw [InternalGrading.shift_piece, ← sub_eq_add_neg]
  simp only [mem_plusHomologyGrading_piece_iff, mem_plusGrading_piece_iff,
    infinityGradedPiece_add_const]

end HomologyGrading

section Tower

/-- **The degrees of `HF⁺` are bounded below.** A nonzero class of `HF⁺` of degree `q` has
`q = gr(x) + 2 (k + 1)` for a generator `x` and some `k : ℕ`: it is the class of a chain of `CF^∞`
of degree `q` outside `CF⁻`, which therefore has a nonzero term `U ^ j x` with `j < 0`, of degree
`gr(x) - 2 j`. -/
theorem exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hy0 : y ≠ 0) : ∃ (x : H.Generator) (k : ℕ), q = gr x + 2 * (k + 1) := by
  obtain ⟨c, hc, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
  obtain ⟨c', hc', hcc'⟩ := mem_plusGrading_piece_iff.mp hc
  -- The chain `c'` does not lie in `CF⁻`, since its class `c` is not zero.
  have hc'0 : c' ∉ H.minusLattice := fun hm => hy0 <| by
    rw [show c = 0 from Subtype.ext (hcc' ▸ (Submodule.Quotient.mk_eq_zero _).mpr hm), map_zero]
  simp only [mem_minusLattice_iff, Set.mem_range, exists_toLaurent_eq_iff, not_forall,
    exists_prop] at hc'0
  obtain ⟨x, j, hj, hj0⟩ := hc'0
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -((k : ℤ) + 1) := ⟨(-j - 1).toNat, by omega⟩
  have hq := mem_infinityGradedPiece_iff.mp hc' x _ hj0
  push_cast at hq
  exact ⟨x, k, by linarith⟩

variable (hd) in
/-- The **degrees of the tower** in `HF⁺`: the degrees `q` of the nonzero homogeneous classes of
`HF⁺` which lie in the image of `HF^∞ → HF⁺`. -/
def towerDegrees (h : H.IsMaslovGrading χ gr) : Set ℚ :=
  {q | ∃ y ∈ (h.plusHomologyGrading hd).piece q,
    y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ≠ 0}

/-- A degree `q` is a tower degree exactly when some nonzero class of `HF⁺` of degree `q` lies in
the image of `HF^∞`. -/
theorem mem_towerDegrees_iff (h : H.IsMaslovGrading χ gr) {q : ℚ} :
    q ∈ h.towerDegrees hd ↔ ∃ y ∈ (h.plusHomologyGrading hd).piece q,
      y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ≠ 0 :=
  Iff.rfl

/-- The tower degrees are nonempty exactly when the image of `HF^∞` in `HF⁺` is nonzero: the image
is a homogeneous submodule, so a nonzero element of it has a nonzero homogeneous component in it.
-/
theorem towerDegrees_nonempty_iff (h : H.IsMaslovGrading χ gr) :
    (h.towerDegrees hd).Nonempty ↔ LinearMap.range (H.infinityToPlus hd) ≠ ⊥ := by
  refine ⟨fun ⟨_, _, _, hy, hy0⟩ hbot => hy0 ((Submodule.mem_bot _).mp (hbot ▸ hy)), fun hne => ?_⟩
  have hsub : ¬((LinearMap.range (H.infinityToPlus hd) : Set (H.plusHomology χ hd)) ⊆
      (⊥ : Submodule (ZMod 2)[X] (H.plusHomology χ hd))) :=
    fun hs => hne (eq_bot_iff.mpr hs)
  obtain ⟨q, y, hyq, hy, hy0⟩ :=
    h.isHomogeneous_infinityToPlus.isHomogeneous_range.exists_mem_notMem_of_not_subset hsub
  exact ⟨q, y, hyq, hy, by simpa using hy0⟩

/-- The tower degrees lie in finitely many progressions `gr(x) + 2 ℕ` bounded below, so only
finitely many of them lie below any given bound. -/
private theorem finite_towerDegrees_inter_Iic (h : H.IsMaslovGrading χ gr) (b : ℚ) :
    (h.towerDegrees hd ∩ Set.Iic b).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun x : H.Generator =>
    (Set.finite_Iic ⌈(b - gr x) / 2⌉₊).image fun k : ℕ => gr x + 2 * (k + 1)) ?_
  rintro q ⟨⟨y, hy, -, hy0⟩, hqb⟩
  obtain ⟨x, k, rfl⟩ := h.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece hy hy0
  have hqb : gr x + 2 * (k + 1) ≤ b := Set.mem_Iic.mp hqb
  have hk : (k : ℚ) ≤ ⌈(b - gr x) / 2⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
  exact Set.mem_iUnion.mpr ⟨x, k, Set.mem_Iic.mpr (by exact_mod_cast hk), rfl⟩

/-- **A nonempty set of tower degrees has a least element.** -/
theorem exists_isLeast_towerDegrees (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) : ∃ q, IsLeast (h.towerDegrees hd) q := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨q, ⟨hq, hqq₀⟩, hmin⟩ := Set.exists_min_image _ id (h.finite_towerDegrees_inter_Iic q₀)
    ⟨q₀, hq₀, Set.mem_Iic.mpr le_rfl⟩
  refine ⟨q, hq, fun p hp => ?_⟩
  rcases le_total p q₀ with hpq₀ | hq₀p
  · exact hmin p ⟨hp, hpq₀⟩
  · exact (Set.mem_Iic.mp hqq₀).trans hq₀p

variable (hd) in
/-- The **bottom of the tower** in `HF⁺`: the least degree of a nonzero homogeneous class in the
image of `HF^∞ → HF⁺` (`isLeast_towerBottom`). When this image is zero there is no such class, and
the value is `0`.

In the conventions of Ozsváth and Szabó, whose `CF⁺` contains `x` in degree `gr(x)`, the least
degree of the tower is `towerBottom - 2`. Their correction term `d(Y, s)` of a rational homology
sphere is that least degree for the absolute grading, on the generators of the spin^c structure
`s`; neither the absolute normalization of `gr` nor the restriction to `s` is part of this
definition. -/
noncomputable def towerBottom (h : H.IsMaslovGrading χ gr) : ℚ :=
  open Classical in
  if hne : (h.towerDegrees hd).Nonempty then (h.exists_isLeast_towerDegrees hne).choose else 0

/-- **The bottom of the tower is the least tower degree**, when the image of `HF^∞` in `HF⁺` is
nonzero. -/
theorem isLeast_towerBottom (h : H.IsMaslovGrading χ gr) (hne : (h.towerDegrees hd).Nonempty) :
    IsLeast (h.towerDegrees hd) (h.towerBottom hd) := by
  rw [towerBottom, dite_eq_left hne]
  exact (h.exists_isLeast_towerDegrees hne).choose_spec

/-- The bottom of the tower is at most every tower degree. -/
theorem towerBottom_le (h : H.IsMaslovGrading χ gr) {q : ℚ} (hq : q ∈ h.towerDegrees hd) :
    h.towerBottom hd ≤ q :=
  (h.isLeast_towerBottom ⟨q, hq⟩).2 hq

/-- The bottom of the tower is the least tower degree, whenever there is one. -/
theorem towerBottom_eq_of_isLeast (h : H.IsMaslovGrading χ gr) {q : ℚ}
    (hq : IsLeast (h.towerDegrees hd) q) : h.towerBottom hd = q :=
  (h.isLeast_towerBottom ⟨q, hq.1⟩).unique hq

/-- If the image of `HF^∞` in `HF⁺` is zero, the bottom of the tower is `0` by convention. -/
theorem towerBottom_eq_zero_of_range_eq_bot (h : H.IsMaslovGrading χ gr)
    (h0 : LinearMap.range (H.infinityToPlus hd) = ⊥) : h.towerBottom hd = 0 := by
  rw [towerBottom, dite_eq_right (by rw [h.towerDegrees_nonempty_iff, not_not]; exact h0)]

/-- **The tower degrees go up in steps of two.** A nonzero class `y` of degree `q` in the image of
`HF^∞` is `U` times a class `y'` of the image; the component of `y'` of degree `q + 2` lies in the
image too, and `U` times it is the component of `y` of degree `q`, which is `y`. -/
theorem add_two_mem_towerDegrees (h : H.IsMaslovGrading χ gr) {q : ℚ}
    (hq : q ∈ h.towerDegrees hd) : q + 2 ∈ h.towerDegrees hd := by
  obtain ⟨y, hyq, ⟨b, rfl⟩, hy0⟩ := hq
  obtain ⟨b', hb'⟩ := exists_X_smul_infinityToPlus_eq hd b
  -- Multiplication by `U` is homogeneous of degree `-2` as a `ZMod 2`-linear map.
  let U : H.plusHomology χ hd →ₗ[ZMod 2] H.plusHomology χ hd :=
    DistribSMul.toLinearMap (ZMod 2) _ (X : (ZMod 2)[X])
  have hU : LinearMap.IsHomogeneous U (h.plusHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece (-2) :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy => by
      simpa [U, sub_eq_add_neg] using h.X_smul_mem_plusHomologyGrading_piece hy
  set y'' := DirectSum.decompose (h.plusHomologyGrading hd).piece (H.infinityToPlus hd b') (q + 2)
  have hUy'' : (X : (ZMod 2)[X]) • (y'' : H.plusHomology χ hd) = H.infinityToPlus hd b := by
    have := hU.map_decompose (q + 2) (H.infinityToPlus hd b')
    simp only [U, DistribSMul.toLinearMap_apply, hb'] at this
    rw [this, add_neg_cancel_right, DirectSum.decompose_of_mem_same _ hyq]
  refine ⟨y'', y''.property,
    h.isHomogeneous_infinityToPlus.isHomogeneous_range (q + 2) ⟨b', rfl⟩, fun h0 => hy0 ?_⟩
  rw [← hUy'', h0, smul_zero]

/-- The tower contains every degree `towerBottom + 2 k`. -/
theorem towerBottom_add_two_mul_mem_towerDegrees (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) (k : ℕ) :
    h.towerBottom hd + 2 * k ∈ h.towerDegrees hd := by
  induction k with
  | zero => simpa using (h.isLeast_towerBottom hne).1
  | succ k ih =>
    push_cast
    simpa [mul_add, add_assoc] using h.add_two_mem_towerDegrees ih

/-- **Shifting the grading by `c` shifts the tower degrees by `c`.** -/
theorem mem_towerDegrees_add_const_iff (h : H.IsMaslovGrading χ gr) (c : ℚ) {q : ℚ} :
    q ∈ (h.add_const c).towerDegrees hd ↔ q - c ∈ h.towerDegrees hd := by
  rw [mem_towerDegrees_iff, mem_towerDegrees_iff, plusHomologyGrading_add_const,
    InternalGrading.shift_piece, ← sub_eq_add_neg]

/-- **Shifting the grading by `c` shifts the bottom of the tower by `c`**, when the image of `HF^∞`
in `HF⁺` is nonzero. -/
theorem towerBottom_add_const (h : H.IsMaslovGrading χ gr) (c : ℚ)
    (hne : (h.towerDegrees hd).Nonempty) :
    (h.add_const c).towerBottom hd = h.towerBottom hd + c := by
  have hl := h.isLeast_towerBottom hne
  refine (h.add_const c).towerBottom_eq_of_isLeast ⟨?_, fun q hq => ?_⟩
  · rw [mem_towerDegrees_add_const_iff, add_sub_cancel_right]
    exact hl.1
  · have := hl.2 ((h.mem_towerDegrees_add_const_iff c).mp hq)
    linarith

/-- **The bottom of the tower when the minus differential vanishes.** Then every chain of `CF⁺` is
a cycle coming from `CF^∞`, and the class of `U⁻¹ x₀`, for a generator `x₀` of least grading, is a
nonzero class of the least possible degree `gr(x₀) + 2`. -/
theorem towerBottom_eq_of_minusDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.minusDifferential χ = 0) {x₀ : H.Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    h.towerBottom hd = gr x₀ + 2 := by
  have hinf := infinityDifferential_eq_zero_of_minusDifferential_eq_zero h₀
  have hplus (w : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice) :
      H.plusDifferential χ w = 0 := by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    simp [plusDifferential_mk, hinf]
  -- The class of `U⁻¹ x₀`, a cycle of `CF⁺` of degree `gr(x₀) + 2`.
  let z : LinearMap.ker (H.plusDifferential χ) :=
    ⟨Submodule.Quotient.mk (Finsupp.single x₀ (T (-1))), hplus _⟩
  have hz : (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) z ≠ 0 := by
    rw [Ne, LinearMap.homologyπ_eq_zero_iff]
    rintro ⟨w, hw⟩
    rw [hplus w, eq_comm, Submodule.Quotient.mk_eq_zero, mem_minusLattice_iff] at hw
    obtain ⟨p, hp⟩ := hw x₀
    have := (exists_toLaurent_eq_iff.mp ⟨p, hp⟩) (-1) (by norm_num)
    simp at this
  refine h.towerBottom_eq_of_isLeast ⟨⟨_, ?_, infinityToPlus_surjective_of_minusDifferential_eq_zero
    hd h₀ _, hz⟩, fun q hq => ?_⟩
  · refine h.mem_plusHomologyGrading_piece_iff.mpr ⟨z, mk_mem_plusGrading_piece ?_, rfl⟩
    convert single_T_mem_infinityGradedPiece (gr := gr) x₀ (-1) using 2
    push_cast
    ring
  · obtain ⟨y, hy, -, hy0⟩ := hq
    obtain ⟨x, k, rfl⟩ := h.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece hy hy0
    have := hx₀ x
    have : (0 : ℚ) ≤ k := k.cast_nonneg
    linarith

end Tower

end IsMaslovGrading

section LensSpace

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- On the genus-one diagram of `L(p, q)` **every function of the generators is a Maslov
grading**: a domain joins only a generator to itself, and is then a multiple `m Σ` of the whole
surface, with `μ(m Σ) = 2 m = 2 n_z(m Σ)`. -/
theorem isMaslovGrading_lensSpace (gr : (lensSpace p q r).Generator → ℚ) :
    (lensSpace p q r).IsMaslovGrading 1 gr where
  sub_eq {x y D} hD := by
    obtain rfl := exists_isDomainBetween_lensSpace_iff.mp ⟨D, hD⟩
    have hP := (isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains ()).mp hD
    rw [periodicDomains_lensSpace, AddSubgroup.mem_bot, sub_eq_zero] at hP
    rw [hP, map_zsmul, maslovIndex_one_eq_two (by simp [ZMod.card]) x x, zsmul_eq_mul]
    simp only [sub_self, lensSpace_basepoint, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.univ_unique, Finset.sum_singleton]
    ring

/-- **The bottom of the tower for the genus-one diagram of a lens space** is `gr(x₀) + 2` for a
generator `x₀` of least grading: the minus differential of this diagram vanishes. -/
theorem towerBottom_lensSpace {gr : (lensSpace p q r).Generator → ℚ}
    {hd : (lensSpace p q r).minusDifferential 1 ∘ₗ (lensSpace p q r).minusDifferential 1 = 0}
    {x₀ : (lensSpace p q r).Generator} (hx₀ : ∀ x, gr x₀ ≤ gr x) :
    (isMaslovGrading_lensSpace gr).towerBottom hd = gr x₀ + 2 :=
  (isMaslovGrading_lensSpace gr).towerBottom_eq_of_minusDifferential_eq_zero
    minusDifferential_lensSpace hx₀

/-- **The bottom of the tower for the genus-one diagram of `S³ = L(1, 1)`** is `gr(x₀) + 2` for its
single generator `x₀`. With `x₀` in degree `0`, the normalization of `HF̂(S³)`, this is `2`, the
degree `0` of Ozsváth and Szabó, and shifting the grading by `c` moves it to `2 + c`
(`IsMaslovGrading.towerBottom_add_const`). -/
theorem towerBottom_lensSpace_one {q : (ZMod 1)ˣ} {r : ZMod 1}
    (gr : (lensSpace 1 q r).Generator → ℚ)
    {hd : (lensSpace 1 q r).minusDifferential 1 ∘ₗ (lensSpace 1 q r).minusDifferential 1 = 0} :
    (isMaslovGrading_lensSpace gr).towerBottom hd = gr (lensSpaceGenerator 1 q r 0) + 2 := by
  refine towerBottom_lensSpace fun x => ?_
  obtain ⟨a, rfl⟩ := lensSpaceGenerator_bijective.2 x
  rw [Subsingleton.elim a 0]

end LensSpace

end HeegaardRegionSystem

end TauCeti
