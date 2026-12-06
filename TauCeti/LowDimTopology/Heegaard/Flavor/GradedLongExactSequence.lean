/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Connecting
public import TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Flavor.Tower

/-!
# The Maslov grading of the long exact sequences relating `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`

Let `H` be a Heegaard diagram, given by its region incidence data
`TauCeti.HeegaardRegionSystem`, whose combinatorial minus differential squares to zero and whose
counts of domains are finite, and let `gr` be a Maslov grading of its generators
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading`). The flavors `HF⁻`, `HF^∞` and `HF⁺` are graded
by `gr` (`TauCeti.LowDimTopology.Heegaard.Flavor.Tower`), and so is `HF̂`
(`IsMaslovGrading.hatHomologyGrading`): a class has degree `q` when it is the class of a cycle of
degree `q`. This file computes the degrees of the maps in the three long exact sequences of
`TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`, in our conventions, in which `U ^ k x`
has degree `gr(x) - 2 k` and `U` lowers degrees by two:

* `HF⁻ --U--> HF⁻ → HF̂ → HF⁻`: setting `U = 0` has degree `0`
  (`IsMaslovGrading.minusToHat_mem_hatHomologyGrading_piece`), and the Bockstein map raises the
  degree by one (`IsMaslovGrading.isHomogeneous_hatToMinus`): if `∂⁻ b = U a` with `b` of degree
  `q`, then `U a` has degree `q - 1`, so `a` has degree `q + 1`. So the part of the sequence
  through `HF̂_q` takes the shape `HF⁻_{q+2} → HF⁻_q → HF̂_q → HF⁻_{q+1} → HF⁻_{q-1}`.
* `HF̂ → HF⁺ --U--> HF⁺ → HF̂`: the inclusion `x ↦ U⁻¹ x` of `CF̂` raises degrees by two
  (`IsMaslovGrading.isHomogeneous_hatToPlusHomology`), and the connecting map lowers degrees by
  one (`IsMaslovGrading.isHomogeneous_plusToHat`).
* `HF⁻ → HF^∞ → HF⁺ → HF⁻`: the first two maps have degree `0`
  (`IsMaslovGrading.isHomogeneous_minusToInfinity`,
  `IsMaslovGrading.isHomogeneous_infinityToPlus`), and the connecting map lowers degrees by one
  (`IsMaslovGrading.isHomogeneous_plusToMinus`).

The degrees of the connecting maps come from the general computation of the degree of a
connecting map, `TauCeti.InternalGrading.exists_homogeneous_connecting_lift`, applied to the
chain-level degrees of `TauCeti.LowDimTopology.Heegaard.Grading`.

As an application, the bottom of the tower comes from `HF̂`. Exactness at the source of `U` on
`HF⁺` holds degree by degree: a class of `HF⁺` of degree `q` killed by `U` is the image of a class
of `HF̂` of degree `q - 2`
(`IsMaslovGrading.exists_mem_hatHomologyGrading_piece_hatToPlusHomology_eq`). A class of the image
of `HF^∞` in `HF⁺` of the least degree `IsMaslovGrading.towerBottom` is killed by `U`, since `U`
maps it into this image in degree two lower. So whenever the image is nonzero, some class of `HF̂`
of degree `towerBottom - 2` maps to a nonzero class at the bottom of the tower
(`IsMaslovGrading.exists_mem_hatHomologyGrading_piece_towerBottom_sub_two`). In the conventions of
Ozsváth and Szabó, which lower the degrees of `HF⁺` by two (see
`TauCeti.LowDimTopology.Heegaard.Flavor.Tower`), the bottom of the tower and this class of `HF̂`
have the same degree.

As throughout `TauCeti.LowDimTopology.Heegaard.MinusDifferential`, these are homologies of counts
of domains, and `∂⁻ ∘ ∂⁻ = 0` is a hypothesis.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.hatHomologyGrading`: the grading of `HF̂`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.minusToHat_mem_hatHomologyGrading_piece`: the map
  `HF⁻ → HF̂` has degree `0`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_hatToMinus`: the Bockstein map
  `HF̂ → HF⁻` has degree `1`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_hatToPlusHomology`: the map
  `HF̂ → HF⁺` has degree `2`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusToHat`: the connecting map
  `HF⁺ → HF̂` has degree `-1`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_plusToMinus`: the connecting map
  `HF⁺ → HF⁻` has degree `-1`.
* `IsMaslovGrading.exists_mem_hatHomologyGrading_piece_hatToPlusHomology_eq`: a class of `HF⁺`
  killed by `U` comes from `HF̂`, in degree two less.
* `IsMaslovGrading.exists_mem_hatHomologyGrading_piece_towerBottom_sub_two`: the bottom of the
  tower in `HF⁺` is the image of a class of `HF̂` of degree two less.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the long exact sequences relating
  `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4 (the correction term as the least
  grading of the image of `HF^∞` in `HF⁺`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ}

namespace IsMaslovGrading

section HatGrading

variable (hd) in
/-- The **grading of `HF̂`** by a Maslov grading `gr`: its piece of degree `q` consists of the
classes of cycles of `CF̂` supported on the generators of degree `q`. -/
noncomputable def hatHomologyGrading (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    InternalGrading (ZMod 2) (H.hatHomology χ hd) ℚ :=
  (H.hatGrading (ZMod 2) gr).homology h.isHomogeneous_hatDifferential hd

/-- A class of `HF̂` has degree `q` exactly when it is the class of a cycle of degree `q`. -/
theorem mem_hatHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr)
    {hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0} {q : ℚ} {y : H.hatHomology χ hd} :
    y ∈ (h.hatHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.hatDifferential χ),
        (c : H.Generator →₀ ZMod 2) ∈ (H.hatGrading (ZMod 2) gr).piece q ∧
          (H.hatDifferential χ).homologyπ hd c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

end HatGrading

variable {hfin : ∀ x y, (H.minusDomains χ x y).Finite}
  {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

/-! ### `HF⁻ --U--> HF⁻ → HF̂ → HF⁻` -/

/-- **Setting `U = 0` preserves degrees**: the map `HF⁻ → HF̂` sends classes of degree `q` to
classes of degree `q`. It is only semilinear, along the constant coefficient, so this is stated on
elements. -/
theorem minusToHat_mem_hatHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} (hy : y ∈ (h.minusHomologyGrading hd).piece q) :
    H.minusToHat hfin hd y ∈
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece q := by
  obtain ⟨⟨c, hc⟩, hcq, rfl⟩ := h.mem_minusHomologyGrading_piece_iff.mp hy
  rw [minusToHat_homologyπ]
  exact h.mem_hatHomologyGrading_piece_iff.mpr ⟨_, by
    simpa only [reduceU_apply] using mapRange_constantCoeff_mem_hatGrading_piece hcq, rfl⟩

/-- **The Bockstein map `HF̂ → HF⁻` raises degrees by one**: if `∂⁻ b = U a` with `b` of degree
`q`, then `a` has degree `q + 1`. -/
theorem isHomogeneous_hatToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.hatToMinus hfin hd)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
      (h.minusHomologyGrading hd).piece 1 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := h.mem_hatHomologyGrading_piece_iff.mp hy
  obtain ⟨b, -, a, ha, rfl, hba, hda⟩ :=
    (H.minusGrading (ZMod 2) gr).exists_homogeneous_connecting_lift (H.minusGrading (ZMod 2) gr)
      (H.hatGrading (ZMod 2) gr)
      (f := LinearMap.lsmul (ZMod 2)[X] _ X) (π := H.reduceU) (a := -2) (b := 0) (c := -1)
      (k := 1) (LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [minusGrading_piece] at hx ⊢
        simpa only [LinearMap.lsmul_apply, sub_eq_add_neg] using X_smul_mem_minusGradedPiece hx)
      (fun _ _ hx => by
        rw [minusGrading_piece] at hx
        simpa only [reduceU_apply, add_zero] using mapRange_constantCoeff_mem_hatGrading_piece hx)
      (by rw [minusGrading_piece]; exact h.isHomogeneous_minusDifferential) (by norm_num)
      hd (LinearMap.lsmul_comp_comm _ X) isRegular_X.left.isSMulRegular.finsupp reduceU_surjective
      exact_X_smul_reduceU (reduceU_comp_minusDifferential hfin) hzq (LinearMap.mem_ker.mp hz)
  rw [hatToMinus_homologyπ hfin hd hba hz hda]
  exact h.mem_minusHomologyGrading_piece_iff.mpr ⟨⟨a, hda⟩, by rwa [minusGrading_piece] at ha, rfl⟩

/-! ### `HF̂ → HF⁺ --U--> HF⁺ → HF̂` -/

/-- **The map `HF̂ → HF⁺` raises degrees by two**: it sends the class of `x` to the class of
`U⁻¹ x`, of degree `gr(x) + 2`. -/
theorem isHomogeneous_hatToPlusHomology (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.hatToPlusHomology hfin hd)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
      (h.plusHomologyGrading hd).piece 2 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨c, hc⟩, hcq, rfl⟩ := h.mem_hatHomologyGrading_piece_iff.mp hy
  rw [hatToPlusHomology_homologyπ]
  exact h.mem_plusHomologyGrading_piece_iff.mpr ⟨_, isHomogeneous_hatToPlus.map_mem hcq, rfl⟩

/-- **The connecting map `HF⁺ → HF̂` lowers degrees by one**: if `∂⁺ b` is the class of `U⁻¹ a`
and `U b` has degree `q`, then `b` has degree `q + 2`, so `U⁻¹ a` has degree `q + 1` and `a` has
degree `q - 1`. -/
theorem isHomogeneous_plusToHat (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusToHat hfin hd) (h.plusHomologyGrading hd).piece
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece (-1) := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
  obtain ⟨b, -, a, ha, rfl, hba, hda⟩ :=
    (H.hatGrading (ZMod 2) gr).exists_homogeneous_connecting_lift (H.plusGrading (ZMod 2) gr)
      (H.plusGrading (ZMod 2) gr)
      (π := H.plusXSMul) (a := 2) (b := -2) (c := -1) (k := -1) isHomogeneous_hatToPlus
      (fun _ _ hx => by
        simpa only [plusXSMul_apply, sub_eq_add_neg] using X_smul_mem_plusGrading_piece hx)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx => h.isHomogeneous_plusDifferential.map_mem hx)
      (by norm_num)
      (restrictScalars_comp_self_eq_zero_of_apply_mk infinityDifferential_mapRange_toLaurent
        plusDifferential_mk hd)
      (hatToPlus_comp_hatDifferential hfin) hatToPlus_injective plusXSMul_surjective
      exact_hatToPlus_plusXSMul (plusXSMul_comp _) hzq (LinearMap.mem_ker.mp hz)
  rw [plusToHat_homologyπ hfin hd hba hz hda]
  exact h.mem_hatHomologyGrading_piece_iff.mpr ⟨⟨a, hda⟩, ha, rfl⟩

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

/-- **The connecting map `HF⁺ → HF⁻` lowers degrees by one**: if the class of `b` in `CF⁺` has
degree `q` and `∂^∞ b = a` has polynomial coefficients, then `a` has degree `q - 1`. -/
theorem isHomogeneous_plusToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusToMinus hd) (h.plusHomologyGrading hd).piece
      (h.minusHomologyGrading hd).piece (-1) := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
  obtain ⟨b, -, a, ha, hbz, hba, hda⟩ :=
    (H.minusGrading (ZMod 2) gr).exists_homogeneous_connecting_lift (H.infinityGrading (ZMod 2) gr)
      (H.plusGrading (ZMod 2) gr) (π := (H.minusLattice (ZMod 2)).mkQ) (a := 0) (b := 0) (c := -1)
      (k := -1)
      (by rw [minusGrading_piece, infinityGrading_piece]; exact isHomogeneous_mapRange_toLaurent)
      (fun _ _ hx => by
        rw [infinityGrading_piece] at hx
        simpa only [Submodule.mkQ_apply, add_zero] using mk_mem_plusGrading_piece hx)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [infinityGrading_piece] at hx ⊢
        exact h.isHomogeneous_infinityDifferential.map_mem hx)
      (by norm_num) (restrictScalars_infinityDifferential_comp_self_eq_zero hd)
      (H.mapRange_linearMap_comp_minusDifferential χ) mapRange_algebraLinearMap_injective
      (Submodule.mkQ_surjective _) exact_mapRange_algebraLinearMap_mkQ
      (H.mkQ_comp_infinityDifferential χ) hzq (LinearMap.mem_ker.mp hz)
  rw [Submodule.mkQ_apply] at hbz
  subst hbz
  rw [plusToMinus_homologyπ hd (by
    simpa only [LinearMap.coe_restrictScalars, Finsupp.mapRange.linearMap_apply,
      coe_algebraLinearMap_eq_toLaurent] using hba) hz hda]
  exact h.mem_minusHomologyGrading_piece_iff.mpr ⟨⟨a, hda⟩, by rwa [minusGrading_piece] at ha, rfl⟩

/-! ### The bottom of the tower comes from `HF̂` -/

/-- **Exactness at the source of `U` on `HF⁺`, degree by degree.** A class of `HF⁺` of degree `q`
killed by `U` is the image of a class of `HF̂` of degree `q - 2`. -/
theorem exists_mem_hatHomologyGrading_piece_hatToPlusHomology_eq (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hXy : (X : (ZMod 2)[X]) • y = 0) :
    ∃ x ∈ (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece (q - 2),
      H.hatToPlusHomology hfin hd x = y := by
  have hy' : y ∈ (h.plusHomologyGrading hd).piece (q - 2 + 2) := by rwa [sub_add_cancel]
  have hmem : y ∈ ((h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
      (q - 2)).map (H.hatToPlusHomology hfin hd) := by
    rw [h.isHomogeneous_hatToPlusHomology.map_piece_eq_inf_range]
    exact ⟨hy', (exact_hatToPlusHomology_X_smul hfin hd y).mp hXy⟩
  exact Submodule.mem_map.mp hmem

/-- **The bottom of the tower is killed by `U`.** A class of `HF⁺` at the bottom of the image of
`HF^∞` is killed by `U`, since `U` maps it into the image in degree two lower. -/
theorem X_smul_eq_zero_of_mem_plusHomologyGrading_piece_towerBottom
    (h : H.IsMaslovGrading χ gr) {y : H.plusHomology χ hd}
    (hy : y ∈ (h.plusHomologyGrading hd).piece (h.towerBottom hd))
    (hyr : y ∈ LinearMap.range (H.infinityToPlus hd)) : (X : (ZMod 2)[X]) • y = 0 := by
  by_contra hXy
  have hle := h.towerBottom_le (q := h.towerBottom hd - 2) (h.mem_towerDegrees_iff.mpr
    ⟨_, h.X_smul_mem_plusHomologyGrading_piece hy, Submodule.smul_mem _ _ hyr, hXy⟩)
  linarith

/-- **The bottom of the tower comes from `HF̂`.** When the image of `HF^∞` in `HF⁺` is nonzero,
some class of `HF̂` of degree `towerBottom - 2` maps to a nonzero class of this image, at the bottom
of the tower. In the conventions of Ozsváth and Szabó, which lower the degrees of `HF⁺` by two,
the degree of this class of `HF̂` is the least degree of the tower. -/
theorem exists_mem_hatHomologyGrading_piece_towerBottom_sub_two (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) :
    ∃ x ∈ (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
        (h.towerBottom hd - 2),
      H.hatToPlusHomology hfin hd x ∈ LinearMap.range (H.infinityToPlus hd) ∧
        H.hatToPlusHomology hfin hd x ≠ 0 := by
  obtain ⟨y, hy, hyr, hy0⟩ := h.mem_towerDegrees_iff.mp (h.isLeast_towerBottom hne).1
  obtain ⟨x, hx, rfl⟩ :=
    h.exists_mem_hatHomologyGrading_piece_hatToPlusHomology_eq (hfin := hfin) hy
      (h.X_smul_eq_zero_of_mem_plusHomologyGrading_piece_towerBottom hy hyr)
  exact ⟨x, hx, hyr, hy0⟩

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
