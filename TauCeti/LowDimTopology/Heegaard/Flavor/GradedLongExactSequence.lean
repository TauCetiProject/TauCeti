/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Connecting
public import TauCeti.Algebra.Module.GradedModule.EulerCharacteristic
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
  (`IsMaslovGrading.isHomogeneous_plusToMinus`). Since `HF⁻` vanishes above the grading of every
  generator, a class of `HF⁺` of high enough degree therefore comes from `HF^∞`
  (`IsMaslovGrading.mem_range_infinityToPlus_of_forall_lt`).

The degrees of the connecting maps come from the general computation of the degree of a
connecting map, `TauCeti.InternalGrading.exists_homogeneous_connecting_lift`, applied to the
chain-level degrees of `TauCeti.LowDimTopology.Heegaard.Grading`. These computations only use that
the differentials have degree `-1` and are intertwined by the maps of the short exact sequences, so
they are made once for any coefficient ring and any such differentials, on the coefficient-free
maps of `TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`
(`TauCeti.HeegaardRegionSystem.isHomogeneous_homologyHatToMinus` and its companions). The mod-two
statements here and the integral ones of `TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Grading`
are instances.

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

* `TauCeti.HeegaardRegionSystem.homologyMap_reduceU_mem_homology_piece`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_homologyHatToMinus`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_homologyHatToPlus`,
  `TauCeti.HeegaardRegionSystem.isHomogeneous_homologyPlusToHat` and
  `TauCeti.HeegaardRegionSystem.isHomogeneous_homologyPlusToMinus`: the degrees `0`, `1`, `2`,
  `-1` and `-1` of the maps of the long exact sequences, for any coefficients and any
  differentials of degree `-1`.
* `TauCeti.HeegaardRegionSystem.exists_mem_homology_piece_homologyHatToPlus_eq`: exactness at the
  source of `U` on `H(dp)`, degree by degree, for any coefficients and any such differentials.
* `finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero`, in the namespace
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading` (the fully qualified name exceeds the line limit):
  when the hat differential vanishes, `HF̂_q` has dimension the number of generators of degree `q`.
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
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_range_infinityToPlus_of_forall_lt`: a class
  of `HF⁺` of degree `q` comes from `HF^∞` when `q - 1` exceeds the grading of every generator.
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

/-! ### Any coefficients and any matrix

The degrees of the maps of the long exact sequences only use that the differentials have degree
`-1` and are intertwined by the maps of the short exact sequences. So they are computed here for
any coefficient ring `R` and any linear maps `dm`, `di`, `dp` and `dh` of `CF⁻`, `CF^∞`, `CF⁺` and
`CF̂` as in `TauCeti.LowDimTopology.Heegaard.Flavor.LongExactSequence`, whose homologies are graded
by `TauCeti.InternalGrading.homology`. The mod-two statements below and the integral ones of
`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Grading` are instances. -/

section Generic

variable {R : Type*} [CommRing R] {gr : H.Generator → ℚ}
  {dm : (H.Generator →₀ R[X]) →ₗ[R[X]] H.Generator →₀ R[X]}
  {di : (H.Generator →₀ R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] H.Generator →₀ R[T;T⁻¹]}
  {dp : ((H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R) →ₗ[R[X]]
    (H.Generator →₀ R[T;T⁻¹]) ⧸ H.minusLattice R}
  {dh : (H.Generator →₀ R) →ₗ[R] H.Generator →₀ R}
  (hdi : ∀ c, di (Finsupp.mapRange toLaurent (map_zero _) c) =
    Finsupp.mapRange toLaurent (map_zero _) (dm c))
  (hdp : ∀ c, dp (Submodule.Quotient.mk c) = Submodule.Quotient.mk (di c))
  (hdh : ∀ c, Finsupp.mapRange constantCoeff (map_zero _) (dm c) =
    dh (Finsupp.mapRange constantCoeff (map_zero _) c))
  (h : dm ∘ₗ dm = 0)
  (hm : LinearMap.IsHomogeneous dm (H.minusGrading R gr).piece (H.minusGrading R gr).piece (-1))
  (hp : LinearMap.IsHomogeneous dp (H.plusGrading R gr).piece (H.plusGrading R gr).piece (-1))
  (hh : LinearMap.IsHomogeneous dh (H.hatGrading R gr).piece (H.hatGrading R gr).piece (-1))

/-- **Setting `U = 0` preserves degrees**: the map `H(dm) → H(dh)` sends classes of degree `q` to
classes of degree `q`. It is only semilinear, along the constant coefficient, so this is stated on
elements. -/
theorem homologyMap_reduceU_mem_homology_piece {q : ℚ} {y : dm.homology h}
    (hy : y ∈ ((H.minusGrading R gr).homology hm h).piece q) :
    LinearMap.homologyMap H.reduceU h (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)
        (reduceU_comp hdh) y ∈
      ((H.hatGrading R gr).homology hh
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)).piece q := by
  have hmem := InternalGrading.homologyMap_mem_homology_piece _ _ hm hh h
    (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h) (reduceU_comp hdh)
    (a := 0) reduceU_mem_hatGrading_piece hy
  rwa [add_zero] at hmem

/-- **The Bockstein map `H(dh) → H(dm)` raises degrees by one**: if `dm b = U a` with `b` of degree
`q`, then `a` has degree `q + 1`. -/
theorem isHomogeneous_homologyHatToMinus :
    LinearMap.IsHomogeneous (H.homologyHatToMinus hdh h)
      ((H.hatGrading R gr).homology hh
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)).piece
      ((H.minusGrading R gr).homology hm h).piece 1 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := (InternalGrading.mem_homology_piece_iff _ _ _).mp hy
  obtain ⟨b, -, a, ha, rfl, hba, hda⟩ :=
    (H.minusGrading R gr).exists_homogeneous_connecting_lift (H.minusGrading R gr)
      (H.hatGrading R gr) (f := LinearMap.lsmul R[X] _ X) (π := H.reduceU) (a := -2) (b := 0)
      (c := -1) (k := 1) (LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [minusGrading_piece] at hx ⊢
        simpa only [LinearMap.lsmul_apply, sub_eq_add_neg] using X_smul_mem_minusGradedPiece hx)
      reduceU_mem_hatGrading_piece
      hm (by norm_num) h (LinearMap.lsmul_comp_comm _ X) isRegular_X.left.isSMulRegular.finsupp
      reduceU_surjective exact_X_smul_reduceU (reduceU_comp hdh) hzq (LinearMap.mem_ker.mp hz)
  rw [homologyHatToMinus_homologyπ hdh h hba hz hda]
  exact InternalGrading.homologyπ_mem_homology_piece _ _ _ ha

/-- **The map `H(dh) → H(dp)` raises degrees by two**: it sends the class of `x` to the class of
`U⁻¹ x`, of degree `gr(x) + 2`. -/
theorem isHomogeneous_homologyHatToPlus :
    LinearMap.IsHomogeneous (H.homologyHatToPlus hdi hdp hdh h)
      ((H.hatGrading R gr).homology hh
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)).piece
      ((H.plusGrading R gr).homology hp (comp_self_eq_zero_of_apply_mk hdi hdp h)).piece 2 := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨c, hcq, rfl⟩ := (InternalGrading.mem_homology_piece_iff _ _ _).mp hy
  rw [LinearMap.homologyπ_apply, homologyHatToPlus_mk, ← LinearMap.homologyπ_apply]
  exact InternalGrading.homologyπ_mem_homology_piece _ _ _ (isHomogeneous_hatToPlus.map_mem hcq)

/-- **The connecting map `H(dp) → H(dh)` lowers degrees by one**: if `dp b` is the class of `U⁻¹ a`
and `U b` has degree `q`, then `b` has degree `q + 2`, so `U⁻¹ a` has degree `q + 1` and `a` has
degree `q - 1`. -/
theorem isHomogeneous_homologyPlusToHat :
    LinearMap.IsHomogeneous (H.homologyPlusToHat hdi hdp hdh h)
      ((H.plusGrading R gr).homology hp (comp_self_eq_zero_of_apply_mk hdi hdp h)).piece
      ((H.hatGrading R gr).homology hh
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)).piece (-1) := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := (InternalGrading.mem_homology_piece_iff _ _ _).mp hy
  obtain ⟨b, -, a, ha, rfl, hba, hda⟩ :=
    (H.hatGrading R gr).exists_homogeneous_connecting_lift (H.plusGrading R gr)
      (H.plusGrading R gr) (π := H.plusXSMul) (a := 2) (b := -2) (c := -1) (k := -1)
      isHomogeneous_hatToPlus
      (fun _ _ hx => by
        simpa only [plusXSMul_apply, sub_eq_add_neg] using X_smul_mem_plusGrading_piece hx)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx => hp.map_mem hx) (by norm_num)
      (restrictScalars_comp_self_eq_zero_of_apply_mk hdi hdp h) (hatToPlus_comp hdi hdp hdh)
      hatToPlus_injective plusXSMul_surjective exact_hatToPlus_plusXSMul (plusXSMul_comp _) hzq
      (LinearMap.mem_ker.mp hz)
  rw [homologyPlusToHat_homologyπ hdi hdp hdh h hba hz hda]
  exact InternalGrading.homologyπ_mem_homology_piece _ _ _ ha

/-- **The connecting map `H(dp) → H(dm)` lowers degrees by one**: if the class of `b` in `CF⁺` has
degree `q` and `di b = a` has polynomial coefficients, then `a` has degree `q - 1`. -/
theorem isHomogeneous_homologyPlusToMinus
    (hi : LinearMap.IsHomogeneous di (H.infinityGradedPiece R gr) (H.infinityGradedPiece R gr)
      (-1)) :
    LinearMap.IsHomogeneous (H.homologyPlusToMinus hdi hdp h)
      ((H.plusGrading R gr).homology hp (comp_self_eq_zero_of_apply_mk hdi hdp h)).piece
      ((H.minusGrading R gr).homology hm h).piece (-1) := by
  refine LinearMap.isHomogeneous_def.2 fun q y hy => ?_
  obtain ⟨⟨z, hz⟩, hzq, rfl⟩ := (InternalGrading.mem_homology_piece_iff _ _ _).mp hy
  obtain ⟨b, -, a, ha, hbz, hba, hda⟩ :=
    (H.minusGrading R gr).exists_homogeneous_connecting_lift (H.infinityGrading R gr)
      (H.plusGrading R gr) (π := (H.minusLattice R).mkQ) (a := 0) (b := 0) (c := -1) (k := -1)
      isHomogeneous_mapRange_toLaurent_minusGrading
      (fun _ _ hx => isHomogeneous_mkQ_plusGrading.map_mem hx)
      (LinearMap.isHomogeneous_def.2 fun _ _ hx => by
        rw [infinityGrading_piece] at hx ⊢
        exact hi.map_mem hx)
      (by norm_num) (restrictScalars_comp_self_eq_zero_of_apply_mapRange_toLaurent hdi h)
      (mapRange_linearMap_comp hdi) mapRange_algebraLinearMap_injective
      (Submodule.mkQ_surjective _) exact_mapRange_algebraLinearMap_mkQ (mkQ_comp hdp) hzq
      (LinearMap.mem_ker.mp hz)
  rw [Submodule.mkQ_apply] at hbz
  subst hbz
  rw [homologyPlusToMinus_homologyπ hdi hdp h (by
    simpa only [LinearMap.coe_restrictScalars, Finsupp.mapRange.linearMap_apply,
      coe_algebraLinearMap_eq_toLaurent] using hba) hz hda]
  exact InternalGrading.homologyπ_mem_homology_piece _ _ _ ha

/-- **Exactness at the source of `U` on `H(dp)`, degree by degree.** A class of `H(dp)` of degree
`q` killed by `U` is the image of a class of `H(dh)` of degree `q - 2`. -/
theorem exists_mem_homology_piece_homologyHatToPlus_eq {q : ℚ}
    {y : dp.homology (comp_self_eq_zero_of_apply_mk hdi hdp h)}
    (hy : y ∈ ((H.plusGrading R gr).homology hp (comp_self_eq_zero_of_apply_mk hdi hdp h)).piece q)
    (hXy : (X : R[X]) • y = 0) :
    ∃ x ∈ ((H.hatGrading R gr).homology hh
        (comp_self_eq_zero_of_mapRange_constantCoeff_apply hdh h)).piece (q - 2),
      H.homologyHatToPlus hdi hdp hdh h x = y := by
  have hy' : y ∈ ((H.plusGrading R gr).homology hp
      (comp_self_eq_zero_of_apply_mk hdi hdp h)).piece (q - 2 + 2) := by
    rwa [sub_add_cancel]
  refine Submodule.mem_map.mp ?_
  rw [(isHomogeneous_homologyHatToPlus hdi hdp hdh h hp hh).map_piece_eq_inf_range]
  exact ⟨hy', (exact_homologyHatToPlus_X_smul hdi hdp hdh h y).mp hXy⟩

end Generic

variable [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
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

/-- The grading of `HF̂` is the grading of the homology of `CF̂` with its free grading by `gr`. -/
theorem hatHomologyGrading_def (h : H.IsMaslovGrading χ gr)
    (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0) :
    h.hatHomologyGrading hd =
      (H.hatGrading (ZMod 2) gr).homology h.isHomogeneous_hatDifferential hd :=
  (rfl)

/-- A class of `HF̂` has degree `q` exactly when it is the class of a cycle of degree `q`. -/
theorem mem_hatHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr)
    {hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0} {q : ℚ} {y : H.hatHomology χ hd} :
    y ∈ (h.hatHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.hatDifferential χ),
        (c : H.Generator →₀ ZMod 2) ∈ (H.hatGrading (ZMod 2) gr).piece q ∧
          (H.hatDifferential χ).homologyπ hd c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **`HF̂` of a diagram whose hat differential vanishes**: its degree-`q` piece has dimension the
number of generators of degree `q`. -/
theorem finrank_hatHomologyGrading_piece_of_hatDifferential_eq_zero (h : H.IsMaslovGrading χ gr)
    (h₀ : H.hatDifferential χ = 0) (hd : H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0)
    (q : ℚ) :
    Module.finrank (ZMod 2) ((h.hatHomologyGrading hd).piece q) = Nat.card {x // gr x = q} := by
  have hq := (H.hatGrading (ZMod 2) gr).finrank_piece_eq_finrank_homology_piece_add
    h.isHomogeneous_hatDifferential hd q
  rw [LinearMap.range_eq_bot.2 h₀, inf_bot_eq, inf_bot_eq, finrank_bot, add_zero, add_zero,
    InternalGrading.finrank_finsupp_piece] at hq
  rw [hatHomologyGrading_def, ← hq]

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
  rw [h.minusHomologyGrading_eq_homology] at hy
  rw [← homologyMap_reduceU_eq_minusToHat]
  exact homologyMap_reduceU_mem_homology_piece (mapRange_constantCoeff_minusDifferential hfin) hd _
    h.isHomogeneous_hatDifferential hy

/-- **The Bockstein map `HF̂ → HF⁻` raises degrees by one**: if `∂⁻ b = U a` with `b` of degree
`q`, then `a` has degree `q + 1`. -/
theorem isHomogeneous_hatToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.hatToMinus hfin hd)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
      (h.minusHomologyGrading hd).piece 1 := by
  rw [h.minusHomologyGrading_eq_homology, ← homologyHatToMinus_eq_hatToMinus]
  exact isHomogeneous_homologyHatToMinus (mapRange_constantCoeff_minusDifferential hfin) hd _
    h.isHomogeneous_hatDifferential

/-! ### `HF̂ → HF⁺ --U--> HF⁺ → HF̂` -/

/-- **The map `HF̂ → HF⁺` raises degrees by two**: it sends the class of `x` to the class of
`U⁻¹ x`, of degree `gr(x) + 2`. -/
theorem isHomogeneous_hatToPlusHomology (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.hatToPlusHomology hfin hd)
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece
      (h.plusHomologyGrading hd).piece 2 := by
  rw [h.plusHomologyGrading_eq_homology, ← homologyHatToPlus_eq_hatToPlusHomology]
  exact isHomogeneous_homologyHatToPlus infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin) hd h.isHomogeneous_plusDifferential
    h.isHomogeneous_hatDifferential

/-- **The connecting map `HF⁺ → HF̂` lowers degrees by one**: if `∂⁺ b` is the class of `U⁻¹ a`
and `U b` has degree `q`, then `b` has degree `q + 2`, so `U⁻¹ a` has degree `q + 1` and `a` has
degree `q - 1`. -/
theorem isHomogeneous_plusToHat (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusToHat hfin hd) (h.plusHomologyGrading hd).piece
      (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece (-1) := by
  rw [h.plusHomologyGrading_eq_homology, ← homologyPlusToHat_eq_plusToHat]
  exact isHomogeneous_homologyPlusToHat infinityDifferential_mapRange_toLaurent plusDifferential_mk
    (mapRange_constantCoeff_minusDifferential hfin) hd h.isHomogeneous_plusDifferential
    h.isHomogeneous_hatDifferential

/-! ### `HF⁻ → HF^∞ → HF⁺ → HF⁻` -/

/-- **The connecting map `HF⁺ → HF⁻` lowers degrees by one**: if the class of `b` in `CF⁺` has
degree `q` and `∂^∞ b = a` has polynomial coefficients, then `a` has degree `q - 1`. -/
theorem isHomogeneous_plusToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.plusToMinus hd) (h.plusHomologyGrading hd).piece
      (h.minusHomologyGrading hd).piece (-1) := by
  rw [h.plusHomologyGrading_eq_homology, h.minusHomologyGrading_eq_homology,
    ← homologyPlusToMinus_eq_plusToMinus]
  exact isHomogeneous_homologyPlusToMinus infinityDifferential_mapRange_toLaurent
    plusDifferential_mk hd _ h.isHomogeneous_plusDifferential h.isHomogeneous_infinityDifferential

/-- **In high degrees, `HF⁺` is all tower.** A class of `HF⁺` of degree `q` comes from `HF^∞` when
`q - 1` exceeds the grading of every generator: its image under the connecting map `HF⁺ → HF⁻` has
degree `q - 1`, above every degree of a nonzero class of `HF⁻`, so it vanishes. -/
theorem mem_range_infinityToPlus_of_forall_lt (h : H.IsMaslovGrading χ gr) {q : ℚ}
    (hq : ∀ x, gr x < q - 1) {y : H.plusHomology χ hd}
    (hy : y ∈ (h.plusHomologyGrading hd).piece q) :
    y ∈ LinearMap.range (H.infinityToPlus hd) := by
  refine (exact_infinityToPlus_plusToMinus hd y).mp ?_
  by_contra hδ
  obtain ⟨x, k, hxk⟩ := h.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece
    (h.isHomogeneous_plusToMinus.map_mem hy) hδ
  have := hq x
  have : (0 : ℚ) ≤ k := k.cast_nonneg
  linarith

/-! ### The bottom of the tower comes from `HF̂` -/

/-- **Exactness at the source of `U` on `HF⁺`, degree by degree.** A class of `HF⁺` of degree `q`
killed by `U` is the image of a class of `HF̂` of degree `q - 2`. -/
theorem exists_mem_hatHomologyGrading_piece_hatToPlusHomology_eq (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hXy : (X : (ZMod 2)[X]) • y = 0) :
    ∃ x ∈ (h.hatHomologyGrading (hatDifferential_comp_self_eq_zero hfin hd)).piece (q - 2),
      H.hatToPlusHomology hfin hd x = y := by
  rw [h.plusHomologyGrading_eq_homology] at hy
  rw [← homologyHatToPlus_eq_hatToPlusHomology]
  exact exists_mem_homology_piece_homologyHatToPlus_eq infinityDifferential_mapRange_toLaurent
    plusDifferential_mk (mapRange_constantCoeff_minusDifferential hfin) hd
    h.isHomogeneous_plusDifferential h.isHomogeneous_hatDifferential hy hXy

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
