/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Iterate
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Minus
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
import TauCeti.InformationTheory.Coding.Binary.Subword

/-!
# The graded hat homology of `#ᵏ (S¹ × S²)` is an exterior algebra

The `k`-fold connected sum of the genus-one diagram of `S³` with the genus-one diagram of
`S¹ × S²` (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere` applied to the lens space
diagram `lensSpace 1 1 0`) is a diagram of `#ᵏ (S¹ × S²)`. Its generators are the choices of one of
the two new intersection points `p = 0` or `q = 1` on each of the `k` new `α`-curves, so they are
indexed by the subsets `s` of `Fin k`, the curves on which `q` is chosen
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator`,
`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator_bijective`). For every
Maslov grading the generator of `s` lies `#s` degrees below the top generator of `∅`
(`IsMaslovGrading.apply_iterateSumCircleTimesSphereLensSpaceGenerator`).

* **The exterior algebra.** The hat differential of the diagram vanishes
  (`TauCeti.HeegaardRegionSystem.hatDifferential_iterateSumCircleTimesSphere_lensSpace`), so
  `HF̂(#ᵏ (S¹ × S²))` is the chain module on the generators, and sending the class of the generator
  of `s = {i₁ < ⋯ < iₙ}` to `e_{i₁} ∧ ⋯ ∧ e_{iₙ}` identifies it with the exterior algebra
  `Λ^* 𝔽₂ᵏ` (`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`,
  `TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_mk`).
* **Its grading.** Under this identification, for every Maslov grading `gr`, the classes of degree
  `gr(∅) - i` are exactly the elements of `Λ^i 𝔽₂ᵏ`
  (`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`),
  so that piece of `HF̂` has dimension `k.choose i`
  (`IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace`).
  For gradings normalized so that the generator of `S³` has degree `0` and the one-handle maps
  have degree `1 / 2`, the top generator has degree `k / 2`
  (`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq` at `ε = 0`), so
  `Λ^i 𝔽₂ᵏ` sits in degree `k / 2 - i`. That this normalization is the absolute grading of Ozsváth
  and Szabó, and the identification of `𝔽₂ᵏ` with `H¹(#ᵏ (S¹ × S²); 𝔽₂)`, are not formalized here.
* **The bottom of the tower.** The minus differential vanishes as well, so the image of `HF^∞` in
  `HF⁺` is all of `HF⁺`, and its least degree is that of the class `U⁻¹ x` of the bottom generator
  `x`, that of `Finset.univ`: `gr(∅) - k + 2`
  (`IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace`).
  Under the one-handle normalization of
  `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`, and in the
  conventions of Ozsváth and Szabó, which lower the degrees of `HF⁺` here by two (see
  `TauCeti.LowDimTopology.Heegaard.Flavor.Tower`), this least degree is `-k / 2`.

The identification is one of graded vector spaces. The exterior algebra structure of
`HF̂(#ᵏ (S¹ × S²))` as a module over `Λ^* (H₁(#ᵏ (S¹ × S²)) / Tors)`, through the action of
`H₁`, is not constructed here. As elsewhere in `TauCeti.LowDimTopology.Heegaard`, the differentials
count domains rather than holomorphic disks.

## Main definitions

* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator`: the generator of
  the diagram of `#ᵏ (S¹ × S²)` choosing `q` on the curves of a subset of `Fin k`.
* `TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`: the
  identification `HF̂(#ᵏ (S¹ × S²)) ≃ Λ^* 𝔽₂ᵏ`, read off on chains by
  `TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply`.

## Main results

* `IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`:
  the identification carries the classes of degree `gr(∅) - i` onto `Λ^i 𝔽₂ᵏ`.
* `IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace`:
  the piece of degree `gr(∅) - i` of `HF̂(#ᵏ (S¹ × S²))` has dimension `k.choose i`.
* `IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace`:
  the bottom of the tower of `#ᵏ (S¹ × S²)` is `gr(∅) - k + 2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds: properties and applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202) (the Floer homology of `S¹ × S²` and of
  connected sums).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §3 and §4 (the absolute grading of
  `HF⁺(#ᵏ (S¹ × S²))` and the tower in `HF⁺`).
-/

public section

open Module

namespace TauCeti

namespace HeegaardRegionSystem

/-! ### The generators of `#ᵏ (S¹ × S²)` -/

section Generator

/-- The generator of the `k`-fold connected sum of the genus-one diagram of `S³` with `S¹ × S²`,
a diagram of `#ᵏ (S¹ × S²)`, choosing the new intersection point `q = 1` on the new `α`-curves
indexed by `s` and `p = 0` on the others. -/
noncomputable def iterateSumCircleTimesSphereLensSpaceGenerator (k : ℕ) (s : Finset (Fin k)) :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator :=
  (lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0 (lensSpaceGenerator 1 1 0 0) k
    fun i => if i ∈ s then 1 else 0

/-- The generator of `s` is the generator `(x₀, ε)` of the connected sum, for the generator `x₀`
of `S³` and the indicator function `ε` of `s`. -/
theorem iterateSumCircleTimesSphereLensSpaceGenerator_def (k : ℕ) (s : Finset (Fin k)) :
    iterateSumCircleTimesSphereLensSpaceGenerator k s =
      (lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0 (lensSpaceGenerator 1 1 0 0) k
        fun i => if i ∈ s then 1 else 0 :=
  (rfl)

/-- The generators of `#ᵏ (S¹ × S²)`, indexed by the subsets of `Fin k`: a subset is sent to its
indicator function (`TauCeti.binaryWordEquivFinset`), paired with the unique generator of `S³`. -/
noncomputable def iterateSumCircleTimesSphereLensSpaceGeneratorEquiv (k : ℕ) :
    Finset (Fin k) ≃ ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator :=
  binaryWordEquivFinset.symm.trans <|
    (Equiv.uniqueProd (Fin k → ZMod 2) (ZMod 1)).symm.trans <|
      ((Equiv.ofBijective _ lensSpaceGenerator_bijective).prodCongr (Equiv.refl _)).trans <|
        (lensSpace 1 1 0).iterateSumCircleTimesSphereGeneratorEquiv 0 k

/-- The equivalence sends `s` to the generator of `s`. -/
@[simp]
theorem iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply (k : ℕ) (s : Finset (Fin k)) :
    iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k s =
      iterateSumCircleTimesSphereLensSpaceGenerator k s := by
  refine ((lensSpace 1 1 0).iterateSumCircleTimesSphereGeneratorEquiv_apply 0 k
    (lensSpaceGenerator 1 1 0 default, binaryWordEquivFinset.symm s)).trans ?_
  rw [iterateSumCircleTimesSphereLensSpaceGenerator_def, Subsingleton.elim default 0]
  congr
  funext i
  exact binaryWordEquivFinset_symm_apply s i

/-- The inverse equivalence reads off the subset of a generator. -/
@[simp]
theorem iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_symm_apply (k : ℕ)
    (s : Finset (Fin k)) :
    (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
      (iterateSumCircleTimesSphereLensSpaceGenerator k s) = s := by
  rw [← iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply, Equiv.symm_apply_apply]

/-- **The generators of `#ᵏ (S¹ × S²)` are indexed by the subsets of `Fin k`.** -/
theorem iterateSumCircleTimesSphereLensSpaceGenerator_bijective (k : ℕ) :
    Function.Bijective (iterateSumCircleTimesSphereLensSpaceGenerator k) :=
  funext (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply k) ▸
    (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).bijective

/-- **The Maslov gradings of `#ᵏ (S¹ × S²)`.** For every Maslov grading, the generator of `s` lies
`#s` degrees below the top generator, that of `∅`. -/
theorem IsMaslovGrading.apply_iterateSumCircleTimesSphereLensSpaceGenerator {k : ℕ}
    {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr)
    (s : Finset (Fin k)) :
    gr (iterateSumCircleTimesSphereLensSpaceGenerator k s) =
      gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - s.card := by
  classical
  have hε := (isMaslovGrading_iterateSumCircleTimesSphere_lensSpace_iff k).mp h
    (lensSpaceGenerator 1 1 0 0) fun i => if i ∈ s then 1 else 0
  have h₀ : (fun i : Fin k => if i ∈ (∅ : Finset (Fin k)) then (1 : Fin 2) else 0) = 0 := by
    funext i
    simp
  rw [iterateSumCircleTimesSphereLensSpaceGenerator_def,
    iterateSumCircleTimesSphereLensSpaceGenerator_def, h₀, hε]
  congr 1
  simp [apply_ite]

end Generator

/-! ### The hat homology -/

section Hat

variable {k : ℕ}
  {hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) = 0}

variable (k hd) in
/-- **`HF̂(#ᵏ (S¹ × S²))` as the exterior algebra `Λ^* 𝔽₂ᵏ`**, as a vector space. The hat
differential of the diagram of `#ᵏ (S¹ × S²)` vanishes, so its hat homology is its chain module,
and the class of the generator choosing `q` on the curves of `s = {i₁ < ⋯ < iₙ}` corresponds to
`e_{i₁} ∧ ⋯ ∧ e_{iₙ}`. The degrees of `HF̂` correspond to the exterior degrees by
`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`. -/
noncomputable def hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
        (iterateSumCircleTimesSphereEuler 1 0 k) hd ≃ₗ[ZMod 2]
      ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2) :=
  (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
      (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) ≪≫ₗ
    Finsupp.domLCongr (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm ≪≫ₗ
    (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm

/-- The identification reads a class as the chain it is, since the hat differential vanishes,
and sends the generator of `s` to the exterior basis vector `e_s`. -/
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y =
      (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm
        (Finsupp.domLCongr (R := ZMod 2) (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
          ((((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
            (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
            (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) y)) :=
  (rfl)

/-- The coordinate of the image of a class at `s`, in the exterior basis, is the coefficient of
the generator of `s` in the chain that the class is. -/
theorem repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) (s : Finset (Fin k)) :
    (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr
        (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y) s =
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
        (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) y
        (iterateSumCircleTimesSphereLensSpaceGenerator k s) := by
  simp only [hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply]

/-- The class of the generator choosing `q` on the curves of `s = {i₁ < ⋯ < iₙ}` corresponds to
the vector `e_{i₁} ∧ ⋯ ∧ e_{iₙ}` of the exterior basis. -/
@[simp]
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_mk (s : Finset (Fin k)) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd
        (Submodule.Quotient.mk
          ⟨Finsupp.single (iterateSumCircleTimesSphereLensSpaceGenerator k s) 1, by simp⟩) =
      (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra s := by
  refine (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.injective (Finsupp.ext fun t => ?_)
  rw [repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv,
    LinearMap.homologyEquivOfEqZero_mk, Basis.repr_self]
  simp [Finsupp.single_apply, (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).1.eq_iff]

variable {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}

/-- **The grading of `HF̂(#ᵏ (S¹ × S²))` is the exterior degree.** For every Maslov grading `gr`,
a class of `HF̂(#ᵏ (S¹ × S²))` has degree `gr(∅) - i`, `i` degrees below the top generator, exactly
when its image in `Λ^* 𝔽₂ᵏ` lies in `Λ^i 𝔽₂ᵏ`. -/
theorem IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr) (i : ℕ)
    {y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd} :
    y ∈ (h.hatHomologyGrading hd).piece
        (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i) ↔
      hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y ∈
        ⋀[ZMod 2]^i (Fin k → ZMod 2) := by
  rw [(Pi.basisFun (ZMod 2) (Fin k)).mem_exteriorPower_iff_exteriorAlgebra_repr,
    hatHomologyGrading_def, ← InternalGrading.homologyEquivOfEqZero_mem_piece_iff _ _ _
      (hatDifferential_iterateSumCircleTimesSphere_lensSpace k),
    InternalGrading.mem_finsupp_piece_iff,
    (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).2.forall]
  refine forall_congr' fun s => ?_
  rw [repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv,
    h.apply_iterateSumCircleTimesSphereLensSpaceGenerator s, sub_right_inj, Nat.cast_inj]

/-- **The graded dimensions of `HF̂(#ᵏ (S¹ × S²))`.** For every Maslov grading `gr`, the classes of
degree `gr(∅) - i`, `i` degrees below the top generator, form a space of dimension `k.choose i`,
that of `Λ^i 𝔽₂ᵏ`. -/
theorem IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr) (i : ℕ) :
    finrank (ZMod 2) ((h.hatHomologyGrading hd).piece
      (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i)) = k.choose i := by
  have hmap : ((h.hatHomologyGrading hd).piece
      (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i)).map
        (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd : _ →ₗ[ZMod 2] _) =
      ⋀[ZMod 2]^i (Fin k → ZMod 2) := by
    ext x
    rw [Submodule.mem_map_equiv,
      h.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff,
      LinearEquiv.apply_symm_apply]
  rw [(LinearEquiv.ofSubmodules _ _ _ hmap).finrank_eq, exteriorPower.finrank_eq,
    Module.finrank_fin_fun]

end Hat

/-! ### The tower -/

/-- **The bottom of the tower of `#ᵏ (S¹ × S²)`.** For every Maslov grading `gr`, the least degree
of the image of `HF^∞` in `HF⁺` is `gr(∅) - k + 2`: the minus differential vanishes, and the
bottom generator, that of `Finset.univ`, lies `k` degrees below the top one. With the top generator
in degree `k / 2`, as under the one-handle normalization of
`iterateSumCircleTimesSphere_lensSpace_grading_eq`, this is `2 - k / 2`, which is `-k / 2` in the
conventions of Ozsváth and Szabó. -/
theorem IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace {k : ℕ}
    {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr)
    {hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).minusDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).minusDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k) = 0} :
    h.towerBottom hd = gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - k + 2 := by
  have hx₀ (x : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator) :
      gr (iterateSumCircleTimesSphereLensSpaceGenerator k Finset.univ) ≤ gr x := by
    obtain ⟨s, rfl⟩ := (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).2 x
    rw [h.apply_iterateSumCircleTimesSphereLensSpaceGenerator Finset.univ,
      h.apply_iterateSumCircleTimesSphereLensSpaceGenerator s, sub_le_sub_iff_left, Nat.cast_le]
    exact s.card_le_univ
  rw [h.towerBottom_eq_of_minusDifferential_eq_zero
      (minusDifferential_iterateSumCircleTimesSphere_lensSpace 1 1 0 0 k) hx₀,
    h.apply_iterateSumCircleTimesSphereLensSpaceGenerator Finset.univ, Finset.card_univ,
    Fintype.card_fin]

end HeegaardRegionSystem

end TauCeti
