/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Grading
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence

/-!
# The Maslov grading of the integral Heegaard Floer complexes

For signs `ε(x, y, D) ∈ ℤˣ` on domains, standing for an orientation system, the signed hat, minus,
infinity and plus differentials of a Heegaard diagram
(`TauCeti.HeegaardRegionSystem.signedHatDifferential` and
`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.Basic`) count the same domains as the differentials
over `𝔽₂`, now with signs. A grading `gr` of the generators grades the integral chain groups
`CF̂`, `CF⁻`, `CF^∞` and `CF⁺` (`TauCeti.HeegaardRegionSystem.hatGrading`,
`TauCeti.HeegaardRegionSystem.minusGrading`, `TauCeti.HeegaardRegionSystem.infinityGrading`,
`TauCeti.HeegaardRegionSystem.plusGrading` with coefficients in `ℤ`), with `U ^ k x` in degree
`gr(x) - 2 k`. This file shows that the signed differentials have degree `-1`, and grades the
integral homologies.

* **The differentials have degree `-1`.** For a Maslov grading modulo a subgroup `Λ` of `ℚ`
  (`TauCeti.HeegaardRegionSystem.IsMaslovGradingMod`), the four signed differentials have degree
  `-1` modulo `Λ` (`IsMaslovGradingMod.isHomogeneous_signedHatDifferential` and its three
  companions), and for a Maslov grading (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`) they have
  degree `-1` (`IsMaslovGrading.isHomogeneous_signedHatDifferential` and its three companions).
  A nonzero coefficient of `U ^ k` from `x` to `y` is a sum of signs of counted domains `D` with
  `n_z(D) = k`, so there is such a domain; it has Maslov index one, so
  `gr(x) - gr(y) = 1 - 2 k`. A sum of signs may vanish, but a vanishing coefficient imposes nothing,
  so the cancellations of an orientation system do not affect the degree. The degrees of the
  signed infinity and plus differentials follow from that of the signed minus differential, which
  they extend.
* **The integral homologies are graded.** When the signed minus differential squares to zero, the
  integral `HF⁻`, `HF^∞` and `HF⁺`
  (`TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`) are graded by `ℚ`
  (`IsMaslovGrading.signedMinusHomologyGrading`, `IsMaslovGrading.signedInfinityHomologyGrading`,
  `IsMaslovGrading.signedPlusHomologyGrading`),
  and so is the integral `HF̂` when its differential squares to zero
  (`IsMaslovGrading.signedHatHomologyGrading`): a class has degree `q` when it is the class of a
  cycle of degree `q`. On `HF⁻`, `HF^∞` and `HF⁺`, `U` lowers the degree by two
  (`IsMaslovGrading.X_smul_mem_signedMinusHomologyGrading_piece` and its two companions).
* **The degrees of the maps of the long exact sequences.** In the three integral long exact
  sequences of `TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence`, setting `U = 0`,
  `HF⁻ → HF^∞` and `HF^∞ → HF⁺` have degree `0`
  (`IsMaslovGrading.signedMinusToHat_mem_signedHatHomologyGrading_piece`,
  `IsMaslovGrading.isHomogeneous_signedMinusToInfinity`,
  `IsMaslovGrading.isHomogeneous_signedInfinityToPlus`), the Bockstein map `HF̂ → HF⁻` has degree
  `1` (`IsMaslovGrading.isHomogeneous_signedHatToMinus`), `HF̂ → HF⁺` has degree `2`
  (`IsMaslovGrading.isHomogeneous_signedHatToPlusHomology`), and the connecting maps `HF⁺ → HF̂`
  and `HF⁺ → HF⁻` have degree `-1` (`IsMaslovGrading.isHomogeneous_signedPlusToHat`,
  `IsMaslovGrading.isHomogeneous_signedPlusToMinus`). So, as over `𝔽₂`, the part of the sequence
  through `HF̂_q` reads `HF⁻_{q+2} → HF⁻_q → HF̂_q → HF⁻_{q+1} → HF⁻_{q-1}`. A class of `HF⁺` of
  degree `q` killed by `U` comes from a class of `HF̂` of degree `q - 2`
  (`IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq`).

The chain-level statements are instances of the degree computations of
`TauCeti.LowDimTopology.Heegaard.Grading` for any coefficients and any matrix, of which the
mod-two differentials are the other instances. Likewise the degrees of the maps of the long exact
sequences are instances of those of `TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence`
for any coefficients. As for the signed differentials themselves, the
signs `ε` are arbitrary, domains are counted in place of holomorphic disks, and `∂ ∘ ∂ = 0` is a
hypothesis where it is needed.

## Main definitions

* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedHatHomologyGrading`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedMinusHomologyGrading`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedInfinityHomologyGrading` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.signedPlusHomologyGrading`: the gradings of the
  integral `HF̂`, `HF⁻`, `HF^∞` and `HF⁺`.

## Main results

* `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedHatDifferential`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedMinusDifferential`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedInfinityDifferential` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGradingMod.isHomogeneous_signedPlusDifferential`: the
  signed differentials have degree `-1` modulo `Λ`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedHatDifferential`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedMinusDifferential`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedInfinityDifferential` and
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_signedPlusDifferential`: the signed
  differentials have degree `-1`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_signedMinusHomologyGrading_piece_iff` and its
  companions: a class has degree `q` exactly when it is the class of a cycle of degree `q`.
* `TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedMinusHomologyGrading_piece`,
  `TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedInfinityHomologyGrading_piece`
  and `TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_mem_signedPlusHomologyGrading_piece`:
  `U` lowers the degree of the integral `HF⁻`, `HF^∞` and `HF⁺` by two.
* In the namespace `TauCeti.HeegaardRegionSystem.IsMaslovGrading`,
  `signedMinusToHat_mem_signedHatHomologyGrading_piece`, `isHomogeneous_signedHatToMinus`,
  `isHomogeneous_signedHatToPlusHomology`, `isHomogeneous_signedPlusToHat`,
  `isHomogeneous_signedMinusToInfinity`, `isHomogeneous_signedInfinityToPlus` and
  `isHomogeneous_signedPlusToMinus`: the degrees of the maps of the integral long exact sequences.
* `IsMaslovGrading.exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq`:
  a class of the integral `HF⁺` killed by `U` comes from `HF̂`, in degree two less.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems)
  and §4.1 (the complexes `CF^∞`, `CF⁻`, `CF⁺` and `CF̂`, the grading
  `gr([x, i]) = gr(x) + 2 i` for torsion spin^c structures, and the long exact sequences relating
  them).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {ε : H.Generator → H.Generator → (Region → ℤ) → ℤˣ} {χ : Region → ℤ} {gr : H.Generator → ℚ}
  {Λ : AddSubgroup ℚ}

/-! ### The signed differentials have degree `-1` -/

namespace IsMaslovGradingMod

/-- **The signed hat differential has degree `-1` modulo `Λ`** for a Maslov grading modulo `Λ`,
for any signs `ε`. -/
theorem isHomogeneous_signedHatDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedHatDifferential ε χ)
      (coarsenGrading (H.hatGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.hatGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_hat_of_apply_single_ne_zero fun x y hxy => by
    rw [signedHatDifferential_single_apply, one_mul] at hxy
    obtain ⟨D, hD⟩ := nonempty_hatDomains_of_signedHatCoefficient_ne_zero hxy
    obtain ⟨hD, hz, -, hμ⟩ := mem_hatDomains_iff.mp hD
    simp [h.coe_sub_eq hD, hμ, hz]

/-- **The signed minus differential has degree `-1` modulo `Λ`** for a Maslov grading modulo `Λ`,
for any signs `ε`: a term `U ^ k y` of the signed minus differential of `x` has
`gr(x) - gr(y) ≡ 1 - 2 k (mod Λ)`. -/
theorem isHomogeneous_signedMinusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusDifferential ε χ)
      (coarsenGrading (H.minusGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.minusGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_minus_of_coeff_apply_single_ne_zero fun x y _ hk => by
    rw [signedMinusDifferential_single_apply, one_mul] at hk
    obtain ⟨D, hD, hk⟩ := exists_mem_minusDomains_of_coeff_signedMinusCoefficient_ne_zero hk
    obtain ⟨hD, -, hμ⟩ := mem_minusDomains_iff.mp hD
    rw [h.coe_sub_eq hD, hμ, ← Int.cast_sum, hk, Int.cast_natCast]

/-- **The signed infinity differential has degree `-1` modulo `Λ`** for a Maslov grading modulo
`Λ`, for any signs `ε`. -/
theorem isHomogeneous_signedInfinityDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityDifferential ε χ)
      (coarsenGrading (H.infinityGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.infinityGradedPiece ℤ gr) (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_infinity_of_apply_mapRange_toLaurent signedInfinityDifferential_mapRange_toLaurent
    h.isHomogeneous_signedMinusDifferential

/-- **The signed plus differential has degree `-1` modulo `Λ`** for a Maslov grading modulo `Λ`,
for any signs `ε`. -/
theorem isHomogeneous_signedPlusDifferential (h : H.IsMaslovGradingMod Λ χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusDifferential ε χ)
      (coarsenGrading (H.plusGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (coarsenGrading (H.plusGrading ℤ gr).piece (QuotientAddGroup.mk' Λ))
      (QuotientAddGroup.mk' Λ (-1)) :=
  isHomogeneous_plus_of_apply_mk signedPlusDifferential_mk
    h.isHomogeneous_signedInfinityDifferential

end IsMaslovGradingMod

namespace IsMaslovGrading

/-! Coarsening along the quotient map of `ℚ` by `⊥`, which is injective
(`QuotientAddGroup.mk'_bot_injective`), merges no degrees, so these are the case `Λ = ⊥` of the
statements modulo `Λ`. -/

/-- **The signed hat differential has degree `-1`** for a Maslov grading. -/
theorem isHomogeneous_signedHatDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatDifferential ε χ) (H.hatGrading ℤ gr).piece
      (H.hatGrading ℤ gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedHatDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- **The signed minus differential has degree `-1`** for a Maslov grading. -/
theorem isHomogeneous_signedMinusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusDifferential ε χ) (H.minusGradedPiece ℤ gr)
      (H.minusGradedPiece ℤ gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedMinusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- **The signed infinity differential has degree `-1`** for a Maslov grading. -/
theorem isHomogeneous_signedInfinityDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityDifferential ε χ) (H.infinityGradedPiece ℤ gr)
      (H.infinityGradedPiece ℤ gr) (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedInfinityDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-- **The signed plus differential has degree `-1`** for a Maslov grading. -/
theorem isHomogeneous_signedPlusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusDifferential ε χ) (H.plusGrading ℤ gr).piece
      (H.plusGrading ℤ gr).piece (-1) :=
  (h.isMaslovGradingMod ⊥).isHomogeneous_signedPlusDifferential.of_coarsenGrading
    (f := QuotientAddGroup.mk' ⊥) QuotientAddGroup.mk'_bot_injective

/-! ### The graded integral homologies -/

section HomologyGrading

variable {hd : H.signedHatDifferential ε χ ∘ₗ H.signedHatDifferential ε χ = 0}
  {hm : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0}

variable (ε hd) in
/-- The **grading of the integral `HF̂`** by a Maslov grading `gr`: its piece of degree `q` consists
of the classes of cycles of `CF̂` supported on the generators of degree `q`. -/
noncomputable def signedHatHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedHatHomology ε χ hd) ℚ :=
  (H.hatGrading ℤ gr).homology h.isHomogeneous_signedHatDifferential hd

variable (ε hm) in
/-- The **grading of the integral `HF⁻`** by a Maslov grading `gr`: its piece of degree `q` consists
of the classes of cycles of `CF⁻` of degree `q`, in which `U ^ k x` has degree `gr(x) - 2 k`. -/
noncomputable def signedMinusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedMinusHomology ε χ hm) ℚ :=
  (H.minusGrading ℤ gr).homology
    (by rw [minusGrading_piece]; exact h.isHomogeneous_signedMinusDifferential) hm

variable (ε hm) in
/-- The **grading of the integral `HF^∞`** by a Maslov grading `gr`: its piece of degree `q`
consists of the classes of cycles of `CF^∞` of degree `q`, in which `U ^ k x` has degree
`gr(x) - 2 k` for every integer `k`. -/
noncomputable def signedInfinityHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedInfinityHomology ε χ hm) ℚ :=
  (H.infinityGrading ℤ gr).homology
    (by
      rw [infinityGrading_piece]
      exact h.isHomogeneous_signedInfinityDifferential.restrictScalars _)
    (restrictScalars_signedInfinityDifferential_comp_self_eq_zero hm)

variable (ε hm) in
/-- The **grading of the integral `HF⁺`** by a Maslov grading `gr`: its piece of degree `q`
consists of the classes of cycles of `CF⁺ = CF^∞ ⧸ CF⁻` of degree `q`, in which the class of
`U ^ k x`, `k < 0`, has degree `gr(x) - 2 k`. -/
noncomputable def signedPlusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading ℤ (H.signedPlusHomology ε χ hm) ℚ :=
  (H.plusGrading ℤ gr).homology h.isHomogeneous_signedPlusDifferential
    (signedPlusDifferential_comp_self_eq_zero hm)

/-- A class of the integral `HF̂` has degree `q` exactly when it is the class of a cycle of degree
`q`. -/
theorem mem_signedHatHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedHatHomology ε χ hd} :
    y ∈ (h.signedHatHomologyGrading ε hd).piece q ↔
      ∃ c : LinearMap.ker (H.signedHatDifferential ε χ),
        (c : H.Generator →₀ ℤ) ∈ (H.hatGrading ℤ gr).piece q ∧
          (H.signedHatDifferential ε χ).homologyπ hd c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- A class of the integral `HF⁻` has degree `q` exactly when it is the class of a cycle of degree
`q`. -/
theorem mem_signedMinusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} :
    y ∈ (h.signedMinusHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker (H.signedMinusDifferential ε χ),
        (c : H.Generator →₀ ℤ[X]) ∈ H.minusGradedPiece ℤ gr q ∧
          (H.signedMinusDifferential ε χ).homologyπ hm c = y := by
  rw [signedMinusHomologyGrading, InternalGrading.mem_homology_piece_iff, minusGrading_piece]

/-- A class of the integral `HF^∞` has degree `q` exactly when it is the class of a cycle of
degree `q`. -/
theorem mem_signedInfinityHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedInfinityHomology ε χ hm} :
    y ∈ (h.signedInfinityHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]),
        (c : H.Generator →₀ ℤ[T;T⁻¹]) ∈ H.infinityGradedPiece ℤ gr q ∧
          ((H.signedInfinityDifferential ε χ).restrictScalars ℤ[X]).homologyπ
            (restrictScalars_signedInfinityDifferential_comp_self_eq_zero hm) c = y := by
  rw [signedInfinityHomologyGrading, InternalGrading.mem_homology_piece_iff,
    infinityGrading_piece]

/-- A class of the integral `HF⁺` has degree `q` exactly when it is the class of a cycle of degree
`q`. -/
theorem mem_signedPlusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedPlusHomology ε χ hm} :
    y ∈ (h.signedPlusHomologyGrading ε hm).piece q ↔
      ∃ c : LinearMap.ker (H.signedPlusDifferential ε χ),
        (c : (H.Generator →₀ ℤ[T;T⁻¹]) ⧸ H.minusLattice ℤ) ∈ (H.plusGrading ℤ gr).piece q ∧
          (H.signedPlusDifferential ε χ).homologyπ
            (signedPlusDifferential_comp_self_eq_zero hm) c = y :=
  InternalGrading.mem_homology_piece_iff _ _ _

/-- **`U` lowers the degree of the integral `HF⁻` by two.** -/
theorem X_smul_mem_signedMinusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} (hy : y ∈ (h.signedMinusHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedMinusHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_minusGrading_homology_piece _ _ hy

/-- **`U` lowers the degree of the integral `HF^∞` by two.** -/
theorem X_smul_mem_signedInfinityHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedInfinityHomology ε χ hm}
    (hy : y ∈ (h.signedInfinityHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedInfinityHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_infinityGrading_homology_piece _ _ hy

/-- **`U` lowers the degree of the integral `HF⁺` by two.** -/
theorem X_smul_mem_signedPlusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedPlusHomology ε χ hm} (hy : y ∈ (h.signedPlusHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedPlusHomologyGrading ε hm).piece (q - 2) :=
  X_smul_mem_plusGrading_homology_piece _ _ hy

end HomologyGrading

/-! ### The degrees of the maps of the integral long exact sequences -/

section LongExactSequence

variable {hfin : ∀ x y, (H.minusDomains χ x y).Finite}
  {hm : H.signedMinusDifferential ε χ ∘ₗ H.signedMinusDifferential ε χ = 0}

/-- **Setting `U = 0` preserves degrees**: the map `HF⁻ → HF̂` on integral homology sends classes
of degree `q` to classes of degree `q`. It is only semilinear, along the constant coefficient, so
this is stated on elements. -/
theorem signedMinusToHat_mem_signedHatHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedMinusHomology ε χ hm} (hy : y ∈ (h.signedMinusHomologyGrading ε hm).piece q) :
    H.signedMinusToHat hfin hm y ∈
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece q := by
  rw [← homologyMap_reduceU_eq_signedMinusToHat]
  exact homologyMap_reduceU_mem_homology_piece
    (mapRange_constantCoeff_signedMinusDifferential hfin) hm _
    h.isHomogeneous_signedHatDifferential hy

/-- **The integral Bockstein map `HF̂ → HF⁻` raises degrees by one**: if `∂⁻ b = U a` with `b` of
degree `q`, then `a` has degree `q + 1`. -/
theorem isHomogeneous_signedHatToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatToMinus hfin hm)
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (h.signedMinusHomologyGrading ε hm).piece 1 := by
  rw [← homologyHatToMinus_eq_signedHatToMinus]
  exact isHomogeneous_homologyHatToMinus (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    _ h.isHomogeneous_signedHatDifferential

/-- **The map `HF̂ → HF⁺` on integral homology raises degrees by two**: it sends the class of `x`
to the class of `U⁻¹ x`, of degree `gr(x) + 2`. -/
theorem isHomogeneous_signedHatToPlusHomology (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedHatToPlusHomology hfin hm)
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (h.signedPlusHomologyGrading ε hm).piece 2 := by
  rw [← homologyHatToPlus_eq_signedHatToPlusHomology]
  exact isHomogeneous_homologyHatToPlus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential

/-- **The integral connecting map `HF⁺ → HF̂` lowers degrees by one**: if `∂⁺ b` is the class of
`U⁻¹ a` and `U b` has degree `q`, then `a` has degree `q - 1`. -/
theorem isHomogeneous_signedPlusToHat (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusToHat hfin hm) (h.signedPlusHomologyGrading ε hm).piece
      (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
      (-1) := by
  rw [← homologyPlusToHat_eq_signedPlusToHat]
  exact isHomogeneous_homologyPlusToHat signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential

/-- **The map `HF⁻ → HF^∞` on integral homology has degree `0`**: the inclusion `CF⁻ → CF^∞`
preserves degrees. -/
theorem isHomogeneous_signedMinusToInfinity (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedMinusToInfinity hm) (h.signedMinusHomologyGrading ε hm).piece
      (h.signedInfinityHomologyGrading ε hm).piece 0 := by
  rw [← homologyMap_mapRange_eq_signedMinusToInfinity]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    (by rw [minusGrading_piece, infinityGrading_piece]; exact isHomogeneous_mapRange_toLaurent)

/-- **The map `HF^∞ → HF⁺` on integral homology has degree `0`**: the quotient map `CF^∞ → CF⁺`
preserves degrees. -/
theorem isHomogeneous_signedInfinityToPlus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedInfinityToPlus hm)
      (h.signedInfinityHomologyGrading ε hm).piece (h.signedPlusHomologyGrading ε hm).piece 0 := by
  rw [← homologyMap_mkQ_eq_signedInfinityToPlus]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    (LinearMap.isHomogeneous_def.2 fun _ _ hx => by
      rw [infinityGrading_piece] at hx
      rw [add_zero]
      exact mk_mem_plusGrading_piece hx)

/-- **The integral connecting map `HF⁺ → HF⁻` lowers degrees by one**: if the class of `b` in
`CF⁺` has degree `q` and `∂^∞ b = a` has polynomial coefficients, then `a` has degree `q - 1`. -/
theorem isHomogeneous_signedPlusToMinus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.signedPlusToMinus hm) (h.signedPlusHomologyGrading ε hm).piece
      (h.signedMinusHomologyGrading ε hm).piece (-1) := by
  rw [← homologyPlusToMinus_eq_signedPlusToMinus]
  exact isHomogeneous_homologyPlusToMinus signedInfinityDifferential_mapRange_toLaurent
    signedPlusDifferential_mk hm _ h.isHomogeneous_signedPlusDifferential
    h.isHomogeneous_signedInfinityDifferential

/-- **Exactness at the source of `U` on the integral `HF⁺`, degree by degree.** A class of `HF⁺`
of degree `q` killed by `U` is the image of a class of `HF̂` of degree `q - 2`. -/
theorem exists_mem_signedHatHomologyGrading_piece_signedHatToPlusHomology_eq
    (h : H.IsMaslovGrading χ gr) {q : ℚ} {y : H.signedPlusHomology ε χ hm}
    (hy : y ∈ (h.signedPlusHomologyGrading ε hm).piece q) (hXy : (X : ℤ[X]) • y = 0) :
    ∃ x ∈ (h.signedHatHomologyGrading ε (signedHatDifferential_comp_self_eq_zero hfin hm)).piece
        (q - 2),
      H.signedHatToPlusHomology hfin hm x = y := by
  rw [← homologyHatToPlus_eq_signedHatToPlusHomology]
  exact exists_mem_homology_piece_homologyHatToPlus_eq
    signedInfinityDifferential_mapRange_toLaurent signedPlusDifferential_mk
    (mapRange_constantCoeff_signedMinusDifferential hfin) hm
    h.isHomogeneous_signedPlusDifferential h.isHomogeneous_signedHatDifferential hy hXy

end LongExactSequence

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
