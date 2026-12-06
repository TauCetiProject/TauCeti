/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.LowDimTopology.Heegaard.Flavor.Signed.LongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Grading
import TauCeti.GroupTheory.QuotientGroup.Basic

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

The chain-level statements are instances of the degree computations of
`TauCeti.LowDimTopology.Heegaard.Grading` for any coefficients and any matrix, of which the
mod-two differentials are the other instances. As for the signed differentials themselves, the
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

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (coherent orientation systems)
  and §4.1 (the complexes `CF^∞`, `CF⁻`, `CF⁺` and `CF̂`, and the grading
  `gr([x, i]) = gr(x) + 2 i` for torsion spin^c structures).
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
    (X : ℤ[X]) • y ∈ (h.signedMinusHomologyGrading ε hm).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [minusGrading_piece] at hc ⊢
  simpa [sub_eq_add_neg] using X_smul_mem_minusGradedPiece hc

/-- **`U` lowers the degree of the integral `HF^∞` by two.** -/
theorem X_smul_mem_signedInfinityHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedInfinityHomology ε χ hm}
    (hy : y ∈ (h.signedInfinityHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedInfinityHomologyGrading ε hm).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  rw [infinityGrading_piece] at hc ⊢
  simpa [sub_eq_add_neg] using X_smul_mem_infinityGradedPiece hc

/-- **`U` lowers the degree of the integral `HF⁺` by two.** -/
theorem X_smul_mem_signedPlusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.signedPlusHomology ε χ hm} (hy : y ∈ (h.signedPlusHomologyGrading ε hm).piece q) :
    (X : ℤ[X]) • y ∈ (h.signedPlusHomologyGrading ε hm).piece (q - 2) := by
  rw [sub_eq_add_neg]
  refine InternalGrading.smul_mem_homology_piece _ _ _ (fun _ _ hc => ?_) hy
  simpa [sub_eq_add_neg] using X_smul_mem_plusGrading_piece hc

end HomologyGrading

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
