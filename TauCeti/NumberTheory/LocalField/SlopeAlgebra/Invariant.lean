/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Invariant
public import TauCeti.NumberTheory.LocalField.SlopeAlgebra.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Classification
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Cyclic

/-!
# The local invariant of the cyclic algebra `D_λ`

Let `K` be a nonarchimedean local field with uniformizer `ϖ`, and let `λ` be a rational number. This
file computes the local invariant of the cyclic algebra `D_λ` (`TauCeti.SlopeAlgebra`): it is `λ`
mod `ℤ`. So the slope of the label `D_λ` is the arithmetic Brauer invariant. The sign belongs to the
relation `Π x = φ(x) Π` with the **arithmetic** Frobenius `φ`; with the geometric Frobenius the
invariant would be `-λ`.

The invariant and the degree determine a central simple algebra over `K`. Hence `D_λ` depends, up to
isomorphism, only on the class of `λ` in `ℚ/ℤ`, and not on the uniformizer, and the algebras `D_λ`
with `0 ≤ λ < 1` are the finite-dimensional central division algebras over `K`, each exactly once.
The usual operations act on the slope: tensor product adds slopes, the opposite algebra negates the
slope, and a finite separable extension `L/K` multiplies it by `[L : K]`.

## Main results

* `TauCeti.SlopeAlgebra.invMap_brauerGroupEquivBr_mk_of_isUniformizer`: the invariant of `D_λ` is
  `λ` mod `ℤ`. For an arbitrary parameter `ϖ ∈ Kˣ` it is `v(ϖ) λ`
  (`TauCeti.SlopeAlgebra.invMap_brauerGroupEquivBr_mk`).
* `TauCeti.SlopeAlgebra.brauerGroupMk_add`, `TauCeti.SlopeAlgebra.brauerGroupMk_neg`: the Brauer
  class of `D_(p + q)` is the product of the classes of `D_p` and `D_q`, and the class of `D_(-q)`
  is the inverse of the class of `D_q`.
* `TauCeti.SlopeAlgebra.invMap_brauerGroupEquivBr_mk_op`: the invariant of the opposite algebra of
  `D_λ` is `-λ`.
* `TauCeti.SlopeAlgebra.invMap_brauerGroupEquivBr_mk_baseChange`,
  `TauCeti.SlopeAlgebra.brauerGroupMk_baseChange`: the invariant of `L ⊗ D_λ` is `[L : K] λ`, so
  `L ⊗ D_λ` is Brauer equivalent to the algebra `D_([L : K] λ)` of `L`.
* `TauCeti.SlopeAlgebra.isSplittingField_iff_den_dvd_finrank`: a finite separable extension `L/K`
  splits `D_λ` exactly when the denominator of `λ` divides `[L : K]`.
* `TauCeti.SlopeAlgebra.nonempty_algEquiv_iff`: `D_p` and `D_q` are isomorphic exactly when
  `p - q ∈ ℤ`.
* `TauCeti.SlopeAlgebra.existsUnique_nonempty_algEquiv`: every finite-dimensional central division
  algebra over `K` is `D_λ` for exactly one `λ` with `0 ≤ λ < 1`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7.
* J.-P. Serre, *Local Fields*, Chapter XIII, §3.
-/

public section

noncomputable section

open Module

universe u

namespace TauCeti.SlopeAlgebra

open ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The local invariant of `D_q` for an arbitrary parameter `ϖ ∈ Kˣ`: it is `v(ϖ) q` mod `ℤ`, where
`v` is the normalized valuation of `K`. For a uniformizer `ϖ` see
`TauCeti.SlopeAlgebra.invMap_brauerGroupEquivBr_mk_of_isUniformizer`. -/
theorem invMap_brauerGroupEquivBr_mk (ϖ : Kˣ) (q : ℚ) :
    invMap K (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ q))))) =
      (((normalizedValuation K ϖ).toAdd * q : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← BrauerGroup.crossedProductClass_def,
    invMap_brauerGroupEquivBr_crossedProductClass_cyclic_unramifiedExtension,
    map_zpow, toAdd_zpow, smul_eq_mul, mul_comm q.num, Int.cast_mul, mul_div_assoc,
    Rat.num_div_den]

/-- **The local invariant of `D_q` is `q` mod `ℤ`**, for a uniformizer `ϖ` of `K`. The sign belongs
to the relation `Π x = φ(x) Π` with the arithmetic Frobenius `φ`. -/
theorem invMap_brauerGroupEquivBr_mk_of_isUniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (q : ℚ) :
    invMap K (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ q))))) =
      (q : AddCircle (1 : ℚ)) := by
  rw [invMap_brauerGroupEquivBr_mk, (isUniformizer_def ϖ).1 hϖ, toAdd_ofAdd, Int.cast_one, one_mul]

/-- **The Brauer class of `D_q` is additive in the slope**: the class of `D_(p + q)` is the product
of the classes of `D_p` and `D_q`. -/
theorem brauerGroupMk_add (ϖ : Kˣ) (p q : ℚ) :
    BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ (p + q))) =
      BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ p)) *
        BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ q)) :=
  Additive.ofMul.injective <| (brauerGroupEquivBr K).injective <| (invMap K).injective <| by
    simp only [ofMul_mul, map_add, invMap_brauerGroupEquivBr_mk, mul_add, AddCircle.coe_add]

/-- **The Brauer class of `D_(-q)` is the inverse of the class of `D_q`.** -/
theorem brauerGroupMk_neg {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ϖ : Kˣ) (q : ℚ) :
    BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ (-q))) =
      (BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ q)))⁻¹ := by
  rw [← BrauerGroup.mk_op]
  exact BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K (SlopeAlgebra ϖ (-q)))
    (B := CSA.op (CSA.of K (SlopeAlgebra ϖ q))) (nonempty_neg_algEquiv_op ϖ q).some

/-- **The invariant of the opposite of `D_q` is `-q`** mod `ℤ`, for a uniformizer `ϖ` of `K`. -/
theorem invMap_brauerGroupEquivBr_mk_op {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (q : ℚ) :
    invMap K (brauerGroupEquivBr K (.ofMul
      (BrauerGroup.mk (CSA.op (CSA.of K (SlopeAlgebra ϖ q)))))) =
        ((-q : ℚ) : AddCircle (1 : ℚ)) := by
  rw [BrauerGroup.mk_op, ofMul_inv, map_neg, map_neg,
    invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ, AddCircle.coe_neg]

/-- **The degree of `D_q`** is the order of `q` in `ℚ/ℤ`. -/
private theorem deg_eq_addOrderOf (ϖ : Kˣ) (q : ℚ) :
    Algebra.deg K (SlopeAlgebra ϖ q) = addOrderOf (q : AddCircle (1 : ℚ)) := by
  rw [deg_eq]
  simpa using (AddCircle.addOrderOf_coe_rat (p := (1 : ℚ)) (q := q)).symm

/-- **`D_p` and `D_q` are isomorphic exactly when `p` and `q` agree modulo `ℤ`.** The uniformizers
of the two algebras can be different, so the isomorphism class of `D_q` does not depend on the
uniformizer. -/
theorem nonempty_algEquiv_iff {ϖ ϖ' : Kˣ} (hϖ : IsUniformizer K ϖ) (hϖ' : IsUniformizer K ϖ')
    {p q : ℚ} :
    Nonempty (SlopeAlgebra ϖ p ≃ₐ[K] SlopeAlgebra ϖ' q) ↔
      (p : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ)) := by
  refine (CSA.nonempty_algEquiv_iff_deg_eq_and_invMap_eq
    (A := CSA.of K (SlopeAlgebra ϖ p)) (B := CSA.of K (SlopeAlgebra ϖ' q))).trans ?_
  rw [invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ,
    invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ']
  exact and_iff_right_of_imp fun h ↦
    (deg_eq_addOrderOf ϖ p).trans ((congrArg addOrderOf h).trans (deg_eq_addOrderOf ϖ' q).symm)

/-- **The algebras `D_q` are the central division algebras.** Every finite-dimensional central
division algebra over `K` is isomorphic to `D_q` for exactly one `q` with `0 ≤ q < 1`. -/
theorem existsUnique_nonempty_algEquiv {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (D : Type)
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    ∃! q : ℚ, q ∈ Set.Ico 0 1 ∧ Nonempty (D ≃ₐ[K] SlopeAlgebra ϖ q) := by
  obtain ⟨q, hq, hqD⟩ := AddCircle.coe_image_Ico_eq (1 : ℚ) 0 ▸
    Set.mem_univ (invMap K (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D)))))
  rw [zero_add] at hq
  have e : Nonempty (D ≃ₐ[K] SlopeAlgebra ϖ q) := by
    refine (CSA.nonempty_algEquiv_iff_deg_eq_and_invMap_eq
      (A := CSA.of K D) (B := CSA.of K (SlopeAlgebra ϖ q))).2
        ⟨?_, by rw [invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ, hqD]⟩
    exact (Algebra.index_eq_deg_of_divisionRing D).symm.trans <|
      (_root_.CSA.index_eq_addOrderOf_invMap (CSA.of K D)).trans <|
        (congrArg addOrderOf hqD.symm).trans (deg_eq_addOrderOf ϖ q).symm
  refine ⟨q, ⟨hq, e⟩, fun p ⟨hp, ⟨f⟩⟩ ↦ ?_⟩
  have h := (nonempty_algEquiv_iff hϖ hϖ).1 ⟨f.symm.trans e.some⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by rwa [zero_add]) (by rwa [zero_add])).1 h

section BaseChange

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [Algebra.IsSeparable K L]

/-- **The invariant of `L ⊗ D_q` is `[L : K] q`** mod `ℤ`, for a finite separable extension `L/K` of
nonarchimedean local fields and a uniformizer `ϖ` of `K`. -/
theorem invMap_brauerGroupEquivBr_mk_baseChange {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (q : ℚ) :
    invMap L (brauerGroupEquivBr L (.ofMul
      (BrauerGroup.mk (CSA.baseChange L (CSA.of K (SlopeAlgebra ϖ q)))))) =
        ((finrank K L * q : ℚ) : AddCircle (1 : ℚ)) := by
  rw [BrauerGroup.invMap_brauerGroupEquivBr_mk_baseChange,
    invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ, ← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- **`L ⊗ D_q` is Brauer equivalent to the algebra of slope `[L : K] q` over `L`**, for a finite
separable extension `L/K` of nonarchimedean local fields with uniformizers `ϖ` of `K` and `ϖ'` of
`L`. -/
theorem brauerGroupMk_baseChange {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {ϖ' : Lˣ}
    (hϖ' : IsUniformizer L ϖ') (q : ℚ) :
    BrauerGroup.mk (CSA.baseChange L (CSA.of K (SlopeAlgebra ϖ q))) =
      BrauerGroup.mk (CSA.of L (SlopeAlgebra ϖ' (finrank K L * q))) :=
  Additive.ofMul.injective <| (brauerGroupEquivBr L).injective <| (invMap L).injective <| by
    rw [invMap_brauerGroupEquivBr_mk_baseChange L hϖ,
      invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ']

end BaseChange

/-- **A finite separable extension `L/K` splits `D_q` exactly when the denominator of `q` divides
`[L : K]`**, for a uniformizer `ϖ` of `K`. -/
theorem isSplittingField_iff_den_dvd_finrank {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (q : ℚ)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Algebra.IsSplittingField K (SlopeAlgebra ϖ q) L ↔ q.den ∣ finrank K L := by
  refine (BrauerGroup.isSplittingField_iff_finrank_nsmul_invMap_eq_zero K L
    (CSA.of K (SlopeAlgebra ϖ q))).trans ?_
  rw [invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    ← deg_eq_addOrderOf ϖ, deg_eq]

/-! ### Checks -/

/-- Sign check: `D_{-1/3}` has invariant `-1/3`, which is not `1/3` mod `ℤ`. -/
example {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {q : ℚ} (hq : q = -1 / 3) :
    invMap K (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K (SlopeAlgebra ϖ q))))) =
        ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) ∧
      ((-1 / 3 : ℚ) : AddCircle (1 : ℚ)) ≠ ((1 / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  refine ⟨by rw [invMap_brauerGroupEquivBr_mk_of_isUniformizer hϖ, hq], fun h ↦ ?_⟩
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff_den_eq_one] at h
  norm_num at h

end TauCeti.SlopeAlgebra
