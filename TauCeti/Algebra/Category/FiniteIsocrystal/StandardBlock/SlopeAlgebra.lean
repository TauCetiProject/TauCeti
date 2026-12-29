/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.LocalField
public import TauCeti.NumberTheory.LocalField.SlopeAlgebra.Basic
import TauCeti.CategoryTheory.Linear.Conj
import TauCeti.NumberTheory.LocalField.SlopeAlgebra.Invariant

/-!
# The cyclic algebra `D_λ` as an endomorphism algebra

Let `E` be a nonarchimedean local field with uniformizer `ϖ`, `Breve E` the completion of its
maximal unramified extension, and `λ = d / h` a rational number in lowest terms, `h > 0`. This file
identifies the cyclic algebra `D_λ` (`TauCeti.SlopeAlgebra`), generated over the unramified
extension `E_h` by `Π` with `Π ^ h = ϖ ^ d` and `Π x = φ(x) Π`, with the endomorphism algebra of the
standard block `D(-d, h)` over `Breve E`.

The sign changes: the block `D(-d, h)` has slope `-λ`. The Fargues–Fontaine curve reverses slopes
again, so `D_λ` belongs to the stable vector bundle `O(λ)` of slope `λ`, the image of `D(-d, h)`.

The block `D(-d, h)` is simple, so `D_λ` is a division algebra, and the endomorphism algebra of a
simple isocrystal of slope `μ` is `D_(-μ)`.

## Main definitions

* `TauCeti.SlopeAlgebra.equivEndStandardBlock`: the isomorphism of `D_λ` with `End D(-d, h)`. It
  sends `x ∈ E_h` to the diagonal endomorphism of `x` and `Π` to the inverse shift.

## Main results

* `TauCeti.SlopeAlgebra.isDomain`: `D_λ` has no zero divisors. As `D_λ` is finite-dimensional and
  central over `E`, it is a central division algebra (`divisionRingOfFiniteDimensional`).
* `TauCeti.SlopeAlgebra.nonempty_algEquiv_end_standardBlock`: `End D(s, r)` is `D_(-s/r)` for
  coprime `s` and `r > 0`.
* `TauCeti.SlopeAlgebra.nonempty_algEquiv_end_of_hasBlockSlopes`: `End D` is `D_λ` for every
  isocrystal `D` over `Breve E` with the single block slope `-λ`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Definition 8.2.7 and Proposition 8.2.8.
-/

public section

noncomputable section

open CategoryTheory ValuativeRel

universe u

namespace TauCeti.SlopeAlgebra

open FiniteIsocrystal MaxUnramifiedCompletion

section Presentation

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (ϖ : Eˣ) (q : ℚ)

/-- The endomorphism algebra of the standard block `D(s, r)` over `Breve E`, for the image of the
unit `ϖ` of `E`. -/
local notation "End_D(" s ", " r ")" => End (standardBlock (MaxUnramifiedCompletion.frobenius E)
  (IsUnit.ne_zero (IsUnit.map (algebraMap E (Breve E)) (Units.isUnit ϖ))) s r)

/-- **`D_q` is the endomorphism algebra of `D(-d, h)`** over `Breve E`, for `q = d / h` in lowest
terms. The block has slope `-q`. The unit `ϖ` need not be a uniformizer. -/
def equivEndStandardBlock : SlopeAlgebra ϖ q ≃ₐ[E] End_D(-q.num, q.den) :=
  haveI : NeZero q.den := ⟨q.den_nz⟩
  standardBlockCrossedProductEquiv
    (mem_zpowers_unramifiedExtensionFrobenius E (AlgebraicClosure E) q.den)
    (orderOf_unramifiedExtensionFrobenius E (AlgebraicClosure E) q.den_nz)
    (fixedFieldFrobeniusPowEquiv E q.den_nz)
    (coe_fixedFieldFrobeniusPowEquiv_symm_unramifiedExtensionFrobenius q.den_nz) (ϖ ^ q.num)
    (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀, neg_neg])
    ((MaxUnramifiedCompletion.frobenius E).commutes _)

/-- The isomorphism sends `x ∈ E_h` to the diagonal endomorphism of its image in `Breve E`. -/
@[simp]
theorem equivEndStandardBlock_inc (x : unramifiedExtension E (AlgebraicClosure E) q.den) :
    haveI : NeZero q.den := ⟨q.den_nz⟩
    equivEndStandardBlock ϖ q (CrossedProduct.inc _ x) =
      standardBlockDiagonal _ _ _ ((fixedFieldFrobeniusPowEquiv E q.den_nz).symm x) :=
  haveI : NeZero q.den := ⟨q.den_nz⟩
  standardBlockCrossedProductEquiv_inc ..

/-- The isomorphism sends the generator `Π` of `D_q` to the inverse shift of the block. -/
@[simp]
theorem equivEndStandardBlock_generator :
    haveI : NeZero q.den := ⟨q.den_nz⟩
    equivEndStandardBlock ϖ q (generator ϖ q) =
      standardBlockShift ((MaxUnramifiedCompletion.frobenius E).commutes _) :=
  haveI : NeZero q.den := ⟨q.den_nz⟩
  standardBlockCrossedProductEquiv_cyclicGenerator ..

variable {ϖ q} in
/-- **For coprime `s` and `r > 0`, the endomorphism algebra of `D(s, r)` is `D_(-s/r)`.** This is
`TauCeti.SlopeAlgebra.equivEndStandardBlock` for a block given by its two integers. -/
theorem nonempty_algEquiv_end_standardBlock {s : ℤ} {r : ℕ} [NeZero r] (hsr : s.natAbs.Coprime r)
    (hq : q = -s / r) : Nonempty (SlopeAlgebra ϖ q ≃ₐ[E] End_D(s, r)) := by
  have hr : (0 : ℤ) < r := mod_cast NeZero.pos r
  have hcop : (-s).natAbs.Coprime (r : ℤ).natAbs := by simpa using hsr
  have hnum : -q.num = s := by
    simpa [hq, neg_eq_iff_eq_neg] using Rat.num_div_eq_of_coprime hr hcop
  have hden : q.den = r := by
    simpa [hq] using Rat.den_div_eq_of_coprime hr hcop
  clear hq hsr hcop hr
  subst hnum hden
  exact ⟨equivEndStandardBlock ϖ q⟩

end Presentation

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- **`D_q` has no zero divisors**, for a uniformizer `ϖ` of `E`. As it is finite-dimensional, it is
a division algebra (`divisionRingOfFiniteDimensional`). -/
theorem isDomain {ϖ : Eˣ} (hϖ : IsUniformizer E ϖ) (q : ℚ) : IsDomain (SlopeAlgebra ϖ q) := by
  have : NeZero q.den := ⟨q.den_nz⟩
  obtain ⟨π, hπ, h⟩ := (isUniformizer_iff_exists_irreducible E ϖ).1 hϖ
  have hπ₀ : algebraMap E (Breve E) ϖ ≠ 0 := by simp
  have : IsDomain (End (standardBlock (MaxUnramifiedCompletion.frobenius E) hπ₀ (-q.num) q.den)) :=
    (isDomain_end_standardBlock_iff (frobenius_valuation_eq (E := E))
      (h ▸ hπ.isUniformizer_algebraMap_breve) ((MaxUnramifiedCompletion.frobenius E).commutes _)).2
        (by simpa using q.reduced)
  exact (equivEndStandardBlock ϖ q).toMulEquiv.isDomain _

/-- **The endomorphism algebra of an isocrystal of slope `-q` is `D_q`.** Let `D` be an isocrystal
over `Breve E` with the single block slope `-q`. If `ϖ` is a uniformizer, these are the simple
isocrystals (`TauCeti.MaxUnramifiedCompletion.simple_iff_existsUnique_hasBlockSlopes`). -/
theorem nonempty_algEquiv_end_of_hasBlockSlopes {ϖ : Eˣ}
    {D : FiniteIsocrystal.{u} (MaxUnramifiedCompletion.frobenius E)} {q : ℚ}
    (hD : D.frobenius.HasBlockSlopes (algebraMap E (Breve E) ϖ) {-q}) :
    Nonempty (SlopeAlgebra ϖ q ≃ₐ[E] End D) := by
  obtain ⟨e⟩ := (nonempty_iso_standardBlock_iff (hπ := by simp)).2 hD
  rw [Rat.neg_num, Rat.neg_den] at e
  exact ⟨(equivEndStandardBlock ϖ q).trans (e.symm.conjAlgEquiv E)⟩

/-! ### Checks -/

section Checks

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {ϖ : Eˣ}

/-- The endomorphism algebra of the standard block `D(s, r)` over `Breve E`, for the image of the
unit `ϖ` of `E`. -/
local notation "End_D(" s ", " r ")" => End (standardBlock (MaxUnramifiedCompletion.frobenius E)
  (IsUnit.ne_zero (IsUnit.map (algebraMap E (Breve E)) (Units.isUnit ϖ))) s r)

/-- `D_{1/3}` is `End D(-1, 3)`. -/
example : Nonempty (SlopeAlgebra ϖ (1 / 3) ≃ₐ[E] End_D(-1, 3)) :=
  nonempty_algEquiv_end_standardBlock (by decide) (by norm_num)

/-- `D_{1/3}` is not `End D(1, 3)`, which is `D_{-1/3}`. -/
example (hϖ : IsUniformizer E ϖ) {p q : ℚ} (hp : p = 1 / 3) (hq : q = -1 / 3) :
    Nonempty (SlopeAlgebra ϖ q ≃ₐ[E] End_D(1, 3)) ∧
      IsEmpty (SlopeAlgebra ϖ p ≃ₐ[E] End_D(1, 3)) := by
  obtain ⟨e⟩ : Nonempty (SlopeAlgebra ϖ q ≃ₐ[E] End_D(1, 3)) :=
    nonempty_algEquiv_end_standardBlock (by decide) (by norm_num [hq])
  refine ⟨⟨e⟩, ⟨fun f ↦ ?_⟩⟩
  have h := (nonempty_algEquiv_iff hϖ hϖ).1 ⟨f.trans e.symm⟩
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff_den_eq_one, hp, hq] at h
  norm_num at h

end Checks

end TauCeti.SlopeAlgebra
