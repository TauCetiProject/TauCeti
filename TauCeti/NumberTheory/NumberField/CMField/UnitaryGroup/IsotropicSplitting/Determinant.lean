/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# Determinants of the parabolic elements of a rational isotropic splitting

Let `D` be a rational isotropic splitting of a framed hermitian space `V` of signs `s` over `V₀` of
signs `s₀`, along `p`. The determinant `G(s) → U(1)(𝔸)` (`TauCeti.adelicUnitaryGroup.det`) of the
adelic Levi element `m(a, g₀)` is `(d / conj d) · det g₀`, where `d ∈ 𝔸^×` is the idele
`(det a_∞, det a_f)`, and the adelic unipotent elements `n(c, b)` have determinant `1`. These are
the determinants through which the characters of a pair of unitary groups are read on the
parabolic subgroup of a splitting.

## Main results

* `TauCeti.IsotropicSplitting.det_adelicLevi`: `det m(a, g₀) = (d / conj d) · det g₀`.
* `TauCeti.IsotropicSplitting.det_adelicUnipotent`: `det n(c, b) = 1`.

## References

Ported from the determinant identity `New.Space.Splitting.det_eq_divStar_mul` in
`src/Lib/Weil/DualPair/MixedModel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is stated for an element mapping
`k` to `k m`; here it is stated for the Levi and unipotent factors of such an element.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open GlobalNumberFields

section Levi

-- `ideleDivConj` is stated for number fields in `Type`.
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- **The determinant of an adelic Levi element**: `det m(a, g₀) = (d / conj d) · det g₀` in
`U(1)(𝔸)`, where `d` is the idele `(det a_∞, det a_f)`. -/
theorem det_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    adelicUnitaryGroup.det E s (D.adelicLevi x) =
      ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det x.1.2)) *
        adelicUnitaryGroup.det E s₀ x.2 := by
  -- Componentwise, `det m(a, g₀) = det a · det g₀ · conj (det a)⁻¹`.
  have h₁ : GeneralLinearGroup.det (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      GeneralLinearGroup.det x.1.1 * GeneralLinearGroup.det
        (x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 *
        star (GeneralLinearGroup.det x.1.1)⁻¹ := by
    ext1
    simp [det_levi]
  have h₂ : GeneralLinearGroup.det (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      GeneralLinearGroup.det x.1.2 * GeneralLinearGroup.det
        (x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 *
        star (GeneralLinearGroup.det x.1.2)⁻¹ := by
    ext1
    simp [det_levi]
  apply Subtype.ext
  simp only [adelicUnitaryGroup.coe_det, Subgroup.coe_mul, coe_ideleDivConj_apply, h₁, h₂,
    map_mul, map_inv, ofInfiniteIdele_star, ofFiniteIdele_star, smul_inv', div_eq_mul_inv]
  ac_rfl

end Levi

section Unipotent

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)

/-- **The adelic unipotent elements have determinant one**: `det n(c, b) = 1`. -/
@[simp]
theorem det_adelicUnipotent (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.det E s (D.adelicUnipotent hj c b) = 1 := by
  have h₁ : GeneralLinearGroup.det
      (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 = 1 := by
    ext1
    simp
  have h₂ : GeneralLinearGroup.det
      (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 = 1 := by
    ext1
    simp
  apply Subtype.ext
  rw [adelicUnitaryGroup.coe_det, h₁, h₂]
  simp

end Unipotent

end TauCeti.IsotropicSplitting
