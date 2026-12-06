/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.TensorProduct
import TauCeti.FieldTheory.Finite.Nonsquare
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Henselian
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.UInvariant

/-!
# Regular quadratic forms over finite fields

Over a finite field `K` in which two is invertible, a regular quadratic form is determined up to
isometry by its rank and its discriminant. A finite field is a Henselian local ring with finite
residue field, so this is the field case of the classification of unimodular diagonal forms in
`TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Henselian`.

Two consequences describe the Witt decomposition `x = m ℍ + a` over `K`. The square class group
of `K` has two elements, and a binary class is isotropic exactly when its discriminant is the
class of `-1`; hence all anisotropic classes of rank two coincide. Since every form of dimension
three over `K` is isotropic, the anisotropic part has rank at most two. A class of even rank is
therefore determined by its rank and its Witt index.

Scaling a form by a unit `c` multiplies its discriminant by `c` to the power of the rank. In odd
rank the scalar can be chosen to match any two discriminants, so any two regular forms of the same
odd dimension over `K` are similar, that is, isometric after scaling one of them. Splitting off
the radical extends this to degenerate forms of the same dimension and the same odd rank.

## Main results

* `TauCeti.RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite`: classes over a finite field
  are equal exactly when their ranks and discriminants agree.
* `TauCeti.RegularFormClass.eq_of_anisotropic_of_rank_eq_two_of_finite`: there is at most one
  anisotropic class of rank two.
* `TauCeti.RegularFormClass.rank_anisotropicPart_le_two_of_finite`: the anisotropic part of a
  class has rank at most two.
* `TauCeti.RegularFormClass.eq_iff_rank_eq_and_wittIndex_eq_of_finite`: classes of even rank are
  equal exactly when their ranks and Witt indices agree.
* `QuadraticForm.equivalent_iff_discr_eq_of_finite`: regular forms of the same dimension are
  isometric exactly when their discriminants agree.
* `QuadraticForm.exists_units_smul_equivalent_of_odd_finrank`: regular forms of the same odd
  dimension are similar.
* `QuadraticForm.exists_units_smul_equivalent_of_finrank_radical_eq`: more generally, forms of
  the same dimension and the same odd rank are similar.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter II, §3, (3.5).
-/

public section

open QuadraticMap

namespace TauCeti

namespace RegularFormClass

universe u

variable {K : Type u} [Field K] [Finite K] [Invertible (2 : K)]

/-- **Classification over a finite field** (Lam II.3.5): two regular-form classes over a finite
field in which two is invertible are equal exactly when they have the same rank and the same
discriminant. -/
theorem eq_iff_rank_eq_and_discr_eq_of_finite {x y : RegularFormClass K} :
    x = y ↔ x.rank = y.rank ∧ discr x = discr y := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hd⟩ ↦ ?_⟩
  induction x using Quotient.inductionOn with | h p =>
  induction y using Quotient.inductionOn with | h q =>
  obtain ⟨n, w⟩ := p
  obtain ⟨m, v⟩ := q
  obtain rfl : n = m := by simpa only [rank_mk] using hr
  -- A finite field is a Henselian local ring whose residue field is finite.
  have : Finite (IsLocalRing.ResidueField K) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  rw [discr_mk, discr_mk, squareClass_eq_iff_isSquare_mul] at hd
  rw [mk_eq_mk_iff, presentedForm_eq_weightedSumSquares, presentedForm_eq_weightedSumSquares]
  exact (equivalent_weightedSumSquares_iff_isSquare_prod_mul_prod_of_isUnit_two
    (isUnit_of_invertible 2) w v).mpr hd

/-- Over a finite field, all anisotropic regular-form classes of rank two are equal: their
discriminants both differ from the class of `-1`, and the square class group has two elements. -/
theorem eq_of_anisotropic_of_rank_eq_two_of_finite {x y : RegularFormClass K}
    (hx : x.Anisotropic) (hy : y.Anisotropic) (hxr : x.rank = 2) (hyr : y.rank = 2) : x = y := by
  refine eq_iff_rank_eq_and_discr_eq_of_finite.mpr ⟨hxr.trans hyr.symm, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, discr x = squareClass u := ⟨_, (squareClass_toMul_out _).symm⟩
  obtain ⟨v, hv⟩ : ∃ v : Kˣ, discr y = squareClass v := ⟨_, (squareClass_toMul_out _).symm⟩
  -- Both discriminants differ from `[-1]`, so `-u` and `-v` are nonsquares.
  have hnu : ¬IsSquare ((u : K) * (-1 : Kˣ)) := by
    rw [← Units.val_mul, Units.isSquare_coe_iff, ← squareClass_eq_iff_isSquare_mul, ← hu]
    exact fun h ↦ (not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two hxr).mpr h hx
  have hnv : ¬IsSquare ((v : K) * (-1 : Kˣ)) := by
    rw [← Units.val_mul, Units.isSquare_coe_iff, ← squareClass_eq_iff_isSquare_mul, ← hv]
    exact fun h ↦ (not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two hyr).mpr h hy
  have huv := FiniteField.isSquare_mul_of_not_isSquare hnu hnv
  rw [hu, hv, squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff]
  convert huv using 1
  simp only [Units.val_mul, Units.val_neg, Units.val_one]
  ring

/-- Over a finite field the anisotropic part of a regular-form class has rank at most two, since
every form of dimension three over a finite field is isotropic. -/
theorem rank_anisotropicPart_le_two_of_finite (x : RegularFormClass K) :
    x.anisotropicPart.rank ≤ 2 := by
  have h := x.rank_anisotropicPart_le_uInvariant
  rw [uInvariant_of_finite] at h
  exact_mod_cast h

/-- **Classification in even rank over a finite field**: two regular-form classes of the same even
rank over a finite field are equal exactly when they have the same Witt index. The parity
hypothesis cannot be dropped: `⟨1⟩` and `⟨ε⟩` with `ε` a nonsquare both have Witt index zero. -/
theorem eq_iff_rank_eq_and_wittIndex_eq_of_finite {x y : RegularFormClass K} (hx : Even x.rank) :
    x = y ↔ x.rank = y.rank ∧ x.wittIndex = y.wittIndex := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hr, hw⟩ ↦ ?_⟩
  have hxa := x.rank_anisotropicPart_le_two_of_finite
  -- The anisotropic parts have the same rank, which is even and at most two.
  have hya : y.anisotropicPart.rank = x.anisotropicPart.rank := by
    have h := y.rank_eq_two_mul_wittIndex_add
    rw [← hr, ← hw, x.rank_eq_two_mul_wittIndex_add] at h
    omega
  have ha : x.anisotropicPart = y.anisotropicPart := by
    obtain ⟨k, hk⟩ := hx
    rw [x.rank_eq_two_mul_wittIndex_add] at hk
    by_cases h0 : x.anisotropicPart.rank = 0
    · have hy0 : y.anisotropicPart.rank = 0 := by omega
      rw [rank_eq_zero_iff.mp h0, rank_eq_zero_iff.mp hy0]
    · exact eq_of_anisotropic_of_rank_eq_two_of_finite x.anisotropic_anisotropicPart
        y.anisotropic_anisotropicPart (by omega) (by omega)
  rw [x.wittDecomposition, y.wittDecomposition, hw, ha]

end RegularFormClass

end TauCeti

namespace QuadraticForm

open TauCeti

universe u

variable {K : Type u} [Field K] [Finite K] [Invertible (2 : K)]
  {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Classification of regular forms over a finite field** (Lam II.3.5): two regular quadratic
forms on spaces of the same finite dimension over a finite field in which two is invertible are
isometric exactly when they have the same discriminant. -/
theorem equivalent_iff_discr_eq_of_finite (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {R : QuadraticForm K W} (hR : R.Nondegenerate)
    (hdim : Module.finrank K V = Module.finrank K W) :
    Q.Equivalent R ↔
      RegularFormClass.discr (formClass Q hQ) = RegularFormClass.discr (formClass R hR) := by
  rw [← formClass_eq_iff Q hQ R hR, RegularFormClass.eq_iff_rank_eq_and_discr_eq_of_finite,
    rank_formClass, rank_formClass]
  exact and_iff_right hdim

/-- **Regular forms of odd dimension over a finite field are similar**: if `Q` and `R` are regular
quadratic forms on spaces of the same odd dimension over a finite field in which two is invertible,
then `c • Q` is isometric to `R` for some unit `c`. Scaling by `c` multiplies the discriminant by
`c` to the odd power `dim V`, which is `c` modulo squares. -/
theorem exists_units_smul_equivalent_of_odd_finrank (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {R : QuadraticForm K W} (hR : R.Nondegenerate)
    (hdim : Module.finrank K V = Module.finrank K W) (hodd : Odd (Module.finrank K V)) :
    ∃ c : Kˣ, ((c : K) • Q).Equivalent R := by
  obtain ⟨u, hu⟩ : ∃ u : Kˣ, RegularFormClass.discr (formClass Q hQ) = squareClass u :=
    ⟨_, (squareClass_toMul_out _).symm⟩
  obtain ⟨v, hv⟩ : ∃ v : Kˣ, RegularFormClass.discr (formClass R hR) = squareClass v :=
    ⟨_, (squareClass_toMul_out _).symm⟩
  refine ⟨u * v, (equivalent_iff_discr_eq_of_finite _
    ((nondegenerate_smul_iff (u * v).isUnit Q).mpr hQ) hR hdim).mpr ?_⟩
  obtain ⟨k, hk⟩ := hodd
  -- `(2k + 1) • [uv] + [u] = [v]`, because every square class has order dividing two.
  have h2 (g : SquareClassGroup K) : (2 : ℕ) • g = 0 := ZModModule.char_nsmul_eq_zero 2 g
  rw [formClass_smul (u * v) Q hQ, RegularFormClass.discr_mk_rankOne_mul, rank_formClass, hk, hu,
    hv, add_nsmul, mul_nsmul', h2, zero_add, one_nsmul, squareClass_mul, add_comm,
    ← add_assoc, ← two_nsmul, h2, zero_add]

/-- **Forms of odd rank over a finite field are similar**: if `Q` and `R` are quadratic forms on
spaces of the same finite dimension over a finite field in which two is invertible, whose radicals
have the same dimension and whose rank `dim V - dim (radical Q)` is odd, then `c • Q` is isometric
to `R` for some unit `c`. Each form is the zero form on its radical plus a regular form of that
rank, and the regular summands are similar. -/
theorem exists_units_smul_equivalent_of_finrank_radical_eq (Q : QuadraticForm K V)
    (R : QuadraticForm K W) (hdim : Module.finrank K V = Module.finrank K W)
    (hrad : Module.finrank K Q.radical = Module.finrank K R.radical)
    (hodd : Odd (Module.finrank K V - Module.finrank K Q.radical)) :
    ∃ c : Kˣ, ((c : K) • Q).Equivalent R := by
  obtain ⟨C₁, hC₁, hQC, hQe⟩ := exists_equivalent_zero_radical_prod Q
  obtain ⟨C₂, hC₂, hRC, hRe⟩ := exists_equivalent_zero_radical_prod R
  have h₁ := Submodule.finrank_add_eq_of_isCompl hC₁
  have h₂ := Submodule.finrank_add_eq_of_isCompl hC₂
  have hrankC₁ : Module.finrank K C₁ = Module.finrank K V - Module.finrank K Q.radical := by
    omega
  obtain ⟨c, hc⟩ := exists_units_smul_equivalent_of_odd_finrank (Q.restrict C₁) hQC hRC
    (by omega) (by rwa [hrankC₁])
  have hz : (0 : QuadraticForm K Q.radical).Equivalent (0 : QuadraticForm K R.radical) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofFinrankEq _ _ hrad, map_app' := fun _ ↦ rfl }⟩
  refine ⟨c, (hQe.smul (c : K)).trans ?_⟩
  rw [smul_prod, smul_zero]
  exact (hz.prod hc).trans hRe.symm

end QuadraticForm
