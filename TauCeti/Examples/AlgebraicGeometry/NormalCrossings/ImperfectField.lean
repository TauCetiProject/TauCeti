/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.NormalCrossings.AlgebraicChart
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.NormalCrossings.AffineLine
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
import TauCeti.FieldTheory.RatFunc.Valuation

/-!
# Normal crossings versus relative normal crossings over imperfect fields

Over an imperfect field `k` of characteristic `p > 0` with `a ∈ k` not a `p`-th power,
`V(X^p - a) ⊂ 𝔸¹_k` is absolute strict normal crossings, yet `d(X^p - a) = 0` in `Ω¹_{k[X]/k}`
and base change to any extension with a root `b` yields non-reduced `V((X - b)^p)`,
so it is not relative
normal crossings over `Spec k`, unlike `V(X)`. The instance `k = 𝔽_p(X)` is verified below.
-/

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Examples.NormalCrossings

open scoped Polynomial

universe u
variable {k : Type u} [Field k]


/-- The closed subscheme `V(X^p - a) ⊂ 𝔸¹_k`. -/
noncomputable abbrev xPowSubCDivisor (p : ℕ) (a : k) : (Spec (.of (Polynomial k))).IdealSheafData :=
  ofIdealSpec (R := .of (Polynomial k)) (Ideal.span {Polynomial.X ^ p - Polynomial.C a})

/-- `V(X^p - a)` is absolute strict normal crossings when `a` has no `p`-th root in `k`. -/
theorem isStrictNormalCrossings_xPowSubCDivisor {p : ℕ} (hp : p.Prime) {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) : (xPowSubCDivisor p a).IsStrictNormalCrossings := by
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ p - Polynomial.C a}
  have : I.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_pow_sub_C_of_prime hp ha)
  exact isStrictNormalCrossings_ofIdealSpec_polynomial I

/-- The pullback of `V(X^p - a)` to any extension containing a root is non-reduced. -/
theorem not_isReduced_baseChange_xPowSubCDivisor {p : ℕ} (hp : p.Prime) [CharP k p] {a : k}
    {L : Type u} [Field L] [Algebra k L] {b : L} (hroot : b ^ p = algebraMap k L a) :
    ¬ IsReduced ((xPowSubCDivisor p a).comap
      (pullback.fst (Spec.algebraMap k k[X]) (Spec.algebraMap k L))).subscheme := by
  intro hred
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.C a
  let g := Spec.algebraMap k L
  have hpb := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k L
  let J : Ideal (CommRingCat.of (Polynomial L)) := Ideal.span {P.map (algebraMap k L)}
  have hcomap : ((xPowSubCDivisor p a).comap (pullback.fst (Spec.algebraMap k k[X]) g)).comap
      hpb.isoPullback.hom = ofIdealSpec J := by
    rw [← comap_comp, hpb.isoPullback_hom_fst, xPowSubCDivisor, comap_ofIdealSpec,
      Ideal.map_span, Set.image_singleton]
    simp only [J, CommRingCat.hom_ofHom, Polynomial.coe_mapRingHom, P]
  let v := subschemeMap (ofIdealSpec J) _ hpb.isoPullback.hom (le_map_iff_comap_le.mpr hcomap.le)
  have : IsIso v := ((xPowSubCDivisor p a).comap _).isIso_subschemeMap_of_comap_eq _ hcomap
    (by rw [Set.range_eq_univ.mpr hpb.isoPullback.hom.surjective]; exact Set.subset_univ _)
  have := isReduced_of_isOpenImmersion (f := v)
  have hrad := ((ofIdealSpec J).isReduced_subscheme_iff_isRadical_ideal.mp inferInstance)
    ⟨⊤, isAffineOpen_top _⟩
  rw [ofIdealSpec, ofIdealTop_ideal, show (Spec _).presheaf.map (homOfLE le_top).op = 𝟙 _
    from by simp, CommRingCat.hom_id, Ideal.map_id] at hrad
  have hJrad : J.IsRadical := Ideal.comap_map_of_bijective (Scheme.ΓSpecIso _).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv) (I := J) ▸ hrad.comap _
  have : CharP L p := charP_of_injective_ringHom (algebraMap k L).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hfac : P.map (algebraMap k L) = (Polynomial.X - Polynomial.C b) ^ p :=
    Polynomial.map_X_pow_sub_C_eq_X_sub_C_pow p hroot
  have hmem : Polynomial.X - Polynomial.C b ∈ J :=
    hJrad ⟨p, by rw [← hfac]; exact Ideal.subset_span rfl⟩
  dsimp only [J] at hmem
  rw [Ideal.mem_span_singleton, hfac] at hmem
  have hle := Polynomial.natDegree_le_of_dvd hmem (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
  exact not_lt_of_ge hle hp.one_lt

/-- `V(X^p - a)` is not a relative normal crossings divisor over `Spec k`. -/
theorem not_isRelativeNormalCrossings_xPowSubCDivisor {p : ℕ} (hp : p.Prime) [CharP k p] {a : k} :
    ¬ (xPowSubCDivisor p a).IsRelativeNormalCrossings (Spec.algebraMap k k[X]) := fun hD ↦ by
  let L := AlgebraicClosure k
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k L a) hp.pos
  let g := Spec.algebraMap k L
  let : (pullback (Spec.algebraMap k k[X]) g).Over (Spec (.of L)) := ⟨pullback.snd _ _⟩
  exact not_isReduced_baseChange_xPowSubCDivisor hp hb (IsRelativeNormalCrossings.isReduced
    (X := pullback (Spec.algebraMap k k[X]) g) (k := L) (hD.baseChange g))

/-- `V(X)` is a relative strict normal crossings divisor on `𝔸¹_k` over `Spec k`. -/
theorem isRelativeStrictNormalCrossings_origin :
    (ofIdealSpec (R := .of (Polynomial k))
      (Ideal.span {Polynomial.X})).IsRelativeStrictNormalCrossings (Spec.algebraMap k k[X]) :=
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  TauCeti.SmoothPair.AlgebraicChart.isRelativeStrictNormalCrossings
    (K := k) (R := .of (Polynomial k)) (σ := Polynomial.C) (I := Ideal.span {Polynomial.X})
    { n := 1, r := 1, le := le_rfl, coord := e.toRingHom
      coord_comp_C := RingHom.ext fun a ↦ e.commutes a
      etale := RingHom.Etale.of_bijective e.bijective
      ideal_eq := by simp only [Fin.prod_univ_one]; congr 2; simp [e] }

/-- `k = 𝔽_p(X)` separates strict normal crossings (`V(Y^p - X)`) from relative ones (`V(Y)`). -/
theorem isStrictNormalCrossings_and_not_isRelativeNormalCrossings_xPowSubCDivisor_ratFunc
    (p : ℕ) [Fact p.Prime] :
    (xPowSubCDivisor p (RatFunc.X : RatFunc (ZMod p))).IsStrictNormalCrossings ∧
    ¬ (xPowSubCDivisor p (RatFunc.X : RatFunc (ZMod p))).IsRelativeNormalCrossings
        (Spec.algebraMap (RatFunc (ZMod p)) (Polynomial (RatFunc (ZMod p)))) ∧
    (ofIdealSpec (R := .of (Polynomial (RatFunc (ZMod p))))
      (Ideal.span {Polynomial.X})).IsRelativeStrictNormalCrossings
        (Spec.algebraMap (RatFunc (ZMod p)) (Polynomial (RatFunc (ZMod p)))) :=
  ⟨isStrictNormalCrossings_xPowSubCDivisor Fact.out
     (TauCeti.ratFunc_pow_ne_X (Fact.out : p.Prime).one_lt),
   not_isRelativeNormalCrossings_xPowSubCDivisor Fact.out,
   isRelativeStrictNormalCrossings_origin⟩

end TauCeti.Examples.NormalCrossings
