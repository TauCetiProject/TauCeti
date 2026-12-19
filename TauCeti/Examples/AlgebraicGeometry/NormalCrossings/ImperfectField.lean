/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.NormalCrossings.AlgebraicChart
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings

/-!
# Normal crossings versus relative normal crossings over imperfect fields

Over an imperfect field `k` of characteristic `p > 0` with `a ∈ k` not a `p`-th power,
`V(X^p - a) ⊂ 𝔸¹_k` is absolute strict normal crossings, yet `d(X^p - a) = 0` in `Ω¹_{k[X]/k}`
and base change to `k[T]/(T^p - a)` yields non-reduced `V((X - T)^p)`, so it is not relative
normal crossings over `Spec k`, unlike `V(X)`. The instance `k = 𝔽_p(X)` is verified below.
-/

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Examples.NormalCrossings

universe u
variable {k : Type u} [Field k]

/-- The structure morphism `𝔸¹_k = Spec k[X] ⟶ Spec k`. -/
noncomputable abbrev affineLineToSpec (k : Type u) [Field k] :
    Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))

/-- The closed subscheme `V(X^p - a) ⊂ 𝔸¹_k`. -/
noncomputable abbrev powSubCDivisor (p : ℕ) (a : k) : (Spec (.of (Polynomial k))).IdealSheafData :=
  ofIdealSpec (R := .of (Polynomial k)) (Ideal.span {Polynomial.X ^ p - Polynomial.C a})

/-- `V(X^p - a)` is absolute strict normal crossings when `a` has no `p`-th root in `k`. -/
theorem isStrictNormalCrossings_powSubC {p : ℕ} (hp : p.Prime) {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) : (powSubCDivisor p a).IsStrictNormalCrossings := by
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ p - Polynomial.C a}
  have hirr := irreducible_X_pow_sub_C_of_prime hp ha
  have hmax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let pt : PrimeSpectrum (Polynomial k) := ⟨I, hmax.isPrime⟩
  have hI_ne : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using hirr.ne_zero
  have hpt : ∀ x ∈ (powSubCDivisor p a).support, x = pt := fun x hx ↦ by
    rw [← SetLike.mem_coe, powSubCDivisor, ofIdealSpec, coe_support_ofIdealTop, Spec_zeroLocus,
      ← Ideal.coe_comap, Ideal.comap_map_of_bijective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)] at hx
    exact PrimeSpectrum.ext (hmax.eq_of_le x.isPrime.ne_top hx).symm
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k) hI_ne
    (Localization.AtPrime pt.asIdeal)
  let e_st := (Spec.stalkIso (.of (Polynomial k)) pt).commRingCatIsoToRingEquiv
  have hsub_pt (y : (powSubCDivisor p a).subscheme) : (powSubCDivisor p a).subschemeι y = pt :=
    hpt _ (by rw [← SetLike.mem_coe, ← (powSubCDivisor p a).range_subschemeι]; exact ⟨y, rfl⟩)
  have hsub_field (y : (powSubCDivisor p a).subscheme) :
      IsField ((powSubCDivisor p a).subscheme.presheaf.stalk y) := by
    have hst := (powSubCDivisor p a).stalkQuotientStalkIdealEquiv y
    rw [hsub_pt y, stalkIdeal_ofIdealTop_map_ΓSpecIso_inv] at hst
    have : (I.map (algebraMap (Polynomial k) (Localization.AtPrime pt.asIdeal))).IsMaximal := by
      rw [Localization.AtPrime.map_eq_maximalIdeal]; exact IsLocalRing.maximalIdeal.isMaximal _
    exact MulEquiv.isField (Ideal.Quotient.field _).toIsField
      ((Ideal.quotientEquiv _ _ e_st.symm rfl).trans hst).symm.toMulEquiv
  have := LocallyOfFiniteType.isLocallyNoetherian (powSubCDivisor p a).subschemeι
  have : TauCeti.AlgebraicGeometry.IsRegular (powSubCDivisor p a).subscheme :=
    ⟨fun y ↦ by let := (hsub_field y).toField; infer_instance⟩
  exact isStrictNormalCrossings_of_isRegular
    (fun x hx ↦ hpt x hx ▸ IsRegularLocalRing.of_ringEquiv e_st.symm) fun y ↦ by
      rw [hsub_pt y, (ringKrullDim_eq_of_ringEquiv e_st).trans
        (IsDiscreteValuationRing.ringKrullDim_eq_one _),
        ringKrullDim_eq_zero_of_isField (hsub_field y), zero_add]

/-- In characteristic `p`, `d(X^p - a) = 0` in `Ω¹_{k[X]/k}`. -/
theorem kaehlerDifferential_powSubC_eq_zero {p : ℕ} [CharP k p] (a : k) :
    KaehlerDifferential.D k (Polynomial k) (Polynomial.X ^ p - Polynomial.C a) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, ← Polynomial.algebraMap_eq, Derivation.map_algebraMap,
    sub_zero, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

/-- Base-changing `V(X^p - a)` to `k[T]/(T^p - a)` yields a non-reduced subscheme. -/
theorem not_isReduced_baseChange_powSubC {p : ℕ} (hp : p.Prime) [CharP k p] {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) :
    let P : Polynomial k := Polynomial.X ^ p - Polynomial.C a
    let g : Spec (.of (AdjoinRoot P)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))
    ¬ IsReduced ((powSubCDivisor p a).comap (pullback.fst (affineLineToSpec k) g)).subscheme := by
  intro P g hred
  have hfield := AdjoinRoot.isField_iff_irreducible.mpr (irreducible_X_pow_sub_C_of_prime hp ha)
  have : Nontrivial (AdjoinRoot P) := hfield.nontrivial; let := Polynomial.algebra k (AdjoinRoot P)
  have hpb : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (Polynomial (AdjoinRoot P)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (AdjoinRoot P) (Polynomial (AdjoinRoot P)))))
      (affineLineToSpec k) g := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k (AdjoinRoot P) _ _)).flip
  let J : Ideal (CommRingCat.of (Polynomial (AdjoinRoot P))) := Ideal.span {P.map (AdjoinRoot.of P)}
  have hcomap : ((powSubCDivisor p a).comap (pullback.fst (affineLineToSpec k) g)).comap
      hpb.isoPullback.hom = ofIdealSpec J := by
    rw [← comap_comp, hpb.isoPullback_hom_fst, powSubCDivisor, comap_ofIdealSpec,
      Ideal.map_span, Set.image_singleton]; rfl
  let v := subschemeMap (ofIdealSpec J) _ hpb.isoPullback.hom (le_map_iff_comap_le.mpr hcomap.le)
  have : IsIso v := ((powSubCDivisor p a).comap _).isIso_subschemeMap_of_comap_eq _ hcomap
    (by rw [Set.range_eq_univ.mpr hpb.isoPullback.hom.surjective]; exact Set.subset_univ _)
  have := isReduced_of_isOpenImmersion (f := v)
  have hrad := ((ofIdealSpec J).isReduced_subscheme_iff_isRadical_ideal.mp inferInstance)
    ⟨⊤, isAffineOpen_top _⟩
  rw [ofIdealSpec, ofIdealTop_ideal, show (Spec _).presheaf.map (homOfLE le_top).op = 𝟙 _
    from by simp, CommRingCat.hom_id, Ideal.map_id] at hrad
  have hJrad : J.IsRadical := Ideal.comap_map_of_bijective (Scheme.ΓSpecIso _).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv) (I := J) ▸ hrad.comap _
  have : CharP (AdjoinRoot P) p := charP_of_injective_ringHom (AdjoinRoot.of P).injective p
  have : Fact p.Prime := ⟨hp⟩; have : IsDomain (AdjoinRoot P) := hfield.isDomain
  have hroot : AdjoinRoot.root P ^ p = AdjoinRoot.of P a :=
    sub_eq_zero.mp (by simpa [P] using AdjoinRoot.eval₂_root P)
  have hfac : P.map (AdjoinRoot.of P) = (Polynomial.X - Polynomial.C (AdjoinRoot.root P)) ^ p := by
    rw [sub_pow_char]; simp [P, ← map_pow, hroot]
  have hmem : Polynomial.X - Polynomial.C (AdjoinRoot.root P) ∈ J :=
    hJrad ⟨p, by rw [← hfac]; exact Ideal.subset_span rfl⟩
  rw [show J = Ideal.span {P.map (AdjoinRoot.of P)} from rfl,
    Ideal.mem_span_singleton, hfac] at hmem
  have hle := Polynomial.natDegree_le_of_dvd hmem (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
  exact not_lt_of_ge hle hp.one_lt

/-- `V(X^p - a)` is not a relative normal crossings divisor over `Spec k`. -/
theorem not_isRelativeNormalCrossings_powSubC {p : ℕ} (hp : p.Prime) [CharP k p] {a : k}
    (ha : ∀ b : k, b ^ p ≠ a) :
    ¬ (powSubCDivisor p a).IsRelativeNormalCrossings (affineLineToSpec k) := fun hD ↦ by
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.C a
  let : Field (AdjoinRoot P) :=
    (AdjoinRoot.isField_iff_irreducible.mpr (irreducible_X_pow_sub_C_of_prime hp ha)).toField
  let g := Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))
  let : (pullback (affineLineToSpec k) g).Over (Spec (.of (AdjoinRoot P))) := ⟨pullback.snd _ _⟩
  exact not_isReduced_baseChange_powSubC hp ha (IsRelativeNormalCrossings.isReduced
    (X := pullback (affineLineToSpec k) g) (k := AdjoinRoot P) (hD.baseChange g))

/-- `V(X)` is a relative strict normal crossings divisor on `𝔸¹_k` over `Spec k`. -/
theorem isRelativeStrictNormalCrossings_origin :
    (ofIdealSpec (R := .of (Polynomial k))
      (Ideal.span {Polynomial.X})).IsRelativeStrictNormalCrossings (affineLineToSpec k) :=
  let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  TauCeti.SmoothPair.AlgebraicChart.isRelativeStrictNormalCrossings
    (K := k) (R := .of (Polynomial k)) (σ := Polynomial.C) (I := Ideal.span {Polynomial.X})
    { n := 1, r := 1, le := le_rfl, coord := e.toRingHom
      coord_comp_C := RingHom.ext fun a ↦ e.commutes a
      etale := RingHom.Etale.of_bijective e.bijective
      ideal_eq := by simp only [Fin.prod_univ_one]; congr 2; ext n; simp [e, MvPolynomial.X,
        Polynomial.coeff_X] }

/-- The indeterminate `X` is not a `p`-th power in `𝔽_p(X)`. -/
theorem pow_ne_ratFunc_X (p : ℕ) [Fact p.Prime] (b : RatFunc (ZMod p)) :
    b ^ p ≠ RatFunc.X := fun h ↦ by
  have hp : p.Prime := Fact.out
  have hb : b ≠ 0 := fun hb0 ↦ RatFunc.X_ne_zero (by simpa [hb0, hp.ne_zero] using h.symm)
  have hpow : ∀ n : ℕ, (b ^ n).intDegree = n * b.intDegree := fun n ↦ by induction n with
    | zero => simp [RatFunc.intDegree_one]
    | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hb) hb, ih]; push_cast; ring
  exact hp.not_dvd_one (Int.ofNat_dvd.mp ⟨b.intDegree, by
    rw [← hpow p, h, RatFunc.intDegree_X, Nat.cast_one]⟩)

/-- `k = 𝔽_p(X)` separates strict normal crossings (`V(Y^p - X)`) from relative ones (`V(Y)`). -/
theorem imperfectField_ratFunc_check (p : ℕ) [Fact p.Prime] :
    (powSubCDivisor p (RatFunc.X : RatFunc (ZMod p))).IsStrictNormalCrossings ∧
    ¬ (powSubCDivisor p (RatFunc.X : RatFunc (ZMod p))).IsRelativeNormalCrossings
        (affineLineToSpec (RatFunc (ZMod p))) ∧
    (ofIdealSpec (R := .of (Polynomial (RatFunc (ZMod p))))
      (Ideal.span {Polynomial.X})).IsRelativeStrictNormalCrossings
        (affineLineToSpec (RatFunc (ZMod p))) :=
  ⟨isStrictNormalCrossings_powSubC Fact.out (pow_ne_ratFunc_X p),
   not_isRelativeNormalCrossings_powSubC Fact.out (pow_ne_ratFunc_X p),
   isRelativeStrictNormalCrossings_origin⟩

end TauCeti.Examples.NormalCrossings
