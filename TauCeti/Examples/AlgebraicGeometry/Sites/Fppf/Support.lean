/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.KrullDimension.Zero
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
import TauCeti.AlgebraicGeometry.Sites.Fppf.Support.Integral
import TauCeti.RingTheory.Localization.Away.Units

/-!
# Examples: fppf cohomology with supports in low degrees

Let `k` be a field, and let `0` denote the origin of `𝔸¹_k = Spec k[t]`.

* `H⁰_{0}(𝔸¹_k, 𝔾_a) = 0`, although the closed subscheme `Spec k` has `𝔾_a`-sections `k`: sections
  supported in `Z` are not sections over `Z`.
* `H⁰_{0}(𝔸¹_k, 𝔾_m) = 0`, and `ℤ ≃ H¹_{0}(𝔸¹_k, 𝔾_m)`, where `n` corresponds to the class of the
  unit `tⁿ` on the complement of the origin.
* For the closed point `Z` of `T = Spec k[ε]`, `H⁰_Z(T, 𝔾_a) = k[ε]`: the support is a closed
  subset, without a scheme structure.
* For `T = Spec 𝔽_p[t]/(tᵖ)`, `H⁰_T(T, μ_p) = 1 + (t)` has order `p ^ (p - 1)`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Opposite Polynomial TopologicalSpace

namespace TauCeti.AlgebraicGeometry.FppfCohomologyWithSupportExamples

universe u

/-! ### The origin of the affine line -/

section AffineLine

variable (k : Type u) [Field k]

/-- The affine line `Spec k[t]`. -/
noncomputable abbrev affineLine : Scheme.{u} :=
  Spec (.of k[X])

/-- The origin of the affine line, the closed subset `t = 0`. -/
noncomputable def origin : Closeds (affineLine k) :=
  ⟨PrimeSpectrum.zeroLocus {X}, PrimeSpectrum.isClosed_zeroLocus _⟩

/-- The complement of the origin is the basic open subset `D(t)`. -/
lemma compl_origin : (origin k).compl = PrimeSpectrum.basicOpen (X : k[X]) :=
  Opens.ext (PrimeSpectrum.basicOpen_eq_zeroLocus_compl _).symm

/-- The origin is not the whole affine line. -/
lemma origin_ne_top : origin k ≠ ⊤ := by
  intro h
  have hX : (⊥ : PrimeSpectrum k[X]) ∈ PrimeSpectrum.zeroLocus {(X : k[X])} :=
    (Closeds.ext_iff.1 h).ge (Set.mem_univ _)
  rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.asIdeal_bot, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_bot] at hX
  exact X_ne_zero hX

variable {S : Scheme.{u}} (f : affineLine k ⟶ S)

/-- **`H⁰_{0}(𝔸¹_k, 𝔾_a) = 0`.** -/
theorem subsingleton_zero_Ga_affineLine :
    Subsingleton
      (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) (Over.mk f) (origin k) 0) :=
  have : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral (Spec (.of k[X])))
  fppfCohomologyWithSupport.subsingleton_zero_Ga_of_ne_top (Over.mk f) (origin_ne_top k)

/-- **`H⁰_{0}(𝔸¹_k, 𝔾_m) = 0`.** -/
theorem subsingleton_zero_Gm_affineLine :
    Subsingleton
      (fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) (Over.mk f) (origin k) 0) :=
  have : IsIntegral (Over.mk f).left := inferInstanceAs (IsIntegral (Spec (.of k[X])))
  fppfCohomologyWithSupport.subsingleton_zero_Gm_of_ne_top (Over.mk f) (origin_ne_top k)

/-- Restriction of polynomials to functions on the complement of the origin. -/
noncomputable def polynomialRestrict :
    k[X] →+* Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of k[X])).inv ≫ (overOpensι (Over.mk f) (origin k).compl).left.appTop).hom

/-- The functions on the complement of the origin are `k[t, t⁻¹]`. -/
lemma isLocalization_polynomialRestrict :
    letI := (polynomialRestrict k f).toAlgebra
    IsLocalization.Away (X : k[X]) Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤) :=
  Spec.isLocalization_away_of_eq_basicOpen (compl_origin k)

lemma isUnit_polynomialRestrict_X : IsUnit (polynomialRestrict k f X) :=
  letI := (polynomialRestrict k f).toAlgebra
  haveI := isLocalization_polynomialRestrict k f
  IsLocalization.Away.algebraMap_isUnit (X : k[X])

/-- The coordinate `t` as a unit on the complement of the origin. -/
noncomputable def coordinate : Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)ˣ :=
  (isUnit_polynomialRestrict_X k f).unit

@[simp]
lemma val_coordinate :
    (coordinate k f : Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)) =
      polynomialRestrict k f X :=
  (rfl)

/-- A unit on the complement of the origin extends to a unit on `𝔸¹_k` exactly when it is the
restriction of a unit of `k[t]`. -/
private lemma exists_units_map_iff {v : Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)ˣ} :
    (∃ w : Γ((Over.mk f).left, ⊤)ˣ,
        Units.map (overOpensι (Over.mk f) (origin k).compl).left.appTop.hom w = v) ↔
      ∃ w : k[X]ˣ, Units.map (polynomialRestrict k f : k[X] →* _) w = v := by
  let e : k[X]ˣ ≃* Γ((Over.mk f).left, ⊤)ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of k[X])).symm.commRingCatIsoToRingEquiv.toMulEquiv
  have he (w : k[X]ˣ) :
      Units.map (polynomialRestrict k f :
        k[X] →* Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)) w =
      Units.map ((overOpensι (Over.mk f) (origin k).compl).left.appTop.hom :
        Γ((Over.mk f).left, ⊤) →* Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)) (e w) :=
    -- by the definitions of `polynomialRestrict` and `e`, both sides apply `(ΓSpecIso _).inv` and
    -- then `appTop` to the polynomial `w`
    Units.ext rfl
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [he, e.apply_symm_apply, hw]⟩,
    fun ⟨w, hw⟩ ↦ ⟨e w, by rw [← he, hw]⟩⟩

/-- No nontrivial power of the coordinate is the restriction of a unit of `k[t]`. -/
private lemma eq_zero_of_coordinate_zpow_eq {n : ℤ} {w : k[X]ˣ}
    (h : Units.map (polynomialRestrict k f : k[X] →* _) w = coordinate k f ^ n) : n = 0 := by
  let := (polynomialRestrict k f).toAlgebra
  have := isLocalization_polynomialRestrict k f
  have hinj : Function.Injective (polynomialRestrict k f) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := k)))
  -- it is enough to treat natural exponents, replacing `w` by its inverse
  have key (m : ℕ) (w : k[X]ˣ)
      (h : Units.map (polynomialRestrict k f : k[X] →* _) w = coordinate k f ^ m) : m = 0 := by
    have h' : (w : k[X]) = X ^ m := hinj (by simpa using congrArg Units.val h)
    by_contra hm
    exact not_isUnit_X ((isUnit_pow_iff hm).1 (h' ▸ w.isUnit))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using key m w (by simpa using h)
  · simpa using key m w⁻¹ (by rw [map_inv, h, zpow_neg, inv_inv, zpow_natCast])

/-- The homomorphism `ℤ ⟶ H¹_{0}(𝔸¹_k, 𝔾_m)` sending `n` to the class of the unit `tⁿ` on the
complement of the origin. -/
noncomputable def coordinateClassHom :
    ℤ →+ fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) (Over.mk f) (origin k) 1 :=
  (fppfCohomologyWithSupport.unitsδ (Over.mk f) (origin k)).comp
    (zmultiplesHom _ (Additive.ofMul (coordinate k f)))

lemma coordinateClassHom_apply (n : ℤ) :
    coordinateClassHom k f n =
      fppfCohomologyWithSupport.unitsδ (Over.mk f) (origin k)
        (Additive.ofMul (coordinate k f ^ n)) := by
  rw [coordinateClassHom, AddMonoidHom.comp_apply, zmultiplesHom_apply, ofMul_zpow]

/-- The classes of the units `tⁿ` in `H¹_{0}(𝔸¹_k, 𝔾_m)` are pairwise distinct. -/
theorem coordinateClassHom_injective : Function.Injective (coordinateClassHom k f) := by
  refine (injective_iff_map_eq_zero _).2 fun n hn ↦ ?_
  rw [coordinateClassHom_apply, fppfCohomologyWithSupport.unitsδ_eq_zero_iff] at hn
  obtain ⟨w, hw⟩ := (exists_units_map_iff k f).1 hn
  exact eq_zero_of_coordinate_zpow_eq k f hw

/-- **`H¹_{0}(𝔸¹_k, 𝔾_m) = ℤ`**, generated by the class of the coordinate, since every line bundle
on `𝔸¹_k` is trivial. -/
theorem coordinateClassHom_bijective : Function.Bijective (coordinateClassHom k f) := by
  refine ⟨coordinateClassHom_injective k f, fun x ↦ ?_⟩
  have : Subsingleton (LineBundleClass (Over.mk f).left) :=
    LineBundleClass.subsingleton_spec (R := k[X])
  have := (subsingleton_fppfCohomology_Gm_one_iff (Over.mk f)).2 this
  obtain ⟨v, rfl⟩ := fppfCohomologyWithSupport.unitsδ_surjective x
  let := (polynomialRestrict k f).toAlgebra
  have := isLocalization_polynomialRestrict k f
  obtain ⟨w, n, hv⟩ := IsLocalization.Away.exists_unit_mul_zpow_of_prime (X : k[X]) prime_X
    (IsRegular.of_ne_zero X_ne_zero).left v.toMul
  refine ⟨n, ?_⟩
  have hw :=
    (fppfCohomologyWithSupport.unitsδ_eq_zero_iff).2 ((exists_units_map_iff k f).2 ⟨w, rfl⟩)
  -- rewrite `hv` in terms of `polynomialRestrict` and `coordinate`
  have ha : algebraMap k[X] Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤) =
      polynomialRestrict k f := RingHom.algebraMap_toAlgebra _
  have hc : (IsLocalization.Away.algebraMap_isUnit
      (S := Γ((overOpens (Over.mk f) (origin k).compl).left, ⊤)) (X : k[X])).unit =
      coordinate k f := Units.ext (by rw [IsUnit.unit_spec, val_coordinate, ha])
  rw [hc, ha, RingHom.toMonoidHom_eq_coe] at hv
  rw [coordinateClassHom_apply, ← zero_add (fppfCohomologyWithSupport.unitsδ _ _ _), ← hw,
    ← map_add, ← ofMul_mul, ← hv, ofMul_toMul]

/-- The isomorphism `ℤ ≃ H¹_{0}(𝔸¹_k, 𝔾_m)` sending `n` to the class of the unit `tⁿ`. -/
noncomputable def coordinateClassEquiv :
    ℤ ≃+ fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) (Over.mk f) (origin k) 1 :=
  AddEquiv.ofBijective _ (coordinateClassHom_bijective k f)

@[simp↓]
lemma coordinateClassEquiv_apply (n : ℤ) :
    coordinateClassEquiv k f n = coordinateClassHom k f n :=
  (rfl)

end AffineLine

/-! ### The closed point of a local Artinian scheme -/

section Artinian

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The closed point of the spectrum of a local ring, as a closed subset. -/
noncomputable def closedPointCloseds : Closeds (Spec (.of R)) :=
  ⟨{IsLocalRing.closedPoint R}, IsLocalRing.isClosed_singleton_closedPoint R⟩

/-- The spectrum of a local ring of dimension zero is its closed point. -/
lemma closedPointCloseds_eq_top [Ring.KrullDimLE 0 R] : closedPointCloseds R = ⊤ :=
  Closeds.ext (Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (α := PrimeSpectrum R) x _)

/-- **`H⁰_Z(Spec R, 𝔾_a) = R`** for the closed point `Z` of a local ring `R` of dimension zero,
whose complement is empty. -/
noncomputable def zeroGaEquivOfKrullDimLEZero [Ring.KrullDimLE 0 R] {S : Scheme.{u}}
    (f : Spec (.of R) ⟶ S) :
    fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) (Over.mk f) (closedPointCloseds R) 0 ≃+
      ULift.{u + 1} R :=
  (AddEquiv.ofBijective _ (fppfCohomologyWithSupport.toFppfCohomology_bijective_of_eq_top
      (closedPointCloseds_eq_top R) 0)).trans
    ((fppfCohomology.zeroEquivFppfSheafLift _ _).trans
      (AddEquiv.ulift.trans ((gaObjSpecEquiv _ (.of R) _).trans AddEquiv.ulift.symm)))

/-- `zeroGaEquivOfKrullDimLEZero` sends a class to the element of `R` given by its underlying
function on `Spec R`. -/
lemma down_zeroGaEquivOfKrullDimLEZero_apply [Ring.KrullDimLE 0 R] {S : Scheme.{u}}
    (f : Spec (.of R) ⟶ S)
    (x : fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) (Over.mk f)
      (closedPointCloseds R) 0) :
    (zeroGaEquivOfKrullDimLEZero R f x).down =
      (Scheme.ΓSpecIso (.of R)).hom (fppfCohomology.zeroEquivFppfSheafLift (Ga S) (Over.mk f)
        (fppfCohomologyWithSupport.toFppfCohomology _ _ _ 0 x)).down :=
  -- the other equivalences in the composite only change the universe or forget the support
  gaObjSpecEquiv_apply S (.of R) f _

/-- **Supports depend only on the closed set.** For the closed point `Z` of `T = Spec k[ε]`,
`H⁰_Z(T, 𝔾_a)` is `k[ε]`, and not `k`. -/
noncomputable def zeroGaDualNumberEquiv (k : Type u) [Field k] {S : Scheme.{u}}
    (f : Spec (.of (DualNumber k)) ⟶ S) :
    fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) (Over.mk f)
      (closedPointCloseds (DualNumber k)) 0 ≃+ ULift.{u + 1} (DualNumber k) :=
  zeroGaEquivOfKrullDimLEZero (DualNumber k) f

/-- `zeroGaDualNumberEquiv` sends a class to the dual number given by its underlying function on
`Spec k[ε]`. -/
lemma down_zeroGaDualNumberEquiv_apply (k : Type u) [Field k] {S : Scheme.{u}}
    (f : Spec (.of (DualNumber k)) ⟶ S)
    (x : fppfCohomologyWithSupport ((fppfSheafLift S).obj (Ga S)) (Over.mk f)
      (closedPointCloseds (DualNumber k)) 0) :
    (zeroGaDualNumberEquiv k f x).down =
      (Scheme.ΓSpecIso (.of (DualNumber k))).hom
        (fppfCohomology.zeroEquivFppfSheafLift (Ga S) (Over.mk f)
          (fppfCohomologyWithSupport.toFppfCohomology _ _ _ 0 x)).down :=
  -- `zeroGaDualNumberEquiv` is by definition the case `R = k[ε]`
  down_zeroGaEquivOfKrullDimLEZero_apply (DualNumber k) f x

end Artinian

/-! ### Roots of unity on a nonreduced scheme -/

section RootsOfUnity

variable (p : ℕ) [Fact p.Prime]

/-- The truncated polynomial ring `𝔽_p[t]/(tᵖ)`. -/
abbrev TruncatedPolynomial : Type :=
  (ZMod p)[X] ⧸ Ideal.span {(X : (ZMod p)[X]) ^ p}

/-- The `p`-th power of a truncated polynomial is its constant coefficient. -/
lemma mk_pow_char (g : (ZMod p)[X]) :
    (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p}) g) ^ p =
      Ideal.Quotient.mk _ (C (g.coeff 0)) := by
  rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := g)
  have h := congrArg (expand (ZMod p) p) hq
  rw [map_sub, map_mul, expand_C, expand_X, ZMod.expand_card] at h
  exact ⟨_, h⟩

/-- The constant coefficient `𝔽_p[t]/(tᵖ) → 𝔽_p`. -/
noncomputable def constantCoeff : TruncatedPolynomial p →+* ZMod p :=
  Ideal.Quotient.lift _ Polynomial.constantCoeff fun g hg ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hg
    simp [(Fact.out : p.Prime).ne_zero.symm]

@[simp]
lemma constantCoeff_mk (g : (ZMod p)[X]) :
    constantCoeff p (Ideal.Quotient.mk _ g) = g.coeff 0 := by
  rw [constantCoeff, Ideal.Quotient.lift_mk, constantCoeff_apply]

/-- A truncated polynomial is a `p`-th root of unity exactly when its constant coefficient is `1`.
-/
lemma pow_eq_one_iff_constantCoeff_eq_one (x : TruncatedPolynomial p) :
    x ^ p = 1 ↔ constantCoeff p x = 1 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mk_pow_char, constantCoeff_mk]
  refine ⟨fun h ↦ by simpa using congrArg (constantCoeff p) h, fun h ↦ by simp [h]⟩

/-- **`μ_p(𝔽_p[t]/(tᵖ)) = 1 + (t)`.** -/
theorem pow_eq_one_iff_sub_one_mem (x : TruncatedPolynomial p) :
    x ^ p = 1 ↔ x - 1 ∈ Ideal.span {(Ideal.Quotient.mk _ X : TruncatedPolynomial p)} := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [pow_eq_one_iff_constantCoeff_eq_one, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hX : X ∣ g - 1 := X_dvd_iff.2 (by simpa [sub_eq_zero] using h)
    simpa using map_dvd (Ideal.Quotient.mk (Ideal.span {(X : (ZMod p)[X]) ^ p})) hX
  · intro h
    simpa [sub_eq_zero] using map_dvd (constantCoeff p) h

/-- The `p`-th roots of unity in `𝔽_p[t]/(tᵖ)` are the `1 + y` with `y` of constant
coefficient zero. -/
private noncomputable def rootsOfUnityEquivKer :
    rootsOfUnity p (TruncatedPolynomial p) ≃ (constantCoeff p).toAddMonoidHom.ker where
  toFun ζ := ⟨((ζ : (TruncatedPolynomial p)ˣ) : TruncatedPolynomial p) - 1, by
    have h := (pow_eq_one_iff_constantCoeff_eq_one p _).1
      (congrArg Units.val ((mem_rootsOfUnity p _).1 ζ.property))
    exact AddMonoidHom.mem_ker.2 (by simpa [sub_eq_zero] using h)⟩
  invFun y :=
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rootsOfUnity.mkOfPowEq (1 + (y : TruncatedPolynomial p))
      ((pow_eq_one_iff_constantCoeff_eq_one p _).2 (by
        have h : constantCoeff p y = 0 := AddMonoidHom.mem_ker.1 y.property
        rw [map_add, map_one, h, add_zero]))
  left_inv ζ := by
    ext
    simp
  right_inv y := by
    ext
    simp

/-- The group `μ_p(𝔽_p[t]/(tᵖ))` has order `p ^ (p - 1)`. -/
theorem card_rootsOfUnity_truncatedPolynomial :
    Nat.card (rootsOfUnity p (TruncatedPolynomial p)) = p ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (TruncatedPolynomial p) = p ^ p := by
    have : Module.Finite (ZMod p) (TruncatedPolynomial p) :=
      (monic_X_pow p).finite_quotient
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), finrank_quotient_span_eq_natDegree,
      natDegree_X_pow, Nat.card_zmod]
  have hrange : (constantCoeff p).toAddMonoidHom.range = ⊤ :=
    AddMonoidHom.range_eq_top.2 fun a ↦ ⟨Ideal.Quotient.mk _ (C a), by simp⟩
  have h := AddSubgroup.card_mul_index (constantCoeff p).toAddMonoidHom.ker
  rw [AddSubgroup.index_ker, hrange, AddSubgroup.card_top, Nat.card_zmod, hcard,
    ← Nat.card_congr (rootsOfUnityEquivKer p)] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos (h.trans (pow_sub_one_mul hp.ne_zero p).symm)

/-- **`H⁰_T(T, μ_p) = μ_p(𝔽_p[t]/(tᵖ))`** for `T = Spec 𝔽_p[t]/(tᵖ)` and full support. -/
noncomputable def zeroMuTruncatedPolynomialEquiv {S : Scheme.{0}}
    (f : Spec (.of (TruncatedPolynomial p)) ⟶ S) :
    fppfCohomologyWithSupport ((fppfSheafLift S).obj (mu S p)) (Over.mk f) ⊤ 0 ≃+
      ULift.{1} (Additive (rootsOfUnity p (TruncatedPolynomial p))) :=
  (fppfCohomologyWithSupport.topAddEquiv _ (Over.mk f) 0).trans
    ((fppfCohomology.zeroEquivFppfSheafLift _ _).trans
      (AddEquiv.ulift.trans
        ((muObjSpecEquiv _ p (.of (TruncatedPolynomial p)) _).trans AddEquiv.ulift.symm)))

omit [Fact p.Prime] in
/-- `zeroMuTruncatedPolynomialEquiv` sends a class to the root of unity given by its underlying
function on `Spec 𝔽_p[t]/(tᵖ)`. -/
lemma coe_zeroMuTruncatedPolynomialEquiv_apply {S : Scheme.{0}}
    (f : Spec (.of (TruncatedPolynomial p)) ⟶ S)
    (x : fppfCohomologyWithSupport ((fppfSheafLift S).obj (mu S p)) (Over.mk f) ⊤ 0) :
    (((zeroMuTruncatedPolynomialEquiv p f x).down.toMul : (TruncatedPolynomial p)ˣ) :
        TruncatedPolynomial p) =
      (Scheme.ΓSpecIso (.of (TruncatedPolynomial p))).hom
        ((Additive.toMul (α := rootsOfUnity p Γ(Spec (.of (TruncatedPolynomial p)), ⊤))
          (fppfCohomology.zeroEquivFppfSheafLift (mu S p) (Over.mk f)
            (fppfCohomologyWithSupport.toFppfCohomology _ _ _ 0 x)).down :
              Γ(Spec (.of (TruncatedPolynomial p)), ⊤)ˣ) :
                Γ(Spec (.of (TruncatedPolynomial p)), ⊤)) := by
  rw [← fppfCohomologyWithSupport.topAddEquiv_apply]
  -- the remaining equivalences in the composite only change the universe
  exact coe_muObjSpecEquiv_apply S p (.of (TruncatedPolynomial p)) f _

/-- For `T = Spec 𝔽_p[t]/(tᵖ)`, the group `H⁰_T(T, μ_p)` has order `p ^ (p - 1)`, although `μ_p` has
no nontrivial sections over a reduced scheme of characteristic `p`. -/
theorem card_zero_mu_truncatedPolynomial {S : Scheme.{0}}
    (f : Spec (.of (TruncatedPolynomial p)) ⟶ S) :
    Nat.card (fppfCohomologyWithSupport ((fppfSheafLift S).obj (mu S p)) (Over.mk f) ⊤ 0) =
      p ^ (p - 1) := by
  rw [Nat.card_congr (zeroMuTruncatedPolynomialEquiv p f).toEquiv, Nat.card_ulift]
  exact card_rootsOfUnity_truncatedPolynomial p

end RootsOfUnity

end TauCeti.AlgebraicGeometry.FppfCohomologyWithSupportExamples
