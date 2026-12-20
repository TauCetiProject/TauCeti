/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.AlgebraicGeometry.Restrict
public import TauCeti.Algebra.Group.UniqueProds.TorsionFree
public import TauCeti.Algebra.MonoidAlgebra.TorusMutation
public import TauCeti.Algebra.MonoidAlgebra.TropicalMutation
public import TauCeti.AlgebraicGeometry.Birational.FunctionField.Basic
public import TauCeti.AlgebraicGeometry.Birational.PartialIso
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic
public import TauCeti.RingTheory.Localization.Away.FractionRing

import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Mutation overlaps of cluster tori

A weighted unfrozen vector defines exchange binomials and integer weights on the
character lattices of the `A` and `X` tori. Evaluation at the weighted vector
gives the weight on the dual lattice. Pairing with the weighted vector by the
skew form gives the weight on the original lattice. Each weight annihilates its
exchange exponent by alternation. The resulting principal-open isomorphisms
are defined over any commutative ring, including when the overlap is empty.
When the group algebra is a domain and the exchange binomial is nonzero, the pullbacks
on the function fields extend the pullbacks on the dense exchange opens. Pulling back the
valuation of a weight on the characters along the rational mutation gives the valuation of the
tropical mutation of that weight
(`TauCeti.fractionWeightValuation_torusMutationPartialIso_functionFieldMap`).

The character formulas follow Gross, Hacking and Keel,
[*Birational geometry of cluster algebras*](https://arxiv.org/abs/1309.2573), (2.5) and (2.6).
The tropical mutation is that of Hacking and Keel, *Mirror symmetry and cluster algebras*,
Proc. ICM 2018, Example 3-10.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped AddMonoidAlgebra

namespace TauCeti

universe u

variable (R : Type u) [CommRing R] {L : Type u} [AddCommGroup L]

/-- The isomorphism from the open `D(1 + z^v)` to `D(1 + z^(-v))` on the two tori,
whose pullback multiplies each character by the exchange factor to its weight. -/
noncomputable def torusMutationOpenIso (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    (Scheme.Opens.toScheme (X := Spec (.of R[L]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R v))) ≅
    (Scheme.Opens.toScheme (X := Spec (.of R[L]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R (-v)))) :=
  basicOpenIsoSpecAway (R := .of R[L]) (torusExchangeFactor R v) ≪≫
    (Scheme.Spec.mapIso (torusMutationPullback R v w hv).toRingEquiv.toCommRingCatIso.op ≪≫
      (basicOpenIsoSpecAway (R := .of R[L]) (torusExchangeFactor R (-v))).symm)

/-- Under the usual affine identification of the overlaps, the open isomorphism is the spectrum
of the localized mutation pullback. -/
@[reassoc]
theorem torusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationOpenIso R v w hv).hom ≫ (basicOpenIsoSpecAway
        (R := .of R[L]) (torusExchangeFactor R (-v))).hom =
      (basicOpenIsoSpecAway (R := .of R[L]) (torusExchangeFactor R v)).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R v w hv).toRingHom) := by
  simp [torusMutationOpenIso]

/-- On affine spectra, the inverse open isomorphism is induced by the inverse pullback. -/
@[reassoc]
theorem torusMutationOpenIso_inv_comp_basicOpenIsoSpecAway_hom (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationOpenIso R v w hv).inv ≫ (basicOpenIsoSpecAway
        (R := .of R[L]) (torusExchangeFactor R v)).hom =
      (basicOpenIsoSpecAway (R := .of R[L]) (torusExchangeFactor R (-v))).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R v w hv).symm.toRingHom) := by
  simp [torusMutationOpenIso]

/-- The mutation overlap isomorphism commutes with the maps to the scalar base scheme. -/
@[reassoc]
theorem torusMutationOpenIso_hom_over (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationOpenIso R v w hv).hom ≫
        (Scheme.Opens.ι (X := Spec (.of R[L]))
          (PrimeSpectrum.basicOpen (torusExchangeFactor R (-v)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R[L])) =
      (Scheme.Opens.ι (X := Spec (.of R[L]))
        (PrimeSpectrum.basicOpen (torusExchangeFactor R v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R[L])) := by
  let e := torusMutationPullback R v w hv
  have he : e.toRingHom.comp (algebraMap R _) = algebraMap R _ :=
    RingHom.ext e.commutes
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := .of R[L]) (torusExchangeFactor R (-v)),
    ← basicOpenIsoSpecAway_hom_SpecMap (R := .of R[L]) (torusExchangeFactor R v),
    Category.assoc, torusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom_assoc]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq, he, e]

/-- For an integral group algebra and a nonzero exchange binomial, the mutation overlap is
dense in both tori. The partial isomorphism represents the rational mutation map. -/
noncomputable def torusMutationPartialIso [IsDomain R[L]] (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) : (Spec (.of R[L])).PartialIso (Spec (.of R[L])) where
  source := PrimeSpectrum.basicOpen (torusExchangeFactor R v)
  dense_source := PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hfactor)
  target := PrimeSpectrum.basicOpen (torusExchangeFactor R (-v))
  dense_target := PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
  iso := torusMutationOpenIso R v w hv

variable [IsDomain R[L]] in
/-- The partial isomorphism is defined on the positive-exponent exchange open. -/
@[simp]
theorem torusMutationPartialIso_source (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) :
    (torusMutationPartialIso R v w hv hfactor).source =
      PrimeSpectrum.basicOpen (torusExchangeFactor R v) :=
  (rfl)

variable [IsDomain R[L]] in
/-- The image open of the partial isomorphism is the negative-exponent exchange open. -/
@[simp]
theorem torusMutationPartialIso_target (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) :
    (torusMutationPartialIso R v w hv hfactor).target =
      PrimeSpectrum.basicOpen (torusExchangeFactor R (-v)) :=
  (rfl)

variable [IsDomain R[L]] in
/-- The isomorphism carried by the partial mutation is the localized torus mutation. -/
theorem torusMutationPartialIso_iso (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) :
    (torusMutationPartialIso R v w hv hfactor).iso ≍ torusMutationOpenIso R v w hv :=
  (HEq.rfl)

section FunctionField

variable [IsDomain R[L]]

/-- The pullback on function fields extends the pullback on the exchange opens along the
canonical maps from their coordinate rings to the function field of the torus. -/
theorem torusMutationPartialIso_functionFieldMap_comp (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) :
    let K := (Spec (.of R[L])).functionField
    letI := Localization.Away.algebraOfIsFractionRing K
      (mem_nonZeroDivisors_of_ne_zero hfactor)
    letI := Localization.Away.algebraOfIsFractionRing K
      (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
    (torusMutationPartialIso R v w hv hfactor).toRationalMap.functionFieldMap.hom.comp
        (algebraMap (Localization.Away (torusExchangeFactor R (-v))) K) =
      (algebraMap (Localization.Away (torusExchangeFactor R v)) K).comp
        (torusMutationPullback R v w hv).toRingHom := by
  let K := (Spec (.of R[L])).functionField
  let φ := torusMutationPartialIso R v w hv hfactor
  let F := φ.toRationalMap
  let i (f : R[L]) (hf : f ≠ 0) : CommRingCat.of (Localization.Away f) ⟶ K :=
    letI := Localization.Away.algebraOfIsFractionRing K (mem_nonZeroDivisors_of_ne_zero hf)
    CommRingCat.ofHom (algebraMap (Localization.Away f) K)
  have hchart (f : R[L]) (hf : f ≠ 0)
      (h : genericPoint (Spec (.of R[L])) ∈ PrimeSpectrum.basicOpen f) :
      Scheme.Opens.fromSpecStalkOfMem (X := Spec (.of R[L])) (PrimeSpectrum.basicOpen f) _ h ≫
        (basicOpenIsoSpecAway (R := .of R[L]) f).hom = Spec.map (i f hf) := by
    let := Localization.Away.algebraOfIsFractionRing K (mem_nonZeroDivisors_of_ne_zero hf)
    have := Localization.Away.isScalarTower_of_isFractionRing K
      (mem_nonZeroDivisors_of_ne_zero hf)
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap R[L] (Localization.Away f)))),
      Category.assoc, basicOpenIsoSpecAway_hom_SpecMap,
      Scheme.Opens.fromSpecStalkOfMem_ι (X := Spec (.of R[L])) (PrimeSpectrum.basicOpen f) _ h]
    have hcomp : CommRingCat.ofHom (algebraMap R[L] (Localization.Away f)) ≫ i f hf =
        CommRingCat.ofHom (algebraMap R[L] K) := by
      apply CommRingCat.hom_ext
      rw [CommRingCat.hom_comp]
      exact (IsScalarTower.algebraMap_eq R[L] (Localization.Away f) K).symm
    rw [← Spec.map_comp, hcomp]
    exact Spec.fromSpecStalk_eq' _ _
  have hpos : genericPoint (Spec (.of R[L])) ∈ PrimeSpectrum.basicOpen (torusExchangeFactor R v) :=
    φ.toPartialMap.genericPoint_mem_domain
  have hneg : genericPoint (Spec (.of R[L])) ∈
      PrimeSpectrum.basicOpen (torusExchangeFactor R (-v)) :=
    φ.symm.toPartialMap.genericPoint_mem_domain
  -- Express the comparison in `CommRingCat` so it can be checked after applying `Spec`.
  suffices i _ (torusExchangeFactor_neg_ne_zero R hfactor) ≫ F.functionFieldMap =
      CommRingCat.ofHom (torusMutationPullback R v w hv).toRingHom ≫ i _ hfactor by
    have h := congrArg CommRingCat.Hom.hom this
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h
    exact h
  apply Spec.map_inj.mp
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom
    (algebraMap R[L] (Localization.Away (torusExchangeFactor R (-v)))))),
    Spec.map_comp, Spec.map_comp, Category.assoc,
    ← hchart _ (torusExchangeFactor_neg_ne_zero R hfactor) hneg, Category.assoc,
    basicOpenIsoSpecAway_hom_SpecMap, Scheme.Opens.fromSpecStalkOfMem_ι
      (X := Spec (.of R[L])) (PrimeSpectrum.basicOpen (torusExchangeFactor R (-v))) _ hneg,
    F.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, ← hchart _ hfactor hpos,
    Category.assoc,
    ← torusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom_assoc,
    basicOpenIsoSpecAway_hom_SpecMap]
  simp only [F, Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.PartialMap.fromSpecStalkOfMem, Scheme.PartialIso.toPartialMap, φ,
    torusMutationPartialIso]

/-- On a monomial the rational pullback multiplies by the exchange binomial to the given
integer weight, evaluated in the function field of the torus. -/
theorem torusMutationPartialIso_functionFieldMap_single (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) (a : L) :
    let K := (Spec (.of R[L])).functionField
    (torusMutationPartialIso R v w hv hfactor).toRationalMap.functionFieldMap
        (algebraMap R[L] K (AddMonoidAlgebra.single a 1)) =
      algebraMap R[L] K (AddMonoidAlgebra.single a 1) *
        (algebraMap R[L] K (torusExchangeFactor R v)) ^ w a := by
  let K := (Spec (.of R[L])).functionField
  let := Localization.Away.algebraOfIsFractionRing K (mem_nonZeroDivisors_of_ne_zero hfactor)
  let := Localization.Away.algebraOfIsFractionRing K
    (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
  have := Localization.Away.isScalarTower_of_isFractionRing K
    (mem_nonZeroDivisors_of_ne_zero hfactor)
  have := Localization.Away.isScalarTower_of_isFractionRing K
    (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
  have h := DFunLike.congr_fun (torusMutationPartialIso_functionFieldMap_comp R v w hv hfactor)
    (algebraMap R[L] (Localization.Away (torusExchangeFactor R (-v))) (AddMonoidAlgebra.single a 1))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
    RingHom.coe_coe] at h
  let g := algebraMap (Localization.Away (torusExchangeFactor R v)) K
  have hg (u : (Localization.Away (torusExchangeFactor R v))ˣ) (n : ℤ) :
      g ↑(u ^ n) = g ↑u ^ n :=
    (g.toMonoidHom.comp (Units.coeHom _)).map_zpow u n
  rw [torusMutationPullback_single, map_mul, hg, val_torusExchangeUnit] at h
  simp only [g, ← IsScalarTower.algebraMap_apply] at h
  exact h

/-- The rational pullback fixes the constants `R ⊆ R[L]`: the mutation is a map over `Spec R`. -/
theorem torusMutationPartialIso_functionFieldMap_algebraMap_algebraMap (v : L) (w : L →+ ℤ)
    (hv : w v = 0) (hfactor : torusExchangeFactor R v ≠ 0) (r : R) :
    let K := (Spec (.of R[L])).functionField
    (torusMutationPartialIso R v w hv hfactor).toRationalMap.functionFieldMap
        (algebraMap R[L] K (algebraMap R R[L] r)) =
      algebraMap R[L] K (algebraMap R R[L] r) := by
  let K := (Spec (.of R[L])).functionField
  let := Localization.Away.algebraOfIsFractionRing K (mem_nonZeroDivisors_of_ne_zero hfactor)
  let := Localization.Away.algebraOfIsFractionRing K
    (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
  have := Localization.Away.isScalarTower_of_isFractionRing K
    (mem_nonZeroDivisors_of_ne_zero hfactor)
  have := Localization.Away.isScalarTower_of_isFractionRing K
    (mem_nonZeroDivisors_of_ne_zero (torusExchangeFactor_neg_ne_zero R hfactor))
  have h := DFunLike.congr_fun (torusMutationPartialIso_functionFieldMap_comp R v w hv hfactor)
    (algebraMap R (Localization.Away (torusExchangeFactor R (-v))) r)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
    RingHom.coe_coe, AlgEquiv.commutes] at h
  rwa [IsScalarTower.algebraMap_apply R R[L] (Localization.Away (torusExchangeFactor R (-v))),
    IsScalarTower.algebraMap_apply R R[L] (Localization.Away (torusExchangeFactor R v)),
    ← IsScalarTower.algebraMap_apply R[L] (Localization.Away (torusExchangeFactor R (-v))) K,
    ← IsScalarTower.algebraMap_apply R[L] (Localization.Away (torusExchangeFactor R v)) K] at h

/-- **Tropicalisation of the rational torus mutation.** Pulling back the valuation of a weight
`w₀` along the rational mutation map gives the valuation of the tropical mutation
`tropicalTorusMutation v w w₀ = w₀ + min 0 (w₀ v) • w` of the weight. -/
theorem fractionWeightValuation_torusMutationPartialIso_functionFieldMap {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : L) (w : L →+ ℤ)
    (hv : w v = 0) (hfactor : torusExchangeFactor R v ≠ 0) (w₀ : L →+ Γ)
    (x : (Spec (.of R[L])).functionField) :
    AddMonoidAlgebra.fractionWeightValuation R w₀
        ((torusMutationPartialIso R v w hv hfactor).toRationalMap.functionFieldMap x) =
      AddMonoidAlgebra.fractionWeightValuation R (tropicalTorusMutation v w w₀) x := by
  refine fractionWeightValuation_map_of_map_single w hv hfactor _ (fun a r ↦ ?_) w₀ x
  have hs : AddMonoidAlgebra.single a r = algebraMap R R[L] r * AddMonoidAlgebra.single a 1 := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self_apply,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hs, map_mul, map_mul, torusMutationPartialIso_functionFieldMap_algebraMap_algebraMap,
    torusMutationPartialIso_functionFieldMap_single, mul_assoc]

end FunctionField

namespace SkewLatticeDatum

variable {N : Type u} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  (d : SkewLatticeDatum N)

section Weights

variable (e : d.unfrozen) (k : ℤ) (hk : k • e.val ∈ d.dualSublattice)

/-- The exponent of the `A`-torus exchange binomial is `d.skewMap e`. Its weight on a
character is minus the evaluation of that character at the weighted unfrozen vector. -/
def aTorusMutationWeight : Module.Dual ℤ d.dualSublattice →+ ℤ :=
  -(Module.Dual.eval ℤ d.dualSublattice ⟨k • e.val, hk⟩).toAddMonoidHom

/-- Evaluate the `A`-torus mutation weight on a character. -/
@[simp]
theorem aTorusMutationWeight_apply (m : Module.Dual ℤ d.dualSublattice) :
    d.aTorusMutationWeight e k hk m = -m ⟨k • e.val, hk⟩ :=
  (rfl)

/-- The exchange exponent of the `A` torus has weight zero. -/
@[simp high]
theorem aTorusMutationWeight_skewMap :
    d.aTorusMutationWeight e k hk (d.skewMap e) = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [aTorusMutationWeight_apply, Int.cast_neg, intCast_skewMap_apply, Int.cast_zero]
  rw [map_zsmul, d.form_self, smul_zero, neg_zero]

/-- The exponent of the `X`-torus exchange binomial is the unfrozen vector itself. Its
weight on a character is the integral skew pairing with the weighted unfrozen vector. -/
noncomputable def xTorusMutationWeight : N →+ ℤ :=
  -(d.integralFlip ⟨k • e.val, d.unfrozen.smul_mem k e.property, hk⟩).toAddMonoidHom

/-- Casting the integral `X`-mutation weight recovers pairing with the weighted vector. -/
theorem intCast_xTorusMutationWeight_apply_eq_form (n : N) :
    (d.xTorusMutationWeight e k hk n : ℚ) = d.form (k • e.val) n := by
  rw [d.form_skew (k • e.val) n]
  simp [xTorusMutationWeight]

/-- The weight on an `X`-torus character is `-k {n, e}` in the skew-form convention. -/
@[simp]
theorem intCast_xTorusMutationWeight_apply (n : N) :
    (d.xTorusMutationWeight e k hk n : ℚ) = -(k : ℚ) * d.form n e.val := by
  rw [d.intCast_xTorusMutationWeight_apply_eq_form]
  simp [zsmul_eq_mul, d.form_skew e.val n]

/-- The exchange exponent of the `X` torus has weight zero. -/
@[simp]
theorem xTorusMutationWeight_apply_self :
    d.xTorusMutationWeight e k hk e.val = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp

end Weights

variable (e : d.unfrozen) (k : ℤ) (hk : k • e.val ∈ d.dualSublattice)

open _root_.Module

/-- The overlap isomorphism for `A`-torus mutation in the weighted direction `k • e`. -/
noncomputable def aTorusMutationOpenIso :
    (Scheme.Opens.toScheme (X := Spec (.of R[Dual ℤ d.dualSublattice]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R (d.skewMap e)))) ≅
    (Scheme.Opens.toScheme (X := Spec (.of R[Dual ℤ d.dualSublattice]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R (-d.skewMap e)))) :=
  torusMutationOpenIso R (d.skewMap e) (d.aTorusMutationWeight e k hk)
    (d.aTorusMutationWeight_skewMap e k hk)

/-- The `A`-torus overlap is the generic torus mutation for the dual-lattice weight. -/
theorem aTorusMutationOpenIso_def :
    aTorusMutationOpenIso R d e k hk =
      torusMutationOpenIso R (d.skewMap e) (d.aTorusMutationWeight e k hk)
        (d.aTorusMutationWeight_skewMap e k hk) :=
  (rfl)

/-- The `A`-torus overlap map on affine spectra is given by the localized character pullback. -/
@[reassoc]
theorem aTorusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom :
    (aTorusMutationOpenIso R d e k hk).hom ≫ (basicOpenIsoSpecAway
        (R := .of R[Dual ℤ d.dualSublattice]) (torusExchangeFactor R (-d.skewMap e))).hom =
      (basicOpenIsoSpecAway (R := .of R[Dual ℤ d.dualSublattice])
        (torusExchangeFactor R (d.skewMap e))).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R (d.skewMap e)
          (d.aTorusMutationWeight e k hk)
          (d.aTorusMutationWeight_skewMap e k hk)).toRingHom) := by
  rw [aTorusMutationOpenIso_def]
  exact torusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom R _ _ _

/-- The overlap isomorphism for `X`-torus mutation in the weighted direction `k • e`. -/
noncomputable def xTorusMutationOpenIso :
    (Scheme.Opens.toScheme (X := Spec (.of R[N]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R e.val))) ≅
    (Scheme.Opens.toScheme (X := Spec (.of R[N]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R (-e.val)))) :=
  torusMutationOpenIso R e.val (d.xTorusMutationWeight e k hk)
    (d.xTorusMutationWeight_apply_self e k hk)

/-- The `X`-torus overlap is the generic torus mutation for the integral skew weight. -/
theorem xTorusMutationOpenIso_def :
    xTorusMutationOpenIso R d e k hk =
      torusMutationOpenIso R e.val (d.xTorusMutationWeight e k hk)
        (d.xTorusMutationWeight_apply_self e k hk) :=
  (rfl)

/-- The `X`-torus overlap map on affine spectra is given by the localized character pullback. -/
@[reassoc]
theorem xTorusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom :
    (xTorusMutationOpenIso R d e k hk).hom ≫
        (basicOpenIsoSpecAway (R := .of R[N]) (torusExchangeFactor R (-e.val))).hom =
      (basicOpenIsoSpecAway (R := .of R[N]) (torusExchangeFactor R e.val)).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R e.val
          (d.xTorusMutationWeight e k hk)
          (d.xTorusMutationWeight_apply_self e k hk)).toRingHom) := by
  rw [xTorusMutationOpenIso_def]
  exact torusMutationOpenIso_hom_comp_basicOpenIsoSpecAway_hom R _ _ _

section Integral

variable [IsDomain R]

/-- The rational `A`-mutation for a weighted unfrozen vector. A nonzero pivot requires
a nonvanishing exchange binomial; the zero pivot acts by the identity. -/
noncomputable def aTorusMutationPartialIso
    (hfactor : e ≠ 0 → torusExchangeFactor R (d.skewMap e) ≠ 0) :
    (Spec (.of R[Dual ℤ d.dualSublattice])).PartialIso (Spec (.of R[Dual ℤ d.dualSublattice])) := by
  classical
  exact if he : e = 0 then Scheme.PartialIso.refl _
    else torusMutationPartialIso R (d.skewMap e) (d.aTorusMutationWeight e k hk)
      (d.aTorusMutationWeight_skewMap e k hk) (hfactor he)

/-- With nonzero pivot, the partial `A`-mutation is represented by the binomial overlap. -/
theorem aTorusMutationPartialIso_of_ne_zero (he : e ≠ 0)
    (hfactor : e ≠ 0 → torusExchangeFactor R (d.skewMap e) ≠ 0) :
    aTorusMutationPartialIso R d e k hk hfactor =
      torusMutationPartialIso R (d.skewMap e) (d.aTorusMutationWeight e k hk)
        (d.aTorusMutationWeight_skewMap e k hk) (hfactor he) := by
  simp [aTorusMutationPartialIso, he]

/-- At a nonzero pivot, the partial `A`-mutation carries the `A`-torus overlap isomorphism. -/
theorem aTorusMutationPartialIso_iso (he : e ≠ 0)
    (hfactor : e ≠ 0 → torusExchangeFactor R (d.skewMap e) ≠ 0) :
    (aTorusMutationPartialIso R d e k hk hfactor).iso ≍ aTorusMutationOpenIso R d e k hk := by
  rewrite [aTorusMutationPartialIso_of_ne_zero R d e k hk he hfactor, aTorusMutationOpenIso_def]
  exact torusMutationPartialIso_iso R _ _ _ _

/-- At a nonzero pivot, the rational `A`-mutation pulls back a character by the exchange
binomial to the negative evaluation of the character at the weighted pivot. -/
theorem aTorusMutationPartialIso_functionFieldMap_single (he : e ≠ 0)
    (hfactor : e ≠ 0 → torusExchangeFactor R (d.skewMap e) ≠ 0)
    (m : Dual ℤ d.dualSublattice) :
    let K := (Spec (.of R[Dual ℤ d.dualSublattice])).functionField
    (aTorusMutationPartialIso R d e k hk hfactor).toRationalMap.functionFieldMap
        (algebraMap R[Dual ℤ d.dualSublattice] K (AddMonoidAlgebra.single m 1)) =
      algebraMap R[Dual ℤ d.dualSublattice] K (AddMonoidAlgebra.single m 1) *
        (algebraMap R[Dual ℤ d.dualSublattice] K (torusExchangeFactor R (d.skewMap e))) ^
          (-m ⟨k • e.val, hk⟩) := by
  rw [Scheme.RationalMap.functionFieldMap_congr (congrArg Scheme.PartialIso.toRationalMap
    (aTorusMutationPartialIso_of_ne_zero R d e k hk he hfactor))]
  rw [← d.aTorusMutationWeight_apply e k hk m]
  exact torusMutationPartialIso_functionFieldMap_single R _ _ _ (hfactor he) m

/-- The zero-pivot `A`-mutation acts by the identity on the whole torus. -/
@[simp]
theorem aTorusMutationPartialIso_zero (h : k • (0 : d.unfrozen).val ∈ d.dualSublattice)
    (hfactor : (0 : d.unfrozen) ≠ 0 → torusExchangeFactor R (d.skewMap 0) ≠ 0) :
    aTorusMutationPartialIso R d 0 k h hfactor = Scheme.PartialIso.refl _ := by
  simp [aTorusMutationPartialIso]

/-- The rational `X`-mutation is defined for all weighted unfrozen vectors, over any
integral domain. The zero pivot acts by the identity. -/
noncomputable def xTorusMutationPartialIso :
    (Spec (.of R[N])).PartialIso (Spec (.of R[N])) := by
  classical
  exact if he : e.val = 0 then Scheme.PartialIso.refl _
    else torusMutationPartialIso R e.val (d.xTorusMutationWeight e k hk)
      (d.xTorusMutationWeight_apply_self e k hk) (torusExchangeFactor_ne_zero R he)

/-- With nonzero pivot, the partial `X`-mutation is represented by the binomial overlap. -/
theorem xTorusMutationPartialIso_of_ne_zero (he : e.val ≠ 0) :
    xTorusMutationPartialIso R d e k hk =
      torusMutationPartialIso R e.val (d.xTorusMutationWeight e k hk)
        (d.xTorusMutationWeight_apply_self e k hk) (torusExchangeFactor_ne_zero R he) := by
  simp [xTorusMutationPartialIso, he]

/-- At a nonzero pivot, the partial `X`-mutation carries the `X`-torus overlap isomorphism. -/
theorem xTorusMutationPartialIso_iso (he : e.val ≠ 0) :
    (xTorusMutationPartialIso R d e k hk).iso ≍ xTorusMutationOpenIso R d e k hk := by
  rewrite [xTorusMutationPartialIso_of_ne_zero R d e k hk he, xTorusMutationOpenIso_def]
  exact torusMutationPartialIso_iso R _ _ _ _

/-- At a nonzero pivot, the rational `X`-mutation pulls back a character by the exchange
binomial to its integral skew weight. -/
theorem xTorusMutationPartialIso_functionFieldMap_single (he : e.val ≠ 0) (n : N) :
    let K := (Spec (.of R[N])).functionField
    (xTorusMutationPartialIso R d e k hk).toRationalMap.functionFieldMap
        (algebraMap R[N] K (AddMonoidAlgebra.single n 1)) =
      algebraMap R[N] K (AddMonoidAlgebra.single n 1) *
        (algebraMap R[N] K (torusExchangeFactor R e.val)) ^ d.xTorusMutationWeight e k hk n := by
  rw [Scheme.RationalMap.functionFieldMap_congr
    (congrArg Scheme.PartialIso.toRationalMap (xTorusMutationPartialIso_of_ne_zero R d e k hk he))]
  exact torusMutationPartialIso_functionFieldMap_single R _ _ _ (torusExchangeFactor_ne_zero R he) n

/-- The zero-pivot `X`-mutation acts by the identity on the whole torus. -/
@[simp]
theorem xTorusMutationPartialIso_zero (h : k • (0 : d.unfrozen).val ∈ d.dualSublattice) :
    xTorusMutationPartialIso R d 0 k h = Scheme.PartialIso.refl _ := by
  simp [xTorusMutationPartialIso]

end Integral

end SkewLatticeDatum

end TauCeti
