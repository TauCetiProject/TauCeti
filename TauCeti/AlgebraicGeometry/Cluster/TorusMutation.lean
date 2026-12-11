/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Restrict
public import TauCeti.Algebra.Group.UniqueProds.TorsionFree
public import TauCeti.Algebra.MonoidAlgebra.TorusMutation
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic

/-!
# Mutation overlaps of cluster tori

A weighted unfrozen vector defines exchange binomials and integer weights on the
character lattices of the `A` and `X` tori. Evaluation at the weighted vector
gives the weight on the dual lattice. Pairing with the weighted vector by the
skew form gives the weight on the original lattice. Each weight annihilates its
exchange exponent by alternation. The resulting principal-open isomorphisms
are defined over any commutative ring, including when the overlap is empty.

The character formulas follow Gross, Hacking and Keel,
[*Birational geometry of cluster algebras*](https://arxiv.org/abs/1309.2573), (2.5) and (2.6).
-/

public section

open AddMonoidAlgebra (single)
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
theorem torusMutationOpenIso_hom (v : L) (w : L →+ ℤ) (hv : w v = 0) :
    (torusMutationOpenIso R v w hv).hom ≫ (basicOpenIsoSpecAway
        (R := .of R[L]) (torusExchangeFactor R (-v))).hom =
      (basicOpenIsoSpecAway (R := .of R[L]) (torusExchangeFactor R v)).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R v w hv).toRingHom) := by
  simp [torusMutationOpenIso]

/-- On affine spectra, the inverse open isomorphism is induced by the inverse pullback. -/
@[reassoc]
theorem torusMutationOpenIso_inv (v : L) (w : L →+ ℤ) (hv : w v = 0) :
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
    Category.assoc, torusMutationOpenIso_hom_assoc]
  simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq, he, e]

/-- For an integral group algebra and a nonzero exchange binomial, the mutation overlap is
dense in both tori. The partial isomorphism represents the rational mutation map. -/
noncomputable def torusMutationPartialIso [IsDomain R[L]] (v : L) (w : L →+ ℤ) (hv : w v = 0)
    (hfactor : torusExchangeFactor R v ≠ 0) : (Spec (.of R[L])).PartialIso (Spec (.of R[L])) where
  source := PrimeSpectrum.basicOpen (torusExchangeFactor R v)
  dense_source := by
    refine (PrimeSpectrum.basicOpen (torusExchangeFactor R v)).isOpen.dense ⟨⊥, ?_⟩
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot] using hfactor
  target := PrimeSpectrum.basicOpen (torusExchangeFactor R (-v))
  dense_target := by
    have hunit : (single (-v) 1 : R[L]) ≠ 0 := by
      simpa only [val_groupAlgebraUnit] using (groupAlgebraUnit R (-v)).ne_zero
    have hneg : torusExchangeFactor R (-v) ≠ 0 := by
      rw [torusExchangeFactor_neg]
      exact mul_ne_zero hfactor hunit
    refine (PrimeSpectrum.basicOpen (torusExchangeFactor R (-v))).isOpen.dense ⟨⊥, ?_⟩
    simpa [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot] using hneg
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
theorem aTorusMutationWeight_skewMap :
    d.aTorusMutationWeight e k hk (d.skewMap e) = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [aTorusMutationWeight_apply, Int.cast_neg, intCast_skewMap_apply, Int.cast_zero]
  rw [map_zsmul, d.form_self, smul_zero, neg_zero]

include hk in
private theorem xTorusMutationWeight_mem_range (n : N) :
    d.form (k • e.val) n ∈ LinearMap.range (Int.castAddHom ℚ).toIntLinearMap :=
  ⟨(d.form (k • e.val) n).num, Rat.intCast_num_of_den_eq_one
    (d.form_unfrozen_inf_dualSublattice_left_den_eq_one
      ⟨d.unfrozen.smul_mem k e.property, hk⟩ n)⟩

/-- The exponent of the `X`-torus exchange binomial is the unfrozen vector itself. Its
weight on a character is the integral skew pairing with the weighted unfrozen vector. -/
noncomputable def xTorusMutationWeight : N →+ ℤ :=
  ((d.form (k • e.val)).codRestrictOfInjective (Int.castAddHom ℚ).toIntLinearMap
    (Int.cast_injective (α := ℚ)) (d.xTorusMutationWeight_mem_range e k hk)).toAddMonoidHom

/-- Casting the integral `X`-mutation weight recovers pairing with the weighted vector. -/
theorem intCast_xTorusMutationWeight_apply_eq_form (n : N) :
    (d.xTorusMutationWeight e k hk n : ℚ) = d.form (k • e.val) n :=
  LinearMap.codRestrictOfInjective_comp_apply (d.form (k • e.val))
    (Int.castAddHom ℚ).toIntLinearMap (Int.cast_injective (α := ℚ))
    (d.xTorusMutationWeight_mem_range e k hk) n

/-- The weight on an `X`-torus character is `-k {n, e}` in the skew-form convention. -/
@[simp]
theorem intCast_xTorusMutationWeight_apply (n : N) :
    (d.xTorusMutationWeight e k hk n : ℚ) = -(k : ℚ) * d.form n e.val := by
  rw [d.intCast_xTorusMutationWeight_apply_eq_form]
  simp [zsmul_eq_mul, d.form_skew e.val n]

/-- The exchange exponent of the `X` torus has weight zero. -/
@[simp]
theorem xTorusMutationWeight_val :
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
theorem aTorusMutationOpenIso_hom :
    (aTorusMutationOpenIso R d e k hk).hom ≫ (basicOpenIsoSpecAway
        (R := .of R[Dual ℤ d.dualSublattice]) (torusExchangeFactor R (-d.skewMap e))).hom =
      (basicOpenIsoSpecAway (R := .of R[Dual ℤ d.dualSublattice])
        (torusExchangeFactor R (d.skewMap e))).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R (d.skewMap e)
          (d.aTorusMutationWeight e k hk)
          (d.aTorusMutationWeight_skewMap e k hk)).toRingHom) := by
  rw [aTorusMutationOpenIso_def]
  exact torusMutationOpenIso_hom R _ _ _

/-- The overlap isomorphism for `X`-torus mutation in the weighted direction `k • e`. -/
noncomputable def xTorusMutationOpenIso :
    (Scheme.Opens.toScheme (X := Spec (.of R[N]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R e.val))) ≅
    (Scheme.Opens.toScheme (X := Spec (.of R[N]))
      (PrimeSpectrum.basicOpen (torusExchangeFactor R (-e.val)))) :=
  torusMutationOpenIso R e.val (d.xTorusMutationWeight e k hk)
    (d.xTorusMutationWeight_val e k hk)

/-- The `X`-torus overlap is the generic torus mutation for the integral skew weight. -/
theorem xTorusMutationOpenIso_def :
    xTorusMutationOpenIso R d e k hk =
      torusMutationOpenIso R e.val (d.xTorusMutationWeight e k hk)
        (d.xTorusMutationWeight_val e k hk) :=
  (rfl)

/-- The `X`-torus overlap map on affine spectra is given by the localized character pullback. -/
@[reassoc]
theorem xTorusMutationOpenIso_hom :
    (xTorusMutationOpenIso R d e k hk).hom ≫
        (basicOpenIsoSpecAway (R := .of R[N]) (torusExchangeFactor R (-e.val))).hom =
      (basicOpenIsoSpecAway (R := .of R[N]) (torusExchangeFactor R e.val)).hom ≫
        Spec.map (CommRingCat.ofHom (torusMutationPullback R e.val
          (d.xTorusMutationWeight e k hk)
          (d.xTorusMutationWeight_val e k hk)).toRingHom) := by
  rw [xTorusMutationOpenIso_def]
  exact torusMutationOpenIso_hom R _ _ _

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
      (d.xTorusMutationWeight_val e k hk) (torusExchangeFactor_ne_zero R he)

/-- With nonzero pivot, the partial `X`-mutation is represented by the binomial overlap. -/
theorem xTorusMutationPartialIso_of_ne_zero (he : e.val ≠ 0) :
    xTorusMutationPartialIso R d e k hk =
      torusMutationPartialIso R e.val (d.xTorusMutationWeight e k hk)
        (d.xTorusMutationWeight_val e k hk) (torusExchangeFactor_ne_zero R he) := by
  simp [xTorusMutationPartialIso, he]

/-- At a nonzero pivot, the partial `X`-mutation carries the `X`-torus overlap isomorphism. -/
theorem xTorusMutationPartialIso_iso (he : e.val ≠ 0) :
    (xTorusMutationPartialIso R d e k hk).iso ≍ xTorusMutationOpenIso R d e k hk := by
  rewrite [xTorusMutationPartialIso_of_ne_zero R d e k hk he, xTorusMutationOpenIso_def]
  exact torusMutationPartialIso_iso R _ _ _ _

/-- The zero-pivot `X`-mutation acts by the identity on the whole torus. -/
@[simp]
theorem xTorusMutationPartialIso_zero (h : k • (0 : d.unfrozen).val ∈ d.dualSublattice) :
    xTorusMutationPartialIso R d 0 k h = Scheme.PartialIso.refl _ := by
  simp [xTorusMutationPartialIso]

end Integral

end SkewLatticeDatum

end TauCeti
