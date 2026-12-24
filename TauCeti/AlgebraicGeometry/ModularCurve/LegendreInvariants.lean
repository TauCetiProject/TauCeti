/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.AlgebraicGeometry.ModularCurve.ReducedInvariants
public import TauCeti.AlgebraicGeometry.ModularCurve.LegendreLine
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.UniversalProperty

/-!
# Natural invariants on the Legendre family

Every scheme-valued natural invariant of rational elliptic curves factors on the Legendre family
through its parameter line. The parameter is the j-invariant divided by 256.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial WeierstrassCurve

namespace TauCeti.AlgebraicGeometry

open LegendreRing

local notation "A" => LegendreRing ℚ
local notation "B" => Spec (CommRingCat.of ℚ)

/-- The universal rational Legendre family, viewed as an object of the elliptic moduli problem. -/
noncomputable abbrev EllObj.rationalLegendre : EllObj B where
  base := Spec (.of A)
  structureMap := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
  curve := (freyCurve (1 : A) (-lambda ℚ)).toEllipticCurveGeom

/-- The value of a natural invariant on the rational Legendre family is fixed by every
anharmonic substitution of the parameter. -/
theorem EllObj.invariant_rationalLegendre {T : Scheme.{0}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W)
    (σ : anharmonicGroup ℚ) :
    Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom) ≫ t rationalLegendre =
      t rationalLegendre := by
  have : IsReduced A := isReduced_of_injective (equivLocalization ℚ) (equivLocalization ℚ).injective
  let f := Spec.map (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)
  let s : Spec (.of A) ⟶ B := Spec.map (CommRingCat.ofHom (algebraMap ℚ A))
  let E := (freyCurve (1 : A) (-lambda ℚ)).toEllipticCurveGeom
  have hs : f ≫ s = s := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  have hj : (E.baseChange f).j = E.j := by
    rw [EllipticCurveGeom.j_baseChange]
    simp only [E, j_toEllipticCurveGeom, freyCurve_one_neg_lambda_j]
    have hh := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ.val.toRingEquiv.toRingHom)
    have hh' := ConcreteCategory.congr_hom hh (256 * algebraMap ℚ[X] A X)
    refine hh'.symm.trans ?_
    apply congrArg ((Scheme.ΓSpecIso (.of A)).inv ·)
    change σ.val (256 * algebraMap ℚ[X] A X) = _
    rw [map_mul, map_ofNat, σ.val.commutes]
  let Z : EllObj B := ⟨Spec (.of A), s, E.baseChange f⟩
  let ρ : Z ⟶ rationalLegendre :=
    { base := f
      base_structureMap := hs
      total := (E.baseChangeIso f).hom ≫ pullback.fst _ _
      isPullback := E.isPullback_baseChange f
      zero_total := (E.zero_baseChangeIso_hom_assoc f _).trans (pullbackSection_fst _ _ _ _) }
  exact (ht ρ).trans (invariant_eq_of_j_eq t ht s hj)

/-- On the rational Legendre family every scheme-valued natural invariant factors uniquely
through the parameter `j / 256` on the affine line. -/
theorem EllObj.existsUnique_invariant_rationalLegendre_desc {T : Scheme.{0}}
    (t : ∀ X : EllObj B, X.base ⟶ T) (ht : ∀ {W X : EllObj B} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃! k : Spec (.of ℚ[X]) ⟶ T,
      Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] A)) ≫ k = t rationalLegendre := by
  let G := anharmonicGroup ℚ
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℚ[X]) (by
    rw [finrank_legendreRing]; decide)
  have : Algebra.IsInvariant ℚ[X] A G := isInvariant_anharmonicGroup ℚ (by norm_num)
  let e := TauCeti.Algebra.IsInvariant.ringEquivFixedPoints ℚ[X] A G
  let i := Spec.map e.toCommRingCatIso.hom
  let π := AffineInvariantQuotient.projection A G
  have hπ : π ≫ i = Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] A)) := by
    dsimp only [π, i]
    rw [AffineInvariantQuotient.projection_def, ← Spec.map_comp]
    exact congrArg Spec.map <| CommRingCat.hom_ext
      (TauCeti.Algebra.IsInvariant.algebraMap_comp_ringEquivFixedPoints ℚ[X] A G)
  obtain ⟨l, hl, huniq⟩ := AffineInvariantQuotient.existsUnique_desc_of_finite
    (t rationalLegendre) (fun σ : G ↦ by
      rw [AffineInvariantQuotient.specComap_def]
      exact invariant_rationalLegendre t ht σ)
  refine ⟨inv i ≫ l, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [← hπ, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hl
  · apply (cancel_epi i).mp
    rw [IsIso.hom_inv_id_assoc]
    apply huniq
    change π ≫ i ≫ k = _
    rwa [← Category.assoc, hπ]

/-- Every geometric point of the rational parameter line lifts to the Legendre family. -/
theorem surjective_rationalLegendre_geometricPoints (K : Type) [Field K] [IsAlgClosed K] :
    Function.Surjective (fun f : Spec (.of K) ⟶ Spec (.of A) ↦
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] A))) := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := ℚ[X]) (by
    rw [finrank_legendreRing]; decide)
  let i := Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] A))
  have : IsFinite i := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Surjective i := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  intro v
  obtain ⟨x, -⟩ := (pullback.snd i v).surjective default
  obtain ⟨g, hg, -⟩ := (pullback.snd i v).exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := K) x
  refine ⟨g ≫ pullback.fst i v, ?_⟩
  change (g ≫ pullback.fst i v) ≫ i = v
  rw [Category.assoc, pullback.condition, ← Category.assoc, hg]
  simp

end TauCeti.AlgebraicGeometry
