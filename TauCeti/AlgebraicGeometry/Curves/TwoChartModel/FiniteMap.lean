/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteExtension
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finite morphisms between two-chart models

An extension of algebraic function fields induces a morphism of their two-chart models. The
normalization maps on both affine charts are finite. The model over the larger field is proper
over the constant field, while the target model is separated. Thus the induced morphism is
proper. It is locally quasi-finite on the two source charts, and therefore finite.

This is the global finiteness assertion for the normalization morphism (`isFinite_map`, and
`isFinite_homOfAlgHom` for arbitrary choices of transcendental parameters). It applies to
inseparable extensions as well. The chart finiteness comes from finite normalization of polynomial
rings; the passage from proper and locally quasi-finite to finite is Mathlib's Zariski main theorem.

See Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.2 and
Appendix B.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

section Map

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']

/-- The morphism of two-chart models induced by a finite function-field extension is finite.
This includes inseparable extensions. -/
theorem isFinite_map (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {x : F} (hx : x ≠ 0) {x' : F'} (hx' : x' ≠ 0)
    (h : algebraMap F F' x = x') (hxt : Transcendental k x) :
    IsFinite (map hF hF' hx hx' h) := by
  let f := map hF hF' hx hx' h
  have hproper : IsProper f := by
    have : IsProper (f ≫ (twoChartModel hF hx ↘ Spec (.of k))) := by
      rw [(Scheme.Hom.isOver_iff (Spec (.of k))).mp
        (inferInstance : f.IsOver (Spec (.of k)))]
      infer_instance
    exact IsProper.of_comp f (twoChartModel hF hx ↘ Spec (.of k))
  have hqf : LocallyQuasiFinite f := by
    have hloc : IsZariskiLocalAtSource @LocallyQuasiFinite :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.QuasiFinite
        instHasRingHomPropertyLocallyQuasiFiniteQuasiFinite
    apply hloc.of_openCover (chartCover hF' hx')
    intro b
    cases b
    · rw [chartCover_f_false, ιFinite_map]
      have : IsFinite (Spec.map (CommRingCat.ofHom (finiteChartMap (k := k) h))) :=
        isFinite_specMap_finiteChartMap hF' hxt h
      infer_instance
    · rw [chartCover_f_true, ιInfinity_map]
      have : IsFinite (Spec.map (CommRingCat.ofHom (infinityChartMap (k := k) h))) :=
        isFinite_specMap_infinityChartMap hF' hxt h
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end Map

section HomOfAlgHom

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

/-- The morphism of two-chart models induced by a `k`-algebra homomorphism `φ : F →ₐ[k] F'` of
algebraic function fields over `k` is finite, for arbitrary choices of transcendental parameters
`x ∈ F` and `x' ∈ F'`. Integrality of `F' / F` under `φ` is automatic from `hF` and `hF'`. -/
theorem isFinite_homOfAlgHom (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    {x : F} (hx : x ≠ 0) {x' : F'} (hx' : x' ≠ 0)
    (hxt : Transcendental k x) (hx't : Transcendental k x') (φ : F →ₐ[k] F') :
    IsFinite (homOfAlgHom hF hF' hx hx' hxt hx't φ) := by
  let _ : Algebra F F' := φ.toRingHom.toAlgebra
  have : IsScalarTower k F F' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have : Algebra.IsAlgebraic F F' := hF.isAlgebraic_of_isFunctionField hF'
  have : Algebra.IsIntegral F F' := Algebra.IsAlgebraic.isIntegral
  let y' : F' := φ x
  have hy' : y' ≠ 0 := (map_ne_zero _).mpr hx
  have hy't : Transcendental k y' := (transcendental_algebraMap_iff φ.injective).mpr hxt
  have hcomp :
      (isoOfAlgEquiv hF' hF' hy' hx' (1 : F' ≃ₐ[k] F')
          (hxt := hy't) (hx't := hx't)).hom ≫
        map hF hF' hx hy' (rfl : algebraMap F F' x = y') =
      homOfAlgHom hF hF' hx hx' hxt hx't φ := by
    rw [isoOfAlgEquiv_hom, map_eq_homOfAlgHom (hxt := hxt) (hx't := hy't), homOfAlgHom_comp]
    exact congrArg (homOfAlgHom hF hF' hx hx' hxt hx't) (AlgHom.ext fun _ ↦ rfl)
  have : IsFinite (map hF hF' hx hy' (rfl : algebraMap F F' x = y')) :=
    isFinite_map hF hF' hx hy' rfl hxt
  rw [← hcomp]
  infer_instance

end HomOfAlgHom

end TauCeti.AlgebraicGeometry.twoChartModel
