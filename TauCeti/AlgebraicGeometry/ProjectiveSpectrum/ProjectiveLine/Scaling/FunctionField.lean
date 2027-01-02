/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.FieldTheory.RatFunc.Mobius.Basic

/-!
# Function-field action of projective-line scaling

Over a field `K`, the unit scaling automorphism `projectiveLine.scalingBy K t` acts on the
function field `k(ℙ¹_K) ≃ₐ[K] K(X)` as the rescaling `TauCeti.RatFunc.rescale t⁻¹`
(`projectiveLine.functionFieldEquiv_scalingBy_functionFieldMap`), and consequently `qShift K q`
(`z ↦ q z`) acts as `TauCeti.RatFunc.rescale q`
(`projectiveLine.functionFieldEquiv_intertwines_qShift`).
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

universe u

section FunctionField

variable (K : Type u) [Field K]

/-- Under `functionFieldEquiv`, a unit scaling `scalingBy K t` on `ℙ¹_K` acts on `K(X)` as
`TauCeti.RatFunc.rescale t⁻¹`. -/
theorem functionFieldEquiv_scalingBy_functionFieldMap (t : Kˣ) :
    (functionFieldEquiv K).toRingHom.comp (scalingBy K t).hom.functionFieldMap.hom =
      (TauCeti.RatFunc.rescale t⁻¹).toRingHom.comp (functionFieldEquiv K).toRingHom := by
  let ι : K →+* RatFunc K := algebraMap K (RatFunc K)
  have hspec :
      Spec.map (CommRingCat.ofHom
          ((TauCeti.RatFunc.rescale t⁻¹).toRingHom.comp (functionFieldEquiv K).toRingHom)) ≫
          (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) =
        Spec.map (CommRingCat.ofHom
            ((functionFieldEquiv K).toRingHom.comp (scalingBy K t).hom.functionFieldMap.hom)) ≫
          (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) :=
    calc
      _ = Spec.map (CommRingCat.ofHom (TauCeti.RatFunc.rescale t⁻¹).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (functionFieldEquiv K).toRingHom) ≫
              (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc]
      _ = polynomialPoint K ι 0 (ι ((t⁻¹ : Kˣ) : K) * RatFunc.X) := by
          rw [SpecMap_functionFieldEquiv_fromSpecStalk, SpecMap_polynomialPoint]
          exact congrArg₂ (polynomialPoint K · 0 ·)
            (TauCeti.RatFunc.rescale t⁻¹).toAlgHom.comp_algebraMap
            ((TauCeti.RatFunc.rescale_X t⁻¹).trans (by rw [← RatFunc.algebraMap_eq_C]))
      _ = polynomialPoint K ι 0 RatFunc.X ≫ (scalingBy K t).hom :=
          (polynomialPoint_chartZero_comp_scalingBy K ι RatFunc.X t).symm
      _ = Spec.map (CommRingCat.ofHom (functionFieldEquiv K).toRingHom) ≫
            (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) ≫
              (scalingBy K t).hom := by
          rw [← SpecMap_functionFieldEquiv_fromSpecStalk, Category.assoc]
      _ = _ := by
          rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, CommRingCat.ofHom_comp,
            CommRingCat.ofHom_hom, Spec.map_comp_assoc]
  rw [cancel_mono, Spec.map_inj] at hspec
  exact (congrArg CommRingCat.Hom.hom hspec).symm

/-- `functionFieldEquiv K` intertwines the function-field endomorphism of `qShift K q` with
`TauCeti.RatFunc.rescale q`. -/
theorem functionFieldEquiv_intertwines_qShift (q : Kˣ) :
    (functionFieldEquiv K).toRingHom.comp (qShift K q).hom.functionFieldMap.hom =
      (TauCeti.RatFunc.rescale q).toRingHom.comp (functionFieldEquiv K).toRingHom := by
  simpa [qShift_def] using functionFieldEquiv_scalingBy_functionFieldMap K q⁻¹

/-- Evaluation of `(qShift K q).hom.functionFieldMap` under `functionFieldEquiv K`. -/
@[simp]
theorem functionFieldEquiv_qShift_functionFieldMap (q : Kˣ)
    (x : (projectiveLine K).functionField) :
    functionFieldEquiv K ((qShift K q).hom.functionFieldMap x) =
      TauCeti.RatFunc.rescale q (functionFieldEquiv K x) :=
  congrArg (fun φ : (projectiveLine K).functionField →+* RatFunc K ↦ φ x)
    (functionFieldEquiv_intertwines_qShift K q)

end FunctionField

end TauCeti.AlgebraicGeometry.projectiveLine
