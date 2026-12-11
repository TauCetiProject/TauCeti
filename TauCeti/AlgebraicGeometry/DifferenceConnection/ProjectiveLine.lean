/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Rational `q`-difference connections on the projective line

Scaling the first homogeneous coordinate by `q⁻¹` gives the automorphism `qShift R q` of
`ℙ¹_R`, which acts on the affine coordinate `z = X₁ / X₀` of the first polynomial chart as
`z ↦ q z`. Over a field `K` (for example `K = ℂ`), the identification
`projectiveLine.functionFieldEquiv K : k(ℙ¹_K) ≃ₐ[K] K(X)` intertwines the function-field
automorphism induced by `qShift K q` with `TauCeti.RatFunc.rescale q : K(X) ≃ₐ[K] K(X)`.
Composing `RationalDifferenceConnection.genericFibreEquivalence` with scalar extension along
`functionFieldEquiv K` yields an equivalence `projectiveLine.qDifferenceEquivalence` from rational
`q`-difference connections on `(ℙ¹_K, z ↦ q z)` to finite-dimensional `q`-difference modules over
`K(X)`.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

section QShift

variable (R : Type u) [CommRing R]

/-- The `q`-shift automorphism `z ↦ q z` on `ℙ¹_R`, realized as `scalingBy R q⁻¹` so that the
affine coordinate `X₁ / X₀` on the first polynomial chart is multiplied by `q`. -/
def qShift (q : Rˣ) : projectiveLine R ≅ projectiveLine R :=
  scalingBy R q⁻¹

/-- Shifting by `q = 1` is the identity automorphism. -/
@[simp]
theorem qShift_one : qShift R 1 = Iso.refl _ := by
  simp [qShift]

/-- Composition of `q`-shifts multiplies the parameters. -/
theorem qShift_mul (q₁ q₂ : Rˣ) :
    qShift R (q₁ * q₂) = qShift R q₂ ≪≫ qShift R q₁ := by
  simp [qShift, mul_inv_rev, scalingBy_mul]

/-- A `q`-shift is an automorphism over `Spec R`. -/
@[reassoc, simp]
theorem qShift_hom_over (q : Rˣ) :
    (qShift R q).hom ≫ (projectiveLine R ↘ Spec (.of R)) =
      (projectiveLine R ↘ Spec (.of R)) :=
  scalingBy_hom_over R q⁻¹

/-- On the first polynomial chart, `qShift R q` multiplies the affine coordinate by `q`. -/
theorem polynomialPoint_chartZero_comp_qShift {A : Type u} [CommRing A]
    (f : R →+* A) (a : A) (q : Rˣ) :
    polynomialPoint R f 0 a ≫ (qShift R q).hom =
      polynomialPoint R f 0 (f (q : R) * a) := by
  simpa [qShift] using polynomialPoint_chartZero_comp_scalingBy R f a q⁻¹

end QShift

section FunctionField

variable (R : Type u) [CommRing R]

private theorem SpecMap_chartSectionsEquiv_fromSpec :
    Spec.map (CommRingCat.ofHom (chartSectionsEquiv R 0).toRingHom) ≫
        (isAffineOpen_image_awayι_top R 0).fromSpec =
      polynomialChartι R 0 := by
  have he : CommRingCat.ofHom (chartSectionsEquiv R 0).toRingHom =
      ((awayι R 0).appIso ⊤).hom ≫ (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (awayEquivPolynomial R 0).toRingHom :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ chartSectionsEquiv_apply R 0 a)
  rw [he, Spec.map_comp_assoc, Spec.map_comp_assoc, Scheme.Hom.appIso_hom',
    IsAffineOpen.SpecMap_appLE_fromSpec _ (hV := isAffineOpen_top _)
      (hU := isAffineOpen_image_awayι_top R 0), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv]
  conv_lhs => rhs; rw [← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  exact (polynomialChartι_def R 0).symm

variable [IsDomain R]

/-- Identifying `k(ℙ¹_R)` with `R(X)` identifies the generic-point morphism `Spec k(ℙ¹_R) ⟶ ℙ¹_R`
with the universal affine point `X` on the first polynomial chart. -/
theorem SpecMap_functionFieldEquiv_fromSpecStalk :
    Spec.map (CommRingCat.ofHom (functionFieldEquiv R).toRingHom) ≫
        (projectiveLine R).fromSpecStalk (genericPoint (projectiveLine R)) =
      polynomialPoint R (algebraMap R (RatFunc R)) 0 RatFunc.X := by
  let hU := isAffineOpen_image_awayι_top R 0
  have hmem : genericPoint (projectiveLine R) ∈ awayι R 0 ''ᵁ ⊤ :=
    ((genericPoint_spec (projectiveLine R)).mem_open_set_iff (awayι R 0 ''ᵁ ⊤).isOpen).mpr
      ⟨(Classical.arbitrary (awayι R 0 ''ᵁ ⊤)).val, trivial,
        (Classical.arbitrary (awayι R 0 ''ᵁ ⊤)).property⟩
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hmem, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc]
  have hring : (projectiveLine R).germToFunctionField (awayι R 0 ''ᵁ ⊤) ≫
      CommRingCat.ofHom (functionFieldEquiv R).toRingHom =
      CommRingCat.ofHom (chartSectionsEquiv R 0).toRingHom ≫
        CommRingCat.ofHom (algebraMap R[X] (RatFunc R)) :=
    CommRingCat.hom_ext <| RingHom.ext fun a ↦ functionFieldEquiv_germToFunctionField R a
  change Spec.map ((projectiveLine R).germToFunctionField (awayι R 0 ''ᵁ ⊤) ≫
      CommRingCat.ofHom (functionFieldEquiv R).toRingHom) ≫ hU.fromSpec = _
  rw [hring, Spec.map_comp_assoc, SpecMap_chartSectionsEquiv_fromSpec]
  have halg : algebraMap R[X] (RatFunc R) =
      Polynomial.eval₂RingHom (algebraMap R (RatFunc R)) RatFunc.X :=
    Polynomial.ringHom_ext (fun r ↦ by simp) (by simp [RatFunc.algebraMap_X])
  rw [halg, polynomialPoint_def]

end FunctionField

section Equivalence

variable (K : Type u) [Field K]

/-- Under `functionFieldEquiv`, a unit scaling `scalingBy K t` on `ℙ¹_K` acts on `K(X)` as
`TauCeti.RatFunc.rescale t⁻¹`. -/
theorem functionFieldEquiv_scalingBy_functionFieldMap (t : Kˣ) :
    (functionFieldEquiv K).toRingHom.comp (scalingBy K t).hom.functionFieldMap.hom =
      (TauCeti.RatFunc.rescale t⁻¹).toRingHom.comp (functionFieldEquiv K).toRingHom := by
  let ι : K →+* RatFunc K := algebraMap K (RatFunc K)
  have heval : CommRingCat.ofHom (Polynomial.eval₂RingHom ι RatFunc.X) ≫
        CommRingCat.ofHom (TauCeti.RatFunc.rescale t⁻¹).toRingHom =
      CommRingCat.ofHom (Polynomial.eval₂RingHom ι (ι ((t⁻¹ : Kˣ) : K) * RatFunc.X)) :=
    CommRingCat.hom_ext <| Polynomial.ringHom_ext
      (fun c ↦ by simpa [ι, RatFunc.algebraMap_C] using TauCeti.RatFunc.rescale_C t⁻¹ c)
      (by simpa [ι, RatFunc.algebraMap_C] using TauCeti.RatFunc.rescale_X t⁻¹)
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
          rw [← Spec.map_comp_assoc]; rfl
      _ = polynomialPoint K ι 0 (ι ((t⁻¹ : Kˣ) : K) * RatFunc.X) := by
          rw [SpecMap_functionFieldEquiv_fromSpecStalk, polynomialPoint_def, ← Spec.map_comp_assoc,
            heval, ← polynomialPoint_def]
      _ = polynomialPoint K ι 0 RatFunc.X ≫ (scalingBy K t).hom :=
          (polynomialPoint_chartZero_comp_scalingBy K ι RatFunc.X t).symm
      _ = Spec.map (CommRingCat.ofHom (functionFieldEquiv K).toRingHom) ≫
            (projectiveLine K).fromSpecStalk (genericPoint (projectiveLine K)) ≫
              (scalingBy K t).hom := by
          rw [← SpecMap_functionFieldEquiv_fromSpecStalk, Category.assoc]
      _ = _ := by
          rw [← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc]; rfl
  rw [cancel_mono, Spec.map_inj] at hspec
  exact (congrArg CommRingCat.Hom.hom hspec).symm

/-- `functionFieldEquiv K` intertwines the function-field endomorphism of `qShift K q` with
`TauCeti.RatFunc.rescale q`. -/
theorem functionFieldEquiv_intertwines_qShift (q : Kˣ) :
    (functionFieldEquiv K).toRingHom.comp (qShift K q).hom.functionFieldMap.hom =
      (TauCeti.RatFunc.rescale q).toRingHom.comp (functionFieldEquiv K).toRingHom := by
  simpa [qShift] using functionFieldEquiv_scalingBy_functionFieldMap K q⁻¹

/-- Evaluation of `(qShift K q).hom.functionFieldMap` under `functionFieldEquiv K`. -/
@[simp]
theorem functionFieldEquiv_qShift_functionFieldMap (q : Kˣ)
    (x : (projectiveLine K).functionField) :
    functionFieldEquiv K ((qShift K q).hom.functionFieldMap x) =
      TauCeti.RatFunc.rescale q (functionFieldEquiv K x) :=
  congrArg (fun φ : (projectiveLine K).functionField →+* RatFunc K ↦ φ x)
    (functionFieldEquiv_intertwines_qShift K q)

/-- **Generic fibre equivalence for `q`-difference connections on `ℙ¹_K`.** Rational difference
connections with rational horizontal morphisms on `(ℙ¹_K, z ↦ q z)` (in particular for `K = ℂ`)
are equivalent to finite-dimensional `q`-difference modules over `(K(X), z ↦ q z)`. -/
def qDifferenceEquivalence (q : Kˣ) :
    RationalDifferenceConnection.WithRationalHom (qShift K q) ≌
      (FrobeniusModuleCat.isFiniteProjective
        (TauCeti.RatFunc.rescale q).toRingHom).FullSubcategory :=
  (RationalDifferenceConnection.genericFibreEquivalence (qShift K q)).trans
    (FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence
      (functionFieldEquiv K).toRingEquiv (functionFieldEquiv_intertwines_qShift K q))

/-- The forward functor of `qDifferenceEquivalence` takes the generic fibre and transports scalars
along `functionFieldEquiv K`. -/
@[simp]
theorem qDifferenceEquivalence_functor (q : Kˣ) :
    (qDifferenceEquivalence K q).functor =
      RationalDifferenceConnection.genericFibreFunctor (qShift K q) ⋙
        FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.toRingHom
          (functionFieldEquiv_intertwines_qShift K q) := by
  rw [qDifferenceEquivalence, Equivalence.trans_functor,
    RationalDifferenceConnection.genericFibreEquivalence_functor,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_functor]

/-- The quasi-inverse of `qDifferenceEquivalence` extends scalars back to `k(ℙ¹_K)` and applies
the trivial-bundle realization. -/
@[simp]
theorem qDifferenceEquivalence_inverse (q : Kˣ) :
    (qDifferenceEquivalence K q).inverse =
      FrobeniusModuleCat.extendScalarsFiniteProjective
          (functionFieldEquiv K).toRingEquiv.symm.toRingHom
          (FrobeniusModuleCat.ringEquiv_symm_intertwines
            (functionFieldEquiv K).toRingEquiv (functionFieldEquiv_intertwines_qShift K q)) ⋙
        (RationalDifferenceConnection.genericFibreEquivalence (qShift K q)).inverse := by
  rw [qDifferenceEquivalence, Equivalence.trans_inverse,
    FrobeniusModuleCat.extendScalarsFiniteProjectiveEquivalence_inverse]

end Equivalence

end

end TauCeti.AlgebraicGeometry.projectiveLine
