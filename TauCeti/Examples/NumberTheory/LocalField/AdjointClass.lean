/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.CenterQuotient

/-!
# Examples for basic classes and the quotient by the center

Let `E` be a nonarchimedean local field with uniformizer `π`.

* For `n > 0` the center of `GL_n` is the torus `𝔾ₘ`, so every class in the unramified Galois
  cohomology of `GL_n / Z(GL_n)` is the adjoint class of a basic class of `GL_n`.
* The center `μ₂` of `SL₂` is not a torus, and `B(SL₂) → B(PGL₂)` is not surjective. The image of
  `!![0, π; 1, 0]` in `PGL₂(Breve E)` represents a class that comes from the unramified Galois
  cohomology of `PGL₂`, and is therefore basic, but does not come from `B(SL₂)`.
-/

open CategoryTheory Matrix TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

section GeneralLinear

universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ}

example (hn : 0 < n) (y : NonabelianH1 Gal(Unramified E/E) (GaloisPoints E
      (FiniteTypeCommHopfAlgCat.of E (GeneralLinear.coordinateHopfAlgebra E n)).centerQuotient
      (Unramified E))) :
    ∃ (x : KottwitzSet E (FiniteTypeCommHopfAlgCat.of E (GeneralLinear.coordinateHopfAlgebra E n)))
      (hx : KottwitzSet.IsBasic x), hx.adjointClass = y := by
  refine torusCommHopfAlgProperty.exists_isBasic_adjointClass_eq ?_ y
  have h := (splitTorusCommHopfAlgProperty_laurentPolynomial E).torus
  exact (torusCommHopfAlgProperty E).prop_of_iso
    (ObjectProperty.isoMk _ (GeneralLinear.centerCoordinateLaurentIso n hn).symm) h

end GeneralLinear

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : 𝒪[E]} (hπ : Irreducible π) {b : GL (Fin 2) (Breve E)}
  (hb : (b : Matrix (Fin 2) (Fin 2) (Breve E)) = !![0, algebraMap E (Breve E) π; 1, 0])

include hb

-- The class comes from Galois cohomology, since `b * σ(b)` is the scalar matrix `π`.
example : (.mk _ (ProjectiveGeneralLinear.pointOfMatrix 2 b) :
      KottwitzSet E (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 E)) ∈
    Set.range
      (nonabelianH1ToKottwitzSet E (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 E)) := by
  have h : ProjectiveGeneralLinear.pointOfMatrix (R := E) 2 b *
      AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E)
        (ProjectiveGeneralLinear.pointOfMatrix 2 b) = 1 := by
    rw [ProjectiveGeneralLinear.mapValue_pointOfMatrix, ← map_mul,
      ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨algebraMap E (Breve E) π, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, Matrix.mul_apply]
  have h₂ : (AlgHom.mapValue (frobenius E : Breve E →ₐ[E] Breve E)).twistedNorm 2
      (ProjectiveGeneralLinear.pointOfMatrix (R := E) 2 b) = 1 := by
    rw [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_zero,
      MonoidHom.map_one, mul_one, h]
  -- The class is given explicitly, because unification over `Breve E` is slow.
  have key := mem_range_nonabelianH1ToKottwitzSet_iff
    (H := ProjectiveGeneralLinear.coordinateHopfAlgebra 2 E)
    (x := .mk _ (ProjectiveGeneralLinear.pointOfMatrix (R := E) 2 b))
  exact key.2 ⟨2, two_ne_zero, _, h₂, rfl⟩

include hπ

-- It does not come from `SL₂`, since `det b = -π` has odd order.
example (x : KottwitzSet E (SpecialLinear.coordinateHopfAlgebra E 2)) :
    AlgHom.TwistedConjClasses.mapDomain _ (SpecialLinear.conjugationMap 2 E).hom x ≠
      .mk _ (ProjectiveGeneralLinear.pointOfMatrix 2 b) := by
  obtain ⟨s, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ x
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, ne_eq, MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  rintro ⟨y, hy⟩
  obtain ⟨g, rfl⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective 2 y
  -- A `σ`-conjugate of `b` lifts to `SL₂`, so its determinant is a square.
  obtain ⟨c, hc⟩ := (SpecialLinear.pointOfMatrix_mem_range_mapDomain_conjugationMap_iff (R := E)
      (g := g * b * (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E) g)⁻¹)).1 <| by
    refine ⟨s, ?_⟩
    rw [← hy, ProjectiveGeneralLinear.mapValue_pointOfMatrix, AlgEquiv.toAlgHom_toRingHom, map_mul,
      map_mul, map_inv]
  -- The order of the determinant does not change under `σ`-conjugation.
  have hκ := congrArg
    (MonoidHom.TwistedConjClasses.kottwitzInvariant (discreteNormalization_frobenius E))
    (MonoidHom.TwistedConjClasses.mk_mul_mul_inv (σ := GeneralLinearGroup.map
      (frobenius E : Breve E →+* Breve E)) g b)
  have hdet : (valuation (Breve E)).discreteNormalization.ord
      (b : Matrix (Fin 2) (Fin 2) (Breve E)).det = 1 := by
    rw [hb, det_fin_two_of, zero_mul, mul_one, zero_sub, Valuation.ord_neg]
    exact hπ.isUniformizer_algebraMap_breve.ord_discreteNormalization
  rw [MonoidHom.TwistedConjClasses.kottwitzInvariant_mk,
    MonoidHom.TwistedConjClasses.kottwitzInvariant_mk, hdet, ← GeneralLinearGroup.val_det_apply,
    ← hc, Units.val_pow_eq_pow_val, Valuation.ord_pow] at hκ
  omega
