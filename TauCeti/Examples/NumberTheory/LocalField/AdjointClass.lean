/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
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
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, SpecialLinear.mapDomain_conjugationMap, ne_eq,
    MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
  rintro ⟨y, hy⟩
  obtain ⟨g, rfl⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective 2 y
  let S := SpecialLinearGroup.toGL (SpecialLinear.pointsMulEquiv (R := E) (A := Breve E) 2 s)
  have h : ProjectiveGeneralLinear.pointOfMatrix (R := E) 2
      (g * b * (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E) g)⁻¹ * S⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one, ← hy, map_mul, map_mul, map_inv,
      ProjectiveGeneralLinear.mapValue_pointOfMatrix]
    -- What remains is that the two coercions of `σ` to a ring homomorphism agree.
    rfl
  rw [ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨c, hc⟩ := h
  -- Up to elements of valuation `1`, the determinant `-π` of `b` is the square of `c`.
  have hd := congrArg (fun M ↦ valuation (Breve E) M.det) hc
  have hg : valuation (Breve E) (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E) g :
      Matrix (Fin 2) (Fin 2) (Breve E)).det =
        valuation (Breve E) (g : Matrix (Fin 2) (Fin 2) (Breve E)).det :=
    (congrArg _ ((frobenius E : Breve E →+* Breve E).map_det _).symm).trans
      (frobenius_valuation_eq _)
  have hg₀ : valuation (Breve E) (g : Matrix (Fin 2) (Fin 2) (Breve E)).det ≠ 0 := by
    simpa using g.det_ne_zero
  have hS : (S : Matrix (Fin 2) (Fin 2) (Breve E)).det = 1 :=
    (SpecialLinear.pointsMulEquiv (R := E) (A := Breve E) 2 s).det_coe
  simp only [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow, Units.val_mul, det_mul, map_mul, coe_units_inv, det_nonsing_inv,
    Ring.inverse_eq_inv', map_inv₀, hb, hS, hg, inv_one, mul_one, det_fin_two_of,
    zero_mul, zero_sub, Valuation.map_neg] at hd
  rw [mul_right_comm, mul_inv_cancel₀ hg₀, one_mul] at hd
  have hu : (valuation (Breve E)).IsUniformizer (c * c) :=
    ((map_mul ..).trans (sq _).symm).trans (hd.trans hπ.isUniformizer_algebraMap_breve)
  have hc1 : valuation (Breve E) c ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    exact hd ▸ hπ.valuation_algebraMap_breve_lt_one.le
  let c₀ : 𝒪[Breve E] := ⟨c, hc1⟩
  exact (isUniformizer_valuation_coe_iff (ϖ := c₀ * c₀)).1 hu |>.not_isSquare ⟨c₀, rfl⟩
