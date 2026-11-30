/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import TauCeti.Topology.MetricSpace.Ultra.Prod

import TauCeti.Algebra.TrivSqZeroExt.Basic

/-!
# The dual numbers with the maximum norm

The ring of dual numbers `K[ε]`, `ε ^ 2 = 0`, with the maximum norm `‖a + b ε‖ = max ‖a‖ ‖b‖`
of its two coefficients (`TauCeti.MaxDualNumber`). Mathlib's `DualNumber K` carries the `ℓ¹`
norm `‖a‖ + ‖b‖` instead, which is not ultrametric, so the maximum norm lives on a type synonym.
Over a complete ultrametric normed ring `K` with `‖1‖ = 1` it is a complete ultrametric normed
ring with `‖1‖ = 1` and `‖ε‖ = 1`, and its norm is not multiplicative since `ε * ε = 0`.

It is a basic example of a nonreduced ultrametric Banach ring (and Banach `𝕜`-algebra whenever `K`
is a normed `𝕜`-algebra), built on Mathlib's `DualNumber K` (`TrivSqZeroExt K K`) through the ring
and algebra identifications `TauCeti.MaxDualNumber.ofDualNumber` and
`TauCeti.MaxDualNumber.ofDualNumberAlgEquiv`, with canonical bounded inclusion
`TauCeti.MaxDualNumber.inlHom` and projection `TauCeti.MaxDualNumber.fstHom` modulo nilpotents.
-/

public section

namespace TauCeti

/-- The dual numbers `K[ε]` with the maximum norm `‖a + b ε‖ = max ‖a‖ ‖b‖` of the two
coefficients, in place of the `ℓ¹` norm Mathlib puts on `DualNumber K`. -/
@[expose] def MaxDualNumber (K : Type*) : Type _ := DualNumber K

namespace MaxDualNumber

variable {K : Type*} [NormedCommRing K] [IsUltrametricDist K]

/-- The maximum norm of the coefficients of dual numbers is submultiplicative, because the norm of
`K` is ultrametric: `‖a * d + b * c‖ ≤ max ‖a * d‖ ‖b * c‖`. -/
private theorem max_norm_mul_le (a b : DualNumber K) :
    max ‖(a * b).fst‖ ‖(a * b).snd‖ ≤ max ‖a.fst‖ ‖a.snd‖ * max ‖b.fst‖ ‖b.snd‖ := by
  rw [TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
    mul_max_of_nonneg _ _ ((norm_nonneg _).trans (le_max_left _ _)),
    max_mul_of_nonneg _ _ (norm_nonneg _), max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact max_le (le_max_of_le_left (le_max_of_le_left (norm_mul_le _ _)))
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (le_max_of_le_right (le_max_of_le_left (norm_mul_le _ _)))
      (le_max_of_le_left (le_max_of_le_right (norm_mul_le _ _)))))

/-- The ring structure of the dual numbers with the maximum norm of the coefficient pair, which
is the norm of `K × K`. -/
noncomputable instance : NormedCommRing (MaxDualNumber K) where
  __ : NormedAddCommGroup (K × K) := inferInstance
  __ : CommRing (DualNumber K) := inferInstance
  -- The norm of `x` is by definition the maximum norm of its coefficients.
  norm_mul_le a b := by exact max_norm_mul_le a b

/-- The identification of `MaxDualNumber K` with Mathlib's dual numbers, as rings. -/
def ofDualNumber : DualNumber K ≃+* MaxDualNumber K := RingEquiv.refl _

/-- The norm of a dual number is the maximum of the norms of its two coefficients. -/
@[simp]
theorem norm_ofDualNumber (x : DualNumber K) :
    ‖ofDualNumber x‖ = max ‖x.fst‖ ‖x.snd‖ := (rfl)

/-- The square-zero generator `ε` of `MaxDualNumber K`. -/
def eps : MaxDualNumber K := ofDualNumber DualNumber.eps

/-- The generator `ε` squares to zero, so `MaxDualNumber K` has nilpotents. -/
@[simp]
theorem eps_mul_eps : (eps * eps : MaxDualNumber K) = 0 := by
  rw [eps, ← map_mul, DualNumber.eps_mul_eps, map_zero]

instance : IsUltrametricDist (MaxDualNumber K) :=
  inferInstanceAs (IsUltrametricDist (K × K))

instance [CompleteSpace K] : CompleteSpace (MaxDualNumber K) :=
  inferInstanceAs (CompleteSpace (K × K))

instance {R : Type*} [SMul R K] : SMul R (MaxDualNumber K) :=
  inferInstanceAs (SMul R (DualNumber K))
instance {R S : Type*} [SMul R K] [SMul S K] [SMul R S] [IsScalarTower R S K] :
    IsScalarTower R S (MaxDualNumber K) := inferInstanceAs (IsScalarTower R S (DualNumber K))
instance {R : Type*} [Semiring R] [Module R K] : Module R (MaxDualNumber K) :=
  inferInstanceAs (Module R (DualNumber K))
instance {R : Type*} [CommSemiring R] [Algebra R K] : Algebra R (MaxDualNumber K) :=
  inferInstanceAs (Algebra R (DualNumber K))

/-- Scalar multiplication on `MaxDualNumber K` is inherited definitionally from `DualNumber K`
through the `inferInstanceAs` synonym, so `ofDualNumber.symm` commutes with `•` by `rfl`. -/
private theorem ofDualNumber_symm_smul {R : Type*} [SMul R K] (r : R) (x : MaxDualNumber K) :
    ofDualNumber.symm (r • x) = r • ofDualNumber.symm x :=
  rfl

private noncomputable def toProd (x : MaxDualNumber K) : K × K :=
  ((ofDualNumber.symm x).fst, (ofDualNumber.symm x).snd)

private theorem toProd_zero : toProd (0 : MaxDualNumber K) = 0 := by
  ext <;> simp [toProd]

private theorem toProd_sub (x y : MaxDualNumber K) : toProd (x - y) = toProd x - toProd y := by
  ext <;> simp [toProd, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub]

private theorem toProd_smul {R : Type*} [SMul R K] (r : R) (x : MaxDualNumber K) :
    toProd (r • x) = r • toProd x := by
  simp only [toProd, ofDualNumber_symm_smul]
  exact Prod.ext (TrivSqZeroExt.fst_smul r (ofDualNumber.symm x))
    (TrivSqZeroExt.snd_smul r (ofDualNumber.symm x))

private theorem norm_toProd (x : MaxDualNumber K) : ‖toProd x‖ = ‖x‖ := by
  obtain ⟨y, rfl⟩ := ofDualNumber.surjective x
  simp [toProd, Prod.norm_mk]

private theorem dist_toProd (x y : MaxDualNumber K) : dist (toProd x) (toProd y) = dist x y := by
  simp only [dist_eq_norm, ← toProd_sub, norm_toProd]

instance {R : Type*} [PseudoMetricSpace R] [Zero R] [SMul R K] [IsBoundedSMul R K] :
    IsBoundedSMul R (MaxDualNumber K) where
  dist_smul_pair' r x y := by
    simpa only [← dist_toProd, toProd_smul] using dist_smul_pair r (toProd x) (toProd y)
  dist_pair_smul' r₁ r₂ x := by
    simpa only [← dist_toProd, toProd_smul, toProd_zero] using
      dist_pair_smul r₁ r₂ (toProd x)
instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 K] : NormedSpace 𝕜 (MaxDualNumber K) where
  norm_smul_le r x := by
    simpa only [← norm_toProd, toProd_smul] using norm_smul_le r (toProd x)
instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 K] : NormedAlgebra 𝕜 (MaxDualNumber K) where
  norm_smul_le := NormedSpace.norm_smul_le

/-- The identification of `MaxDualNumber K` with Mathlib's dual numbers, as `R`-algebras. -/
def ofDualNumberAlgEquiv (R : Type*) [CommSemiring R] [Algebra R K] :
    DualNumber K ≃ₐ[R] MaxDualNumber K := AlgEquiv.refl

@[simp] theorem ofDualNumberAlgEquiv_apply (R : Type*) [CommSemiring R] [Algebra R K]
    (x : DualNumber K) : ofDualNumberAlgEquiv R x = ofDualNumber x := (rfl)
@[simp] theorem norm_algebraMap (a : K) : ‖algebraMap K (MaxDualNumber K) a‖ = ‖a‖ := by
  simp [← (ofDualNumberAlgEquiv K).commutes, TrivSqZeroExt.algebraMap_eq_inl]

/-- The canonical ring inclusion `K →+* MaxDualNumber K`. -/
noncomputable def inlHom (K : Type*) [NormedCommRing K] [IsUltrametricDist K] :
    K →+* MaxDualNumber K :=
  ofDualNumber.toRingHom.comp (TrivSqZeroExt.inlHom K K)

/-- The canonical ring projection `MaxDualNumber K →+* K`. -/
noncomputable def fstHom (K : Type*) [NormedCommRing K] [IsUltrametricDist K] :
    MaxDualNumber K →+* K :=
  (TrivSqZeroExt.fstHom ℕ K K).toRingHom.comp ofDualNumber.symm.toRingHom

/-- Applying `MaxDualNumber.inlHom` embeds an element as the constant part in `MaxDualNumber K`. -/
@[simp]
theorem inlHom_apply (x : K) : inlHom K x = ofDualNumber (TrivSqZeroExt.inl x) := by
  simp only [inlHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    TrivSqZeroExt.inlHom_apply]

/-- Applying `MaxDualNumber.fstHom` extracts the constant coefficient of a dual number. -/
@[simp]
theorem fstHom_apply (y : MaxDualNumber K) : fstHom K y = (ofDualNumber.symm y).fst := by
  simp only [fstHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, TrivSqZeroExt.fstHom_apply]

/-- The canonical inclusion `MaxDualNumber.inlHom K` is bounded with constant `1` for the
maximum norm. -/
theorem isBounded_inlHom (K : Type*) [NormedCommRing K] [IsUltrametricDist K] :
    (inlHom K).IsBounded :=
  ⟨1, zero_lt_one, fun x ↦ by simp⟩

/-- The canonical projection `MaxDualNumber.fstHom K` is bounded with constant `1` for the
maximum norm. -/
theorem isBounded_fstHom (K : Type*) [NormedCommRing K] [IsUltrametricDist K] :
    (fstHom K).IsBounded :=
  ⟨1, zero_lt_one, fun y ↦ by
    obtain ⟨z, rfl⟩ := ofDualNumber.surjective y
    rw [fstHom_apply, RingEquiv.symm_apply_apply, norm_ofDualNumber, one_mul]
    exact le_max_left _ _⟩

/-- Projecting after `MaxDualNumber.inlHom` recovers the original element. -/
theorem fstHom_inlHom (x : K) : fstHom K (inlHom K x) = x := by
  rw [fstHom_apply, inlHom_apply, RingEquiv.symm_apply_apply, TrivSqZeroExt.fst_inl]

/-- Every element of `MaxDualNumber K` differs from `inlHom K (fstHom K y)` by a nilpotent
element. -/
theorem isNilpotent_sub_inlHom_fstHom (y : MaxDualNumber K) :
    IsNilpotent (y - inlHom K (fstHom K y)) := by
  rw [fstHom_apply, inlHom_apply]
  obtain ⟨n, hn⟩ := TrivSqZeroExt.isNilpotent_sub_inl_fst (ofDualNumber.symm y)
  refine ⟨n, ?_⟩
  simpa only [map_sub, map_pow, RingEquiv.apply_symm_apply, map_zero] using
    congrArg ofDualNumber hn

section NormOneClass

variable [NormOneClass K]

instance : NormOneClass (MaxDualNumber K) :=
  ⟨by rw [← map_one ofDualNumber, norm_ofDualNumber]; simp⟩

/-- The generator `ε` has norm one, the norm of its only nonzero coefficient. -/
@[simp]
theorem norm_eps : ‖(eps : MaxDualNumber K)‖ = 1 := by
  rw [eps, norm_ofDualNumber, DualNumber.fst_eps, DualNumber.snd_eps]
  simp

/-- The maximum norm on the dual numbers is not multiplicative: `‖ε * ε‖ = 0` while `‖ε‖ = 1`. -/
theorem not_normMulClass : ¬NormMulClass (MaxDualNumber K) := fun _ ↦ by
  simpa using norm_mul (eps : MaxDualNumber K) eps

end NormOneClass

end MaxDualNumber

end TauCeti
