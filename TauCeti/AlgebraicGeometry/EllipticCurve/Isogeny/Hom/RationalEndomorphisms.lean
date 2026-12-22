/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import Mathlib.Algebra.QuadraticAlgebra.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication

/-!
# Endomorphisms over `ℚ` are multiplication by integers

A morphism `f : W₁ → W₂` of elliptic curves pulls the invariant differential `ω₂` back to a
constant multiple `f^*ω₂ = c ω₁`. This file names that constant `differentialScalar f` and
records its compatibility with addition, composition, negation and scalar action. In
characteristic zero it vanishes only for the zero morphism, so it is injective on morphisms.

For an endomorphism `f` of an elliptic curve `W`, the dual isogeny gives the characteristic
polynomial `f² = t f - deg f` with integer coefficients, where `t` is the trace
(`TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree`). Applying `differentialScalar` shows
that the scalar `c` is integral over `ℤ`. Over `ℚ`, an integral rational number is an integer,
so `f` is multiplication by that integer: the canonical ring map `ℤ → Hom W W` is bijective.
This includes elliptic curves with geometric complex multiplication; geometric endomorphisms
defined only over an extension need not be rational integers.

## Main definitions

* `TauCeti.Isogeny.Hom.differentialScalar`: the scalar by which a morphism acts on the invariant
  differential.
* `TauCeti.Isogeny.Hom.differentialScalarRingHom`: the action of the endomorphism ring on the
  invariant differential line.
* `TauCeti.Isogeny.Hom.intEndRingEquiv`: for an elliptic curve over `ℚ`, the ring equivalence
  `ℤ ≃+* Hom W W`.

## Main results

* `TauCeti.Isogeny.Hom.differentialScalar_eq_zero_iff`: in characteristic zero, the differential
  scalar vanishes exactly at the zero morphism.
* `TauCeti.Isogeny.Hom.isIntegral_differentialScalar`: the differential scalar of an endomorphism
  is integral over `ℤ`.
* `TauCeti.Isogeny.Hom.existsUnique_eq_intCast`: over `ℚ`, every endomorphism is multiplication
  by a unique integer.
* `TauCeti.Isogeny.Hom.intCastRingHom_bijective`: the canonical ring map `ℤ → Hom W W` is
  bijective.
* `TauCeti.Isogeny.Hom.degree_intCast`: multiplication by `n` has degree `n²`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.2–III.4.3, III.5,
  III.6.2 and III.9.
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}

/-! ### The differential scalar of a morphism -/

section DifferentialScalar

variable [W₁.IsElliptic] [W₂.IsElliptic]

/-- **The scalar by which a morphism acts on the invariant differential**: the unique `c ∈ F`
with `f^*ω₂ = c ω₁`. It is `0` for the zero morphism. -/
noncomputable def differentialScalar (f : Hom W₁ W₂) : F :=
  (f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul).choose

/-- The defining property of the differential scalar. -/
theorem pullbackDifferential_eq_smul_differentialScalar (f : Hom W₁ W₂) :
    f.pullbackDifferential (invariantDifferential W₂) =
      f.differentialScalar • invariantDifferential W₁ :=
  (f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul).choose_spec.1

/-- A scalar satisfying the defining equation of the differential scalar equals it. -/
theorem differentialScalar_eq_of_pullbackDifferential_eq_smul {f : Hom W₁ W₂} {c : F}
    (hc : f.pullbackDifferential (invariantDifferential W₂) =
      c • invariantDifferential W₁) :
    c = f.differentialScalar :=
  (f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul).choose_spec.2 c hc

@[simp]
theorem differentialScalar_zero : (0 : Hom W₁ W₂).differentialScalar = 0 := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul (c := 0) ?_
  rw [Hom.pullbackDifferential_zero, LinearMap.zero_apply, zero_smul]

@[simp]
theorem differentialScalar_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    (Hom.id W).differentialScalar = 1 := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul (c := 1) ?_
  rw [Hom.pullbackDifferential_id, LinearMap.id_apply, one_smul]

/-- The differential scalar is additive in the morphism. -/
@[simp]
theorem differentialScalar_add (f g : Hom W₁ W₂) :
    (f + g).differentialScalar = f.differentialScalar + g.differentialScalar := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul ?_
  rw [Hom.pullbackDifferential_add_invariantDifferential,
    pullbackDifferential_eq_smul_differentialScalar f,
    pullbackDifferential_eq_smul_differentialScalar g, add_smul]

/-- The differential scalar is negated by negation of the morphism. -/
@[simp]
theorem differentialScalar_neg (f : Hom W₁ W₂) :
    (-f).differentialScalar = -f.differentialScalar := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul ?_
  rw [Hom.pullbackDifferential_neg_invariantDifferential,
    pullbackDifferential_eq_smul_differentialScalar f, neg_smul]

/-- The differential scalar is subtracted under subtraction of morphisms. -/
@[simp]
theorem differentialScalar_sub (f g : Hom W₁ W₂) :
    (f - g).differentialScalar = f.differentialScalar - g.differentialScalar := by
  simp only [sub_eq_add_neg, differentialScalar_add, differentialScalar_neg, sub_eq_add_neg]

/-- The differential scalar is multiplicative under composition. -/
@[simp]
theorem differentialScalar_comp {W₃ : WeierstrassCurve.Affine F} [W₃.IsElliptic]
    (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).differentialScalar = f.differentialScalar * g.differentialScalar := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul ?_
  rw [Hom.pullbackDifferential_comp, LinearMap.comp_apply,
    pullbackDifferential_eq_smul_differentialScalar g,
    LinearMap.map_smul, pullbackDifferential_eq_smul_differentialScalar f, smul_smul, mul_comm]

/-- The differential scalar of multiplication by an integer. -/
@[simp]
theorem differentialScalar_intCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : Hom W W)).differentialScalar = (n : F) := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul ?_
  have hn : ((n : Hom W W)) = n • Hom.id W := by
    rw [← Hom.one_def, ← zsmul_one]
  rw [hn, Hom.pullbackDifferential_zsmul_id_invariantDifferential, Int.cast_smul_eq_zsmul]

/-- Base change along a field homomorphism commutes with the differential scalar. -/
@[simp]
theorem differentialScalar_map {K : Type*} [Field K] (f : Hom W₁ W₂) (g : F →+* K) :
    (f.map g).differentialScalar = g f.differentialScalar := by
  symm
  refine differentialScalar_eq_of_pullbackDifferential_eq_smul ?_
  rcases f.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · simp
  · rw [Hom.ofIsogeny_map, Hom.pullbackDifferential_ofIsogeny]
    have hspec : φ.pullbackDifferential (invariantDifferential W₂) =
        (Hom.ofIsogeny φ).differentialScalar • invariantDifferential W₁ := by
      simpa only [Hom.pullbackDifferential_ofIsogeny] using
        pullbackDifferential_eq_smul_differentialScalar (Hom.ofIsogeny φ)
    exact Isogeny.map_pullbackDifferential_invariantDifferential_eq_smul φ g hspec

/-- The endomorphism ring acts on the invariant differential line by the differential scalar. -/
noncomputable def differentialScalarRingHom (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Hom W W →+* F where
  toFun := differentialScalar
  map_zero' := differentialScalar_zero
  map_one' := by simp [Hom.one_def]
  map_add' := differentialScalar_add
  map_mul' f g := by
    rw [Hom.mul_def, differentialScalar_comp, mul_comm]

/-- **The differential scalar vanishes only for the zero morphism in characteristic zero**. -/
theorem differentialScalar_eq_zero_iff [CharZero F] (f : Hom W₁ W₂) :
    f.differentialScalar = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨φ, rfl⟩ := f.eq_zero_or_exists_ofIsogeny.resolve_left hf
    have hc : (Hom.ofIsogeny φ).pullbackDifferential (invariantDifferential W₂) =
        (0 : F) • invariantDifferential W₁ := by
      rw [← h, ← pullbackDifferential_eq_smul_differentialScalar (Hom.ofIsogeny φ)]
    have hc' : φ.pullbackDifferential (invariantDifferential W₂) =
        (0 : F) • invariantDifferential W₁ := by
      simpa only [Hom.pullbackDifferential_ofIsogeny] using hc
    exact Isogeny.ne_zero_of_pullbackDifferential_eq_smul φ hc' rfl
  · rintro rfl
    exact differentialScalar_zero

/-- **The differential scalar is injective on morphisms in characteristic zero**. -/
theorem differentialScalar_injective [CharZero F] :
    Function.Injective (differentialScalar : Hom W₁ W₂ → F) := by
  intro f g h
  have hsub : (f - g).differentialScalar = 0 := by
    rw [differentialScalar_sub, h, sub_self]
  exact sub_eq_zero.mp ((differentialScalar_eq_zero_iff (f - g)).mp hsub)

/-- The differential scalar is nonzero exactly for nonzero morphisms in characteristic zero. -/
theorem differentialScalar_ne_zero_iff [CharZero F] (f : Hom W₁ W₂) :
    f.differentialScalar ≠ 0 ↔ f ≠ 0 :=
  not_congr (differentialScalar_eq_zero_iff f)

end DifferentialScalar

/-! ### Integrality of endomorphisms and the rational endomorphism ring -/

section IntegralEndomorphisms

/-- **The differential scalar of an endomorphism is integral over `ℤ`**: the characteristic
polynomial `f² = t f - deg f` has integer coefficients. -/
theorem isIntegral_differentialScalar (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (f : Hom W W) : IsIntegral ℤ f.differentialScalar := by
  set t : ℤ := QuadraticMap.polar (fun h : Hom W W => (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  have hrel : f * f = t • f - d • (1 : Hom W W) :=
    Hom.mul_self_eq_polar_smul_sub_degree f
  have hring : f.differentialScalar * f.differentialScalar =
      (t : F) * f.differentialScalar - (d : F) := by
    have h := congrArg (differentialScalarRingHom W) hrel
    simp only [RingHom.map_mul, RingHom.map_sub, zsmul_eq_mul, mul_one,
      map_intCast] at h
    exact h
  refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d,
    by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C, pow_two]
  linear_combination hring

/-- **The differential scalar of an endomorphism over `ℚ` is a rational integer**. -/
theorem differentialScalar_exists_intCast (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (f : Hom W W) : ∃ n : ℤ, (n : ℚ) = f.differentialScalar := by
  have hint := isIntegral_differentialScalar (F := ℚ) W f
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨n, by simpa using hn⟩

/-- An endomorphism over `ℚ` equals the integer cast of its differential scalar. -/
theorem differentialScalar_eq_intCast_iff (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (f : Hom W W) (n : ℤ) :
    f.differentialScalar = (n : ℚ) ↔ f = (n : Hom W W) := by
  constructor
  · intro h
    have hsub : f - (n : Hom W W) = 0 := by
      refine (differentialScalar_eq_zero_iff (F := ℚ) (W₁ := W) (W₂ := W) _).mp ?_
      rw [differentialScalar_sub, h, differentialScalar_intCast, sub_self]
    exact sub_eq_zero.mp hsub
  · rintro rfl
    exact differentialScalar_intCast W n

/-- **Every endomorphism of an elliptic curve over `ℚ` is multiplication by a unique integer**. -/
theorem existsUnique_eq_intCast (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (f : Hom W W) : ∃! n : ℤ, f = (n : Hom W W) := by
  obtain ⟨n, hn⟩ := differentialScalar_exists_intCast W f
  refine ⟨n, (differentialScalar_eq_intCast_iff W f n).mp hn.symm, fun m hm => ?_⟩
  have hscalar : f.differentialScalar = (m : ℚ) := by
    rw [hm, differentialScalar_intCast]
  exact_mod_cast (hn.trans hscalar).symm

/-- **The canonical ring map `ℤ → Hom W W` is bijective for an elliptic curve over `ℚ`**. -/
theorem intCastRingHom_bijective (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    Function.Bijective (Int.castRingHom (Hom W W)) := by
  refine ⟨fun m n h => ?_, fun f => ?_⟩
  · have hm : (m : ℚ) = (n : ℚ) := by
      have h' := congrArg (differentialScalarRingHom W) h
      simpa [differentialScalarRingHom, differentialScalar_intCast] using h'
    exact_mod_cast hm
  · obtain ⟨n, hn, -⟩ := existsUnique_eq_intCast W f
    exact ⟨n, hn.symm⟩

/-- **The endomorphism ring of an elliptic curve over `ℚ` is `ℤ`**: the canonical ring map
`ℤ → Hom W W` is a ring equivalence. -/
noncomputable def intEndRingEquiv (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    ℤ ≃+* Hom W W :=
  RingEquiv.ofBijective (Int.castRingHom (Hom W W)) (intCastRingHom_bijective W)

theorem intEndRingEquiv_apply (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] (n : ℤ) :
    intEndRingEquiv W n = (n : Hom W W) :=
  (rfl)

/-- The inverse of `intEndRingEquiv` is the differential scalar, read as an integer. -/
theorem differentialScalar_eq_intEndRingEquiv_symm (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (f : Hom W W) :
    f.differentialScalar = (((intEndRingEquiv W).symm f : ℤ) : ℚ) := by
  have h : (((intEndRingEquiv W).symm f : ℤ) : Hom W W) = f := by
    simpa using (intEndRingEquiv W).apply_symm_apply f
  have h' := congrArg (differentialScalar : Hom W W → ℚ) h
  rw [differentialScalar_intCast] at h'
  exact h'.symm

/-- **Multiplication by an integer in the endomorphism ring has degree its square**. -/
@[simp]
theorem degree_intCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : Hom W W)).degree = n.natAbs ^ 2 := by
  have hn : ((n : Hom W W)) = n • Hom.id W := by
    rw [← Hom.one_def, ← zsmul_one]
  rw [hn, Hom.degree_zsmul, Hom.degree_id, mul_one]

end IntegralEndomorphisms

/-! ### Examples and checks -/

section Examples

open TauCeti.CurveX3SubX

variable (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]

example : (0 : Hom W W).differentialScalar = 0 := by simp

example : (1 : Hom W W).differentialScalar = 1 := by
  rw [Hom.one_def, differentialScalar_id]

example : ((-2 : ℤ) : Hom W W).differentialScalar = -2 := by
  rw [differentialScalar_intCast]
  norm_num

example : ((-2 : ℤ) : Hom W W).degree = 4 := by
  rw [degree_intCast]
  norm_num

/-- The Gaussian integer `i` on `y² = x³ + a₄x` pulls the invariant differential back by `i`. -/
private theorem differentialScalar_gaussianIntCMAction_sqrtd {K : Type*} [Field K]
    (W : WeierstrassCurve.Affine K) [W.IsShortNF] [W.IsElliptic]
    (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd : Hom W W).differentialScalar = i := by
  have h : (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pullbackDifferential
      (invariantDifferential W) = i • invariantDifferential W := by
    simpa using WeierstrassCurve.pullbackDifferential_gaussianIntCMAction_invariantDifferential
      W ha₆ hi Zsqrtd.sqrtd
  exact (differentialScalar_eq_of_pullbackDifferential_eq_smul h).symm

private abbrev QI := QuadraticAlgebra ℚ (-1) 0

private theorem qI_not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

private local instance : Fact (¬ IsSquare (-1 : ℚ)) := ⟨qI_not_isSquare_neg_one⟩

private theorem qI_omega_sq : (QuadraticAlgebra.omega : QI) ^ 2 = -1 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add]
  simp

private theorem qI_omega_notMem_range_intCast :
    (QuadraticAlgebra.omega : QI) ∉ Set.range (Int.cast : ℤ → QI) := by
  rintro ⟨n, hn⟩
  have h := congrArg QuadraticAlgebra.im hn
  simp at h

private local instance : (CurveX3SubX.curve QI).IsShortNF :=
  ⟨CurveX3SubX.curve_a₁ QI, CurveX3SubX.curve_a₂ QI, CurveX3SubX.curve_a₃ QI⟩

private local instance : (CurveX3SubX.curve ℚ).IsShortNF :=
  ⟨CurveX3SubX.curve_a₁ ℚ, CurveX3SubX.curve_a₂ ℚ, CurveX3SubX.curve_a₃ ℚ⟩

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` has differential scalar `i` and is
not multiplication by an integer. -/
example :
    ((CurveX3SubX.curve QI).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QI) qI_omega_sq Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine).differentialScalar =
      (QuadraticAlgebra.omega : QI) :=
  differentialScalar_gaussianIntCMAction_sqrtd _ (by simp) qI_omega_sq

example :
    ((CurveX3SubX.curve QI).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QI) qI_omega_sq Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine) ∉
      Set.range (Int.cast :
        ℤ → Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine) := by
  rintro ⟨n, hn⟩
  have hscalar := congrArg (differentialScalar :
    Hom (CurveX3SubX.curve QI).toAffine (CurveX3SubX.curve QI).toAffine → QI) hn
  rw [differentialScalar_gaussianIntCMAction_sqrtd _ (by simp) qI_omega_sq,
    differentialScalar_intCast] at hscalar
  exact qI_omega_notMem_range_intCast ⟨n, hscalar⟩

/-- The Gaussian endomorphism of `y² = x³ - x` over `ℚ(i)` is not the base change of an
endomorphism over `ℚ`. -/
private abbrev curveQI := ((CurveX3SubX.curve ℚ).map (algebraMap ℚ QI)).toAffine

example :
    ¬ ∃ f : Hom (CurveX3SubX.curve ℚ).toAffine (CurveX3SubX.curve ℚ).toAffine,
      f.map (algebraMap ℚ QI) =
        (curveQI.gaussianIntCMAction (by simp [curveQI]) (QuadraticAlgebra.omega : QI)
          qI_omega_sq Zsqrtd.sqrtd : Hom curveQI curveQI) := by
  rintro ⟨f, hf⟩
  have hscalar := congrArg (differentialScalar : Hom curveQI curveQI → QI) hf
  rw [differentialScalar_map, differentialScalar_gaussianIntCMAction_sqrtd _ (by simp [curveQI])
    qI_omega_sq] at hscalar
  obtain ⟨m, hm⟩ := differentialScalar_exists_intCast _ f
  apply qI_omega_notMem_range_intCast
  refine ⟨m, ?_⟩
  simpa [← hm] using hscalar

/-- `y² = x³ - x` has geometric complex multiplication, but every endomorphism defined over `ℚ`
is an integer. -/
example :
    (CurveX3SubX.curve ℚ).HasGeometricCM ∧
      Function.Bijective (Int.castRingHom (Hom (CurveX3SubX.curve ℚ).toAffine
        (CurveX3SubX.curve ℚ).toAffine)) := by
  constructor
  · exact (CurveX3SubX.curve ℚ).hasGeometricCM_of_a₆_eq_zero (CurveX3SubX.curve_a₆ ℚ)
  · exact intCastRingHom_bijective _

end Examples

end TauCeti.Isogeny.Hom

end
