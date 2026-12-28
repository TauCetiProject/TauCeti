/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.EulerSequence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hermitian splitting of the Euler sequence

Orthogonal projection determines the splitting of the Euler sequence for the standard Hermitian
form. The normalizations on the affine opens give the same radial coefficient and the same
orthogonal lift in the original middle bundle.

## Reference

J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §14, Theorem 14.10, pp. 169–170.
-/

public noncomputable section

open Bundle Function Submodule
open scoped BigOperators Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace Projectivization

variable {n : ℕ}

local notation3 "⟪" v ", " a "⟫ₑ" => inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 a)

private theorem euclideanInner_eq_sum {m : ℕ} (v a : Fin m → ℂ) :
    ⟪v, a⟫ₑ = ∑ k, star (v k) * a k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private theorem euclideanInner_smul_smul {m : ℕ} (c : ℂ) (v a : Fin m → ℂ) :
    ⟪c • v, c • a⟫ₑ = (star c * c) * ⟪v, a⟫ₑ := by
  change inner ℂ (c • WithLp.toLp 2 v) (c • WithLp.toLp 2 a) = _
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, mul_assoc]

private theorem radialScalar_smul_smul {m : ℕ} {c : ℂ} (hc : c ≠ 0) (v a : Fin m → ℂ) :
    ⟪c • v, c • a⟫ₑ / ⟪c • v, c • v⟫ₑ =
      ⟪v, a⟫ₑ / ⟪v, v⟫ₑ := by
  rw [euclideanInner_smul_smul, euclideanInner_smul_smul, mul_div_mul_left]
  exact mul_ne_zero (by simpa using hc) hc

/-- The Hermitian radial coefficient of `a` relative to the homogeneous vector `v`. -/
def radialScalar {m : ℕ} (v a : Fin m → ℂ) : ℂ :=
  ⟪v, a⟫ₑ / ⟪v, v⟫ₑ

private theorem euclideanInner_self_eq_normSq_sum {m : ℕ} (v : Fin m → ℂ) :
    ⟪v, v⟫ₑ = (↑(∑ k, Complex.normSq (v k)) : ℂ) := by
  simp only [euclideanInner_eq_sum, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    starRingEnd_apply]

/-- The coefficient is the Hermitian pairing divided by the squared length. -/
theorem radialScalar_eq_sum {m : ℕ} (v a : Fin m → ℂ) :
    radialScalar v a = (∑ k, star (v k) * a k) / (↑(∑ k, Complex.normSq (v k)) : ℂ) := by
  rw [radialScalar, euclideanInner_self_eq_normSq_sum, euclideanInner_eq_sum]

private theorem euclideanInner_self_ne_zero {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) :
    ⟪v, v⟫ₑ ≠ 0 := by
  exact inner_self_ne_zero.mpr (fun h ↦ hv (congrArg WithLp.ofLp h))

/-- The component of the vector orthogonal to the given homogeneous representative. -/
def orthogonalPart {m : ℕ} (v a : Fin m → ℂ) : Fin m → ℂ :=
  a - radialScalar v a • v

private theorem euclideanInner_orthogonalPart {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0)
    (a : Fin m → ℂ) : ⟪v, orthogonalPart v a⟫ₑ = 0 := by
  change inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 a - radialScalar v a • WithLp.toLp 2 v) = 0
  rw [inner_sub_right, inner_smul_right, radialScalar,
    div_mul_cancel₀ _ (euclideanInner_self_ne_zero hv), sub_self]

private theorem orthogonalPart_smul_smul {m : ℕ} {c : ℂ} (hc : c ≠ 0) (v a : Fin m → ℂ) :
    orthogonalPart (c • v) (c • a) = c • orthogonalPart v a := by
  unfold orthogonalPart
  rw [radialScalar, radialScalar_smul_smul hc, ← radialScalar, smul_sub]
  congr 1
  rw [smul_smul, smul_smul, mul_comm]

private theorem orthogonalPart_eq_of_eq_add_radial {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0)
    {a b : Fin m → ℂ} {c : ℂ} (h : a - b = c • v)
    (ha : ⟪v, a⟫ₑ = 0) (hb : ⟪v, b⟫ₑ = 0) : a = b := by
  have hvanish : c * ⟪v, v⟫ₑ = 0 := by
    rw [← inner_smul_right]
    change ⟪v, c • v⟫ₑ = 0
    rw [← h]
    change inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 a - WithLp.toLp 2 b) = 0
    rw [inner_sub_right, ha, hb, sub_self]
  have hc := (mul_eq_zero.mp hvanish).resolve_right (euclideanInner_self_ne_zero hv)
  exact sub_eq_zero.mp (by simpa [hc] using h)

private def radialScalarLinear {m : ℕ} (v : Fin m → ℂ) : (Fin m → ℂ) →ₗ[ℂ] ℂ where
  toFun := radialScalar v
  map_add' a b := by
    change inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 a + WithLp.toLp 2 b) / ⟪v, v⟫ₑ =
      radialScalar v a + radialScalar v b
    rw [inner_add_right, add_div, radialScalar, radialScalar]
  map_smul' c a := by
    change inner ℂ (WithLp.toLp 2 v) (c • WithLp.toLp 2 a) / ⟪v, v⟫ₑ = c * radialScalar v a
    rw [inner_smul_right, mul_div_assoc, radialScalar]

/-- The coefficient of the radial projection, in the trivial summand of the Euler sequence. -/
def eulerRadialCoefficient (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (eulerMiddle n).Fiber x →ₗ[ℂ] ℂ :=
  radialScalarLinear (eulerRepresentative x)

/-- Orthogonal projection onto the original radial injection recovers its scalar. -/
theorem eulerRadialCoefficient_radial (x : ℙ ℂ (Fin (n + 1) → ℂ)) (c : ℂ) :
    eulerRadialCoefficient x (eulerRadial x c) = c := by
  let v := eulerRepresentative x
  change ⟪v, eulerRadial x c⟫ₑ / ⟪v, v⟫ₑ = c
  rw [eulerRadial_apply]
  change inner ℂ (WithLp.toLp 2 v) (c • WithLp.toLp 2 v) / ⟪v, v⟫ₑ = c
  rw [inner_smul_right, mul_div_cancel_right₀ _ (euclideanInner_self_ne_zero
    (eulerRepresentative_ne_zero x))]

private theorem eulerQuotient_radial (x : ℙ ℂ (Fin (n + 1) → ℂ)) (c : ℂ) :
    eulerQuotient x (eulerRadial x c) = 0 := by
  have h : eulerRadial x c ∈ (eulerRadial x).toLinearMap.range := ⟨c, rfl⟩
  rw [exact_eulerRadial_eulerQuotient] at h
  exact h

/-- At each projective point the Hermitian projection and the Euler quotient lift the
middle fibre to the direct sum of the trivial complex line and the native tangent. -/
def eulerSplitting (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (eulerMiddle n).Fiber x ≃L[ℂ] ℂ × TangentSpace 𝓘(ℂ, Fin n → ℂ) x := by
  let f := (eulerRadialCoefficient x).prod (eulerQuotient x).toLinearMap
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).toContinuousLinearEquiv
  · refine LinearMap.ker_eq_bot.mp ?_
    apply le_antisymm ?_ bot_le
    intro a ha
    have h : f a = 0 := ha
    have hq : a ∈ (eulerQuotient x).toLinearMap.ker := congrArg Prod.snd h
    rw [← exact_eulerRadial_eulerQuotient] at hq
    rcases hq with ⟨c, rfl⟩
    have hc : eulerRadialCoefficient x (eulerRadial x c) = 0 := congrArg Prod.fst h
    rw [eulerRadialCoefficient_radial] at hc
    simp [hc]
  · rintro ⟨c, t⟩
    obtain ⟨a, ha⟩ := surjective_eulerQuotient x t
    refine ⟨a + eulerRadial x (c - eulerRadialCoefficient x a), Prod.ext ?_ ?_⟩
    · change eulerRadialCoefficient x (a + eulerRadial x _) = c
      rw [map_add, eulerRadialCoefficient_radial, add_sub_cancel]
    · change eulerQuotient x (a + eulerRadial x _) = t
      rw [map_add, eulerQuotient_radial, add_zero, ha]

/-- The trivial component of the splitting is the Hermitian radial coefficient. -/
theorem eulerSplitting_fst (x : ℙ ℂ (Fin (n + 1) → ℂ)) (a : (eulerMiddle n).Fiber x) :
    (eulerSplitting x a).1 = eulerRadialCoefficient x a := by
  rfl

/-- The tangent component of the splitting is the original Euler quotient. -/
theorem eulerSplitting_snd (x : ℙ ℂ (Fin (n + 1) → ℂ)) (a : (eulerMiddle n).Fiber x) :
    (eulerSplitting x a).2 = eulerQuotient x a := by
  rfl

/-- The trivial summand embeds via the original Euler radial map. -/
theorem eulerSplitting_symm_radial (x : ℙ ℂ (Fin (n + 1) → ℂ)) (c : ℂ) :
    (eulerSplitting x).symm (c, 0) = eulerRadial x c := by
  apply (eulerSplitting x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (eulerRadialCoefficient_radial x c).symm (eulerQuotient_radial x c).symm

/-- Homogeneous data `(v, a)` give a vector of the Euler middle bundle at `[v]`.
The preferred chart divides the vector and its representative by the same coordinate. -/
def eulerHomogeneousVector {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (a : Fin (n + 1) → ℂ) :
    (eulerMiddle n).Fiber (mk ℂ v hv) :=
  (v ((eulerMiddle n).indexAt (mk ℂ v hv)))⁻¹ • a

/-- The splitting on homogeneous data is the Hermitian coefficient paired with the derivative
of projectivization at the original representative. -/
theorem eulerSplitting_homogeneousVector {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (a : Fin (n + 1) → ℂ) :
    eulerSplitting (mk ℂ v hv) (eulerHomogeneousVector hv a) =
      (radialScalar v a, mfderivMk v a) := by
  let x := mk ℂ v hv
  let j := (eulerMiddle n).indexAt x
  have hj : x ∈ affineOpen j := mem_affineOpen_twistSumCore_indexAt _ x
  have hnonzero : v j ≠ 0 := (mk_mem_affineOpen_iff j v hv).mp hj
  have hrep := insertNth_affineChart_eq_twist_smul hj
  rw [twistTransition_self _ hj, one_smul] at hrep
  have hnormalized : eulerRepresentative x = (v j)⁻¹ • v := by
    rw [← hrep]
    change j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j (mk ℂ v hv)) = _
    rw [affineChart_mk]
    exact Fin.insertNth_one_div_eq_inv_smul j v hnonzero
  have hr : eulerRadialCoefficient x (eulerHomogeneousVector hv a) = radialScalar v a := by
    change radialScalar (eulerRepresentative x) ((v j)⁻¹ • a) = radialScalar v a
    rw [hnormalized]
    exact radialScalar_smul_smul (inv_ne_zero hnonzero) v a
  have ht : mfderivMk (eulerRepresentative x) ((v j)⁻¹ • a) = mfderivMk v a := by
    rw [hnormalized]
    exact mfderivMk_smul_smul hv (inv_ne_zero hnonzero) a
  exact Prod.ext ((eulerSplitting_fst x _).trans hr)
    ((eulerSplitting_snd x _).trans ((eulerQuotient_apply x _).trans ht))

/-- In every affine chart the radial projection is the Hermitian coefficient of the chart
representative and the middle-bundle coordinate. -/
theorem eulerRadialCoefficient_localTriv {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (a : (eulerMiddle n).Fiber x) :
    eulerRadialCoefficient x a =
      radialScalar (j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j x))
        (((eulerMiddle n).localTriv j ⟨x, a⟩).2) := by
  let i := (eulerMiddle n).indexAt x
  let c := twistTransition 1 i j x
  have hc : c ≠ 0 := by
    dsimp only [c]
    rw [twistTransition_def, zpow_one]
    exact div_ne_zero ((mem_affineOpen_iff i x).mp (mem_affineOpen_twistSumCore_indexAt _ x))
      ((mem_affineOpen_iff j x).mp hj)
  have ha : ((eulerMiddle n).localTriv j ⟨x, a⟩).2 = c • (a : Fin (n + 1) → ℂ) := by
    funext l
    exact twistSumCore_localTriv_apply_snd _ j x a l
  rw [insertNth_affineChart_eq_twist_smul hj, ha]
  exact (radialScalar_smul_smul hc (eulerRepresentative x) a).symm

/-- The inverse splitting of a pure tangent has vanishing radial coefficient. -/
theorem eulerRadialCoefficient_orthogonalLift (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    eulerRadialCoefficient x ((eulerSplitting x).symm (0, v)) = 0 :=
  (eulerSplitting_fst x _).symm.trans
    (congrArg Prod.fst ((eulerSplitting x).apply_symm_apply (0, v)))

/-- The original native quotient sends the orthogonal lift back to its tangent vector. -/
theorem eulerQuotient_orthogonalLift (x : ℙ ℂ (Fin (n + 1) → ℂ))
    (v : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    eulerQuotient x ((eulerSplitting x).symm (0, v)) = v :=
  (eulerSplitting_snd x _).symm.trans
    (congrArg Prod.snd ((eulerSplitting x).apply_symm_apply (0, v)))

/-- The orthogonal lift in a normalized chart is the orthogonal projection of the lift with
zero pivot coordinate. -/
theorem eulerOrthogonalLift_localTriv {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (t : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    ((eulerMiddle n).localTriv j ⟨x, (eulerSplitting x).symm (0, t)⟩).2 =
      orthogonalPart (j.insertNth 1 (affineChart j x)) (j.insertNth 0
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart j) x t)) := by
  let a := (eulerSplitting x).symm (0, t)
  let b := ((eulerMiddle n).localTriv j ⟨x, a⟩).2
  let v := j.insertNth (α := fun _ ↦ ℂ) 1 (affineChart j x)
  let z := j.insertNth (α := fun _ ↦ ℂ) 0
    (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart j) x t)
  have hv : v ≠ 0 := Fin.insertNth_one_ne_zero j _
  have hb : radialScalar v b = 0 :=
    (eulerRadialCoefficient_localTriv hj a).symm.trans (eulerRadialCoefficient_orthogonalLift x t)
  have hz : z = b - b j • v := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨l, rfl⟩
    · have hz₀ : z k = 0 := Fin.insertNth_apply_same _ _ _
      have hv₀ : v k = 1 := Fin.insertNth_apply_same _ _ _
      rw [hz₀, Pi.sub_apply, Pi.smul_apply, hv₀, smul_eq_mul, mul_one, sub_self]
    · have h := mfderiv_affineChart_eulerQuotient_apply hj a l
      have ht : eulerQuotient x a = t := eulerQuotient_orthogonalLift x t
      rw [ht] at h
      have hz₁ : z (j.succAbove l) =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart j) x t l :=
        Fin.insertNth_apply_succAbove _ _ _ _
      have hv₁ : v (j.succAbove l) = affineChart j x l := Fin.insertNth_apply_succAbove _ _ _ _
      rw [hz₁, Pi.sub_apply, Pi.smul_apply, hv₁, smul_eq_mul, mul_comm (b j)]
      exact h
  change b = orthogonalPart v z
  apply orthogonalPart_eq_of_eq_add_radial hv (c := b j + radialScalar v z)
  · calc
      b - orthogonalPart v z = (b - z) + radialScalar v z • v := by
        unfold orthogonalPart
        abel
      _ = (b j + radialScalar v z) • v := by
        have hd : b - z = b j • v := by rw [hz, sub_sub_cancel]
        rw [hd, add_smul]
  · exact (div_eq_zero_iff.mp hb).resolve_right (euclideanInner_self_ne_zero hv)
  · exact euclideanInner_orthogonalPart hv z

/-- In an affine chart the inverse splitting adds the normalized radial vector and the
orthogonal lift of the native tangent. -/
theorem eulerSplittingInverse_localTriv {x : ℙ ℂ (Fin (n + 1) → ℂ)} {j : Fin (n + 1)}
    (hj : x ∈ affineOpen j) (c : ℂ) (t : TangentSpace 𝓘(ℂ, Fin n → ℂ) x) :
    ((eulerMiddle n).localTriv j ⟨x, (eulerSplitting x).symm (c, t)⟩).2 =
      c • j.insertNth 1 (affineChart j x) +
        orthogonalPart (j.insertNth 1 (affineChart j x)) (j.insertNth 0
          (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (affineChart j) x t)) := by
  let e := (eulerMiddle n).localTriv j
  have he : x ∈ e.baseSet := by simpa only [e, eulerMiddle, twistSumCore_localTriv_baseSet] using hj
  have hsum : (c, t) = (c, 0) + (0, t) := by simp
  rw [hsum, map_add, eulerSplitting_symm_radial]
  change (e ⟨x, eulerRadial x c + (eulerSplitting x).symm (0, t)⟩).2 = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e he, map_add,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e he,
    Trivialization.continuousLinearMapAt_apply_of_mem ℂ e he]
  exact congrArg₂ (· + ·) (eulerRadial_localTriv hj c) (eulerOrthogonalLift_localTriv hj t)

section RealSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
  {m : ℕ} {v a : E → Fin m → ℂ}

private theorem contDiff_euclideanInner (hv : ContDiff ℝ r v) (ha : ContDiff ℝ r a) :
    ContDiff ℝ r (fun x ↦ ⟪v x, a x⟫ₑ) := by
  simp only [euclideanInner_eq_sum]
  exact ContDiff.sum fun k _ ↦
    (Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ (fun _ ↦ ℂ) k).comp hv)).mul
      ((contDiff_apply ℝ (fun _ ↦ ℂ) k).comp ha)

private theorem contDiff_radialScalar (hv : ContDiff ℝ r v) (ha : ContDiff ℝ r a)
    (hnz : ∀ x, v x ≠ 0) : ContDiff ℝ r (fun x ↦ radialScalar (v x) (a x)) := by
  have realNorm : ContDiff ℝ r (fun x ↦ (⟪v x, v x⟫ₑ).re) :=
    Complex.reCLM.contDiff.comp (contDiff_euclideanInner hv hv)
  have realNorm_ne_zero (x) : (⟪v x, v x⟫ₑ).re ≠ 0 := by
    have h := euclideanInner_self_ne_zero (hnz x)
    rw [euclideanInner_self_eq_normSq_sum, Complex.ofReal_re]
    rwa [euclideanInner_self_eq_normSq_sum, Complex.ofReal_ne_zero] at h
  have invNorm : ContDiff ℝ r (fun x ↦ ((⟪v x, v x⟫ₑ).re)⁻¹) := by
    have h := (contDiff_const (c := (1 : ℝ))).div realNorm realNorm_ne_zero
    change ContDiff ℝ r (fun x ↦ 1 / (⟪v x, v x⟫ₑ).re) at h
    simpa only [one_div] using h
  have h := (contDiff_euclideanInner hv ha).mul (Complex.ofRealCLM.contDiff.comp invNorm)
  convert h using 1
  funext x
  change ⟪v x, a x⟫ₑ / ⟪v x, v x⟫ₑ =
    ⟪v x, a x⟫ₑ * (↑((⟪v x, v x⟫ₑ).re)⁻¹)
  rw [euclideanInner_self_eq_normSq_sum, Complex.ofReal_re, Complex.ofReal_inv, div_eq_mul_inv]

private theorem contDiff_orthogonalPart (hv : ContDiff ℝ r v) (ha : ContDiff ℝ r a)
    (hnz : ∀ x, v x ≠ 0) : ContDiff ℝ r (fun x ↦ orthogonalPart (v x) (a x)) :=
  ha.sub ((contDiff_radialScalar hv ha hnz).smul hv)

private theorem contDiff_insertNth_const {n : ℕ} {f : E → Fin n → ℂ} (hf : ContDiff ℝ r f)
    (i : Fin (n + 1)) (c : ℂ) :
    ContDiff ℝ r (fun x ↦ i.insertNth (α := fun _ ↦ ℂ) c (f x)) := by
  apply contDiff_pi.2
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using (contDiff_const (c := c))
  · have h : ContDiff ℝ r (fun x ↦ f x j) := (contDiff_apply ℝ (fun _ ↦ ℂ) j).comp hf
    simpa only [Fin.insertNth_apply_succAbove] using h

/-- The orthogonal lift in normalized coordinates is real smooth in the base and tangent. -/
theorem contDiff_orthogonalLift {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ r (fun z : (Fin n → ℂ) × (Fin n → ℂ) ↦
      orthogonalPart (i.insertNth 1 z.1) (i.insertNth 0 z.2) : _ → Fin (n + 1) → ℂ) := by
  apply contDiff_orthogonalPart (contDiff_insertNth_const contDiff_fst i 1)
    (contDiff_insertNth_const contDiff_snd i 0)
  intro x h
  simpa using congr_fun h i

/-- In an affine frame the forward splitting has real-smooth fibre coordinates. -/
theorem contDiff_eulerSplittingCoordinates {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ r (fun p : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦
      let v := i.insertNth (α := fun _ ↦ ℂ) 1 p.1
      (radialScalar v p.2, fun k ↦ p.2 (i.succAbove k) - p.1 k * p.2 i)) := by
  refine (contDiff_radialScalar (contDiff_insertNth_const contDiff_fst i 1)
    contDiff_snd ?_).prodMk (contDiff_pi.2 fun k ↦ ?_)
  · exact fun p ↦ Fin.insertNth_one_ne_zero i p.1
  · let ev (l : Fin (n + 1)) := (contDiff_apply ℝ (fun _ ↦ ℂ) l).comp
          (contDiff_snd : ContDiff ℝ r (Prod.snd :
            (Fin n → ℂ) × (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ))
    exact (ev (i.succAbove k)).sub (((contDiff_apply ℝ (fun _ ↦ ℂ) k).comp contDiff_fst).mul (ev i))

/-- In an affine frame the inverse splitting adds the original radial term to the real-smooth
orthogonal lift. -/
theorem contDiff_eulerSplittingInverseCoordinates {n : ℕ} (i : Fin (n + 1)) :
    ContDiff ℝ r (fun p : (Fin n → ℂ) × (ℂ × (Fin n → ℂ)) ↦
      let v := i.insertNth (α := fun _ ↦ ℂ) 1 p.1
      p.2.1 • v + orthogonalPart v (i.insertNth 0 p.2.2)) := by
  have hr : ContDiff ℝ r (fun p : (Fin n → ℂ) × (ℂ × (Fin n → ℂ)) ↦
      p.2.1 • i.insertNth (α := fun _ ↦ ℂ) 1 p.1) :=
    (contDiff_fst.comp contDiff_snd).smul (contDiff_insertNth_const contDiff_fst i 1)
  have hb : ContDiff ℝ r (fun p : (Fin n → ℂ) × (ℂ × (Fin n → ℂ)) ↦
      (p.1, p.2.2)) := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hl := (contDiff_orthogonalLift (r := r) i).comp hb
  exact hr.add hl

end RealSmooth

end Projectivization
