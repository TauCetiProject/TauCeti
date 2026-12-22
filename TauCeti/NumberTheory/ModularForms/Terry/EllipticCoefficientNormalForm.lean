/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SumOverResidueClass
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import TauCeti.Analysis.Complex.PowSubstitution
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality
public import TauCeti.LinearAlgebra.Eigenspace.CyclicRoots
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
/-!
# Local coefficient normal forms at elliptic points
This file develops the finite-order linear algebra and coefficient bookkeeping used by the local
orbifold normal form of a vector-valued modular function.  If `A` is the weight-corrected action of
an elliptic stabilizer and `ξ` is its disk-coordinate multiplier, equivariance forces the `n`th
Taylor coefficient into the `ξ ^ n` eigenspace of `A`.  Only the subspace on which `A ^ m = 1`
is used; no relation is imposed on an unused ambient summand.
The analytic statements below use ordinary Taylor series in the disk coordinate.  This keeps the
local assertion independent of cusp expansions and of any global presentation by `S` and `T`.
The downstream target is `PrincipalPartsOfVectorValuedModularForms`, §2.1: its explicit index
calculation needs the elliptic local exponents, and its coherent-bundle alternative needs the
bidirectional dictionary between holomorphic weight-`k` vector germs and invariant local sections.
The forced eigenspaces and the analytic residue decomposition below provide the local coefficient
part of that dictionary. They do not prove the global bundle gluing, finite index or index formula.
`FuchsianOrbifolds`, §§1.1–1.2, supplies the existing `Subgroup.LinearizingCoordinate` and cyclic
quotient charts. `EllipticCoefficientNormalForm.Linearizing` pulls the coefficient results back
through those coordinates, using their existing holomorphic inverse and rotation-equivariance API.
The integer-weight germ statements use the existing upper-half-plane disc homeomorphism;
no additional coordinate or quotient carrier is constructed.
The primary source is Terry Gannon, arXiv:1310.4458v1, §2.3, Lemma 2.1, equations `expansions` and
`SUtrans`, and the subsequent discussion of the residue coordinate. The source treats admissible
finite-dimensional modular-group data; the Banach-valued local statements and uniqueness for
arbitrary competing analytic quotient germs below are proved here under their displayed hypotheses.
-/
public section
open scoped BigOperators MatrixGroups UpperHalfPlane
namespace TauCeti.EllipticCoefficientNormalForm
open Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The linear subspace on which the `m`th power of an elliptic action is the identity. -/
def compatibleSubspace (A : V →L[ℂ] V) (m : ℕ) : Submodule ℂ V :=
  (A ^ m - ContinuousLinearMap.id ℂ V).ker
theorem mem_compatibleSubspace_iff {A : V →L[ℂ] V} {m : ℕ} {v : V} :
    v ∈ compatibleSubspace A m ↔ (A ^ m) v = v := by
  simp only [compatibleSubspace, LinearMap.mem_ker]
  change (A ^ m) v - v = 0 ↔ (A ^ m) v = v
  exact sub_eq_zero
/-- An actually occurring `ξ ^ n` eigenvector lies in the compatible subspace. -/
theorem mem_compatibleSubspace_of_coefficient_relation {A : V →L[ℂ] V} {ξ : ℂ}
    {m n : ℕ} {v : V} (hξ : ξ ^ m = 1) (hv : A v = ξ ^ n • v) :
    v ∈ compatibleSubspace A m := by
  rw [mem_compatibleSubspace_iff]
  have hp := Module.End.pow_apply_of_eq_smul (S := A.toLinearMap) hv m
  simp only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at hp
  rw [hp]
  rw [← pow_mul, mul_comm n m, pow_mul, hξ, one_pow, one_smul]
/-- The finite Fourier projector associated to the residue class `a`.
The formula is defined on the whole ambient space, but its eigenspace properties are asserted only
on `compatibleSubspace A m`.
-/
noncomputable def spectralProjection (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) : V →L[ℂ] V :=
  (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
    (ξ⁻¹ ^ (a * j)) • A ^ j
/-- The continuous Fourier sum is the existing cyclic eigenprojector after forgetting continuity.
This adapter keeps the continuous-map API used by the analytic coefficient statements. -/
theorem spectralProjection_apply_eq_cyclicEigenProj {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ}
    [Invertible (m : ℂ)] (hξ : ξ ≠ 0) (v : V) :
    spectralProjection A ξ m a v =
      Module.End.cyclicEigenProj A.toLinearMap m (Units.mk0 ξ hξ ^ a) v := by
  simp only [spectralProjection, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Module.End.cyclicEigenProj_def, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    invOf_eq_inv, inv_pow, ← pow_mul, ← ContinuousLinearMap.toLinearMap_pow,
    ContinuousLinearMap.coe_coe]
/-- The Fourier projector is the identity on its matching eigenspace. -/
theorem spectralProjection_apply_of_eigen {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hm : 0 < m) (hξ : ξ ≠ 0) (hv : A v = ξ ^ a • v) :
    spectralProjection A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [spectralProjection_apply_eq_cyclicEigenProj hξ]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace
  simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, Units.val_pow_eq_pow_val,
    Units.val_mk0] using hv
/-- Distinct residue projectors kill an eigenvector in the other residue class. -/
theorem spectralProjection_apply_of_eigen_of_ne {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} {v : V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m) (hb : b < m)
    (hab : a ≠ b) (hv : A v = ξ ^ b • v) :
    spectralProjection A ξ m a v = 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hξ0 := hξ.ne_zero hm.ne'
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  rw [spectralProjection_apply_eq_cyclicEigenProj hξ0]
  apply Module.End.cyclicEigenProj_apply_of_mem_eigenspace_ne
    (μ := Units.mk0 ξ hξ0 ^ b)
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ.pow_eq_one, one_pow]
  · apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm b m, pow_mul, hξ.pow_eq_one, one_pow]
  · intro h
    apply hab
    apply hξ.pow_inj ha hb
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val h
  · simpa only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      Units.val_pow_eq_pow_val,
      Units.val_mk0] using hv
/-- Fourier orthogonality for the characters of the cyclic group generated by a primitive root. -/
theorem sum_inverse_pow_mul_eq_zero {ξ : ℂ} {m j : ℕ} (hξ : IsPrimitiveRoot ξ m)
    (hj0 : j ≠ 0) (hjm : j < m) :
    ∑ a ∈ Finset.range m, ξ⁻¹ ^ (a * j) = 0 := by
  simpa only [← pow_mul, mul_comm j] using
    (hξ.inv.sum_range_pow_pow_eq j).trans
      (ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hjm))
/-- The finite Fourier projectors are complete on the full compatible subspace
`ker (A ^ m - 1)`, not merely on vectors already known to be eigenvectors. -/
theorem sum_spectralProjection_apply {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (v : V) :
    ∑ a ∈ Finset.range m, spectralProjection A ξ m a v = v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  simp_rw [spectralProjection_apply_eq_cyclicEigenProj (hξ.ne_zero hm.ne')]
  simpa only [LinearMap.sum_apply, one_apply_eq_self] using
    LinearMap.congr_fun (Module.End.sum_cyclicEigenProj A.toLinearMap
      (ζ := Units.mk0 ξ (hξ.ne_zero hm.ne')) (by simpa using hξ)) v
/-- On `ker (A ^ m - 1)`, the range of the `a`th Fourier projector is contained in the
`ξ ^ a` eigenspace. -/
theorem spectralProjection_eigen_of_mem_compatible {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {v : V}
    (hv : v ∈ compatibleSubspace A m) :
    A (spectralProjection A ξ m a v) = ξ ^ a • spectralProjection A ξ m a v := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)
  let W := compatibleSubspace A m
  have hstable : ∀ x ∈ W, A.toLinearMap x ∈ W := by
    intro x hx
    rw [mem_compatibleSubspace_iff] at hx ⊢
    change (A ^ m) (A x) = A x
    change ((A ^ m) * A) x = A x
    rw [← pow_succ, pow_succ']
    change A ((A ^ m) x) = A x
    rw [hx]
  let B := A.toLinearMap.restrict hstable
  have hB : B ^ m = 1 := by
    ext x
    change ↑((A.toLinearMap.restrict hstable ^ m) x) = (x : V)
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe,
      one_apply_eq_self] using
      (mem_compatibleSubspace_iff.mp x.property)
  let ζ : ℂˣ := Units.mk0 ξ (hξ.ne_zero hm.ne') ^ a
  have hζ : ζ ^ m = 1 := by
    apply Units.ext
    simp only [ζ, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm a m, pow_mul, hξ.pow_eq_one, one_pow]
  have hmap := Module.End.map_cyclicEigenProj W.subtype
    (T := B) (T' := A.toLinearMap) (n := m) (ζ := ζ) (ζ' := ζ)
    (fun _ ↦ rfl) (by rfl) (⟨v, hv⟩ : W)
  have heigen := Module.End.cyclicEigenProj_apply_mem_eigenspace hB hζ (⟨v, hv⟩ : W)
  rw [Module.End.mem_eigenspace_iff] at heigen
  have hval := congrArg W.subtype heigen
  rw [map_smul, hmap] at hval
  have hcomm (x : W) : W.subtype (B x) = A.toLinearMap (W.subtype x) := rfl
  rw [hcomm, hmap] at hval
  simp only [ContinuousLinearMap.coe_coe] at hval
  rw [show W.subtype ⟨v, hv⟩ = v from rfl] at hval
  simpa only [spectralProjection_apply_eq_cyclicEigenProj (hξ.ne_zero hm.ne'),
    ζ, Units.val_pow_eq_pow_val, Units.val_mk0] using hval
/-- Distinct Fourier projectors are orthogonal on the compatible subspace. -/
theorem spectralProjection_orthogonal_of_mem_compatible {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m)
    (ha : a < m) (hb : b < m) (hab : a ≠ b) {v : V}
    (hv : v ∈ compatibleSubspace A m) :
    spectralProjection A ξ m a (spectralProjection A ξ m b v) = 0 := by
  apply spectralProjection_apply_of_eigen_of_ne hξ ha hb hab
  exact spectralProjection_eigen_of_mem_compatible hξ hm hv
/-- Coefficients in one residue class, with the initial exponent retained separately. -/
def residueCoefficients (v : ℕ → V) (m a : ℕ) : ℕ → V :=
  fun q ↦ v (a + m * q)
/-- Reassemble a coefficient sequence from its `m` residue-class subsequences. -/
def reassembledCoefficient (v : ℕ → V) (m n : ℕ) : V :=
  ∑ a ∈ Finset.range m,
    if _h : n % m = a then residueCoefficients v m a (n / m) else 0
omit [NormedSpace ℂ V] in
/-- Euclidean division gives an exact coefficient-level residue decomposition. -/
theorem reassembledCoefficient_eq (v : ℕ → V) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    reassembledCoefficient v m n = v n := by
  rw [reassembledCoefficient, Finset.sum_eq_single (n % m)]
  · simp only [residueCoefficients, ↓reduceDIte]
    rw [Nat.mod_add_div n m]
  · intro b hb hbn
    simp only [Finset.mem_range] at hb
    simp [Ne.symm hbn]
  · simp [Nat.mod_lt n hm]
omit [NormedSpace ℂ V] in
/-- The residue-class coefficient decomposition is unique: evaluating at `a + m * q` recovers
the `q`th coefficient of the `a`th summand. -/
theorem residueCoefficients_unique (v : ℕ → V) {m a q : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) :
    w a q = residueCoefficients v m a q := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hmod : (a + m * q) % m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + m * q) / m = q := by
    rw [Nat.add_mul_div_left a q hm, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hn := hrep (a + m * q)
  simp [hmod, hdiv, ha] at hn
  exact hn.symm
/-- Extend the existing inverse chart outside its open disc only to represent a germ on `ℂ`.
All inverse and equivariance facts below come from `discCoordinateHomeomorph`. -/
private noncomputable def discInverseGerm (τ₀ : ℍ) (t : ℂ) : ℍ :=
  if ht : ‖t‖ < 1 then (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
    (Complex.UnitDisc.mk t ht) else τ₀
private theorem discInverseGerm_of_lt (τ₀ : ℍ) {t : ℂ} (ht : ‖t‖ < 1) :
    discInverseGerm τ₀ t = (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
      (Complex.UnitDisc.mk t ht) := by rw [discInverseGerm, dite_eq_left ht]
private theorem discInverseGerm_zero (τ₀ : ℍ) : discInverseGerm τ₀ 0 = τ₀ := by
  apply UpperHalfPlane.discCoordinate_injective τ₀
  rw [discInverseGerm_of_lt τ₀ (by norm_num),
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm]
  simp
private theorem discInverseGerm_continuousAt (τ₀ : ℍ) :
    ContinuousAt (discInverseGerm τ₀) 0 := by
  apply UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
  have h : (fun t : ℂ ↦ (discInverseGerm τ₀ t : ℂ)) =ᶠ[𝓝 0]
      (fun t ↦ ((τ₀ : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ) * t) / (1 - t)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
    rw [discInverseGerm_of_lt τ₀ (by simpa using ht)]
    exact UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply _ _
  exact ((UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm τ₀) 0
    (by simp)).continuousAt.congr h.symm
/-- The integer-weight gauge of an actual upper-half-plane function in the existing disc chart. -/
noncomputable def localEllipticGauge (τ₀ : ℍ) (k : ℤ) (F : ℍ → V) (t : ℂ) : V :=
  ((discInverseGerm τ₀ t : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k • F (discInverseGerm τ₀ t)
/-- Reconstruction of an upper-half-plane function from its disc germ. -/
noncomputable def inverseLocalEllipticGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) : V :=
  ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) • H (UpperHalfPlane.discCoordinate τ₀ z)
theorem inverseLocalEllipticGauge_apply (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) :
    inverseLocalEllipticGauge τ₀ k H z =
      ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) •
        H (UpperHalfPlane.discCoordinate τ₀ z) := by
  rw [inverseLocalEllipticGauge]
/-- Reconstruction is a left inverse for every integer weight. -/
theorem inverseLocalEllipticGauge_localEllipticGauge (τ₀ : ℍ) (k : ℤ) (F : ℍ → V)
    (z : ℍ) : inverseLocalEllipticGauge τ₀ k (localEllipticGauge τ₀ k F) z = F z := by
  have hi : discInverseGerm τ₀ (UpperHalfPlane.discCoordinate τ₀ z) = z := by
    rw [discInverseGerm_of_lt τ₀ (UpperHalfPlane.norm_discCoordinate_lt_one τ₀ z)]
    rw [show Complex.UnitDisc.mk (UpperHalfPlane.discCoordinate τ₀ z)
        (UpperHalfPlane.norm_discCoordinate_lt_one τ₀ z) =
        UpperHalfPlane.discCoordinateHomeomorph τ₀ z from
      Complex.UnitDisc.coe_injective (by simp only [Complex.UnitDisc.coe_mk,
        UpperHalfPlane.coe_discCoordinateHomeomorph_apply])]
    exact (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm_apply_apply z
  rw [inverseLocalEllipticGauge, localEllipticGauge, hi, ← mul_smul,
    zpow_neg_mul_zpow_self k (UpperHalfPlane.coe_sub_conj_ne_zero τ₀ z), one_smul]
/-- The gauge is also a right inverse throughout the existing open disc. -/
theorem localEllipticGauge_inverseLocalEllipticGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V)
    {t : ℂ} (ht : ‖t‖ < 1) :
    localEllipticGauge τ₀ k (inverseLocalEllipticGauge τ₀ k H) t = H t := by
  rw [localEllipticGauge, inverseLocalEllipticGauge, discInverseGerm_of_lt τ₀ ht,
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm, ← mul_smul,
    ← zpow_add₀ (UpperHalfPlane.coe_sub_conj_ne_zero _ _), add_neg_cancel, zpow_zero,
    one_smul]
  simp only [Complex.UnitDisc.coe_mk]
/-- Analyticity of an upper-half-plane germ is expressed in its existing open complex chart. -/
theorem localEllipticGauge_analyticAt (τ₀ : ℍ) {k : ℤ} {F : ℍ → V}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ)) :
    AnalyticAt ℂ (localEllipticGauge τ₀ k F) 0 := by
  let g : ℂ → ℂ := fun t ↦ ((τ₀ : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ) * t) / (1 - t)
  have hg : AnalyticAt ℂ g 0 :=
    (UpperHalfPlane.analyticOnNhd_discCoordinateHomeomorph_symm τ₀) 0 (by simp)
  have hg0 : g 0 = (τ₀ : ℂ) := by simp [g]
  have hb : g 0 - (starRingEnd ℂ) (τ₀ : ℂ) ≠ 0 := by
    rw [hg0]; exact UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ₀
  have ha : AnalyticAt ℂ (fun t ↦ (g t - (starRingEnd ℂ) (τ₀ : ℂ)) ^ k •
      (F ∘ UpperHalfPlane.ofComplex) (g t)) 0 :=
    ((hg.fun_sub analyticAt_const).fun_zpow hb).fun_smul (hF.comp_of_eq hg hg0)
  apply ha.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
  have ht' : ‖t‖ < 1 := by simpa using ht
  have hc : (discInverseGerm τ₀ t : ℂ) = g t := by
    rw [discInverseGerm_of_lt τ₀ ht']
    exact UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply _ _
  simp only [localEllipticGauge, Function.comp_apply, ← hc, UpperHalfPlane.ofComplex_apply]
/-- An analytic disc germ reconstructs an analytic upper-half-plane germ in the same chart. -/
theorem inverseLocalEllipticGauge_analyticAt (τ₀ : ℍ) {k : ℤ} {H : ℂ → V}
    (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (inverseLocalEllipticGauge τ₀ k H ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) := by
  have hn := UpperHalfPlane.coe_sub_conj_ne_zero τ₀ τ₀
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ (z - (τ₀ : ℂ)) / (z - (starRingEnd ℂ) (τ₀ : ℂ))) (τ₀ : ℂ) :=
    (analyticAt_id.fun_sub analyticAt_const).fun_div
      (analyticAt_id.fun_sub analyticAt_const) hn
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ (z - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) •
      H ((z - (τ₀ : ℂ)) / (z - (starRingEnd ℂ) (τ₀ : ℂ)))) (τ₀ : ℂ) :=
    ((analyticAt_id.fun_sub analyticAt_const).fun_zpow hn).fun_smul
      (hH.comp_of_eq hd (by simp))
  apply ha.congr
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ₀.im_pos] with z hz
  simp only [Function.comp_apply, inverseLocalEllipticGauge,
    UpperHalfPlane.discCoordinate_def, Function.comp_apply, id_eq] at hz ⊢
  rw [hz]
private theorem fixedPoint_multiplier_norm (γ : SL(2, ℝ)) (τ₀ : ℍ) (hfix : γ • τ₀ = τ₀) :
    ‖(UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2‖ = 1 := by
  have h := Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self hfix
  rw [Complex.normSq_eq_norm_sq] at h
  have hn := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  rw [norm_pow, norm_inv, hn, inv_one, one_pow]
private theorem mapGL_real_eq_toGL (γ : SL(2, ℝ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.toGL γ := by
  apply Units.ext
  simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Algebra.algebraMap_self,
    Matrix.SpecialLinearGroup.map_id, MonoidHom.id_apply]
private theorem discInverseGerm_rotation (γ : SL(2, ℝ)) (τ₀ : ℍ) (hfix : γ • τ₀ = τ₀)
    {t : ℂ} (ht : ‖t‖ < 1) :
    discInverseGerm τ₀ ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      γ • discInverseGerm τ₀ t := by
  have ht' : ‖(UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t‖ < 1 := by
    rw [norm_mul, fixedPoint_multiplier_norm γ τ₀ hfix, one_mul]; exact ht
  apply UpperHalfPlane.discCoordinate_injective τ₀
  rw [discInverseGerm_of_lt τ₀ ht', UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm,
    UpperHalfPlane.discCoordinate_specialLinearGroup_smul_of_smul_eq_self hfix,
    discInverseGerm_of_lt τ₀ ht, UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm,
    ← mapGL_real_eq_toGL γ, Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hfix]
  simp only [Complex.UnitDisc.coe_mk, div_eq_mul_inv, pow_two]
/-- A single automorphy equation becomes constant equivariance in the existing disc chart. -/
theorem localEllipticGauge_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀) {t : ℂ} (ht : ‖t‖ < 1)
    (hF : F (γ • (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
          (Complex.UnitDisc.mk t ht)) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht))) ^ k •
        ρ (F ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)))) :
    localEllipticGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (localEllipticGauge τ₀ k F t) := by
  have hF' : F (γ • discInverseGerm τ₀ t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (discInverseGerm τ₀ t)) ^ k •
        ρ (F (discInverseGerm τ₀ t)) := by
    simpa only [discInverseGerm_of_lt τ₀ ht] using hF
  let u := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀
  let p := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (discInverseGerm τ₀ t)
  have hp : p ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [localEllipticGauge, discInverseGerm_rotation γ τ₀ hfix ht, hF',
    UpperHalfPlane.coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hfix]
  have heq (x : ℂ) : (x * p⁻¹ * u) ^ k * p ^ k = u ^ k * x ^ k := by
    rw [mul_zpow, mul_zpow, inv_zpow]
    field_simp [zpow_ne_zero k hp]
  rw [← mul_smul, heq, localEllipticGauge, map_smul, mul_smul]
/-- The converse equation uses the same chart and one actual point. -/
theorem inverseLocalEllipticGauge_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀) (z : ℍ)
    (hH : H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 *
        UpperHalfPlane.discCoordinate τ₀ z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (H (UpperHalfPlane.discCoordinate τ₀ z))) :
    inverseLocalEllipticGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  let u := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀
  let p := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  have hu : u ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hp : p ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [inverseLocalEllipticGauge,
    UpperHalfPlane.discCoordinate_specialLinearGroup_smul_of_smul_eq_self hfix,
    ← mapGL_real_eq_toGL γ, Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self hfix]
  simp only [div_eq_mul_inv, ← pow_two]
  rw [hH, UpperHalfPlane.coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hfix]
  have heq (x : ℂ) : (x * p⁻¹ * u) ^ (-k) * u ^ k = p ^ k * x ^ (-k) := by
    rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
    field_simp [zpow_ne_zero k hp, zpow_ne_zero k hu]
    rw [zpow_neg_mul_zpow_self k hu, one_div]
  rw [← mul_smul, heq, inverseLocalEllipticGauge, map_smul, mul_smul]
/-- An automorphy germ pulls back through the existing chart to a constant-equivariant germ. -/
theorem localEllipticGauge_eventually_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀)
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∀ᶠ t in 𝓝 0, localEllipticGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (localEllipticGauge τ₀ k F t) := by
  have htend : Tendsto (discInverseGerm τ₀) (𝓝 0) (𝓝 τ₀) := by
    simpa only [discInverseGerm_zero] using (discInverseGerm_continuousAt τ₀).tendsto
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, htend.eventually hF] with t ht hf
  have ht' : ‖t‖ < 1 := by simpa using ht
  apply localEllipticGauge_equivariant γ τ₀ ρ F hfix ht'
  simpa only [discInverseGerm_of_lt τ₀ ht'] using hf
/-- The converse germ law follows by applying the pointwise converse along the disc coordinate. -/
theorem inverseLocalEllipticGauge_eventually_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀)
    (hH : ∀ᶠ t in 𝓝 0, H
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t)) :
    ∀ᶠ z in 𝓝 τ₀, inverseLocalEllipticGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  have htend : Tendsto (UpperHalfPlane.discCoordinate τ₀) (𝓝 τ₀) (𝓝 0) := by
    simpa only [UpperHalfPlane.discCoordinate_self] using
      (UpperHalfPlane.continuous_discCoordinate τ₀).continuousAt.tendsto (x := τ₀)
  filter_upwards [htend.eventually hH] with z hz
  exact inverseLocalEllipticGauge_automorphic γ τ₀ ρ H hfix z hz
/-- Reconstruction gives an analytic automorphic upper-half-plane germ for every integer weight. -/
theorem inverseLocalEllipticGauge_local_analytic_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀)
    (hAnalytic : AnalyticAt ℂ H 0)
    (hH : ∀ᶠ t in 𝓝 0, H
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t)) :
    AnalyticAt ℂ (inverseLocalEllipticGauge τ₀ k H ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) ∧
      ∀ᶠ z in 𝓝 τ₀, inverseLocalEllipticGauge τ₀ k H (γ • z) =
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
          ρ (inverseLocalEllipticGauge τ₀ k H z) :=
  ⟨inverseLocalEllipticGauge_analyticAt τ₀ hAnalytic,
    inverseLocalEllipticGauge_eventually_automorphic γ τ₀ ρ H hfix hH⟩
/-- The coefficient relation forced by the local equivariance equation. -/
def CoefficientRelation (A : V →L[ℂ] V) (ξ : ℂ) (v : ℕ → V) : Prop :=
  ∀ n, A (v n) = ξ ^ n • v n
/-- The ordinary Taylor coefficient at the disk origin. -/
noncomputable def taylorCoefficient (H : ℂ → V) (n : ℕ) : V :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n H 0
/-- A holomorphic function on a neighborhood of the disk origin has its actual Taylor series as a
local formal power series. -/
theorem hasFPowerSeriesAt_taylorCoefficient [CompleteSpace V]
    (H : ℂ → V) (r : ℝ) (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r)) :
    HasFPowerSeriesAt H (mkPiRingSeries ℂ (taylorCoefficient H)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  simpa [mkPiRingSeries_apply, taylorCoefficient, smul_smul, mul_comm] using
    (Complex.hasSum_taylorSeries_on_ball hH hz)
/-- The actual Taylor expansion of a local holomorphic disk germ. -/
theorem tsum_taylorCoefficient_eq_on_ball [CompleteSpace V]
    (H : ℂ → V) {r : ℝ} (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    ∑' n : ℕ, z ^ n • taylorCoefficient H n = H z := by
  simpa [taylorCoefficient, smul_smul, mul_comm] using
    (Complex.taylorSeries_eq_on_ball hH hz)
/-- On some positive local disk the Taylor expansion is normally convergent, rather than merely
pointwise summable. -/
theorem exists_normalRadius_taylorCoefficient [CompleteSpace V]
    (H : ℂ → V) (r : ℝ) (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r)) :
    ∃ R : ENNReal,
      HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoefficient H)) 0 R ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
        Summable fun n : ℕ ↦ ‖z ^ n • taylorCoefficient H n‖ := by
  rcases hasFPowerSeriesAt_taylorCoefficient H r hr hH with ⟨R, hR⟩
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (mkPiRingSeries ℂ (taylorCoefficient H)).radius :=
    Metric.eball_subset_eball hR.r_le hz
  simpa only [mkPiRingSeries_apply] using
    (mkPiRingSeries ℂ (taylorCoefficient H)).summable_norm_apply hz'
/-- The coefficient relation follows from analytic equivariance; it is not an independent
assumption.  The factorial normalization is the usual one for Taylor coefficients. -/
theorem coefficientRelation_of_equivariant (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V)
    (hH : ContDiff ℂ ⊤ H) (hEquiv : ∀ z, H (ξ * z) = A (H z)) :
    CoefficientRelation A ξ
      (taylorCoefficient H) := by
  intro n
  have hfun : (fun z ↦ H (ξ * z)) = A ∘ H := by
    funext z
    exact hEquiv z
  have hd := congrArg (fun f : (ℂ → V) ↦ iteratedDeriv n f 0) hfun
  rw [iteratedDeriv_comp_const_smul (hH.of_le le_top) ξ] at hd
  have hd0 : ξ ^ n • iteratedDeriv n H 0 = iteratedDeriv n (A ∘ H) 0 := by
    simpa using hd
  have hcomp : iteratedDeriv n (A ∘ H) 0 = A (iteratedDeriv n H 0) :=
    A.iteratedDeriv_comp_left hH.contDiffAt le_top
  rw [hcomp] at hd0
  rw [taylorCoefficient, map_smul, smul_comm]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·) hd0.symm
/-- Local analytic equivariance is enough to force the Taylor coefficient relation.  In
particular, the disk-coordinate germ need not extend to an entire function. -/
theorem coefficientRelation_of_equivariantOnBall [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r) (hξnorm : ‖ξ‖ = 1)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoefficient H) := by
  intro n
  have hzero : (0 : ℂ) ∈ Metric.ball 0 r := by simpa using hr
  have hud : UniqueDiffOn ℂ (Metric.ball (0 : ℂ) r) :=
    Metric.isOpen_ball.uniqueDiffOn
  have hcont : ContDiffOn ℂ n H (Metric.ball 0 r) :=
    hH.contDiffOn Metric.isOpen_ball
  have hmaps : Set.MapsTo (ξ * ·) (Metric.ball (0 : ℂ) r) (Metric.ball 0 r) := by
    intro z hz
    simpa [Metric.mem_ball, norm_mul, hξnorm] using hz
  have hleft := iteratedDerivWithin_comp_const_smul hzero hud hcont ξ hmaps
  have heq := (iteratedDerivWithin_congr (n := n) hEquiv) hzero
  have hH0 : ContDiffAt ℂ n H 0 :=
    (hcont 0 hzero).contDiffAt (Metric.isOpen_ball.mem_nhds hzero)
  have heq' : ξ ^ n • iteratedDeriv n H 0 = iteratedDeriv n (A ∘ H) 0 := by
    rw [hleft, mul_zero] at heq
    rw [iteratedDerivWithin_eq_iteratedDeriv hud hH0 hzero] at heq
    change ξ ^ n • iteratedDeriv n H 0 =
      iteratedDerivWithin n (A ∘ H) (Metric.ball 0 r) 0 at heq
    rw [iteratedDerivWithin_eq_iteratedDeriv hud
      ((A.contDiff : ContDiff ℂ n A).contDiffAt.comp 0 hH0) hzero] at heq
    exact heq
  rw [A.iteratedDeriv_comp_left hH0 le_rfl] at heq'
  rw [taylorCoefficient, map_smul, smul_comm]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·) heq'.symm
/-- The local hypotheses simultaneously give the forced coefficient relation and a normally
convergent Taylor expansion on a genuine disk.  No extension of the germ to the whole complex
plane is used. -/
theorem localCoefficientNormalForm [CompleteSpace V]
    (A : V →L[ℂ] V) (ξ : ℂ) (H : ℂ → V) (r : ℝ)
    (hr : 0 < r) (hξnorm : ‖ξ‖ = 1)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r))
    (hEquiv : Set.EqOn (fun z ↦ H (ξ * z)) (fun z ↦ A (H z)) (Metric.ball 0 r)) :
    CoefficientRelation A ξ (taylorCoefficient H) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall H (mkPiRingSeries ℂ (taylorCoefficient H)) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦ ‖z ^ n • taylorCoefficient H n‖ := by
  exact ⟨coefficientRelation_of_equivariantOnBall A ξ H r hr hξnorm hH hEquiv,
    exists_normalRadius_taylorCoefficient H r hr hH⟩
/-- The caller-facing local bridge from an actual analytic weight-`k` germ to its normally
convergent elliptic coefficient normal form, for a real special-linear transformation fixing a
point of the upper half-plane.  Analyticity and automorphy are assumed only as germs at the fixed
point.  The disk radius and the unit norm of the multiplier are derived using the existing
fixed-point and disc-coordinate suppliers. -/
theorem exists_localCoefficientNormalForm_of_analyticAt_automorphic [CompleteSpace V] {k : ℤ}
    (γ : SL(2, ℝ)) (τ₀ : ℍ) (ρ : V →L[ℂ] V) (F : ℍ → V)
    (hfix : γ • τ₀ = τ₀)
    (hAnalytic : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ))
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (localEllipticGauge τ₀ k F) (Metric.ball 0 r) ∧
      Set.EqOn
        (fun t ↦ localEllipticGauge τ₀ k F
          ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t))
        (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
          ρ (localEllipticGauge τ₀ k F t)) (Metric.ball 0 r) ∧
      CoefficientRelation ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2)
        (taylorCoefficient (localEllipticGauge τ₀ k F)) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall (localEllipticGauge τ₀ k F)
          (mkPiRingSeries ℂ (taylorCoefficient (localEllipticGauge τ₀ k F))) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦ ‖z ^ n • taylorCoefficient (localEllipticGauge τ₀ k F) n‖ := by
  have hξnorm := fixedPoint_multiplier_norm γ τ₀ hfix
  let H := localEllipticGauge τ₀ k F
  have hHa : AnalyticAt ℂ H 0 := localEllipticGauge_analyticAt τ₀ hAnalytic
  have hHeq : ∀ᶠ t in 𝓝 0,
      H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t) :=
    localEllipticGauge_eventually_equivariant γ τ₀ ρ F hfix hF
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℂ),
      AnalyticAt ℂ H t ∧
        H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
          (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t) :=
    hHa.eventually_analyticAt.and hHeq
  rcases Metric.eventually_nhds_iff.mp hlocal with ⟨r, hr, hball⟩
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).1.differentiableAt.differentiableWithinAt
  have hEqOn : Set.EqOn
      (fun t ↦ H (((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹) ^ 2 * t))
      (fun t ↦ (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t))
      (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).2
  refine ⟨r, hr, hHd, hEqOn, ?_⟩
  exact localCoefficientNormalForm
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ)
    ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2) H r hr hξnorm hHd hEqOn
/-- Every coefficient forced by an order-`m` multiplier belongs to the compatible subspace. -/
theorem coefficient_mem_compatibleSubspace {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v) (n : ℕ) :
    v n ∈ compatibleSubspace A m :=
  mem_compatibleSubspace_of_coefficient_relation hξ (hv n)
/-- The matching Fourier projector recovers every actual Taylor coefficient. -/
theorem spectralProjection_apply_coefficient {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m)
    (hv : CoefficientRelation A ξ v) (n : ℕ) :
    spectralProjection A ξ m (n % m) (v n) = v n := by
  apply spectralProjection_apply_of_eigen hm (hξ.ne_zero hm.ne')
  rw [← _root_.pow_eq_pow_mod n hξ.pow_eq_one]
  exact hv n
/-- Exact vanishing-order congruence: a coefficient placed in the wrong eigenspace is zero. -/
theorem coefficient_eq_zero_of_wrong_eigen {A : V →L[ℂ] V} {ξ : ℂ} {m a n : ℕ}
    {v : ℕ → V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m)
    (hv : CoefficientRelation A ξ v) (hva : A (v n) = ξ ^ a • v n)
    (hna : n % m ≠ a) : v n = 0 := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hpne : ξ ^ n ≠ ξ ^ a := by
    intro hp
    have hp' : ξ ^ (n % m) = ξ ^ a := (_root_.pow_eq_pow_mod n hξ.pow_eq_one).symm.trans hp
    exact hna (hξ.pow_inj (Nat.mod_lt n hm) ha hp')
  have hs : (ξ ^ n - ξ ^ a) • v n = 0 := by
    rw [sub_smul, ← hv n, ← hva, sub_self]
  exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hpne)
/-- Every value of a convergent equivariant germ lies in the compatible subspace, even when the
ambient operator does not have finite order. -/
theorem tsum_mem_compatibleSubspace {A : V →L[ℂ] V} {ξ z : ℂ}
    {m : ℕ} {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n ∈ compatibleSubspace A m := by
  rw [mem_compatibleSubspace_iff, (A ^ m).map_tsum hs]
  apply tsum_congr
  intro n
  rw [map_smul]
  have hp := Module.End.pow_apply_of_eq_smul (S := A.toLinearMap) (hv n) m
  simp only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] at hp
  rw [hp]
  simp only [← mul_smul]
  rw [← pow_mul, mul_comm n m, pow_mul, hξ, one_pow, mul_one]
/-- Conversely, a normally convergent coefficient sequence satisfying the coefficient relation
reconstructs an equivariant analytic germ. -/
theorem tsum_equivariant_of_coefficientRelation (A : V →L[ℂ] V) (ξ z : ℂ)
    (v : ℕ → V) (hv : CoefficientRelation A ξ v)
    (hz : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, (ξ * z) ^ n • v n = A (∑' n : ℕ, z ^ n • v n) := by
  rw [A.map_tsum hz]
  apply tsum_congr
  intro n
  rw [map_smul, hv n, mul_pow]
  simp only [mul_smul]
  rw [smul_comm]
/-- A coefficient sequence with a positive normal-convergence radius defines an actual analytic
germ.  This supplies the analytic half of the converse normal-form construction. -/
theorem analyticAt_tsum_of_summable_norm [CompleteSpace V] (v : ℕ → V)
    (r : NNReal) (hr : 0 < r)
    (hs : Summable fun n : ℕ ↦ ‖v n‖ * (r : ℝ) ^ n) :
    AnalyticAt ℂ (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • v n) 0 := by
  let p := mkPiRingSeries ℂ v
  have hs' : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
    simpa [p, norm_mkPiRingSeries] using hs
  have hle : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hs'
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hle
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • v n) = p.sum := by
    funext z
    rw [FormalMultilinearSeries.sum]
    apply tsum_congr
    intro n
    simp only [p, mkPiRingSeries_apply]
  rw [heq]
  exact (p.hasFPowerSeriesOnBall hpos).analyticAt
/-- Each residue-class subsequence has a constant eigenvalue. -/
theorem residueCoefficients_eigen {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (a q : ℕ) :
    A (residueCoefficients v m a q) = ξ ^ a • residueCoefficients v m a q := by
  rw [residueCoefficients, hv, pow_add, pow_mul, hξ, one_pow, mul_one]
/-- Coefficient normal forms are natural under an intertwining change of coordinates. -/
theorem coefficientRelation_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : V →L[ℂ] V} {B : W →L[ℂ] W} {L : V →L[ℂ] W} {ξ : ℂ} {v : ℕ → V}
    (hL : ∀ x, L (A x) = B (L x)) (hv : CoefficientRelation A ξ v) :
    CoefficientRelation B ξ (fun n ↦ L (v n)) := by
  intro n
  rw [← hL, hv n, map_smul]
/-- The analytic germ carried by one residue class. -/
noncomputable def residueQuotientPowerSeries (v : ℕ → V) (m a : ℕ) :
    FormalMultilinearSeries ℂ ℂ V :=
  mkPiRingSeries ℂ (residueCoefficients v m a)
/-- The analytic quotient germ `H_a(w)` whose substitution `w = z ^ m` gives the `a`th
residue-class summand. -/
noncomputable def residueQuotientGerm (v : ℕ → V) (m a : ℕ) (w : ℂ) : V :=
  (residueQuotientPowerSeries v m a).sum w
@[simp]
theorem residueQuotientPowerSeries_coeff (v : ℕ → V) (m a q : ℕ) :
    (residueQuotientPowerSeries v m a).coeff q = residueCoefficients v m a q := by
  simp [residueQuotientPowerSeries]
/-- A normally convergent coefficient majorant gives each quotient germ a genuinely positive
analytic radius. -/
theorem residueQuotientGerm_analyticAt [CompleteSpace V] (v : ℕ → V) (m a : ℕ)
    (r : NNReal) (hr : 0 < r)
    (hs : Summable fun q : ℕ ↦ ‖residueCoefficients v m a q‖ * (r : ℝ) ^ q) :
    AnalyticAt ℂ (residueQuotientGerm v m a) 0 := by
  have heq : residueQuotientGerm v m a =
      fun w : ℂ ↦ ∑' q : ℕ, w ^ q • residueCoefficients v m a q := by
    funext w
    rw [residueQuotientGerm, FormalMultilinearSeries.sum]
    apply tsum_congr
    intro q
    simp only [residueQuotientPowerSeries, mkPiRingSeries_apply]
  rw [heq]
  exact analyticAt_tsum_of_summable_norm _ r hr hs
/-- The quotient analytic power series are unique: any coefficient-level residue decomposition
has precisely the canonical residue coefficients. -/
theorem residueQuotientPowerSeries_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) :
    mkPiRingSeries ℂ (w a) = residueQuotientPowerSeries v m a := by
  exact congrArg (mkPiRingSeries ℂ) (funext fun q ↦ residueCoefficients_unique v ha w hrep)
/-- The corresponding quotient germs are therefore unique as analytic sums. -/
theorem residueQuotientGerm_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) (z : ℂ) :
    (mkPiRingSeries ℂ (w a)).sum z = residueQuotientGerm v m a z := by
  rw [residueQuotientGerm, residueQuotientPowerSeries_unique v ha w hrep]
/-- The analytic germ carried by one residue class. -/
noncomputable def residueGerm (v : ℕ → V) (m : ℕ) (a : ZMod m) (z : ℂ) : V :=
  ∑' q : ℕ, (z ^ m) ^ q • v (a.val + m * q)
theorem residueGerm_eq_quotient (v : ℕ → V) (m : ℕ) (a : ZMod m) (z : ℂ) :
    residueGerm v m a z = residueQuotientGerm v m a.val (z ^ m) := by
  rw [residueGerm, residueQuotientGerm, FormalMultilinearSeries.sum]
  apply tsum_congr
  intro q
  simp only [residueQuotientPowerSeries, mkPiRingSeries_apply, residueCoefficients]
/-- Each normally convergent residue germ takes values in its exact eigenspace. -/
theorem residueGerm_eigen {A : V →L[ℂ] V} {ξ z : ℂ} {m : ℕ}
    (a : ZMod m) {v : ℕ → V} (hξ : ξ ^ m = 1) (hv : CoefficientRelation A ξ v)
    (hs : Summable fun q : ℕ ↦ (z ^ m) ^ q • v (a.val + m * q)) :
    A (residueGerm v m a z) = ξ ^ a.val • residueGerm v m a z := by
  rw [residueGerm, A.map_tsum hs, ← tsum_const_smul'']
  apply tsum_congr
  intro q
  rw [map_smul, hv, pow_add, pow_mul, hξ, one_pow, mul_one]
  exact smul_comm _ _ _
/-- Intertwiners commute with every normally convergent residue germ. -/
theorem map_residueGerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) (v : ℕ → V)
    (m : ℕ) (a : ZMod m) (z : ℂ)
    (hv : Summable fun q : ℕ ↦ (z ^ m) ^ q • v (a.val + m * q)) :
    L (residueGerm v m a z) = residueGerm (fun n ↦ L (v n)) m a z := by
  rw [residueGerm, L.map_tsum hv, residueGerm]
  apply tsum_congr
  intro q
  rw [map_smul]
/-- A convergent vector power series is the finite sum of its residue-class germs. -/
theorem tsum_eq_sum_residueGerms [CompleteSpace V] (v : ℕ → V) (z : ℂ) (m : ℕ)
    [NeZero m] (hv : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n =
      ∑ a : ZMod m, z ^ a.val • residueGerm v m a z := by
  rw [Nat.sumByResidueClasses hv m]
  apply Finset.sum_congr rfl
  intro a _
  rw [residueGerm, ← tsum_const_smul'']
  apply tsum_congr
  intro q
  rw [pow_add, pow_mul, mul_smul]
omit [NormedSpace ℂ V] in
/-- Normal convergence of a power series passes to each residue-class germ. -/
theorem summable_residue_norm (v : ℕ → V) (r : ℝ) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    Summable fun q : ℕ ↦ r ^ a * (r ^ m) ^ q * ‖residueCoefficients v m a q‖ := by
  have hi : Function.Injective (fun q : ℕ ↦ a + m * q) := by
    intro q₁ q₂ hq
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hq)
  have hfun :
      (fun q : ℕ ↦ r ^ a * (r ^ m) ^ q * ‖residueCoefficients v m a q‖) =
        (fun n : ℕ ↦ r ^ n * ‖v n‖) ∘ fun q : ℕ ↦ a + m * q := by
    funext q
    simp only [Function.comp_apply, residueCoefficients, pow_add, pow_mul]
  rw [hfun]
  exact hv.comp_injective hi
/-- The same majorant identifies the canonical formal power series of the residue quotient. -/
theorem residueQuotientGerm_hasFPowerSeriesAt_of_normalMajorant [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    HasFPowerSeriesAt (residueQuotientGerm v m a)
      (residueQuotientPowerSeries v m a) 0 := by
  have hs := summable_residue_norm v r hm a hv
  have hra : r ^ a ≠ 0 := pow_ne_zero a hr.ne'
  have hs' : Summable fun q : ℕ ↦ (r ^ m) ^ q * ‖residueCoefficients v m a q‖ := by
    apply (summable_mul_left_iff hra).mp
    convert hs using 1
    ext q
    ring
  let R : NNReal := ⟨r ^ m, pow_nonneg hr.le m⟩
  have hR : 0 < R := by exact_mod_cast pow_pos hr m
  let p := residueQuotientPowerSeries v m a
  have hsP : Summable fun q : ℕ ↦ ‖p q‖ * (R : ℝ) ^ q := by
    change Summable fun q : ℕ ↦ ‖p q‖ * (r ^ m) ^ q
    simpa [p, residueQuotientPowerSeries, norm_mkPiRingSeries, mul_comm] using hs'
  have hle : (R : ENNReal) ≤ p.radius := p.le_radius_of_summable hsP
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hR) hle
  change HasFPowerSeriesAt p.sum p 0
  exact ⟨p.radius, p.hasFPowerSeriesOnBall hpos⟩
/-- A positive normal-convergence radius for the original Taylor series automatically gives a
positive analytic radius for every residue quotient.  No separate residue summability assumption
is needed. -/
theorem residueQuotientGerm_analyticAt_of_normalMajorant [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    AnalyticAt ℂ (residueQuotientGerm v m a) 0 :=
  (residueQuotientGerm_hasFPowerSeriesAt_of_normalMajorant v r hr hm a hv).analyticAt
/-- Native uniqueness of power series upgrades equality of arbitrary analytic quotient germs to
equality with the canonical residue quotient series.  No coefficient decomposition is assumed. -/
theorem residueQuotientPowerSeries_unique_of_eventuallyEq [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖)
    (G : ℂ → V) (hG : AnalyticAt ℂ G 0)
    (heq : G =ᶠ[𝓝 0] residueQuotientGerm v m a) :
    ∃ p : FormalMultilinearSeries ℂ ℂ V,
      HasFPowerSeriesAt G p 0 ∧ p = residueQuotientPowerSeries v m a := by
  rcases hG with ⟨p, hp⟩
  have hcanonical := residueQuotientGerm_hasFPowerSeriesAt_of_normalMajorant
    v r hr hm a hv
  exact ⟨p, hp, HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hp hcanonical heq⟩
/-- A residue quotient obtained from the original normal majorant takes values in its prescribed
eigenspace on a genuine neighborhood of the origin. -/
theorem residueQuotientGerm_eventually_eigen_of_normalMajorant [CompleteSpace V]
    {A : V →L[ℂ] V} {ξ : ℂ} (v : ℕ → V) (r : ℝ) (hr : 0 < r)
    {m : ℕ} (hm : 0 < m) (hξpow : ξ ^ m = 1) (a : ℕ)
    (hv : CoefficientRelation A ξ v)
    (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    ∀ᶠ w in 𝓝 (0 : ℂ),
      A (residueQuotientGerm v m a w) = ξ ^ a • residueQuotientGerm v m a w := by
  have hp := residueQuotientGerm_hasFPowerSeriesAt_of_normalMajorant v r hr hm a hs
  filter_upwards [hp.eventually_hasSum] with w hw
  have hw' : HasSum (fun n ↦ (residueQuotientPowerSeries v m a n) fun _ ↦ w)
      (residueQuotientGerm v m a w) := by simpa only [zero_add] using hw
  rw [← hw'.tsum_eq, A.map_tsum hw'.summable, ← tsum_const_smul'']
  apply tsum_congr
  intro q
  simp only [residueQuotientPowerSeries, mkPiRingSeries_apply]
  rw [map_smul, residueCoefficients_eigen hξpow hv]
  exact smul_comm _ _ _
/-- A Fourier projector extracts one term from a finite sum of vectors in the prescribed distinct
eigenspaces. -/
theorem spectralProjection_sum_eigen {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ} [NeZero m]
    (hξ : IsPrimitiveRoot ξ m) (x : ZMod m → V)
    (hx : ∀ b, A (x b) = ξ ^ b.val • x b) (a : ZMod m) :
    spectralProjection A ξ m a.val (∑ b, x b) = x a := by
  rw [map_sum, Finset.sum_eq_single a]
  · exact spectralProjection_apply_of_eigen (NeZero.pos m) (hξ.ne_zero (NeZero.ne m)) (hx a)
  · intro b _ hba
    apply spectralProjection_apply_of_eigen_of_ne hξ a.val_lt b.val_lt
    · intro hab
      exact hba (ZMod.val_injective m hab.symm)
    · exact hx b
  · simp
/-- Analytic germs that agree after the substitution `z ↦ z ^ m` on a punctured neighborhood
already agree as germs.  Isolated-zero uniqueness fills the origin; explicit complex `m`th roots
then descend the equality from the source coordinate to the quotient coordinate. -/
theorem eventuallyEq_of_eventuallyEq_comp_pow {f g : ℂ → V} {m : ℕ} [NeZero m]
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hfg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (z ^ m) = g (z ^ m)) :
    f =ᶠ[𝓝 0] g := by
  have hm : 0 < m := NeZero.pos m
  have hfa : AnalyticAt ℂ (fun z : ℂ ↦ f (z ^ m)) 0 := by
    exact hf.comp_of_eq (analyticAt_id.pow m) (by simp [hm.ne'])
  have hga : AnalyticAt ℂ (fun z : ℂ ↦ g (z ^ m)) 0 := by
    exact hg.comp_of_eq (analyticAt_id.pow m) (by simp [hm.ne'])
  have hComposed : ∀ᶠ z in 𝓝 (0 : ℂ), f (z ^ m) = g (z ^ m) :=
    (hfa.frequently_eq_iff_eventually_eq hga).mp hfg.frequently
  rw [← TauCeti.map_add_pow_nhds_zero hm.ne' 0]
  change ∀ᶠ y in Filter.map (fun z : ℂ ↦ 0 + z ^ m) (𝓝 0), f y = g y
  exact Filter.eventually_map.mpr (by simpa only [zero_add] using hComposed)
/-- Fourier averaging in the source coordinate isolates any residue summand, without an
eigenspace condition on the competing quotient germs. -/
private theorem fourier_sum_rotated_residue_terms {ξ : ℂ} {m : ℕ} [NeZero m]
    (hξ : IsPrimitiveRoot ξ m) (G : ZMod m → ℂ → V) (a : ZMod m) (z : ℂ) :
    (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, ξ⁻¹ ^ (a.val * j) •
      ∑ b : ZMod m, (ξ ^ j * z) ^ b.val • G b ((ξ ^ j * z) ^ m) =
        z ^ a.val • G a (z ^ m) := by
  let w (b : ZMod m) := z ^ b.val • G b (z ^ m)
  let L (b : ZMod m) : V →L[ℂ] V := ξ ^ b.val • ContinuousLinearMap.id ℂ V
  have hpow (j : ℕ) : (ξ ^ j * z) ^ m = z ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm j m, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  have hterm (j : ℕ) (b : ZMod m) :
      (ξ ^ j * z) ^ b.val • G b ((ξ ^ j * z) ^ m) = (ξ ^ b.val) ^ j • w b := by
    rw [hpow, mul_pow, mul_smul]
    dsimp [w]; rw [← pow_mul, mul_comm j b.val, pow_mul]
  have hproject (b : ZMod m) :
      (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
        ξ⁻¹ ^ (a.val * j) • ((ξ ^ b.val) ^ j • w b) =
          spectralProjection (L b) ξ m a.val (w b) := by
    rw [spectralProjection, smul_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 1
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using
      (Module.End.pow_apply_of_eq_smul
        (S := (L b).toLinearMap) (show L b (w b) = ξ ^ b.val • w b by simp [L]) j).symm
  have hisolate (b : ZMod m) : spectralProjection (L b) ξ m a.val (w b) =
      if b = a then w a else 0 := by
    by_cases hba : b = a
    · subst b; rw [ite_eq_left rfl]
      exact spectralProjection_apply_of_eigen (NeZero.pos m) (hξ.ne_zero (NeZero.ne m))
        (by simp [L])
    · rw [ite_eq_right hba]
      exact spectralProjection_apply_of_eigen_of_ne hξ (ZMod.val_lt a) (ZMod.val_lt b)
        (fun h ↦ hba ((ZMod.val_injective m) h.symm)) (by simp [L])
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : ZMod m, spectralProjection (L b) ξ m a.val (w b) := by
      apply Finset.sum_congr rfl; intro b _; rw [← Finset.smul_sum, hproject]
    _ = _ := by simp_rw [hisolate]; simp [w]
/-- Uniqueness of the complete analytic residue decomposition follows from equality of the actual
functions, rather than from an assumed coefficient decomposition.  Source-coordinate Fourier
averaging isolates each summand after `w = z ^ m`; analytic uniqueness fills the origin, and
existence of complex `m`th roots descends the equality to the quotient germs themselves. -/
theorem residueNormalForm_unique_of_eventuallyEq [CompleteSpace V]
    {ξ : ℂ} {m : ℕ} [NeZero m]
    (hξ : IsPrimitiveRoot ξ m) (v : ℕ → V)
    (r : ℝ) (hr : 0 < r)
    (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖)
    (G : ZMod m → ℂ → V) (hG : ∀ a, AnalyticAt ℂ (G a) 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      (∑ a : ZMod m, z ^ a.val • G a (z ^ m)) =
        ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m)) :
    ∀ a, G a =ᶠ[𝓝 0] residueQuotientGerm v m a.val := by
  intro a
  have hrot : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : Fin m,
      (∑ b : ZMod m, (ξ ^ (j : ℕ) * z) ^ b.val • G b ((ξ ^ (j : ℕ) * z) ^ m)) =
        ∑ b : ZMod m, (ξ ^ (j : ℕ) * z) ^ b.val •
          residueQuotientGerm v m b.val ((ξ ^ (j : ℕ) * z) ^ m) := by
    apply Filter.eventually_all.2; intro j
    have ht : Tendsto (fun z : ℂ ↦ ξ ^ (j : ℕ) * z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)))
    exact ht.eventually heq
  have hIsolated : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ^ a.val • G a (z ^ m) =
        z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
    filter_upwards [hrot] with z hz
    rw [← fourier_sum_rotated_residue_terms hξ G a z,
      ← fourier_sum_rotated_residue_terms hξ
        (fun b ↦ residueQuotientGerm v m b.val) a z]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (ξ⁻¹ ^ (a.val * j) • ·) (hz ⟨j, Finset.mem_range.mp hj⟩)
  have hPunctured : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      G a (z ^ m) = residueQuotientGerm v m a.val (z ^ m) := by
    filter_upwards [hIsolated.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzne
    exact smul_right_injective V (pow_ne_zero a.val hzne) hz
  exact eventuallyEq_of_eventuallyEq_comp_pow (hG a)
    (residueQuotientGerm_analyticAt_of_normalMajorant v r hr (NeZero.pos m) a.val hs) hPunctured
/-- A genuine local Taylor expansion assembles into the finite residue normal form on a smaller
positive disk, and all quotient germs are analytic there. -/
theorem exists_residueNormalForm_of_hasFPowerSeriesOnBall [CompleteSpace V]
    (H : ℂ → V) (v : ℕ → V) (m : ℕ) [NeZero m] (R : ENNReal)
    (hH : HasFPowerSeriesOnBall H (mkPiRingSeries ℂ v) 0 R) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < R ∧
      (∀ a : ZMod m, AnalyticAt ℂ (residueQuotientGerm v m a.val) 0) ∧
      ∀ {z : ℂ}, ‖z‖ < r →
        H z = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hH.r_pos with ⟨r, hr, hrR⟩
  have hrNN : 0 < r := ENNReal.coe_pos.mp hr
  have hm : 0 < m := NeZero.pos m
  have hv : Summable fun n : ℕ ↦ (r : ℝ) ^ n * ‖v n‖ := by
    have hs := (mkPiRingSeries ℂ v).summable_norm_mul_pow (hrR.trans_le hH.r_le)
    simpa [norm_mkPiRingSeries, mul_comm] using hs
  refine ⟨r, hrNN, hrR, fun a ↦
    residueQuotientGerm_analyticAt_of_normalMajorant v r (by exact_mod_cast hrNN) hm a.val hv, ?_⟩
  intro z hz
  have hzR : z ∈ Metric.eball (0 : ℂ) R := by
    apply mem_eball_zero_iff.mpr
    have hzNN : ‖z‖₊ < r := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hzNN).trans hrR
  have hsum : HasSum (fun n : ℕ ↦ z ^ n • v n) (H z) := by
    simpa only [mkPiRingSeries_apply, zero_add] using hH.hasSum hzR
  calc
    H z = ∑' n : ℕ, z ^ n • v n := hsum.tsum_eq.symm
    _ = ∑ a : ZMod m, z ^ a.val • residueGerm v m a z :=
      tsum_eq_sum_residueGerms v z m hsum.summable
    _ = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [residueGerm_eq_quotient]
end TauCeti.EllipticCoefficientNormalForm
