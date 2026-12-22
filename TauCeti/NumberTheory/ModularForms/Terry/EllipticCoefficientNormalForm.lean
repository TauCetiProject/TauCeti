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
The ambient complex-plane formulas here retain the original integer-weight germ statements;
they are not a replacement for the existing upper-half-plane coordinate or quotient carrier.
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
/-- Iterating an eigenvector equation raises its eigenvalue to the same power. -/
theorem continuousLinearMap_pow_apply_of_apply_eq_smul {A : V →L[ℂ] V} {μ : ℂ} {v : V}
    (hAv : A v = μ • v) (j : ℕ) : (A ^ j) v = μ ^ j • v := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ']
      change A ((A ^ j) v) = _
      rw [ih, map_smul, hAv, pow_succ, mul_smul]
/-- An actually occurring `ξ ^ n` eigenvector lies in the compatible subspace. -/
theorem mem_compatibleSubspace_of_coefficient_relation {A : V →L[ℂ] V} {ξ : ℂ}
    {m n : ℕ} {v : V} (hξ : ξ ^ m = 1) (hv : A v = ξ ^ n • v) :
    v ∈ compatibleSubspace A m := by
  rw [mem_compatibleSubspace_iff, continuousLinearMap_pow_apply_of_apply_eq_smul hv]
  rw [← pow_mul, mul_comm n m, pow_mul, hξ, one_pow, one_smul]
/-- The finite Fourier projector associated to the residue class `a`.
The formula is defined on the whole ambient space, but its eigenspace properties are asserted only
on `compatibleSubspace A m`.
-/
noncomputable def spectralProjection (A : V →L[ℂ] V) (ξ : ℂ) (m a : ℕ) : V →L[ℂ] V :=
  (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
    (ξ⁻¹ ^ (a * j)) • A ^ j
/-- The Fourier projector is the identity on its matching eigenspace. -/
theorem spectralProjection_apply_of_eigen {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ} {v : V}
    (hm : 0 < m) (hξ : ξ ≠ 0) (hv : A v = ξ ^ a • v) :
    spectralProjection A ξ m a v = v := by
  rw [spectralProjection, smul_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  simp_rw [continuousLinearMap_pow_apply_of_apply_eq_smul hv]
  have hmℂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [← mul_smul, ← pow_mul, hξ, ← Nat.cast_smul_eq_nsmul ℂ, hmℂ]
/-- A nontrivial `m`th root of unity has vanishing geometric sum of length `m`. -/
theorem geom_sum_eq_zero_of_pow_eq_one {ζ : ℂ} {m : ℕ} (hpow : ζ ^ m = 1) (hne : ζ ≠ 1) :
    ∑ j ∈ Finset.range m, ζ ^ j = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, hpow, sub_self]
/-- Distinct residue projectors kill an eigenvector in the other residue class. -/
theorem spectralProjection_apply_of_eigen_of_ne {A : V →L[ℂ] V} {ξ : ℂ}
    {m a b : ℕ} {v : V} (hξ : IsPrimitiveRoot ξ m) (ha : a < m) (hb : b < m)
    (hab : a ≠ b) (hv : A v = ξ ^ b • v) :
    spectralProjection A ξ m a v = 0 := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt ha)
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hm
  have hratio : ξ⁻¹ ^ a * ξ ^ b ≠ 1 := by
    intro h
    have hp : ξ ^ a = ξ ^ b := by
      simpa [inv_pow, inv_mul_eq_one₀ (pow_ne_zero a hξ0)] using h
    exact hab (hξ.pow_inj ha hb hp)
  have hratio_pow : (ξ⁻¹ ^ a * ξ ^ b) ^ m = 1 := by
    calc
      _ = (ξ ^ (a * m))⁻¹ * ξ ^ (b * m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow]
      _ = ((ξ ^ m) ^ a)⁻¹ * (ξ ^ m) ^ b := by
        rw [mul_comm a m, mul_comm b m, pow_mul, pow_mul]
      _ = 1 := by rw [hξ.pow_eq_one]; simp
  have hsum := geom_sum_eq_zero_of_pow_eq_one hratio_pow hratio
  rw [spectralProjection, smul_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
  simp_rw [continuousLinearMap_pow_apply_of_apply_eq_smul hv]
  have hterm (j : ℕ) : ξ⁻¹ ^ (a * j) • (ξ ^ b) ^ j • v =
      (ξ⁻¹ ^ a * ξ ^ b) ^ j • v := by
    rw [← mul_smul, pow_mul, mul_pow]
  have hsumv : (∑ j ∈ Finset.range m, ξ⁻¹ ^ (a * j) • (ξ ^ b) ^ j • v) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range m, (ξ⁻¹ ^ a * ξ ^ b) ^ j • v := by
        apply Finset.sum_congr rfl
        intro j _
        exact hterm j
      _ = (∑ j ∈ Finset.range m, (ξ⁻¹ ^ a * ξ ^ b) ^ j) • v := by
        rw [Finset.sum_smul]
      _ = 0 := by rw [hsum, zero_smul]
  rw [hsumv, smul_zero]
/-- Fourier orthogonality for the characters of the cyclic group generated by a primitive root. -/
theorem sum_inverse_pow_mul_eq_zero {ξ : ℂ} {m j : ℕ} (hξ : IsPrimitiveRoot ξ m)
    (hj0 : j ≠ 0) (hjm : j < m) :
    ∑ a ∈ Finset.range m, ξ⁻¹ ^ (a * j) = 0 := by
  have hmpos : 0 < m := lt_trans (Nat.pos_of_ne_zero hj0) hjm
  have hm : m ≠ 0 := hmpos.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hm
  have hpow : (ξ⁻¹ ^ j) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hξ.inv.pow_eq_one, one_pow]
  have hne : ξ⁻¹ ^ j ≠ 1 := by
    intro h
    have hjone : ξ ^ j = 1 := by
      have := congrArg Inv.inv h
      simpa [inv_pow, hξ0] using this
    have hp : ξ ^ j = ξ ^ 0 := by simpa using hjone
    exact hj0 (hξ.pow_inj hjm hmpos hp)
  simpa [mul_comm, pow_mul] using geom_sum_eq_zero_of_pow_eq_one hpow hne
/-- The finite Fourier projectors are complete on the full compatible subspace
`ker (A ^ m - 1)`, not merely on vectors already known to be eigenvectors. -/
theorem sum_spectralProjection_apply {A : V →L[ℂ] V} {ξ : ℂ} {m : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (v : V) :
    ∑ a ∈ Finset.range m, spectralProjection A ξ m a v = v := by
  have hmℂ : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinner (j : ℕ) (hj : j ∈ Finset.range m) :
      (∑ a ∈ Finset.range m, ξ⁻¹ ^ (a * j) • (A ^ j) v) =
        if j = 0 then (m : ℂ) • v else 0 := by
    by_cases hj0 : j = 0
    · subst j
      simp [← Nat.cast_smul_eq_nsmul ℂ]
    · simp only [ite_eq_right hj0]
      rw [← Finset.sum_smul]
      rw [sum_inverse_pow_mul_eq_zero hξ hj0 (Finset.mem_range.mp hj), zero_smul]
  simp only [spectralProjection, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_eq_single 0]
  · simp [hmℂ]
  · intro j _ hj0
    simp [hj0]
  · simp [hm]
/-- On `ker (A ^ m - 1)`, the range of the `a`th Fourier projector is contained in the
`ξ ^ a` eigenspace. -/
theorem spectralProjection_eigen_of_mem_compatible {A : V →L[ℂ] V} {ξ : ℂ} {m a : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {v : V}
    (hv : v ∈ compatibleSubspace A m) :
    A (spectralProjection A ξ m a v) = ξ ^ a • spectralProjection A ξ m a v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (Nat.succ_ne_zero n)
  have hvpow : (A ^ (n + 1)) v = v := by
    simpa [Nat.succ_eq_add_one] using (mem_compatibleSubspace_iff.mp hv)
  have hstepScalar (j : ℕ) :
      ξ ^ a * ξ⁻¹ ^ (a * (j + 1)) = ξ⁻¹ ^ (a * j) := by
    rw [mul_add, mul_one, pow_add, inv_pow]
    field_simp [pow_ne_zero a hξ0]
    simp [hξ0]
  have hlastScalar : ξ⁻¹ ^ (a * n) = ξ ^ a := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, ← Nat.mul_succ, mul_comm a (n + 1), pow_mul,
      ← Nat.succ_eq_add_one, hξ.pow_eq_one, one_pow]
  have hstep (j : ℕ) :
      ξ⁻¹ ^ (a * j) • (A ^ (j + 1)) v =
        ξ ^ a • (ξ⁻¹ ^ (a * (j + 1)) • (A ^ (j + 1)) v) := by
    rw [← mul_smul, hstepScalar]
  have hlast :
      ξ⁻¹ ^ (a * n) • (A ^ (n + 1)) v = ξ ^ a • v := by
    rw [hvpow, hlastScalar]
  have hApow (j : ℕ) : A ((A ^ j) v) = (A ^ (j + 1)) v := by
    rw [pow_succ']
    rfl
  simp only [spectralProjection, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [map_smul, smul_comm (ξ ^ a) ((n + 1 : ℕ) : ℂ)⁻¹]
  congr 1
  simp only [map_sum, map_smul]
  simp_rw [hApow]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, one_smul]
  rw [smul_add]
  change _ = ξ ^ a • _ + ξ ^ a • v
  rw [hlast]
  apply congrArg (fun x : V ↦ x + ξ ^ a • v)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact hstep j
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
/-- The disk coordinate centered at `τ₀`, written on the ambient complex plane. -/
noncomputable def diskCoordinate (τ₀ z : ℂ) : ℂ :=
  (z - τ₀) / (z - star τ₀)
/-- The ambient disk coordinate's formula, available without exposing its implementation. -/
theorem diskCoordinate_def (τ₀ z : ℂ) :
    diskCoordinate τ₀ z = (z - τ₀) / (z - star τ₀) := (rfl)
/-- The inverse fractional-linear disk coordinate. -/
noncomputable def inverseDiskCoordinate (τ₀ t : ℂ) : ℂ :=
  (τ₀ - t * star τ₀) / (1 - t)
/-- The inverse disk coordinate minus its center. -/
theorem inverseDiskCoordinate_sub_center {τ₀ t : ℂ} (ht : t ≠ 1) :
    inverseDiskCoordinate τ₀ t - τ₀ = t * (τ₀ - star τ₀) / (1 - t) := by
  rw [inverseDiskCoordinate]
  field_simp [ht]
  ring
/-- The inverse disk coordinate minus the conjugate center. -/
theorem inverseDiskCoordinate_sub_conj {τ₀ t : ℂ} (ht : t ≠ 1) :
    inverseDiskCoordinate τ₀ t - star τ₀ = (τ₀ - star τ₀) / (1 - t) := by
  rw [inverseDiskCoordinate]
  field_simp [ht]
  ring
/-- The disk coordinate is a left inverse to its fractional-linear inverse. -/
theorem diskCoordinate_inverseDiskCoordinate {τ₀ t : ℂ} (ht : t ≠ 1)
    (hτ₀ : τ₀ ≠ star τ₀) :
    diskCoordinate τ₀ (inverseDiskCoordinate τ₀ t) = t := by
  rw [diskCoordinate, inverseDiskCoordinate_sub_center ht, inverseDiskCoordinate_sub_conj ht]
  field_simp [hτ₀, ht]
/-- The inverse disk coordinate is a left inverse to the disk coordinate. -/
theorem inverseDiskCoordinate_diskCoordinate {τ₀ z : ℂ} (hz : z ≠ star τ₀)
    (hτ₀ : τ₀ ≠ star τ₀) :
    inverseDiskCoordinate τ₀ (diskCoordinate τ₀ z) = z := by
  rw [inverseDiskCoordinate, diskCoordinate]
  field_simp [hz, hτ₀]
  rw [show z - star τ₀ - (z - τ₀) = τ₀ - star τ₀ by ring,
    show τ₀ * (z - star τ₀) - (z - τ₀) * star τ₀ = z * (τ₀ - star τ₀) by ring]
  field_simp [hτ₀]
/-- The nowhere-zero integer-weight gauge from the upper-half-plane coordinate to the disk. -/
noncomputable def localEllipticGauge (τ₀ : ℂ) (k : ℤ) (F : ℂ → V) (t : ℂ) : V :=
  (inverseDiskCoordinate τ₀ t - star τ₀) ^ k • F (inverseDiskCoordinate τ₀ t)
/-- Reconstruction from the disk gauge; integer powers include all negative weights. -/
noncomputable def inverseLocalEllipticGauge (τ₀ : ℂ) (k : ℤ) (H : ℂ → V) (z : ℂ) : V :=
  (z - star τ₀) ^ (-k) • H (diskCoordinate τ₀ z)
/-- Evaluation of reconstruction, available to external callers at every integer weight. -/
theorem inverseLocalEllipticGauge_apply (τ₀ : ℂ) (k : ℤ) (H : ℂ → V) (z : ℂ) :
    inverseLocalEllipticGauge τ₀ k H z = (z - star τ₀) ^ (-k) • H (diskCoordinate τ₀ z) := (rfl)
/-- Reconstruction is a left inverse to the local gauge for every integer weight. -/
theorem inverseLocalEllipticGauge_localEllipticGauge {τ₀ z : ℂ} {k : ℤ} (F : ℂ → V)
    (hz : z ≠ star τ₀) (hτ₀ : τ₀ ≠ star τ₀) :
    inverseLocalEllipticGauge τ₀ k (localEllipticGauge τ₀ k F) z = F z := by
  rw [inverseLocalEllipticGauge, localEllipticGauge,
    inverseDiskCoordinate_diskCoordinate hz hτ₀]
  rw [← mul_smul, zpow_neg_mul_zpow_self k (sub_ne_zero.mpr hz), one_smul]
/-- The local gauge is also a right inverse away from the boundary point `t = 1`. -/
theorem localEllipticGauge_inverseLocalEllipticGauge {τ₀ t : ℂ} {k : ℤ} (H : ℂ → V)
    (ht : t ≠ 1) (hτ₀ : τ₀ ≠ star τ₀) :
    localEllipticGauge τ₀ k (inverseLocalEllipticGauge τ₀ k H) t = H t := by
  have hb : inverseDiskCoordinate τ₀ t - star τ₀ ≠ 0 := by
    rw [inverseDiskCoordinate_sub_conj ht]
    exact div_ne_zero (sub_ne_zero.mpr hτ₀) (sub_ne_zero.mpr (Ne.symm ht))
  rw [localEllipticGauge, inverseLocalEllipticGauge,
    diskCoordinate_inverseDiskCoordinate ht hτ₀]
  rw [← mul_smul, ← zpow_add₀ hb, add_neg_cancel, zpow_zero, one_smul]
/-- The inverse disk coordinate is analytic at the center of the disk. -/
theorem inverseDiskCoordinate_analyticAt (τ₀ : ℂ) :
    AnalyticAt ℂ (inverseDiskCoordinate τ₀) 0 := by
  unfold inverseDiskCoordinate
  fun_prop (disch := norm_num)
/-- The disk coordinate is analytic at its center whenever the center is off the real axis. -/
theorem diskCoordinate_analyticAt {τ₀ : ℂ} (hτ₀ : τ₀ ≠ star τ₀) :
    AnalyticAt ℂ (diskCoordinate τ₀) τ₀ := by
  unfold diskCoordinate
  apply (analyticAt_id.fun_sub analyticAt_const).fun_div
      (analyticAt_id.fun_sub analyticAt_const)
  exact sub_ne_zero.mpr hτ₀
/-- A locally analytic function remains locally analytic after applying the elliptic gauge.  This
includes every negative integer weight because the gauge factor is nonzero at the disk center. -/
theorem localEllipticGauge_analyticAt {τ₀ : ℂ} {k : ℤ} {F : ℂ → V}
    (hτ₀ : τ₀ ≠ star τ₀) (hF : AnalyticAt ℂ F τ₀) :
    AnalyticAt ℂ (localEllipticGauge τ₀ k F) 0 := by
  have hi := inverseDiskCoordinate_analyticAt τ₀
  have hFi : AnalyticAt ℂ (fun t ↦ F (inverseDiskCoordinate τ₀ t)) 0 := by
    simpa [Function.comp_def] using hF.comp_of_eq hi (by simp [inverseDiskCoordinate])
  have hb : AnalyticAt ℂ (fun t ↦ inverseDiskCoordinate τ₀ t - star τ₀) 0 :=
    hi.fun_sub analyticAt_const
  have hb0 : inverseDiskCoordinate τ₀ 0 - star τ₀ ≠ 0 := by
    simpa [inverseDiskCoordinate] using sub_ne_zero.mpr hτ₀
  exact (hb.fun_zpow hb0).fun_smul hFi
/-- Conversely, an analytic disk germ reconstructs an analytic germ in the original coordinate,
again for every integer weight. -/
theorem inverseLocalEllipticGauge_analyticAt {τ₀ : ℂ} {k : ℤ} {H : ℂ → V}
    (hτ₀ : τ₀ ≠ star τ₀) (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (inverseLocalEllipticGauge τ₀ k H) τ₀ := by
  have hd := diskCoordinate_analyticAt hτ₀
  have hHd : AnalyticAt ℂ (fun z ↦ H (diskCoordinate τ₀ z)) τ₀ := by
    simpa [Function.comp_def] using hH.comp_of_eq hd (by simp [diskCoordinate])
  have hb : AnalyticAt ℂ (fun z ↦ z - star τ₀) τ₀ :=
    analyticAt_id.fun_sub analyticAt_const
  exact (hb.fun_zpow (sub_ne_zero.mpr hτ₀)).fun_smul hHd
/-- Fractional-linear action, stated over `ℂ` so it can be reused after coercing an integral
special-linear matrix. -/
noncomputable def complexMobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)
/-- For a real determinant-one matrix fixing a point off the real axis, all auxiliary identities
used by the disk-coordinate calculation are consequences, rather than extra hypotheses. -/
theorem real_fixedPoint_data (a b c d : ℝ) (τ₀ : ℂ) (him : τ₀.im ≠ 0)
    (hdet : (a : ℂ) * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀) :
    complexMobius a b c d (star τ₀) = star τ₀ ∧
      (c : ℂ) * τ₀ + d ≠ 0 ∧ (c : ℂ) * star τ₀ + d ≠ 0 ∧
      ((c : ℂ) * τ₀ + d) * ((c : ℂ) * star τ₀ + d) = 1 := by
  have hτne : τ₀ ≠ star τ₀ := by
    intro h
    have hc : star τ₀ = τ₀ := h.symm
    exact him (Complex.conj_eq_iff_im.mp hc)
  have hden : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro hz
    have hc : c = 0 := by
      have hi := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at hi
      exact (mul_eq_zero.mp hi).resolve_right him
    have hd : d = 0 := by simpa [hc] using hz
    norm_num [hc, hd] at hdet
  have hfixStar : complexMobius a b c d (star τ₀) = star τ₀ := by
    have h := congrArg (starRingEnd ℂ) hfix
    simpa [complexMobius] using h
  have hStarDen : (c : ℂ) * star τ₀ + d ≠ 0 := by
    intro hz
    apply hden
    have h := congrArg (starRingEnd ℂ) hz
    simpa using h
  have hfixEq : (a : ℂ) * τ₀ + b = τ₀ * ((c : ℂ) * τ₀ + d) :=
    (div_eq_iff hden).mp hfix
  have hfixStarEq : (a : ℂ) * star τ₀ + b =
      star τ₀ * ((c : ℂ) * star τ₀ + d) :=
    (div_eq_iff hStarDen).mp hfixStar
  have hlinear : (a : ℂ) - d = c * (τ₀ + star τ₀) := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr hτne))
    linear_combination hfixEq - hfixStarEq
  have ha : (a : ℂ) = d + c * (τ₀ + star τ₀) := by
    linear_combination hlinear
  have hb : (b : ℂ) = -c * τ₀ * star τ₀ := by
    calc
      (b : ℂ) = τ₀ * (c * τ₀ + d) - a * τ₀ := by linear_combination hfixEq
      _ = -c * τ₀ * star τ₀ := by rw [ha]; ring
  refine ⟨hfixStar, hden, hStarDen, ?_⟩
  calc
    (c * τ₀ + d) * (c * star τ₀ + d) =
        c * c * τ₀ * star τ₀ + d * (c * (τ₀ + star τ₀) + d) := by ring
    _ = c * c * τ₀ * star τ₀ + d * a := by rw [ha]; ring
    _ = 1 := by rw [hb] at hdet; linear_combination hdet
/-- The preceding derived identities specialized to an actual real special-linear
transformation fixing a point of the upper half-plane.  An integral stabilizer is mapped here by
`SpecialLinearGroup.map (algebraMap ℤ ℝ)`. -/
theorem sl2_fixedPoint_data (γ : SL(2, ℝ)) (τ₀ : ℍ)
    (hfix : complexMobius (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (τ₀ : ℂ) = (τ₀ : ℂ)) :
    complexMobius (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (τ₀ : ℂ) = (τ₀ : ℂ) ∧
    complexMobius (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (star (τ₀ : ℂ)) = star (τ₀ : ℂ) ∧
      ((γ 1 0 : ℂ) * (τ₀ : ℂ) + γ 1 1) ≠ 0 ∧
      ((γ 1 0 : ℂ) * star (τ₀ : ℂ) + γ 1 1) ≠ 0 ∧
      ((γ 1 0 : ℂ) * (τ₀ : ℂ) + γ 1 1) *
        ((γ 1 0 : ℂ) * star (τ₀ : ℂ) + γ 1 1) = 1 := by
  have hdetℝ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℝ) := by
    have h := γ.property
    rw [Matrix.det_fin_two] at h
    exact h
  have hdetℂ : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    exact_mod_cast hdetℝ
  have hdata := real_fixedPoint_data (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)
    (τ₀ : ℂ) (UpperHalfPlane.im_ne_zero τ₀) hdetℂ hfix
  exact ⟨hfix, hdata⟩
/-- The determinant-one fixed-point identity in a form adapted to the disk coordinate. -/
theorem complexMobius_sub_fixed {a b c d τ₀ z : ℂ}
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hzden : c * z + d ≠ 0) :
    complexMobius a b c d z - τ₀ =
      (z - τ₀) / ((c * z + d) * (c * τ₀ + d)) := by
  have hτden' : τ₀ * c + d ≠ 0 := by simpa [mul_comm] using hτden
  have hzden' : z * c + d ≠ 0 := by simpa [mul_comm] using hzden
  have hfix' : a * τ₀ + b = τ₀ * (c * τ₀ + d) := by
    exact (div_eq_iff hτden).mp hfix
  have hcoef : (a - τ₀ * c) * (c * τ₀ + d) = 1 := by
    calc
      _ = a * d - b * c + c * (a * τ₀ + b - τ₀ * (c * τ₀ + d)) := by ring
      _ = 1 := by rw [hfix', sub_self, mul_zero, add_zero, hdet]
  calc
    complexMobius a b c d z - τ₀ =
        ((a - τ₀ * c) * (z - τ₀)) / (c * z + d) := by
      rw [complexMobius]
      field_simp [hzden, hzden']
      linear_combination hfix'
    _ = (z - τ₀) / ((c * z + d) * (c * τ₀ + d)) := by
      field_simp [hzden, hzden', hτden, hτden']
      linear_combination (z - τ₀) * hcoef
/-- A determinant-one transformation fixing both conjugate centers acts by a scalar in the disk
coordinate. -/
theorem diskCoordinate_complexMobius {a b c d τ₀ z : ℂ}
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hzden : c * z + d ≠ 0) (hzStar : z ≠ star τ₀) :
    diskCoordinate τ₀ (complexMobius a b c d z) =
      ((c * star τ₀ + d) / (c * τ₀ + d)) * diskCoordinate τ₀ z := by
  have hcancel (x y p q r : ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
      (hr : r ≠ 0) (hy : y ≠ 0) :
      (x / (p * q)) / (y / (p * r)) = (r / q) * (x / y) := by
    field_simp [hp, hq, hr, hy]
  have hzStar' : z - star τ₀ ≠ 0 := sub_ne_zero.mpr hzStar
  rw [diskCoordinate, complexMobius_sub_fixed hdet hfix hτden hzden,
    complexMobius_sub_fixed hdet hfixStar hStarDen hzden]
  exact hcancel (z - τ₀) (z - star τ₀) (c * z + d) (c * τ₀ + d)
    (c * star τ₀ + d) hzden hτden hStarDen hzStar'
/-- If the two fixed-point automorphy factors multiply to one, the disk multiplier is `u⁻²`. -/
theorem diskCoordinate_complexMobius_eq_inv_sq {a b c d τ₀ z : ℂ}
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hzden : c * z + d ≠ 0) (hzStar : z ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1) :
    diskCoordinate τ₀ (complexMobius a b c d z) =
      ((c * τ₀ + d)⁻¹) ^ 2 * diskCoordinate τ₀ z := by
  rw [diskCoordinate_complexMobius hdet hfix hfixStar hτden hStarDen hzden hzStar]
  congr 1
  field_simp [hτden]
  simpa [mul_comm] using hunit
/-- The inverse disk coordinate conjugates the fixed-point Möbius action to multiplication by the
inverse square of its automorphy factor. -/
theorem inverseDiskCoordinate_inv_sq_mul {a b c d τ₀ t : ℂ}
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (ht : t ≠ 1) (hτ₀ : τ₀ ≠ star τ₀)
    (hzden : c * inverseDiskCoordinate τ₀ t + d ≠ 0)
    (hmob : complexMobius a b c d (inverseDiskCoordinate τ₀ t) ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1) :
    inverseDiskCoordinate τ₀ (((c * τ₀ + d)⁻¹) ^ 2 * t) =
      complexMobius a b c d (inverseDiskCoordinate τ₀ t) := by
  have hdisk := diskCoordinate_complexMobius_eq_inv_sq hdet hfix hfixStar hτden hStarDen
    hzden (by
      rw [← sub_ne_zero, inverseDiskCoordinate_sub_conj ht]
      exact div_ne_zero (sub_ne_zero.mpr hτ₀) (sub_ne_zero.mpr (Ne.symm ht))) hunit
  rw [diskCoordinate_inverseDiskCoordinate ht hτ₀] at hdisk
  calc
    inverseDiskCoordinate τ₀ (((c * τ₀ + d)⁻¹) ^ 2 * t) =
        inverseDiskCoordinate τ₀
          (diskCoordinate τ₀ (complexMobius a b c d (inverseDiskCoordinate τ₀ t))) := by
      rw [hdisk]
    _ = complexMobius a b c d (inverseDiskCoordinate τ₀ t) :=
      inverseDiskCoordinate_diskCoordinate hmob hτ₀
/-- Integer powers in the local gauge cancel the variable automorphy factor, including at negative
weights. -/
theorem localGauge_zpow_identity {x p q u : ℂ} {k : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0)
    (huq : u * q = 1) :
    (x / (p * q)) ^ k * p ^ k = u ^ k * x ^ k := by
  have hp' : p ^ k ≠ 0 := zpow_ne_zero k hp
  have hq' : q ^ k ≠ 0 := zpow_ne_zero k hq
  have hu' : u ^ k ≠ 0 := zpow_ne_zero k hu
  have huq' : u ^ k * q ^ k = 1 := by
    rw [← mul_zpow, huq, one_zpow]
  have hqu' : q ^ k * u ^ k = 1 := by simpa [mul_comm] using huq'
  rw [div_zpow, mul_zpow]
  field_simp [hp', hq', hu']
  calc
    x ^ k = x ^ k * 1 := by rw [mul_one]
    _ = x ^ k * (q ^ k * u ^ k) := by rw [hqu']
    _ = x ^ k * q ^ k * u ^ k := by rw [mul_assoc]
/-- The inverse-gauge form of `localGauge_zpow_identity`. -/
theorem inverseLocalGauge_zpow_identity {x p q u : ℂ} {k : ℤ}
    (hp : p ≠ 0) (hu : u ≠ 0)
    (huq : u * q = 1) :
    (x / (p * q)) ^ (-k) * u ^ k = p ^ k * x ^ (-k) := by
  have hqeq : u⁻¹ = q := (mul_eq_one_iff_inv_eq₀ hu).mp huq
  have hbase : x / (p * q) = x * u / p := by
    rw [← hqeq]
    field_simp [hp, hu]
  rw [hbase, div_zpow, mul_zpow, div_eq_mul_inv]
  rw [show (p ^ (-k))⁻¹ = p ^ k from
    inv_eq_of_mul_eq_one_right (zpow_neg_mul_zpow_self k hp)]
  rw [show (x ^ (-k) * u ^ (-k) * p ^ k) * u ^ k =
      (x ^ (-k) * p ^ k) * (u ^ (-k) * u ^ k) by ring,
    zpow_neg_mul_zpow_self k hu, mul_one, mul_comm]
/-- An actual weight-`k` transformation law becomes constant linear equivariance in the disk
gauge.  No finite-order relation is required on the ambient action `ρ`. -/
theorem localEllipticGauge_equivariant {a b c d τ₀ t : ℂ} {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℂ → V)
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (ht : t ≠ 1) (hτ₀ : τ₀ ≠ star τ₀)
    (hzden : c * inverseDiskCoordinate τ₀ t + d ≠ 0)
    (hmob : complexMobius a b c d (inverseDiskCoordinate τ₀ t) ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1)
    (hF : ∀ z, F (complexMobius a b c d z) = (c * z + d) ^ k • ρ (F z)) :
    localEllipticGauge τ₀ k F (((c * τ₀ + d)⁻¹) ^ 2 * t) =
      (c * τ₀ + d) ^ k • ρ (localEllipticGauge τ₀ k F t) := by
  simp only [localEllipticGauge]
  rw [inverseDiskCoordinate_inv_sq_mul hdet hfix hfixStar hτden hStarDen ht hτ₀
    hzden hmob hunit, hF,
    complexMobius_sub_fixed hdet hfixStar hStarDen hzden, ← mul_smul,
    localGauge_zpow_identity hzden hStarDen hτden hunit, map_smul, mul_smul]
/-- Conversely, a disk-equivariant germ reconstructs a function with the original weight-`k`
Möbius transformation law.  Together with the two gauge inverse lemmas this gives the exact local
automorphic/germ correspondence, for every integer weight. -/
theorem inverseLocalEllipticGauge_automorphic {a b c d τ₀ z : ℂ} {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V)
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hzden : c * z + d ≠ 0) (hzStar : z ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1)
    (hH : ∀ t, H (((c * τ₀ + d)⁻¹) ^ 2 * t) =
      (c * τ₀ + d) ^ k • ρ (H t)) :
    inverseLocalEllipticGauge τ₀ k H (complexMobius a b c d z) =
      (c * z + d) ^ k • ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  simp only [inverseLocalEllipticGauge]
  rw [diskCoordinate_complexMobius_eq_inv_sq hdet hfix hfixStar hτden hStarDen hzden
    hzStar hunit, hH, complexMobius_sub_fixed hdet hfixStar hStarDen hzden,
    ← mul_smul,
    inverseLocalGauge_zpow_identity hzden hτden hunit,
    map_smul, mul_smul]
/-- A transformation law holding only as a germ at the fixed point gives constant equivariance of
the gauged germ.  All denominator conditions are consequences near the fixed point, not extra
global hypotheses. -/
theorem localEllipticGauge_eventually_equivariant {a b c d τ₀ : ℂ} {k : ℤ}
    (ρ : V →L[ℂ] V) (F : ℂ → V)
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hτ₀ : τ₀ ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1)
    (hF : ∀ᶠ z in 𝓝 τ₀,
      F (complexMobius a b c d z) = (c * z + d) ^ k • ρ (F z)) :
    ∀ᶠ t in 𝓝 0,
      localEllipticGauge τ₀ k F (((c * τ₀ + d)⁻¹) ^ 2 * t) =
        (c * τ₀ + d) ^ k • ρ (localEllipticGauge τ₀ k F t) := by
  have hi := inverseDiskCoordinate_analyticAt τ₀
  have hitend : Tendsto (inverseDiskCoordinate τ₀) (𝓝 0) (𝓝 τ₀) := by
    have h := hi.continuousAt.tendsto
    rw [show inverseDiskCoordinate τ₀ 0 = τ₀ by simp [inverseDiskCoordinate]] at h
    exact h
  have hFlocal := hitend.eventually hF
  have ht : ∀ᶠ t : ℂ in 𝓝 0, t ≠ 1 := eventually_ne_nhds (by norm_num)
  have hdenAnalytic :
      AnalyticAt ℂ (fun t ↦ c * inverseDiskCoordinate τ₀ t + d) 0 := by
    fun_prop
  have hden0 : c * inverseDiskCoordinate τ₀ 0 + d ≠ 0 := by
    simpa [inverseDiskCoordinate] using hτden
  have hzden := hdenAnalytic.continuousAt.eventually_ne hden0
  have hmobAnalytic : AnalyticAt ℂ (fun z ↦ complexMobius a b c d z) τ₀ := by
    unfold complexMobius
    fun_prop
  have hmobComp :
      AnalyticAt ℂ (fun t ↦ complexMobius a b c d (inverseDiskCoordinate τ₀ t)) 0 := by
    simpa [Function.comp_def] using hmobAnalytic.comp_of_eq hi
      (by simp [inverseDiskCoordinate])
  have hmob0 : complexMobius a b c d (inverseDiskCoordinate τ₀ 0) ≠ star τ₀ := by
    simpa [inverseDiskCoordinate, hfix] using hτ₀
  have hmob := hmobComp.continuousAt.eventually_ne hmob0
  filter_upwards [ht, hzden, hmob, hFlocal] with t ht hzden hmob hFlocal
  simp only [localEllipticGauge]
  rw [inverseDiskCoordinate_inv_sq_mul hdet hfix hfixStar hτden hStarDen ht hτ₀
    hzden hmob hunit, hFlocal,
    complexMobius_sub_fixed hdet hfixStar hStarDen hzden, ← mul_smul,
    localGauge_zpow_identity hzden hStarDen hτden hunit, map_smul, mul_smul]
/-- A disk-equivariant analytic germ reconstructs a locally automorphic analytic function.  The
automorphy statement is local at the fixed point rather than an unjustified whole-plane law. -/
theorem inverseLocalEllipticGauge_eventually_automorphic {a b c d τ₀ : ℂ} {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V)
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hτ₀ : τ₀ ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1)
    (hH : ∀ᶠ t in 𝓝 0,
      H (((c * τ₀ + d)⁻¹) ^ 2 * t) = (c * τ₀ + d) ^ k • ρ (H t)) :
    ∀ᶠ z in 𝓝 τ₀,
      inverseLocalEllipticGauge τ₀ k H (complexMobius a b c d z) =
        (c * z + d) ^ k • ρ (inverseLocalEllipticGauge τ₀ k H z) := by
  have hd := diskCoordinate_analyticAt hτ₀
  have hdtend : Tendsto (diskCoordinate τ₀) (𝓝 τ₀) (𝓝 0) := by
    have h := hd.continuousAt.tendsto
    rw [show diskCoordinate τ₀ τ₀ = 0 by simp [diskCoordinate]] at h
    exact h
  have hHlocal := hdtend.eventually hH
  have hdenAnalytic : AnalyticAt ℂ (fun z ↦ c * z + d) τ₀ := by fun_prop
  have hzden := hdenAnalytic.continuousAt.eventually_ne hτden
  have hzStar : ∀ᶠ z : ℂ in 𝓝 τ₀, z ≠ star τ₀ := eventually_ne_nhds hτ₀
  filter_upwards [hzden, hzStar, hHlocal] with z hzden hzStar hHlocal
  simp only [inverseLocalEllipticGauge]
  rw [diskCoordinate_complexMobius_eq_inv_sq hdet hfix hfixStar hτden hStarDen hzden
    hzStar hunit, hHlocal, complexMobius_sub_fixed hdet hfixStar hStarDen hzden,
    ← mul_smul,
    inverseLocalGauge_zpow_identity hzden hτden hunit,
    map_smul, mul_smul]
/-- The complete local inverse direction: the reconstructed function is analytic and obeys the
original weight law as a germ at the elliptic fixed point. -/
theorem inverseLocalEllipticGauge_local_analytic_automorphic {a b c d τ₀ : ℂ} {k : ℤ}
    (ρ : V →L[ℂ] V) (H : ℂ → V)
    (hdet : a * d - b * c = 1)
    (hfix : complexMobius a b c d τ₀ = τ₀)
    (hfixStar : complexMobius a b c d (star τ₀) = star τ₀)
    (hτden : c * τ₀ + d ≠ 0) (hStarDen : c * star τ₀ + d ≠ 0)
    (hτ₀ : τ₀ ≠ star τ₀)
    (hunit : (c * τ₀ + d) * (c * star τ₀ + d) = 1)
    (hAnalytic : AnalyticAt ℂ H 0)
    (hH : ∀ᶠ t in 𝓝 0,
      H (((c * τ₀ + d)⁻¹) ^ 2 * t) = (c * τ₀ + d) ^ k • ρ (H t)) :
    AnalyticAt ℂ (inverseLocalEllipticGauge τ₀ k H) τ₀ ∧
      ∀ᶠ z in 𝓝 τ₀,
        inverseLocalEllipticGauge τ₀ k H (complexMobius a b c d z) =
          (c * z + d) ^ k • ρ (inverseLocalEllipticGauge τ₀ k H z) :=
  ⟨inverseLocalEllipticGauge_analyticAt hτ₀ hAnalytic,
    inverseLocalEllipticGauge_eventually_automorphic ρ H hdet hfix hfixStar hτden
      hStarDen hτ₀ hunit hH⟩
/-- The coefficient relation forced by the local equivariance equation. -/
def CoefficientRelation (A : V →L[ℂ] V) (ξ : ℂ) (v : ℕ → V) : Prop :=
  ∀ n, A (v n) = ξ ^ n • v n
/-- The ordinary Taylor coefficient at the disk origin. -/
noncomputable def taylorCoefficient (H : ℂ → V) (n : ℕ) : V :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n H 0
/-- The one-variable formal power series with a prescribed sequence of vector coefficients. -/
noncomputable def coefficientPowerSeries (v : ℕ → V) :
    FormalMultilinearSeries ℂ ℂ V :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (v n)
@[simp]
theorem coefficientPowerSeries_coeff (v : ℕ → V) (n : ℕ) :
    (coefficientPowerSeries v).coeff n = v n := by
  simp [FormalMultilinearSeries.coeff, coefficientPowerSeries]
/-- A holomorphic function on a neighborhood of the disk origin has its actual Taylor series as a
local formal power series. -/
theorem hasFPowerSeriesAt_taylorCoefficient [CompleteSpace V]
    (H : ℂ → V) (r : ℝ) (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 r)) :
    HasFPowerSeriesAt H (coefficientPowerSeries (taylorCoefficient H)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  simpa [coefficientPowerSeries, taylorCoefficient, smul_smul, mul_comm] using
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
      HasFPowerSeriesOnBall H (coefficientPowerSeries (taylorCoefficient H)) 0 R ∧
      ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
        Summable fun n : ℕ ↦ ‖z ^ n • taylorCoefficient H n‖ := by
  rcases hasFPowerSeriesAt_taylorCoefficient H r hr hH with ⟨R, hR⟩
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (coefficientPowerSeries (taylorCoefficient H)).radius :=
    Metric.eball_subset_eball hR.r_le hz
  simpa [coefficientPowerSeries] using
    (coefficientPowerSeries (taylorCoefficient H)).summable_norm_apply hz'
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
  have hcomp : iteratedDeriv n (A ∘ H) 0 = A (iteratedDeriv n H 0) := by
    simp only [iteratedDeriv]
    rw [A.iteratedFDeriv_comp_left hH.contDiffAt le_top]
    simp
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
  have hright : iteratedDerivWithin n (fun z ↦ A (H z)) (Metric.ball 0 r) 0 =
      A (iteratedDerivWithin n H (Metric.ball 0 r) 0) := by
    simp only [iteratedDerivWithin]
    change (iteratedFDerivWithin ℂ n (A ∘ H) (Metric.ball 0 r) 0) (fun _ ↦ 1) = _
    rw [A.iteratedFDerivWithin_comp_left (hcont 0 hzero) hud hzero le_rfl]
    simp
  rw [hleft, mul_zero, hright,
    iteratedDerivWithin_eq_iteratedDeriv hud hH0 hzero] at heq
  rw [taylorCoefficient, map_smul, smul_comm]
  exact congrArg ((n.factorial : ℂ)⁻¹ • ·) heq.symm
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
        HasFPowerSeriesOnBall H (coefficientPowerSeries (taylorCoefficient H)) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦ ‖z ^ n • taylorCoefficient H n‖ := by
  exact ⟨coefficientRelation_of_equivariantOnBall A ξ H r hr hξnorm hH hEquiv,
    exists_normalRadius_taylorCoefficient H r hr hH⟩
/-- The caller-facing local bridge from an actual analytic weight-`k` germ to its normally
convergent elliptic coefficient normal form, for a real special-linear transformation fixing a
point of the upper half-plane.  Analyticity and automorphy are assumed only as germs at the fixed
point.  The disk radius, the conjugate fixed point, both nonvanishing denominators, the
unit-factor identity and the unit norm of the multiplier are all derived. -/
theorem exists_localCoefficientNormalForm_of_analyticAt_automorphic [CompleteSpace V] {k : ℤ}
    (γ : SL(2, ℝ)) (τ₀ : ℍ) (ρ : V →L[ℂ] V) (F : ℂ → V)
    (hfix : complexMobius (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) (τ₀ : ℂ) = (τ₀ : ℂ))
    (hAnalytic : AnalyticAt ℂ F τ₀)
    (hF : ∀ᶠ z in 𝓝 (τ₀ : ℂ), F (complexMobius (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) z) =
      ((γ 1 0 : ℂ) * z + γ 1 1) ^ k • ρ (F z)) :
    ∃ r : ℝ, 0 < r ∧
      DifferentiableOn ℂ (localEllipticGauge (τ₀ : ℂ) k F) (Metric.ball 0 r) ∧
      Set.EqOn
        (fun t ↦ localEllipticGauge (τ₀ : ℂ) k F
          ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2 * t))
        (fun t ↦ ((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ (localEllipticGauge (τ₀ : ℂ) k F t))
        (Metric.ball 0 r) ∧
      CoefficientRelation (((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ)
        ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2)
        (taylorCoefficient (localEllipticGauge (τ₀ : ℂ) k F)) ∧
      ∃ R : ENNReal,
        HasFPowerSeriesOnBall (localEllipticGauge (τ₀ : ℂ) k F)
          (coefficientPowerSeries (taylorCoefficient (localEllipticGauge (τ₀ : ℂ) k F))) 0 R ∧
        ∀ {z : ℂ}, z ∈ Metric.eball 0 R →
          Summable fun n : ℕ ↦
            ‖z ^ n • taylorCoefficient (localEllipticGauge (τ₀ : ℂ) k F) n‖ := by
  obtain ⟨-, hfixStar, hτden, hStarDen, hunit⟩ := sl2_fixedPoint_data γ τ₀ hfix
  have hdet : (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.property
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hτ₀ : (τ₀ : ℂ) ≠ star (τ₀ : ℂ) := fun h ↦
    UpperHalfPlane.im_ne_zero τ₀ (Complex.conj_eq_iff_im.mp h.symm)
  have hconj : (γ 1 0 : ℂ) * star (τ₀ : ℂ) + γ 1 1 =
      starRingEnd ℂ ((γ 1 0 : ℂ) * τ₀ + γ 1 1) := by
    simp
  have hnorm : ‖(γ 1 0 : ℂ) * τ₀ + γ 1 1‖ = 1 := by
    rw [hconj, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq] at hunit
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hunit
  have hξnorm : ‖(((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2‖ = 1 := by
    rw [norm_pow, norm_inv, hnorm, inv_one, one_pow]
  let H := localEllipticGauge (τ₀ : ℂ) k F
  have hHa : AnalyticAt ℂ H 0 := localEllipticGauge_analyticAt hτ₀ hAnalytic
  have hHeq : ∀ᶠ t in 𝓝 0,
      H ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2 * t) = ((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ (H t) :=
    localEllipticGauge_eventually_equivariant ρ F hdet hfix hfixStar hτden hStarDen
      hτ₀ hunit hF
  have hlocal : ∀ᶠ t in 𝓝 (0 : ℂ),
      AnalyticAt ℂ H t ∧
        H ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2 * t) = ((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ (H t) :=
    hHa.eventually_analyticAt.and hHeq
  rcases Metric.eventually_nhds_iff.mp hlocal with ⟨r, hr, hball⟩
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).1.differentiableAt.differentiableWithinAt
  have hEqOn : Set.EqOn
      (fun t ↦ H ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2 * t))
      (fun t ↦ ((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ (H t)) (Metric.ball 0 r) := by
    intro t ht
    exact (hball (by simpa [Metric.mem_ball] using ht)).2
  refine ⟨r, hr, hHd, hEqOn, ?_⟩
  exact localCoefficientNormalForm (((γ 1 0 : ℂ) * τ₀ + γ 1 1) ^ k • ρ)
    ((((γ 1 0 : ℂ) * τ₀ + γ 1 1)⁻¹) ^ 2) H r hr hξnorm hHd hEqOn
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
  rw [map_smul, continuousLinearMap_pow_apply_of_apply_eq_smul (hv n)]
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
  let p := coefficientPowerSeries v
  have hs' : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
    simpa [p, coefficientPowerSeries, ContinuousMultilinearMap.norm_mkPiRing] using hs
  have hle : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hs'
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hle
  have heq : (fun z : ℂ ↦ ∑' n : ℕ, z ^ n • v n) = p.sum := by
    funext z
    rw [FormalMultilinearSeries.sum]
    apply tsum_congr
    intro n
    simp [p, coefficientPowerSeries]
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
  coefficientPowerSeries (residueCoefficients v m a)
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
    simp [residueQuotientPowerSeries, coefficientPowerSeries]
  rw [heq]
  exact analyticAt_tsum_of_summable_norm _ r hr hs
/-- The quotient analytic power series are unique: any coefficient-level residue decomposition
has precisely the canonical residue coefficients. -/
theorem residueQuotientPowerSeries_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) :
    coefficientPowerSeries (w a) = residueQuotientPowerSeries v m a := by
  funext q
  change ContinuousMultilinearMap.mkPiRing ℂ (Fin q) (w a q) =
    ContinuousMultilinearMap.mkPiRing ℂ (Fin q) (residueCoefficients v m a q)
  apply ContinuousMultilinearMap.mkPiRing_eq_iff.mpr
  exact residueCoefficients_unique v ha w hrep
/-- The corresponding quotient germs are therefore unique as analytic sums. -/
theorem residueQuotientGerm_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) (z : ℂ) :
    (coefficientPowerSeries (w a)).sum z = residueQuotientGerm v m a z := by
  rw [residueQuotientGerm, residueQuotientPowerSeries_unique v ha w hrep]
/-- The analytic germ carried by one residue class. -/
noncomputable def residueGerm (v : ℕ → V) (m : ℕ) (a : ZMod m) (z : ℂ) : V :=
  ∑' q : ℕ, (z ^ m) ^ q • v (a.val + m * q)
theorem residueGerm_eq_quotient (v : ℕ → V) (m : ℕ) (a : ZMod m) (z : ℂ) :
    residueGerm v m a z = residueQuotientGerm v m a.val (z ^ m) := by
  rw [residueGerm, residueQuotientGerm, FormalMultilinearSeries.sum]
  apply tsum_congr
  intro q
  simp [residueQuotientPowerSeries, coefficientPowerSeries, residueCoefficients]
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
    simpa [p, residueQuotientPowerSeries, coefficientPowerSeries,
      ContinuousMultilinearMap.norm_mkPiRing, mul_comm] using hs'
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
  simp only [residueQuotientPowerSeries, coefficientPowerSeries,
    ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const]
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
  rcases Metric.eventually_nhds_iff.mp hComposed with ⟨δ, hδ, hball⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ ^ m, pow_pos hδ m, ?_⟩
  intro w hw
  obtain ⟨z, hz : z ^ m = w⟩ : ∃ z : ℂ, z ^ m = w := by
    by_cases hw0 : w = 0
    · exact ⟨0, by simp [hw0, hm.ne']⟩
    · refine ⟨Complex.exp (Complex.log w / (m : ℂ)), ?_⟩
      rw [← Complex.exp_mul_natCast, div_mul_cancel₀]
      · exact Complex.exp_log hw0
      · exact Nat.cast_ne_zero.mpr hm.ne'
  have hzpow : ‖z‖ ^ m < δ ^ m := by
    simpa [Metric.mem_ball, dist_zero_right, ← hz, norm_pow] using hw
  have hzlt : ‖z‖ < δ := lt_of_pow_lt_pow_left₀ m hδ.le hzpow
  rw [← hz]
  exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hzlt)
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
    rw [continuousLinearMap_pow_apply_of_apply_eq_smul
      (show L b (w b) = ξ ^ b.val • w b by simp [L]) j]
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
    (hH : HasFPowerSeriesOnBall H (coefficientPowerSeries v) 0 R) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < R ∧
      (∀ a : ZMod m, AnalyticAt ℂ (residueQuotientGerm v m a.val) 0) ∧
      ∀ {z : ℂ}, ‖z‖ < r →
        H z = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hH.r_pos with ⟨r, hr, hrR⟩
  have hrNN : 0 < r := ENNReal.coe_pos.mp hr
  have hm : 0 < m := NeZero.pos m
  have hv : Summable fun n : ℕ ↦ (r : ℝ) ^ n * ‖v n‖ := by
    have hs := (coefficientPowerSeries v).summable_norm_mul_pow (hrR.trans_le hH.r_le)
    simpa [coefficientPowerSeries, ContinuousMultilinearMap.norm_mkPiRing, mul_comm] using hs
  refine ⟨r, hrNN, hrR, fun a ↦
    residueQuotientGerm_analyticAt_of_normalMajorant v r (by exact_mod_cast hrNN) hm a.val hv, ?_⟩
  intro z hz
  have hzR : z ∈ Metric.eball (0 : ℂ) R := by
    apply mem_eball_zero_iff.mpr
    have hzNN : ‖z‖₊ < r := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hzNN).trans hrR
  have hsum : HasSum (fun n : ℕ ↦ z ^ n • v n) (H z) := by
    simpa [coefficientPowerSeries] using hH.hasSum hzR
  calc
    H z = ∑' n : ℕ, z ^ n • v n := hsum.tsum_eq.symm
    _ = ∑ a : ZMod m, z ^ a.val • residueGerm v m a z :=
      tsum_eq_sum_residueGerms v z m hsum.summable
    _ = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [residueGerm_eq_quotient]
end TauCeti.EllipticCoefficientNormalForm
