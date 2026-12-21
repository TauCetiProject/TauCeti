/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.BaseChange
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.RingTheory.Valuation.Basic

/-!
# Pro-`p` Iwahori double-coset descent under twisted norms

Valuation-theoretic descent lemmas for pro-`p` Iwahori subgroups `I₁ ⊆ GL_m(K)` and
`I₁' ⊆ GL_m(K')` and their double cosets along a valuation-preserving endomorphism `σ : K →+* K`
and a valuation-compatible homomorphism `ι : K' →+* K`:

* `TauCeti.mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm`: descent of a conjugated twisted
  norm into `I₁' · diag(s) · I₁'`.
* `TauCeti.inv_mul_mem_map_iwahoriOne_of_twisted_conj`: coset membership `a⁻¹ * δ ∈ I₁`.

Adapted from `New.mem_iwahoriDoubleCoset_of_conj_map_eq_twistedNorm` and
`New.inv_mul_mem_proIwahori_of_twisted_conj` in `Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary finite linearly ordered index types and valued fields.
-/

public section

namespace TauCeti

open Matrix Finset DoubleCoset

/-- Let `I₁ ⊆ GL_m(K)` and `I₁' ⊆ GL_m(K')` denote the pro-`p` Iwahori subgroups. Suppose
`σ : K →+* K` preserves the valuation, `ι : K' →+* K` is valuation-compatible and every `σ`-fixed
element of `K` lies in `ι.range`, and `ι(diag(s)) = N_σ(diag(t))`. If `k, diag(d) ∈ I₁`,
`k⁻¹ * a * σ(k) = diag(t * d)`, `a = k * diag(t * d₀) * k⁻¹`, and `x : GL m K'` satisfies
`k⁻¹ * ι(x) * k = N_σ(diag(t * d))`, then `x ∈ I₁' · diag(s) · I₁'`. -/
theorem mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm
    {K K' Γ₀ Γ₀' m : Type*} [Field K] [Field K']
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {σ : K →+* K} {p : ℕ} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {ι : K' →+* K} (h_range : ∀ x : K, σ x = x → x ∈ ι.range)
    (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {t : m → Kˣ} {s : m → K'ˣ}
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t))
    {k a : GL m K} (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    {d₀ d : m → Kˣ} (hd : GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v
        (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * a * GeneralLinearGroup.map σ k = GeneralLinearGroup.diagonal (t * d))
    (ha : k * GeneralLinearGroup.diagonal (t * d₀) * k⁻¹ = a) {x : GL m K'}
    (hx : k⁻¹ * GeneralLinearGroup.map ι x * k =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal (t * d))) :
    x ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')))
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K'))) := by
  have hk_map : GeneralLinearGroup.map σ k = k * ((GeneralLinearGroup.diagonal (t * d₀))⁻¹ *
      GeneralLinearGroup.diagonal (t * d)) := by
    rw [← h_twist, ← ha]; group
  obtain ⟨-, -, hk_diag_one⟩ := mem_map_iwahoriOne_iff_valued.mp hk
  let e (i : m) : Kˣ := Units.mk0 (k i i) fun h0 ↦ by have := hk_diag_one i; simp [h0] at this
  have he_mem : GeneralLinearGroup.diagonal e ∈ (iwahoriOne m (Valued.v
      (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := (diagGL_mem_map_iwahoriOne_iff _).mpr fun i ↦
    (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one.mp
      (by simpa [e] using hk_diag_one i)
  have hσii (i : m) : σ (k i i) = k i i * (((t * d₀) i : K)⁻¹ * (t * d) i) := by
    simpa [← map_inv, mul_assoc] using congrArg (fun g : GL m K ↦ (g : Matrix m m K) i i) hk_map
  have h_fixed : GeneralLinearGroup.map σ (k * GeneralLinearGroup.diagonal e⁻¹) = k *
      GeneralLinearGroup.diagonal e⁻¹ := by
    rw [map_mul, hk_map, mul_assoc]; congr 1
    simp only [map_diagGL, ← map_inv, ← map_mul]
    congr 1; ext i
    simp [e, hσii i]
    field_simp
  obtain ⟨g, hg⟩ := GeneralLinearGroup.mem_range_map_iff.mpr fun i j ↦
    h_range _ (congrArg (fun u : GL m K ↦ (u : Matrix m m K) i j) h_fixed)
  have h_diag_eq : GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm
      (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal (t * d)) =
      GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) *
        (GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
            (GeneralLinearGroup.diagonal d)) := by
    apply Units.ext
    simp [-map_mul, hs_norm, diagonal_mul_diagonal, prod_mul_distrib, mul_left_comm]
  have hr : GeneralLinearGroup.map ι ((g * GeneralLinearGroup.diagonal s)⁻¹ * x) =
      GeneralLinearGroup.diagonal e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p
          (GeneralLinearGroup.diagonal d) * k⁻¹ := by
    have h1 : GeneralLinearGroup.map ι ((g * GeneralLinearGroup.diagonal s)⁻¹ * x) =
        (GeneralLinearGroup.map ι
        (GeneralLinearGroup.diagonal s))⁻¹ * (GeneralLinearGroup.diagonal e * (k⁻¹ *
            GeneralLinearGroup.map ι x * k)) * k⁻¹ := by
      simp only [map_mul, map_inv, hg]; group
    rw [h1, hx, h_diag_eq, inv_mul_cancel_left]
  have h_val_sub :=
    ((Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).symm.comap ι).trans
      (h_val.trans (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K'))))
  exact mem_doubleCoset.mpr ⟨g, h_val_sub.map_mem_map_iwahoriOne_iff.mp
    (by rw [hg, map_inv]; exact mul_mem hk (inv_mem he_mem)), _,
    h_val_sub.map_mem_map_iwahoriOne_iff.mp (by
      rw [hr]
      exact mul_mem (mul_mem he_mem (MonoidHom.twistedNorm_mem _
        (fun _ ↦ map_mem_map_iwahoriOne_of_forall_valuation_eq hv) hd p)) (inv_mem hk)),
    (mul_inv_cancel_left _ x).symm⟩

/-- For `σ : K →+* K` preserving the valuation, if `k, diag(d₀), diag(d) ∈ I₁` with
`k⁻¹ * δ * σ(k) = diag(t * d)` and `a = k * diag(t * d₀) * k⁻¹`, then `a⁻¹ * δ ∈ I₁`. -/
theorem inv_mul_mem_map_iwahoriOne_of_twisted_conj
    {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [Fintype m] [LinearOrder m] {σ : K →+* K} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {t d₀ d : m → Kˣ} {k a δ : GL m K}
    (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd₀ : GeneralLinearGroup.diagonal d₀ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd : GeneralLinearGroup.diagonal d ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * δ * GeneralLinearGroup.map σ k = GeneralLinearGroup.diagonal (t * d))
    (ha : k * GeneralLinearGroup.diagonal (t * d₀) * k⁻¹ = a) :
    a⁻¹ * δ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := by
  have hq : a⁻¹ * δ = k * ((GeneralLinearGroup.diagonal d₀)⁻¹ * GeneralLinearGroup.diagonal d) *
      (GeneralLinearGroup.map σ k)⁻¹ := by
    rw [← ha, ← inv_mul_cancel_left (GeneralLinearGroup.diagonal t) (GeneralLinearGroup.diagonal
        d), ← map_mul, ← h_twist, map_mul]; group
  exact hq ▸ mul_mem (mul_mem hk (mul_mem (inv_mem hd₀) hd))
    (inv_mem (map_mem_map_iwahoriOne_of_forall_valuation_eq hv hk))

/-- If `ι(diag(s)) = N_σ(diag(t))` where `σ` preserves `Valued.v`, `p > 0`, `ι` is
valuation-compatible, and `t` has strictly increasing valuations, then so does `s`. -/
theorem strictMono_valuation_of_map_diagGL_eq_twistedNorm {K K' Γ₀ Γ₀' m : Type*} [Field K]
    [Field K'] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {σ : K →+* K} {p : ℕ} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x) (hp : 0 < p)
    {ι : K' →+* K} (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {t : m → Kˣ} {s : m → K'ˣ}
    (ht_mono : StrictMono fun i : m ↦ Valued.v (t i : K))
    (hs_norm : GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (GeneralLinearGroup.diagonal t)) :
    StrictMono fun i : m ↦ Valued.v (s i : K') := fun i j hij ↦ h_val.lt_iff_lt.mp <| by
  have hv_s (a : m) : Valued.v (ι (s a : K')) = Valued.v (t a : K) ^ p := by
    have heq := congrArg (fun g : GL m K ↦ (g : Matrix m m K) a a) hs_norm
    simp only [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.coe_diagonal_apply,
        Matrix.diagonal_map (map_zero ι),
      GeneralLinearGroup.twistedNorm_diagGL_val, diagonal_apply_eq] at heq
    rw [heq, Valued.v.map_prod_range_pow_apply hv]
  simpa only [Valuation.comap_apply, hv_s] using pow_lt_pow_left₀ (ht_mono hij) zero_le hp.ne'

end TauCeti
