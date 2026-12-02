/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.Algebra.Group.Hom.TwistedNorm
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Pro-`p` Iwahori double-coset descent under twisted norms

Valuation-theoretic descent lemmas for pro-`p` Iwahori subgroups `I₁ ⊆ GL_m(K)` and their double
cosets `I₁ · diag(t) · I₁` along a valuation-preserving endomorphism `σ : K →+* K` and
`ι : K' →+* K`:

* `TauCeti.twistedNorm_diagGL_val`: diagonal entries of `N_σ(diag(u))`.
* `TauCeti.map_mem_map_iwahoriOne_iff_of_isEquiv`: valuation-equivalent ring homs preserve `I₁`.
* `TauCeti.exists_generalLinearGroup_map_eq_of_mem_range`: lifting `GL_m` along `ι : K' →+* K`.
* `TauCeti.mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm`: descent into `I₁' diag(s) I₁'`.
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

/-- The twisted norm of `diagGL u` has diagonal entries `∏ l ∈ range p, (σ ^ l) (u i)`. -/
theorem twistedNorm_diagGL_val {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (σ : R →+* R) (p : ℕ) (u : m → Rˣ) :
    ((MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL u) : GL m R) : Matrix m m R) =
      diagonal fun i ↦ ∏ l ∈ range p, (σ ^ l) (u i : R) := by
  induction p with
  | zero => simp
  | succ q ih =>
    rw [MonoidHom.twistedNorm_succ, Units.val_mul]
    have hmap : ((GeneralLinearGroup.map σ
        (MonoidHom.twistedNorm (GeneralLinearGroup.map σ) q (diagGL u)) : GL m R) :
          Matrix m m R) = diagonal fun i ↦ σ (∏ l ∈ range q, (σ ^ l) (u i : R)) := by
      ext i j; rw [GeneralLinearGroup.map_apply, ih]; by_cases h : i = j <;> simp [h]
    rw [hmap, diagGL_coe, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [prod_range_succ', map_prod, pow_zero, RingHom.coe_one, id_eq, mul_comm]
    congr 1; exact prod_congr rfl fun l _ ↦ by rw [pow_succ', RingHom.coe_mul]; rfl

/-- A ring homomorphism `ι : K' →+* K` along which `Valued.v` restricts to an equivalent valuation
preserves and reflects membership in the pro-`p` Iwahori subgroup `I₁`. -/
theorem map_mem_map_iwahoriOne_iff_of_isEquiv {K K' Γ₀ Γ₀' m : Type*} [Field K] [Field K']
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {ι : K' →+* K} (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {g : GL m K'} :
    GeneralLinearGroup.map ι g ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)) ↔
      g ∈ (iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')) := by
  simp only [mem_map_iwahoriOne_iff_valued, GeneralLinearGroup.map_apply]
  refine and_congr (forall₂_congr fun i j ↦ h_val.le_one_iff_le_one)
    (and_congr (forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ h_val.lt_one_iff_lt_one)
      (forall_congr' fun i ↦ ?_))
  rw [← map_one ι, ← map_sub]; exact h_val.lt_one_iff_lt_one

/-- An invertible matrix over `K` whose entries lie in the range of a ring homomorphism
`ι : K' →+* K` from a field lifts to `GL m K'`. -/
theorem exists_generalLinearGroup_map_eq_of_mem_range {K K' m : Type*} [Field K'] [CommRing K]
    [Fintype m] [DecidableEq m] (ι : K' →+* K) {g : GL m K}
    (hg : ∀ i j : m, (g : Matrix m m K) i j ∈ ι.range) :
    ∃ g' : GL m K', GeneralLinearGroup.map ι g' = g := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  choose M hM using hg
  have hM_map : (Matrix.of M).map ι = (g : Matrix m m K) := Matrix.ext hM
  exact ⟨GeneralLinearGroup.mk'' (Matrix.of M) (isUnit_iff_ne_zero.mpr fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
      (by rw [← hM_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])),
    Units.ext hM_map⟩

/-- Descent into the pro-`p` Iwahori double coset `I₁' · diag(s) · I₁'` from a twisted conjugacy
and conjugated twisted norm identity. -/
theorem mem_doubleCoset_iwahoriOne_of_conj_map_eq_twistedNorm
    {K K' Γ₀ Γ₀' m : Type*} [Field K] [Field K']
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [LinearOrderedCommGroupWithZero Γ₀'] [Valued K' Γ₀'] [Fintype m] [LinearOrder m]
    {σ : K →+* K} {p : ℕ} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {ι : K' →+* K} (h_range : ∀ x : K, σ x = x → x ∈ ι.range)
    (h_val : (Valued.v.comap ι).IsEquiv Valued.v) {t : m → Kˣ} {s : m → K'ˣ}
    (hs_norm : GeneralLinearGroup.map ι (diagGL s) =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL t))
    {k a : GL m K} (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    {d₀ d : m → Kˣ} (hd : diagGL d ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * a * GeneralLinearGroup.map σ k = diagGL (t * d))
    (ha : k * diagGL (t * d₀) * k⁻¹ = a) {x : GL m K'}
    (hx : k⁻¹ * GeneralLinearGroup.map ι x * k =
      MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL (t * d))) :
    x ∈ doubleCoset (diagGL s)
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K')))
      ((iwahoriOne m (Valued.v (R := K')).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K'))) := by
  have hk_map : GeneralLinearGroup.map σ k = k * ((diagGL (t * d₀))⁻¹ * diagGL (t * d)) := by
    rw [← h_twist, ← ha]; group
  obtain ⟨-, -, hk_diag_one⟩ := mem_map_iwahoriOne_iff_valued.mp hk
  let e (i : m) : Kˣ := Units.mk0 (k i i) fun h0 ↦ by have := hk_diag_one i; simp [h0] at this
  have he_mem : diagGL e ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := (diagGL_mem_map_iwahoriOne_iff _).mpr fun i ↦
    (Valuation.isEquiv_valuation_valuationSubring Valued.v).lt_one_iff_lt_one.mp
      (by simpa [e] using hk_diag_one i)
  have hσii (i : m) : σ (k i i) = k i i * (((t * d₀) i : K)⁻¹ * (t * d) i) := by
    simpa [← map_inv, mul_assoc] using congrArg (fun g : GL m K ↦ (g : Matrix m m K) i i) hk_map
  have h_fixed : GeneralLinearGroup.map σ (k * diagGL e⁻¹) = k * diagGL e⁻¹ := by
    rw [map_mul, hk_map, mul_assoc]; congr 1
    have hdiag : GeneralLinearGroup.map σ (diagGL e) =
        diagGL fun i ↦ Units.map σ.toMonoidHom (e i) :=
      Units.ext <| Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij]
    rw [map_inv, map_inv, hdiag, ← map_inv, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
    congr 1; ext i
    have hσinv : (((Units.map σ.toMonoidHom (e i))⁻¹ : Kˣ) : K) = (σ (k i i))⁻¹ := by
      simp [e, Units.val_inv_eq_inv_val]
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_mul,
      Units.val_inv_eq_inv_val, Pi.inv_apply, hσinv, hσii i, mul_inv,
      mul_comm ((k : Matrix m m K) i i)⁻¹, ← mul_assoc, mul_inv_cancel₀
        (mul_ne_zero (inv_ne_zero ((t * d₀) i).ne_zero) ((t * d) i).ne_zero), one_mul]; rfl
  obtain ⟨g, hg⟩ := exists_generalLinearGroup_map_eq_of_mem_range ι fun i j ↦
    h_range _ (congrArg (fun u : GL m K ↦ (u : Matrix m m K) i j) h_fixed)
  have h_diag_eq : diagGL e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL (t * d)) =
      GeneralLinearGroup.map ι (diagGL s) *
        (diagGL e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL d)) := by
    apply Units.ext
    simp only [hs_norm, Units.val_mul, twistedNorm_diagGL_val, diagGL_coe, diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.mul_apply, Units.val_mul, map_mul, prod_mul_distrib, mul_left_comm]
  have hr : GeneralLinearGroup.map ι ((g * diagGL s)⁻¹ * x) =
      diagGL e * MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p (diagGL d) * k⁻¹ := by
    have h1 : GeneralLinearGroup.map ι ((g * diagGL s)⁻¹ * x) = (GeneralLinearGroup.map ι
        (diagGL s))⁻¹ * (diagGL e * (k⁻¹ * GeneralLinearGroup.map ι x * k)) * k⁻¹ := by
      simp only [map_mul, map_inv, hg]; group
    rw [h1, hx, h_diag_eq, inv_mul_cancel_left]
  have hσ_mem (u : GL m K) :=
    (map_mem_map_iwahoriOne_iff_of_isEquiv (m := m) (.of_eq (Valuation.ext hv)) (g := u)).mpr
  exact mem_doubleCoset.mpr ⟨g, (map_mem_map_iwahoriOne_iff_of_isEquiv h_val).mp
    (by rw [hg, map_inv]; exact mul_mem hk (inv_mem he_mem)), _,
    (map_mem_map_iwahoriOne_iff_of_isEquiv h_val).mp (by
      rw [hr]; exact mul_mem (mul_mem he_mem (MonoidHom.twistedNorm_mem _ hσ_mem hd p))
        (inv_mem hk)), (mul_inv_cancel_left _ x).symm⟩

/-- If `k, diag(d₀), diag(d) ∈ I₁` with `k⁻¹ * δ * σ(k) = diag(t * d)` and
`a = k * diag(t * d₀) * k⁻¹`, then `a⁻¹ * δ ∈ I₁`. -/
theorem inv_mul_mem_map_iwahoriOne_of_twisted_conj
    {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
    [Fintype m] [LinearOrder m] {σ : K →+* K} (hv : ∀ x : K, Valued.v (σ x) = Valued.v x)
    {t d₀ d : m → Kˣ} {k a δ : GL m K}
    (hk : k ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd₀ : diagGL d₀ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (hd : diagGL d ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))
    (h_twist : k⁻¹ * δ * GeneralLinearGroup.map σ k = diagGL (t * d))
    (ha : k * diagGL (t * d₀) * k⁻¹ = a) :
    a⁻¹ * δ ∈ (iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)) := by
  have hq : a⁻¹ * δ = k * ((diagGL d₀)⁻¹ * diagGL d) * (GeneralLinearGroup.map σ k)⁻¹ := by
    rw [← ha, ← inv_mul_cancel_left (diagGL t) (diagGL d), ← map_mul, ← h_twist, map_mul]; group
  exact hq ▸ mul_mem (mul_mem hk (mul_mem (inv_mem hd₀) hd))
    (inv_mem ((map_mem_map_iwahoriOne_iff_of_isEquiv (.of_eq (Valuation.ext hv))).mpr hk))

end TauCeti
