/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.IntegralScalars

/-!
# The normalized length of two lattices at a place

Let `place : K →+* F` be a ring homomorphism into an ultrametric seminormed ring with `‖1‖ = 1`,
and `𝔬 = place.integralScalarSubring` the subring of the `x ∈ K` with `‖place x‖ ≤ 1`. For two
free full `𝔬`-lattices `N`, `M` in a `K`-module `V`, every `𝔬`-linear equivalence `e : N ≃ M`
extends to a `K`-linear automorphism `ê` of `V`, and `‖place (det ê)‖` does not depend on `e`.
This is `Submodule.latticeDetNorm place N M`; in bases of `N` and `M` it is the norm at `place`
of the determinant of the matrix expressing the basis of `M` in the basis of `N`. For a natural
number `ℓ` (a prime in applications), the *normalized length* is
`len(N/M) = -log_ℓ ‖place (det ê)‖` (`Submodule.normalizedLength`).

When `𝔬` is a valuation ring that is not discrete (for instance for a place of `ℂ` above `ℓ`),
the quotient `N / M` of lattices `M ≤ N` usually has infinite length as an `𝔬`-module, so the
module-length index `Submodule.lengthIndex`, which is meant for Noetherian rings of dimension at
most one, does not measure it; the normalized length does.

Everything rests on one comparison: if a `K`-linear endomorphism `Λ` of `V` maps `N` into `M`,
then `det Λ = det ê · r` with `r ∈ 𝔬` (`LinearEquiv.exists_det_eq_det_extendOfIsFullLattice_mul`
in `TauCeti.Algebra.Module.Lattice`), so `‖place (det Λ)‖ ≤ ‖place (det ê)‖`, and `Λ = ê`
attains the bound.

## Main definitions

* `Submodule.latticeDetNorm`: the norm at `place` of the determinant of the change of lattices.
* `Submodule.normalizedLength`: the normalized length `len(N/M) = -log_ℓ` of that norm.

## Main statements

* `Submodule.latticeDetNorm_eq`: the norm may be computed with any equivalence `N ≃ M`, and
  `Submodule.latticeDetNorm_eq_norm_det_toMatrix` with any bases of `N` and `M`.
* `Submodule.latticeDetNorm_mul_latticeDetNorm`, `Submodule.normalizedLength_add_normalizedLength`:
  for a multiplicative norm,
  multiplicativity of the norm and additivity of the length along three lattices, with no
  inclusion among them.
* `Submodule.latticeDetNorm_eq_one_iff_of_le`: determinant norm one detects equality of nested
  lattices.
* `Submodule.normalizedLength_eq_normalizedLength_iff_of_le`: for `ℓ > 1`, the lengths of nested
  lattices measured against the same lattice agree exactly when the nested lattices coincide.
* `Submodule.latticeDetNorm_anti_left`, `Submodule.normalizedLength_mono_left`: for `N ≤ P`,
  `latticeDetNorm place P M ≤ latticeDetNorm place N M` and `len(N/M) ≤ len(P/M)`; with
  `Submodule.normalizedLength_nonneg`, `len(N/M) ≥ 0` for `M ≤ N`.
* `Submodule.exists_le_norm_det_iff_le_latticeDetNorm`: some `Λ` mapping `N` into `M` has
  `c ≤ ‖place (det Λ)‖` if and only if `c ≤ latticeDetNorm place N M`;
  `Submodule.exists_exp_neg_le_norm_det_iff`: for `1 < ℓ` and real `t`, some `Λ` mapping `N`
  into `M` has `exp(-t) ≤ ‖place (det Λ)‖` if and only if `len(N/M) · log ℓ ≤ t`.

## References

The determinant condition `exp(-t) ≤ ‖place (det Λ)‖` on an endomorphism `Λ` clearing
denominators is the one of the denominator bound `TauCeti.ThetaLift.DenominatorLe` of a
projection, from the folder `grh` of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Module

namespace Submodule

variable {K F V : Type*} [CommRing K] [SeminormedRing F] [NormOneClass F] [IsUltrametricDist F]
  [AddCommGroup V] [Module K V] {place : K →+* F}
  {N M P : Submodule place.integralScalarSubring V} [N.IsFullLattice K] [M.IsFullLattice K]
  [P.IsFullLattice K] [Module.Free place.integralScalarSubring N]
  [Module.Free place.integralScalarSubring M] [Module.Free place.integralScalarSubring P]

omit [Module.Free place.integralScalarSubring M] in
/-- If `Λ` maps `N` into `M`, then `‖place (det Λ)‖ ≤ ‖place (det ê)‖` for the extension `ê` of
any equivalence `N ≃ M`. -/
private theorem norm_det_le_norm_det_extendOfIsFullLattice
    (e : N ≃ₗ[place.integralScalarSubring] M) {Λ : V →ₗ[K] V} (hΛ : ∀ x ∈ N, Λ x ∈ M) :
    ‖place (LinearMap.det Λ)‖ ≤
      ‖place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V))‖ := by
  obtain ⟨r, hr⟩ := e.exists_det_eq_det_extendOfIsFullLattice_mul hΛ
  rw [hr, map_mul]
  refine (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact RingHom.mem_integralScalarSubring.mp r.property

variable (place N M) in
/-- The **determinant norm** of two free full lattices `N`, `M` over the integral scalars
`𝔬 = place.integralScalarSubring`: the norm `‖place (det ê)‖` of the determinant of the
extension `ê` of an `𝔬`-linear equivalence `N ≃ M` to a `K`-linear automorphism of `V`. It does
not depend on the equivalence (`Submodule.latticeDetNorm_eq`), and is the norm of the determinant
of the matrix expressing a basis of `M` in a basis of `N`
(`Submodule.latticeDetNorm_eq_norm_det_toMatrix`). -/
noncomputable def latticeDetNorm : ℝ :=
  ‖place (LinearMap.det ((nonempty_linearEquiv_of_isFullLattice K N M).some.extendOfIsFullLattice
    (K := K) : V →ₗ[K] V))‖

/-- The determinant norm may be computed with any equivalence `e : N ≃ M`. -/
theorem latticeDetNorm_eq (e : N ≃ₗ[place.integralScalarSubring] M) :
    latticeDetNorm place N M =
      ‖place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V))‖ := by
  set e' := (nonempty_linearEquiv_of_isFullLattice K N M).some
  exact le_antisymm
    (norm_det_le_norm_det_extendOfIsFullLattice e fun _ ↦ e'.extendOfIsFullLattice_apply_mem)
    (norm_det_le_norm_det_extendOfIsFullLattice e' fun _ ↦ e.extendOfIsFullLattice_apply_mem)

/-- In bases `bN` of `N` and `bM` of `M`, the determinant norm is the norm at `place` of the
determinant of the matrix expressing `bM` in `bN`. -/
theorem latticeDetNorm_eq_norm_det_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bN : Basis ι place.integralScalarSubring N) (bM : Basis ι place.integralScalarSubring M) :
    latticeDetNorm place N M =
      ‖place ((bN.extendOfIsFullLattice K).toMatrix (bM.extendOfIsFullLattice K)).det‖ := by
  set e := bN.equiv bM (Equiv.refl ι)
  have h : ⇑(bM.extendOfIsFullLattice K) =
      (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V) ∘ bN.extendOfIsFullLattice K := by
    ext i
    simp [e, Basis.extendOfIsFullLattice_apply]
  rw [latticeDetNorm_eq e, ← Basis.det_apply, h, Basis.det_comp, Basis.det_self, mul_one]

/-- The determinant norm of a lattice with itself is `1`. -/
@[simp]
theorem latticeDetNorm_self : latticeDetNorm place N N = 1 := by
  simp [latticeDetNorm_eq (LinearEquiv.refl _ N)]

/-- In the zero module the determinant norm is `1`. -/
@[simp]
theorem latticeDetNorm_eq_one_of_subsingleton [Subsingleton V] :
    latticeDetNorm place N M = 1 := by
  simp [latticeDetNorm_eq (nonempty_linearEquiv_of_isFullLattice K N M).some,
    LinearMap.det_eq_one_of_subsingleton]

/-- **Clearing bound.** A `K`-linear endomorphism `Λ` of `V` mapping `N` into `M` has
`‖place (det Λ)‖ ≤ latticeDetNorm place N M`. -/
theorem norm_det_le_latticeDetNorm {Λ : V →ₗ[K] V} (hΛ : ∀ x ∈ N, Λ x ∈ M) :
    ‖place (LinearMap.det Λ)‖ ≤ latticeDetNorm place N M := by
  rw [latticeDetNorm_eq (nonempty_linearEquiv_of_isFullLattice K N M).some]
  exact norm_det_le_norm_det_extendOfIsFullLattice _ hΛ

/-- **Clearing denominators, attained.** Some `K`-linear endomorphism `Λ` of `V` maps `N` into `M`
with `c ≤ ‖place (det Λ)‖` if and only if `c ≤ latticeDetNorm place N M`. -/
theorem exists_le_norm_det_iff_le_latticeDetNorm {c : ℝ} :
    (∃ Λ : V →ₗ[K] V, (∀ x ∈ N, Λ x ∈ M) ∧ c ≤ ‖place (LinearMap.det Λ)‖) ↔
      c ≤ latticeDetNorm place N M := by
  refine ⟨fun ⟨Λ, hΛ, hc⟩ ↦ hc.trans (norm_det_le_latticeDetNorm hΛ), fun hc ↦ ?_⟩
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  exact ⟨e.extendOfIsFullLattice (K := K), fun _ ↦ e.extendOfIsFullLattice_apply_mem,
    (latticeDetNorm_eq e).ge.trans' hc⟩

/-- Enlarging the first lattice decreases the determinant norm: for `N ≤ P`,
`latticeDetNorm place P M ≤ latticeDetNorm place N M`. -/
theorem latticeDetNorm_anti_left (h : N ≤ P) :
    latticeDetNorm place P M ≤ latticeDetNorm place N M := by
  set e := (nonempty_linearEquiv_of_isFullLattice K P M).some
  rw [latticeDetNorm_eq e]
  exact norm_det_le_latticeDetNorm fun _ hx ↦ e.extendOfIsFullLattice_apply_mem (h hx)

/-- Enlarging the second lattice increases the determinant norm: for `M ≤ P`,
`latticeDetNorm place N M ≤ latticeDetNorm place N P`. -/
theorem latticeDetNorm_mono_right (h : M ≤ P) :
    latticeDetNorm place N M ≤ latticeDetNorm place N P := by
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  rw [latticeDetNorm_eq e]
  exact norm_det_le_latticeDetNorm fun _ hx ↦ h (e.extendOfIsFullLattice_apply_mem hx)

/-- For `M ≤ N`, the determinant norm of `N` and `M` is at most `1`. -/
theorem latticeDetNorm_le_one (h : M ≤ N) : latticeDetNorm place N M ≤ 1 :=
  (latticeDetNorm_anti_left h).trans_eq latticeDetNorm_self

/-- The determinant norm is positive. -/
theorem latticeDetNorm_pos : 0 < latticeDetNorm place N M := by
  set e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  rw [latticeDetNorm_eq e]
  -- The determinant `d` of `ê` has an inverse `d'`, and `1 ≤ ‖place d‖ * ‖place d'‖`.
  have h := norm_mul_le (place (LinearMap.det (e.extendOfIsFullLattice (K := K) : V →ₗ[K] V)))
    (place (LinearMap.det ((e.extendOfIsFullLattice (K := K)).symm : V →ₗ[K] V)))
  rw [← map_mul, LinearEquiv.det_mul_det_symm, map_one, norm_one] at h
  refine (norm_nonneg _).lt_of_ne fun h0 ↦ ?_
  rw [← h0, zero_mul] at h
  exact one_pos.not_ge h

variable (place N M) in
/-- The **normalized length** `len(N/M) = -log_ℓ (latticeDetNorm place N M)` of two free full
lattices over the integral scalars of `place`, for a base `ℓ` (a prime in applications). For
`M ≤ N` it is nonnegative (`Submodule.normalizedLength_nonneg`). -/
noncomputable def normalizedLength (ℓ : ℕ) : ℝ :=
  -Real.logb ℓ (latticeDetNorm place N M)

/-- The defining formula of `Submodule.normalizedLength`. -/
theorem normalizedLength_def (ℓ : ℕ) :
    normalizedLength place N M ℓ = -Real.logb ℓ (latticeDetNorm place N M) := by
  rw [normalizedLength]

/-- The normalized length of a lattice in itself is `0`. -/
@[simp]
theorem normalizedLength_self (ℓ : ℕ) : normalizedLength place N N ℓ = 0 := by
  simp [normalizedLength_def]

/-- A smaller determinant norm gives a larger normalized length: if
`latticeDetNorm place N' M' ≤ latticeDetNorm place N M`, then `len(N/M) ≤ len(N'/M')`, for every
`ℓ : ℕ`. -/
theorem normalizedLength_le_of_latticeDetNorm_le {N' M' : Submodule place.integralScalarSubring V}
    [N'.IsFullLattice K] [M'.IsFullLattice K] [Module.Free place.integralScalarSubring N']
    [Module.Free place.integralScalarSubring M'] (ℓ : ℕ)
    (h : latticeDetNorm place N' M' ≤ latticeDetNorm place N M) :
    normalizedLength place N M ℓ ≤ normalizedLength place N' M' ℓ := by
  simpa only [normalizedLength_def, neg_le_neg_iff, Real.logb] using
    div_le_div_of_nonneg_right (Real.log_le_log latticeDetNorm_pos h) (Real.log_natCast_nonneg ℓ)

/-- **Monotonicity.** For full lattices `N ≤ P` and any `M`, `len(N/M) ≤ len(P/M)`; for
`M ≤ N ≤ P` this compares the lengths of `N / M ⊆ P / M`. -/
theorem normalizedLength_mono_left (ℓ : ℕ) (h : N ≤ P) :
    normalizedLength place N M ℓ ≤ normalizedLength place P M ℓ :=
  normalizedLength_le_of_latticeDetNorm_le ℓ (latticeDetNorm_anti_left h)

/-- **Antitonicity.** For full lattices `M ≤ P` and any `N`, `len(N/P) ≤ len(N/M)`. -/
theorem normalizedLength_anti_right (ℓ : ℕ) (h : M ≤ P) :
    normalizedLength place N P ℓ ≤ normalizedLength place N M ℓ :=
  normalizedLength_le_of_latticeDetNorm_le ℓ (latticeDetNorm_mono_right h)

/-- For `M ≤ N`, the normalized length `len(N/M)` is nonnegative. -/
theorem normalizedLength_nonneg (ℓ : ℕ) (h : M ≤ N) : 0 ≤ normalizedLength place N M ℓ :=
  (normalizedLength_self (N := M) ℓ).symm.trans_le (normalizedLength_mono_left ℓ h)

/-- For `1 < ℓ`, `len(N/M) · log ℓ = -log (latticeDetNorm place N M)`. -/
theorem normalizedLength_mul_log {ℓ : ℕ} (hℓ : 1 < ℓ) :
    normalizedLength place N M ℓ * Real.log ℓ = -Real.log (latticeDetNorm place N M) := by
  have hlog : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast hℓ)).ne'
  rw [normalizedLength_def, ← Real.log_div_log, neg_mul, div_mul_cancel₀ _ hlog]

/-- **Clearing denominators, in lengths.** For `1 < ℓ` and a real `t`, some `K`-linear
endomorphism `Λ` of `V` maps `N` into `M` with `exp(-t) ≤ ‖place (det Λ)‖` if and only if
`len(N/M) · log ℓ ≤ t`. -/
theorem exists_exp_neg_le_norm_det_iff {ℓ : ℕ} (hℓ : 1 < ℓ) {t : ℝ} :
    (∃ Λ : V →ₗ[K] V, (∀ x ∈ N, Λ x ∈ M) ∧ Real.exp (-t) ≤ ‖place (LinearMap.det Λ)‖) ↔
      normalizedLength place N M ℓ * Real.log ℓ ≤ t := by
  rw [exists_le_norm_det_iff_le_latticeDetNorm (place := place) (N := N) (M := M),
    ← Real.le_log_iff_exp_le latticeDetNorm_pos, normalizedLength_mul_log hℓ]
  exact _root_.neg_le

variable [NormMulClass F]

/-- For nested free full lattices, the determinant norm is one exactly when they coincide. -/
theorem latticeDetNorm_eq_one_iff_of_le (hMN : M ≤ N) :
    latticeDetNorm place N M = 1 ↔ M = N := by
  refine ⟨fun h ↦ le_antisymm hMN ?_, ?_⟩
  swap
  · rintro rfl
    exact latticeDetNorm_self
  let e := (nonempty_linearEquiv_of_isFullLattice K N M).some
  let a := (inclusion hMN).comp e.toLinearMap
  let d : place.integralScalarSubring := LinearMap.det a
  let u := LinearEquiv.det (e.extendOfIsFullLattice (K := K))
  have hu : (u : K) = (d : K) := calc
    (u : K) = LinearMap.det (e.extendOfIsFullLattice (K := K)).toLinearMap :=
      LinearEquiv.coe_det _
    _ = algebraMap place.integralScalarSubring K d :=
      LinearMap.det_eq_algebraMap_det_of_isFullLattice _ a fun x ↦ by
        dsimp only [a]
        rw [LinearEquiv.coe_toLinearMap, e.extendOfIsFullLattice_apply, LinearMap.comp_apply,
          coe_inclusion, LinearEquiv.coe_toLinearMap]
    _ = (d : K) := rfl
  have hn : ‖place (u : K)‖ = 1 := by
    simpa only [latticeDetNorm_eq e, u, LinearEquiv.coe_det] using h
  have hunit : IsUnit d :=
    (place.isUnit_integralScalarSubring_iff_isUnit_and_norm_eq_one).mpr
      ⟨hu ▸ u.isUnit, hu ▸ hn⟩
  have := IsLattice.finite K N
  have ha : Function.Surjective (inclusion hMN ∘ e) :=
    ((Module.End.isUnit_iff a).mp ((LinearMap.isUnit_iff_isUnit_det a).mpr hunit)).surjective
  rw [← comap_subtype_eq_top, ← range_inclusion M N hMN, LinearMap.range_eq_top]
  exact ha.of_comp

/-- **Multiplicativity.** For a multiplicative norm and free full lattices `N`, `M`, `P`, with no
inclusion among them,
`latticeDetNorm place N M * latticeDetNorm place M P = latticeDetNorm place N P`. -/
theorem latticeDetNorm_mul_latticeDetNorm :
    latticeDetNorm place N M * latticeDetNorm place M P = latticeDetNorm place N P := by
  set e₁ := (nonempty_linearEquiv_of_isFullLattice K N M).some
  set e₂ := (nonempty_linearEquiv_of_isFullLattice K M P).some
  rw [latticeDetNorm_eq e₁, latticeDetNorm_eq e₂, latticeDetNorm_eq (e₁.trans e₂),
    LinearEquiv.extendOfIsFullLattice_trans]
  simp only [LinearEquiv.coe_trans, LinearMap.det_comp, map_mul, norm_mul, mul_comm]

/-- **Additivity.** For a multiplicative norm and free full lattices `N`, `M`, `P`, with no
inclusion among them, `len(N/M) + len(M/P) = len(N/P)`. -/
theorem normalizedLength_add_normalizedLength (ℓ : ℕ) :
    normalizedLength place N M ℓ + normalizedLength place M P ℓ = normalizedLength place N P ℓ := by
  simp only [normalizedLength_def]
  rw [← latticeDetNorm_mul_latticeDetNorm (N := N) (M := M) (P := P),
    Real.logb_mul latticeDetNorm_pos.ne' latticeDetNorm_pos.ne', neg_add]

/-- For `ℓ > 1`, the lengths of two nested free full lattices measured against the same reference
lattice agree exactly when the nested lattices coincide. -/
theorem normalizedLength_eq_normalizedLength_iff_of_le {ℓ : ℕ} (hℓ : 1 < ℓ) (hNP : N ≤ P) :
    normalizedLength place N M ℓ = normalizedLength place P M ℓ ↔ N = P := by
  rw [← normalizedLength_add_normalizedLength (N := P) (M := N) (P := M) (place := place) ℓ,
    right_eq_add]
  constructor
  · intro h
    rw [normalizedLength_def, neg_eq_zero] at h
    exact (latticeDetNorm_eq_one_iff_of_le hNP).mp
      (Real.eq_one_of_pos_of_logb_eq_zero (by exact_mod_cast hℓ) latticeDetNorm_pos h)
  · rintro rfl
    exact normalizedLength_self ℓ

end Submodule
