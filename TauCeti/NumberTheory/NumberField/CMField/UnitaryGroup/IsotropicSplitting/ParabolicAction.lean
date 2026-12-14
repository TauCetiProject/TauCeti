/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors

/-!
# Parabolic elements on the adelic vectors of an isotropic splitting

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over a framed
hermitian space `V₀` of signs `s₀`, along `p`. The adelic Levi elements `m(a, g₀)` and the adelic
unipotent elements `n(c, b)` of `D` act on the adelic vectors `x⁻¹ l a`, `x⁻¹ k b` and
`x⁻¹ ι x₀ w` of the splitting through the matrix identities of the adelic frames, and the
commutator of a scalar Levi element with a unipotent element is unipotent.

## Main results

* `TauCeti.IsotropicSplitting.adelicLevi_smul_kVec`,
  `TauCeti.IsotropicSplitting.adelicLevi_smul_coreVec`,
  `TauCeti.IsotropicSplitting.adelicLevi_smul_lVec`: `m(a, g₀)` acts by `a` on `k`, by `g₀` on the
  core and by `(a⁻¹)*` on `l`.
* `TauCeti.IsotropicSplitting.adelicUnipotent_smul_kVec`,
  `TauCeti.IsotropicSplitting.adelicUnipotent_smul_coreVec`: `n(c, b)` fixes `k` and moves the
  core vector `x⁻¹ ι x₀ w` to `x⁻¹(ι x₀ w + k (c* ε w))`.
* `TauCeti.IsotropicSplitting.adelicUnipotent_zero_smul_smul_lVec`: for `Z` skew-hermitian,
  `n(0, j Z)` moves `x⁻¹ l a` to `x⁻¹(l a - k (Z a))`.
* `TauCeti.IsotropicSplitting.commutatorElement_adelicLevi_scalar_adelicUnipotent`: for
  `r ∈ E^×`, `⁅m(r, 1), n(c, b)⁆ = n(r* c, r r* b) n(-c, -b)`.

## References

The action of the parabolic elements on the frames is used throughout
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing commutatorElement

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- The adelic Levi element `m(a, g₀)` moves the vector `x⁻¹ k b` of the frame `k` to
`x⁻¹ k (a b)`. -/
theorem adelicLevi_smul_kVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.kVec b =
      D.kVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E)),
        (x.1.2 : Matrix p p 𝔸ᶠ[E])) b) := by
  rw [adelicUnitaryGroup.smul_def, kVec_apply, kVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec, adelicLevi_fst,
      adelicLevi_snd, mulVec_mulVec, levi_mul_k]

/-- The adelic Levi element `m(a, g₀)` moves the core vector `x⁻¹ ι x₀ w` to `x⁻¹ ι x₀ (g₀ w)`. -/
theorem adelicLevi_smul_coreVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.coreVec w = D.coreVec (x.2 • w) := by
  rw [adelicUnitaryGroup.smul_def, adelicUnitaryGroup.smul_def, coreVec_apply, coreVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec, adelicLevi_fst,
      adelicLevi_snd, mulVec_mulVec, levi_mul_ι, MulEquiv.subgroupCongr_apply]

/-- The adelic Levi element `m(a, g₀)` moves the vector `x⁻¹ l a'` of the frame `l` to
`x⁻¹ l ((a⁻¹)* a')`. -/
theorem adelicLevi_smul_lVec
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicLevi x • D.lVec a =
      D.lVec (Prod.adelicMulVec ((x.1.1 : Matrix p p (InfiniteAdeleRing E))⁻¹ᴴ,
        (x.1.2 : Matrix p p 𝔸ᶠ[E])⁻¹ᴴ) a) := by
  rw [adelicUnitaryGroup.smul_def, lVec_apply, lVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec, adelicLevi_fst,
      adelicLevi_snd, mulVec_mulVec, levi_mul_l]

variable {j : Eˣ} (hj : star (j : E) = -j)

/-- The adelic unipotent element `n(c, b)` fixes the vectors `x⁻¹ k v` of the frame `k`. -/
theorem adelicUnipotent_smul_kVec
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (v : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c b • D.kVec v = D.kVec v := by
  rw [adelicUnitaryGroup.smul_def, kVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, unipotent_mul_k]

/-- The adelic unipotent element `n(c, b)` moves the core vector `x⁻¹ ι x₀ w` to
`x⁻¹(ι x₀ w + k (c* ε w))`, where `ε` is `diag(s₀)` at the infinite places and `1_{n₀}` at the
finite places. -/
theorem adelicUnipotent_smul_coreVec
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj c b • D.coreVec w = D.coreVec w + D.kVec (Prod.adelicMulVec
      (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)), c.2ᴴ) w) := by
  rw [adelicUnitaryGroup.smul_def]
  simp only [kVec_apply, coreVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, unipotent_mul_ι,
      Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, Matrix.mul_one]

/-- For a skew-hermitian adelic matrix `Z` (`Z* = -Z` in both components), the adelic unipotent
element `n(0, j Z)` moves the vector `x⁻¹ l a` of the frame `l` to `x⁻¹(l a - k (Z a))`. -/
theorem adelicUnipotent_zero_smul_smul_lVec
    {Z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]} (hZ₁ : Z.1ᴴ = -Z.1)
    (hZ₂ : Z.2ᴴ = -Z.2) (a : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    D.adelicUnipotent hj 0 (algebraMap E (InfiniteAdeleRing E) j • Z.1,
        algebraMap E 𝔸ᶠ[E] j • Z.2) • D.lVec a =
      D.lVec a - D.kVec (Z.adelicMulVec a) := by
  rw [adelicUnitaryGroup.smul_def]
  simp only [kVec_apply, lVec_apply, Prod.adelicMulVec_apply]
  have h₁ := D.infiniteSplitting.unipotent_smul_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (c := 0) (Z := Z.1) (by simp [hZ₁])
  have h₂ := D.finiteSplitting.unipotent_smul_mul_l
    (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (c := 0) (Z := Z.2) (by simp [hZ₂])
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Matrix.mul_zero, sub_zero] at h₁ h₂
  refine Prod.ext ?_ ?_ <;>
    simp only [Subgroup.smul_def, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart, Units.smul_def, Matrix.smul_eq_mulVec,
      adelicUnipotent_fst, adelicUnipotent_snd, mulVec_mulVec, h₁, h₂, Prod.fst_zero,
      Prod.snd_zero, Prod.fst_sub, Prod.snd_sub, Matrix.sub_mulVec]

/-- **The commutator of a scalar Levi element with a unipotent element**: for `r ∈ E^×`, the
commutator of the adelic Levi element `m(r, 1)` with `n(c, b)` is `n(r* c, r r* b) n(-c, -b)`. -/
theorem commutatorElement_adelicLevi_scalar_adelicUnipotent (r : Eˣ)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    ⁅D.adelicLevi ((GeneralLinearGroup.scalar p
        (Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom r),
        GeneralLinearGroup.scalar p (Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom r)), 1),
      D.adelicUnipotent hj c b⁆ =
      D.adelicUnipotent hj (algebraMap E (InfiniteAdeleRing E) (star (r : E)) • c.1,
          algebraMap E 𝔸ᶠ[E] (star (r : E)) • c.2)
        (algebraMap E (InfiniteAdeleRing E) ((r : E) * star (r : E)) • b.1,
          algebraMap E 𝔸ᶠ[E] ((r : E) * star (r : E)) • b.2) * D.adelicUnipotent hj (-c) (-b) := by
  rw [commutatorElement_def, D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi,
    D.adelicUnipotent_inv]
  congr 2 <;> simp only [GeneralLinearGroup.coe_scalar, Units.coe_map,
      RingHom.coe_toMonoidHom, scalar_apply, diagonal_conjTranspose,
      OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mul,
      Prod.ext_iff] <;>
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      ← algebraMap_star_comm, map_mul] <;> ring

end IsotropicSplitting

end TauCeti
