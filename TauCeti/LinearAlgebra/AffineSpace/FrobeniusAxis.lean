/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.BaseChange
public import TauCeti.LinearAlgebra.AffineSpace.NewtonPoint
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# The axis of a twisted affine transformation

Let a monoid `G` act on an abelian group `N` by affine automorphisms `ρ`, and let `σ` be an
endomorphism of `G`. Suppose that `σ` is realized on `V = ℚ ⊗ N` by an affine map `F` of finite
order: `F ∘ g = σ(g) ∘ F` for all `g : G`. For the Iwahori–Weyl group of a reductive group over a
local field, `F` is the action of Frobenius on the apartment. It need not have a fixed point in the
lattice `N`, and need not fix the origin.

Then the twisted norms of `w : G` are the powers of the affine transformation `w F`, up to powers of
`F`. Suppose that `w` has an admissible exponent: for some `n ≠ 0` with `σⁿ w = w`, the `n`-th
twisted norm of `w` is a translation. Then the Newton point `ν` of `w` is the vector by which `w F`
translates its axis: it is the only vector fixed by the linear part of `w F` such that
`w F y = y + ν` for some `y : V`.

## Main definitions

* `MonoidHom.IsAffineFrobenius ρ σ F`: the affine map `F` has finite order and realizes `σ`.

## Main results

* `MonoidHom.IsAffineFrobenius.mem_periodicPts`: if `ρ` is faithful and `N` is torsion-free, all
  elements of `G` are periodic under `σ`.
* `MonoidHom.IsAffineFrobenius.newtonPoint_eq_iff`: the characterization of the Newton point by the
  axis of `w F`, for `w` with an admissible exponent.

## References

* X. He, S. Nie, *On the acceptable elements*, Int. Math. Res. Not. 2018, §1.4.
-/

public section

open Function TensorProduct

namespace MonoidHom

variable {G N : Type*} [Monoid G] [AddCommGroup N]

/-- The affine map `F` of `ℚ ⊗ N` has finite order and **realizes the endomorphism `σ`** of `G`:
`σ(g) F = F g` as affine maps of `ℚ ⊗ N`, for every `g : G`. -/
structure IsAffineFrobenius (ρ : G →* N ≃ᵃ[ℤ] N) (σ : G →* G)
    (F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N) : Prop where
  /-- Some iterate `F^r` with `r ≠ 0` is the identity. -/
  exists_iterate_eq_id : ∃ r : ℕ, r ≠ 0 ∧ F^[r] = _root_.id
  /-- The map `F` intertwines `g` and `σ g`. -/
  map_apply (g : G) (y : ℚ ⊗[ℤ] N) :
    (ρ (σ g)).toAffineMap.baseChange ℚ (F y) = F ((ρ g).toAffineMap.baseChange ℚ y)

namespace IsAffineFrobenius

variable {ρ : G →* N ≃ᵃ[ℤ] N} {σ : G →* G} {F : ℚ ⊗[ℤ] N →ᵃ[ℚ] ℚ ⊗[ℤ] N}

/-- An affine Frobenius has a fixed point. -/
theorem exists_isFixedPt (h : ρ.IsAffineFrobenius σ F) : ∃ y, IsFixedPt F y := by
  obtain ⟨r, hr, hF⟩ := h.exists_iterate_eq_id
  exact AffineMap.exists_isFixedPt_of_isPeriodicPt (congrFun hF 0) (Nat.cast_ne_zero.mpr hr)

/-- The iterates of an affine Frobenius realize the iterates of the endomorphism. -/
theorem iterate_apply (h : ρ.IsAffineFrobenius σ F) (k : ℕ) (g : G) (y : ℚ ⊗[ℤ] N) :
    (ρ (σ^[k] g)).toAffineMap.baseChange ℚ (F^[k] y) =
      F^[k] ((ρ g).toAffineMap.baseChange ℚ y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', h.map_apply, ih]

/-- **Periodicity.** If `G` acts faithfully on a torsion-free group and `σ` is realized by an affine
map of finite order, every element of `G` is periodic under `σ`. -/
theorem mem_periodicPts [IsAddTorsionFree N] (h : ρ.IsAffineFrobenius σ F) (hρ : Injective ρ)
    (g : G) : g ∈ periodicPts σ := by
  obtain ⟨r, hr, hF⟩ := h.exists_iterate_eq_id
  refine mk_mem_periodicPts (Nat.pos_of_ne_zero hr) (hρ (AffineEquiv.ext fun x ↦ ?_))
  have hx : (1 : ℚ) ⊗ₜ[ℤ] (ρ (σ^[r] g) x - ρ g x) = 0 := by
    simpa [hF, tmul_sub, sub_eq_zero] using h.iterate_apply r g (1 ⊗ₜ x)
  rwa [TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder, isOfFinAddOrder_iff_eq_zero, sub_eq_zero] at hx

/-- The iterates of `w F` are the twisted norms of `w` composed with the iterates of `F`. -/
theorem iterate_comp (h : ρ.IsAffineFrobenius σ F) (w : G) (k : ℕ) (y : ℚ ⊗[ℤ] N) :
    (((ρ w).toAffineMap.baseChange ℚ).comp F)^[k] y =
      (ρ (σ.twistedNorm k w)).toAffineMap.baseChange ℚ (F^[k] y) := by
  induction k with
  | zero => simp [AffineEquiv.one_def]
  | succ k ih =>
    rw [iterate_succ_apply', ih, AffineMap.comp_apply, ← h.map_apply, iterate_succ_apply']
    simp [AffineEquiv.mul_def, AffineMap.baseChange_comp]

/-- **The Newton point is the translation along the axis.** Let `σ` be realized by an affine map `F`
of finite order, and let `w` have an admissible exponent. The Newton point of `w` is `ν` exactly
when `ν` is fixed by the linear part of `w F` and `w F y = y + ν` for some `y`. -/
theorem newtonPoint_eq_iff (h : ρ.IsAffineFrobenius σ F) {w : G}
    (hw : ∃ n x, ρ.IsNormTranslation σ w n x) {ν : ℚ ⊗[ℤ] N} :
    ρ.newtonPoint σ w = ν ↔
      (ρ w).linear.toLinearMap.baseChange ℚ (F.linear ν) = ν ∧
        ∃ y, (ρ w).toAffineMap.baseChange ℚ (F y) = y + ν := by
  obtain ⟨n, x, hw⟩ := hw
  obtain ⟨r, hr, hF⟩ := h.exists_iterate_eq_id
  have hK : ((n * r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hw.ne_zero hr)
  -- A power of `w F` is a translation along the Newton point.
  have hw' := hw.mul_right hr
  have hF' : F^[n * r] = _root_.id := by rw [mul_comm, iterate_mul, hF, iterate_id]
  have hν : ((n * r : ℕ) : ℚ) • ρ.newtonPoint σ w = 1 ⊗ₜ (r • x) := by
    rw [hw'.newtonPoint_eq, smul_tmul', smul_eq_mul, mul_inv_cancel₀ hK]
  have hpow (y : ℚ ⊗[ℤ] N) : (((ρ w).toAffineMap.baseChange ℚ).comp F)^[n * r] y =
      y + ((n * r : ℕ) : ℚ) • ρ.newtonPoint σ w := by
    rw [h.iterate_comp, hw'.map_twistedNorm_eq, hF', hν]
    simp [add_comm]
  simpa using AffineMap.eq_iff_linear_eq_and_exists_apply_eq_add hK hpow (w := ν)

end IsAffineFrobenius

end MonoidHom
