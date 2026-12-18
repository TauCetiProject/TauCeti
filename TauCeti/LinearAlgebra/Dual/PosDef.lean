/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Restricting a positive definite map `V* → V` along an injective map

Let `V` and `W` be vector spaces over a partially ordered field `𝕜`, such as `ℝ`, and let
`K : V* → V` be a linear map which is symmetric, `ν (K ν') = ν' (K ν)`, and positive definite,
`0 < ν (K ν)` for `ν ≠ 0`. Over `ℝ` and in finite dimension it is the inverse of an inner product
on `V`, and `ν ↦ ν (K ν)` is the dual norm square on `V*`; this is how norm squares of moment maps
are written. Let `Φ : W → V` be an injective linear map, such as the inclusion of a subspace or the
differential of the inclusion of a Lie subgroup.

* A covector `ν` with `K ν` in the image of `Φ` is determined by its restriction `ν ∘ Φ`
  (`LinearMap.injOn_comp_setOf_apply_mem_range`): for two such covectors, `d = ν - ν'` has
  `K d = Φ w`, so `d (K d) = (d ∘ Φ) w`, which vanishes when the restrictions agree.
* Restricting the symmetric positive definite form `⟨K⁻¹ ·, ·⟩` of `V` to `W` along `Φ` and
  inverting gives a symmetric positive definite `L : W* → W` with `L (ν ∘ Φ) = w` whenever
  `K ν = Φ w` (`LinearMap.exists_symm_posDef_apply_comp_eq`). So the norm square defined by `L`
  on `W*` agrees with that of `K` on the covectors `ν` with `K ν ∈ Φ(W)`:
  `(ν ∘ Φ) (L (ν ∘ Φ)) = ν (K ν)`.

These are used to pass from the norm square of the moment map of a compact Lie group to that of
its maximal torus.
-/

public section

open Module

namespace LinearMap

section CommRing

variable {𝕜 V W : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- **A covector is determined by its restriction.** Let `K : V* → V` be positive definite and
`Φ : W → V` linear. A covector `ν` with `K ν` in the image of `Φ` is determined by its restriction
`ν ∘ Φ` to `W`. -/
theorem injOn_comp_setOf_apply_mem_range (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν)) :
    Set.InjOn (fun ν : Dual 𝕜 V ↦ ν ∘ₗ Φ) {ν | K ν ∈ LinearMap.range Φ} := by
  rintro ν ⟨w, hw⟩ ν' ⟨w', hw'⟩ hνν'
  by_contra hne
  have hd := hKpos (ν - ν') (sub_ne_zero.2 hne)
  have h0 : ν (Φ (w - w')) = ν' (Φ (w - w')) := LinearMap.congr_fun hνν' (w - w')
  rw [map_sub K, ← hw, ← hw', ← map_sub, LinearMap.sub_apply] at hd
  exact (sub_self (ν' (Φ (w - w')))).not_gt (h0 ▸ hd)

end CommRing

section Field

variable {𝕜 V W : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] (K : Dual 𝕜 V →ₗ[𝕜] V) {Φ : W →ₗ[𝕜] V}

/-- **Restricting a positive definite map `V* → V` along an injective map.** Let `K : V* → V` be
symmetric and positive definite and `Φ : W → V` injective, in finite dimension. Then some
symmetric positive definite `L : W* → W` sends the restriction `ν ∘ Φ` of a covector `ν` with
`K ν = Φ w` to `w`. -/
theorem exists_symm_posDef_apply_comp_eq [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hK : ∀ ν ν' : Dual 𝕜 V, ν (K ν') = ν' (K ν)) (hKpos : ∀ ν : Dual 𝕜 V, ν ≠ 0 → 0 < ν (K ν))
    (hΦ : Function.Injective Φ) :
    ∃ L : Dual 𝕜 W →ₗ[𝕜] W, (∀ l l' : Dual 𝕜 W, l (L l') = l' (L l)) ∧
      (∀ l : Dual 𝕜 W, l ≠ 0 → 0 < l (L l)) ∧
      ∀ (ν : Dual 𝕜 V) (w : W), K ν = Φ w → L (ν ∘ₗ Φ) = w := by
  have hKinj : Function.Injective K := by
    refine (injective_iff_map_eq_zero K).2 fun ν hν ↦ ?_
    by_contra hne
    simpa [hν] using hKpos ν hne
  let eK := K.linearEquivOfInjective hKinj Subspace.dual_finrank_eq
  have heK (ν : Dual 𝕜 V) : eK ν = K ν := K.linearEquivOfInjective_apply hKinj _ ν
  -- `P w = (K⁻¹ (Φ w)) ∘ Φ` is the restriction to `W` of the inner product `⟨K⁻¹ ·, ·⟩`.
  let P : W →ₗ[𝕜] Dual 𝕜 W := Φ.dualMap ∘ₗ eK.symm.toLinearMap ∘ₗ Φ
  have hP (w u : W) : P w u = eK.symm (Φ w) (Φ u) := by simp [P, LinearMap.dualMap_apply]
  have hKΦ (w : W) : K (eK.symm (Φ w)) = Φ w := by rw [← heK, eK.apply_symm_apply]
  have hsymm (w u : W) : eK.symm (Φ w) (Φ u) = eK.symm (Φ u) (Φ w) := by
    simpa only [hKΦ] using hK (eK.symm (Φ w)) (eK.symm (Φ u))
  have hPinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun w hw ↦ ?_
    have h0 : eK.symm (Φ w) = 0 := by
      by_contra hne
      have := hKpos _ hne
      rw [hKΦ, ← hP, hw, LinearMap.zero_apply] at this
      exact lt_irrefl _ this
    exact hΦ (by rw [map_zero, ← hKΦ w, h0, map_zero])
  let eP := P.linearEquivOfInjective hPinj Subspace.dual_finrank_eq.symm
  have heP (l : Dual 𝕜 W) (u : W) : l u = eK.symm (Φ (eP.symm l)) (Φ u) := by
    rw [← hP]
    exact congrArg (· u) (eP.apply_symm_apply l).symm
  refine ⟨eP.symm.toLinearMap, fun l l' ↦ ?_, fun l hl ↦ ?_, fun ν w hν ↦ ?_⟩
  · simp only [LinearEquiv.coe_toLinearMap]
    rw [heP l, heP l', hsymm]
  · simp only [LinearEquiv.coe_toLinearMap]
    have hne : eK.symm (Φ (eP.symm l)) ≠ 0 := by
      intro h0
      refine hl (eP.symm.injective ?_)
      rw [map_zero]
      exact hΦ (by rw [map_zero, ← hKΦ, h0, map_zero])
    simpa only [heP l, hKΦ] using hKpos _ hne
  · -- `ν = K⁻¹ (Φ w)`, so `ν ∘ Φ = P w`.
    have hν' : ν = eK.symm (Φ w) := by rw [← hν, ← heK, eK.symm_apply_apply]
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hν',
      P.linearEquivOfInjective_apply hPinj]
    ext u
    exact (hP w u).symm

end Field

end LinearMap
