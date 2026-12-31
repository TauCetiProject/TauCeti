/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Herbrand.Means
public import TauCeti.NumberTheory.LocalField.Herbrand.SwanSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RingTheory.LocalRing.Herbrand.TransitionFunction

/-!
# The Herbrand function of a separable extension of local fields from its Swan slopes

Let `L/K` be a finite separable extension of nonarchimedean local fields inside a finite Galois
extension `M/K`, with `G = Gal(M/K)` and `H = Gal(M/L)`. The extension `L/K`, Galois or not, has an
inverse Herbrand function `ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}`, with inverse
`φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}`. Neither depends on `M`.

This file computes both functions from the Swan slopes `s_1 ≤ ⋯ ≤ s_w` of `L/K`. By Serre's integral
formula `f ψ_{L/K}(u) = ∫_0^u [G : G^t H] dt`, and the orbit count `[G : G^t H]` is `f ε p ^ k` for
`t` in `(s_k, s_{k+1}]`, where `f`, `ε` are the residue degree and tame ramification index of `L/K`
and `s_0 = 0`. Hence `ψ_{L/K}` is the piecewise affine function through the points
`(0, 0), (s_1, r_1), …, (s_w, r_w)`, of slope `ε p ^ k` on `[s_k, s_{k+1}]` and `ε p ^ w` beyond
`s_w`, where `r_k` is the `k`-th ram `TauCeti.slopeRam` of the Swan slopes. Its inverse `φ_{L/K}` is
the piecewise affine function through the points `(r_k, s_k)`, which the LMFDB plots as the Herbrand
function of a family of `p`-adic fields.

On `[-1, 0]` both functions are the identity
(`TauCeti.LocalFieldsRamification.herbrand_of_coe_le_zero`,
`TauCeti.LocalFieldsRamification.inverseHerbrand_of_coe_le_zero`).

## Main results

* `TauCeti.coe_herbrand_inverseHerbrand_eq_integral`: Serre's integral formula
  `ψ_{L/K}(u) = (1 / f) ∫_0^u [G : G^t H] dt`.
* `TauCeti.coe_herbrand_inverseHerbrand_sub_of_forall_eq`: `ψ_{L/K}` is affine of slope `c / f`
  where the orbit count is the constant `c`.
* `TauCeti.coe_herbrand_inverseHerbrand_of_swanSlope_le_of_le`:
  `ψ_{L/K}(u) = r_k + ε p ^ k (u - s_k)` for `s_k ≤ u ≤ s_{k+1}`.
* `TauCeti.coe_herbrand_inverseHerbrand_swanSlope`: `ψ_{L/K}(s_k) = r_k`.
* `TauCeti.coe_herbrand_inverseHerbrand_of_slopeRam_le_of_le`:
  `φ_{L/K}(v) = s_k + (v - r_k) / (ε p ^ k)` for `r_k ≤ v ≤ r_{k+1}`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
* The LMFDB Collaboration, *The L-functions and modular forms database*, local-field knowl
  `lf.herbrand_invariant`.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing MeasureTheory TauCeti.LocalFieldsRamification

namespace TauCeti

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [Module.Finite K M] [Module.Finite L M] [IsGalois K M] [IsGalois L M]

/-- **Serre's integral formula for local fields.** For `u ≥ -1`, the inverse Herbrand function
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` of a separable extension `L/K` is
`ψ_{L/K}(u) = ∫_0^u [G : G^t H] / f(L/K) dt`, the integrand being the normalized
orbit count: the orbit count `[G : G^t H]` of `L/K` divided by the residue degree `f(L/K)`. -/
theorem coe_herbrand_inverseHerbrand_eq_integral (u : RamificationIndexDomain) :
    (herbrand L M (inverseHerbrand K M u) : ℝ) =
      ∫ t in (0 : ℝ)..u, (embeddingOrbitCount K L M ⟨max t (-1), le_max_right t (-1)⟩ : ℝ) /
        inertiaDegree K L := by
  rw [coe_herbrand_eq_herbrandFun, coe_inverseHerbrand_eq_inverseHerbrandFun,
    TauCeti.IsLocalRing.herbrandFun_eq_of_smul_eq
      (φ := (algEquivEquivEmbeddingSubgroup K L M : (M ≃ₐ[L] M) →* embeddingSubgroup K L M))
      (algEquivEquivEmbeddingSubgroup K L M).bijective
      (fun σ x ↦ Subtype.ext (by simp [Subgroup.smul_def])),
    TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun_eq_integral]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have ht' : -1 ≤ t := (le_inf (by norm_num) u.property).trans ht.1.le
  rw [← lowerRamificationGroup_def, index_lowerRamificationGroup_zero_sup_embeddingSubgroup,
    embeddingOrbitCount_def, upperRamificationGroup_eq_isLocalRing_upperRamificationGroup,
    Subtype.coe_mk, max_eq_left ht']

/-- Over an interval `(a, b]` on which the orbit count `[G : G^t H]` of `L/K` is the constant `c`,
the inverse Herbrand function `ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` increases by `c / f(L/K) * (b - a)`. -/
theorem coe_herbrand_inverseHerbrand_sub_of_forall_eq {a b : RamificationIndexDomain}
    (hab : a ≤ b) {c : ℕ}
    (hc : ∀ t : RamificationIndexDomain, a < t → t ≤ b → embeddingOrbitCount K L M t = c) :
    (herbrand L M (inverseHerbrand K M b) : ℝ) - herbrand L M (inverseHerbrand K M a) =
      c / inertiaDegree K L * ((b : ℝ) - a) := by
  have hint (x y : ℝ) := (intervalIntegrable_embeddingOrbitCount K L M x y).div_const
    (inertiaDegree K L : ℝ)
  rw [coe_herbrand_inverseHerbrand_eq_integral, coe_herbrand_inverseHerbrand_eq_integral,
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _), mul_comm, ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [Set.uIoc_of_le (Subtype.coe_le_coe.2 hab)] at ht
  have ht' : -1 ≤ t := a.property.trans ht.1.le
  have hmax : (⟨max t (-1), le_max_right t (-1)⟩ : RamificationIndexDomain) = ⟨t, ht'⟩ :=
    Subtype.ext (max_eq_left ht')
  rw [hmax, hc ⟨t, ht'⟩ (Subtype.coe_lt_coe.1 ht.1) (Subtype.coe_le_coe.1 ht.2)]

/-- From `s_k` to a point `u ≤ s_{k+1}`, the function `ψ_{L/K}` increases by `ε p ^ k (u - s_k)`:
the orbit count is `f ε p ^ k` there. -/
private theorem coe_herbrand_inverseHerbrand_sub_swanSlope {k : ℕ}
    (hk : k ≤ wildRamificationExponent K L) {a u : RamificationIndexDomain}
    (ha : (a : ℝ) = swanSlope K L M k) (hau : a ≤ u)
    (hu : k < wildRamificationExponent K L → (u : ℝ) ≤ swanSlope K L M (k + 1)) :
    (herbrand L M (inverseHerbrand K M u) : ℝ) - herbrand L M (inverseHerbrand K M a) =
      tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k * (u - swanSlope K L M k) := by
  rw [coe_herbrand_inverseHerbrand_sub_of_forall_eq K L M hau fun t ht₁ ht₂ ↦
    embeddingOrbitCount_of_swanSlope_lt_of_le K L M hk (ha ▸ Subtype.coe_lt_coe.2 ht₁)
      fun h ↦ (Subtype.coe_le_coe.2 ht₂).trans (hu h), ha]
  have hf : (inertiaDegree K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 inertiaDegree_pos.ne'
  push_cast
  field_simp

/-- **The rams are the values of `ψ_{L/K}` at the Swan slopes.** For `k ≤ w(L/K)`, the inverse
Herbrand function `ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` takes the value `r_k` at `s_k`, where `s_k` is the
`k`-th Swan slope of `L/K` and `r_k` the `k`-th ram of the sequence of Swan slopes. -/
theorem coe_herbrand_inverseHerbrand_swanSlope {k : ℕ}
    (hk : k ≤ wildRamificationExponent K L) {u : RamificationIndexDomain}
    (hu : (u : ℝ) = swanSlope K L M k) :
    (herbrand L M (inverseHerbrand K M u) : ℝ) =
      slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) k := by
  induction k generalizing u with
  | zero =>
    have hu₀ : (u : ℝ) = 0 := by simpa using hu
    rw [inverseHerbrand_of_coe_le_zero K M hu₀.le, herbrand_of_coe_le_zero L M hu₀.le, hu₀,
      slopeRam_zero, Rat.cast_zero]
  | succ k ih =>
    have hS : (0 : ℝ) ≤ swanSlope K L M k := Rat.cast_nonneg.2 (swanSlope_nonneg K L M k)
    let a : RamificationIndexDomain := ⟨swanSlope K L M k, Set.mem_Ici.2 (by linarith)⟩
    have hau : a ≤ u := Subtype.coe_le_coe.1 <| hu ▸ Rat.cast_le.2 (monotoneOn_swanSlope K L M
      (Set.mem_Iic.2 (Nat.le_of_succ_le hk)) (Set.mem_Iic.2 hk) k.le_succ)
    have hstep := coe_herbrand_inverseHerbrand_sub_swanSlope K L M (Nat.le_of_succ_le hk)
      (a := a) rfl hau fun _ ↦ hu.le
    rw [ih (Nat.le_of_succ_le hk) (u := a) rfl, hu] at hstep
    rw [slopeRam_succ]
    push_cast
    linarith

/-- **The inverse Herbrand function of `L/K` is piecewise affine through its Swan slopes and
rams.** For `k ≤ w(L/K)` and `u` in `[s_k, s_{k+1}]`, or in `[s_w, ∞)` for `k = w`, the function
`ψ_{L/K} = φ_{M/L} ∘ ψ_{M/K}` takes the value `r_k + ε p ^ k (u - s_k)` at `u`, where `s_k` is the
`k`-th Swan slope of `L/K` and `r_k` the `k`-th ram of the sequence of Swan slopes. -/
theorem coe_herbrand_inverseHerbrand_of_swanSlope_le_of_le {k : ℕ}
    (hk : k ≤ wildRamificationExponent K L) {u : RamificationIndexDomain}
    (hu₁ : (swanSlope K L M k : ℝ) ≤ u)
    (hu₂ : k < wildRamificationExponent K L → (u : ℝ) ≤ swanSlope K L M (k + 1)) :
    (herbrand L M (inverseHerbrand K M u) : ℝ) =
      slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) k +
        tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k * (u - swanSlope K L M k) := by
  have hS : (0 : ℝ) ≤ swanSlope K L M k := Rat.cast_nonneg.2 (swanSlope_nonneg K L M k)
  let a : RamificationIndexDomain := ⟨swanSlope K L M k, Set.mem_Ici.2 (by linarith)⟩
  rw [← coe_herbrand_inverseHerbrand_sub_swanSlope K L M hk (a := a) rfl
    (Subtype.coe_le_coe.1 hu₁) hu₂, coe_herbrand_inverseHerbrand_swanSlope K L M hk (u := a) rfl,
    add_sub_cancel]

/-- **The Herbrand function of `L/K` is piecewise affine through its rams and Swan slopes.** For
`k ≤ w(L/K)` and `v` in `[r_k, r_{k+1}]`, or in `[r_w, ∞)` for `k = w`, the function
`φ_{L/K} = φ_{M/K} ∘ ψ_{M/L}` takes the value `s_k + (v - r_k) / (ε p ^ k)` at `v`, where `s_k` is
the `k`-th Swan slope of `L/K` and `r_k` the `k`-th ram of the sequence of Swan slopes. -/
theorem coe_herbrand_inverseHerbrand_of_slopeRam_le_of_le {k : ℕ}
    (hk : k ≤ wildRamificationExponent K L) {v : RamificationIndexDomain}
    (hv₁ : (slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) k : ℝ) ≤ v)
    (hv₂ : k < wildRamificationExponent K L → (v : ℝ) ≤
      slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) (k + 1)) :
    (herbrand K M (inverseHerbrand L M v) : ℝ) =
      swanSlope K L M k +
        (v - slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M) k) /
          (tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k) := by
  set r := slopeRam (ringChar 𝓀[K]) (tameRamificationIndex K L) (swanSlope K L M)
  have hc : (0 : ℝ) < tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k :=
    mul_pos (Nat.cast_pos.2 (tameRamificationIndex_pos K L))
      (pow_pos (Nat.cast_pos.2 (CharP.prime_ringChar 𝓀[K]).pos) k)
  have hS : (0 : ℝ) ≤ swanSlope K L M k := Rat.cast_nonneg.2 (swanSlope_nonneg K L M k)
  have hnonneg : (0 : ℝ) ≤ (v - r k) / (tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k) :=
    div_nonneg (sub_nonneg.2 hv₁) hc.le
  -- The claimed value `u` satisfies `ψ_{L/K}(u) = v`.
  let u : RamificationIndexDomain := ⟨swanSlope K L M k +
    (v - r k) / (tameRamificationIndex K L * (ringChar 𝓀[K] : ℝ) ^ k),
      Set.mem_Ici.2 (by linarith)⟩
  have hu : (herbrand L M (inverseHerbrand K M u) : ℝ) = v := by
    rw [coe_herbrand_inverseHerbrand_of_swanSlope_le_of_le K L M hk (u := u)
      (le_add_of_nonneg_right hnonneg) fun hkw ↦ ?_]
    · simp only [u, add_sub_cancel_left, mul_div_cancel₀ _ hc.ne', r, add_sub_cancel]
    · have h := hv₂ hkw
      simp only [r, slopeRam_succ] at h
      push_cast at h
      rw [← le_sub_iff_add_le', div_le_iff₀' hc]
      linarith
  have hv : inverseHerbrand L M v = inverseHerbrand K M u := by
    rw [← Subtype.ext hu, inverseHerbrand_herbrand]
  rw [hv, herbrand_inverseHerbrand]

end TauCeti
