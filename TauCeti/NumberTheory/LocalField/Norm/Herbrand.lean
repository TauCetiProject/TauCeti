/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Different.Herbrand
public import TauCeti.NumberTheory.LocalField.Herbrand.Tower
public import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.Data.Nat.RoundUp
import TauCeti.NumberTheory.LocalField.FiniteExtension.GaloisInduction
import TauCeti.NumberTheory.LocalField.Herbrand.PPrimary
import TauCeti.NumberTheory.LocalField.Norm.PrimeDegree

/-!
# The norm on the unit filtration, with the Herbrand shift

Let `L/K` be a finite Galois extension of nonarchimedean local fields, and let
`ψℕ_{L/K} : ℕ → ℕ` be its integral inverse Herbrand function. This file proves that the norm
carries the unit filtration of `L` into that of `K` after the Herbrand shift:

`N_{L/K}(U(L, ψℕ_{L/K}(n))) ⊆ U(K, n)`   and   `N_{L/K}(U(L, ψℕ_{L/K}(n) + 1)) ⊆ U(K, n + 1)`

for every `n : ℕ`. Read without the shift, these give
`N_{L/K}(U(L, i)) ⊆ U(K, ⌊φ_{L/K}(i)⌋)`. The shift cannot be dropped:
`N_{L/K}(U(L, n)) ⊆ U(K, n)` fails in general for ramified extensions
(`TauCeti.not_map_normUnits_unitFiltration_le`). These inclusions are the input to the
comparison of the norm group of an abelian extension with its upper ramification filtration,
through which its conductor is computed.

Wintenberger’s estimate bounds the norm additivity defect `N(α + β) - N(α) - N(β)` by
`𝓂[K] ^ ⌈(p - 1) * u / p⌉₊` when `G^u = Gal(L/K)`, where `p` is the residue characteristic.
This gives the additivity input for norm maps between the truncated integer rings
`𝒪_E / 𝔪^{r(E)}` in the field-of-norms construction. In prime degree it comes from the different:
Hilbert's formula bounds `d(L/K)` below, and the trace terms of the norm expansion are bounded by
the different. In general `G^u` is a `p`-group, so `L/K` is a tower of Galois steps of degree `p`,
each inheriting `G^u = Gal`; along `L/F/K`, write `N_{L/F}(α + β) = N(α) + N(β) + γ` and apply the
estimate for `F/K` to the three terms.

The proof is Serre's. The trace bound in
`TauCeti.NumberTheory.LocalField.Different.Herbrand` comes first: Hilbert's formula
`d(L/K) = ∑_{i ≥ 0} (#G_i - 1)` and the defining identity `#G_1 + ⋯ + #G_m = n · #G_0` of
`m = ψℕ_{L/K}(n)` give `e(L/K) (n + 1) ≤ ψℕ_{L/K}(n) + 1 + d(L/K)`, so the trace carries
`𝓂[L] ^ (ψℕ_{L/K}(n) + 1)` into `𝓂[K] ^ (n + 1)`. For a Galois extension of prime degree, the
expansion `N(1 + x) = 1 + Tr(x) + Tr(y) + N(x)` with `y ∈ 𝓂[L] ^ (2m)` reduces the inclusion to
this bound and to `N(𝓂[L] ^ m) ⊆ 𝓂[K] ^ m`. In general the Galois group is solvable, so it has a
normal subgroup of prime index, whose fixed field `F` is Galois of prime degree over `K`; the norm
is transitive, `N_{L/K} = N_{F/K} ∘ N_{L/F}`, and so is the inverse Herbrand function,
`ψℕ_{L/K} = ψℕ_{L/F} ∘ ψℕ_{F/K}`, so induction on the degree concludes.

## Main results

* `TauCeti.map_normUnits_unitFiltration_psiNat_add_one_le`:
  `N_{L/K}(U(L, ψℕ_{L/K}(n) + 1)) ⊆ U(K, n + 1)`.
* `TauCeti.map_normUnits_unitFiltration_psiNat_le`: `N_{L/K}(U(L, ψℕ_{L/K}(n))) ⊆ U(K, n)`.
* `TauCeti.map_normUnits_unitFiltration_le_floor_herbrand`: the unshifted form,
  `N_{L/K}(U(L, i)) ⊆ U(K, ⌊φ_{L/K}(i)⌋)`.
* `TauCeti.norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top`:
  if `G^u = Gal(L/K)` and `p` is the residue characteristic, then
  `N(α + β) - N(α) - N(β) ∈ 𝓂[K] ^ ⌈(p - 1) * u / p⌉₊` for integral `α` and `β`.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter V, §3 (Lemmas 4 and 5) and §6
  (Proposition 8).
* J.-P. Wintenberger, [*Le corps des normes de certaines extensions infinies de corps locaux;
  applications*](https://www.numdam.org/item/ASENS_1983_4_16_1_59_0/),
  Annales scientifiques de l’École Normale Supérieure 16 (1983), 59–89, Proposition 2.2.1 and
  §2.2.2, Lemmas 2.2.2.1 and 2.2.2.3.
-/

public section

open ValuativeRel IsLocalRing Module TauCeti.LocalFieldsRamification

universe u v

namespace TauCeti

section Norm

variable {K : Type u} {L : Type v} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

variable (K L) in
/-- The Herbrand-shifted inclusion `N_{L/K}(U(L, ψℕ_{L/K}(n) + 1)) ⊆ U(K, n + 1)`, as a
proposition about the extension `L/K`; the induction on the degree runs through it. -/
private def NormShift : Prop :=
  ∀ n : ℕ, (unitFiltration L (psiNat K L n + 1)).map (Algebra.normUnits K) ≤
    unitFiltration K (n + 1)

/-- The Herbrand-shifted inclusion for a Galois extension of prime degree: the expansion
`N(1 + x) = 1 + Tr(x) + Tr(y) + N(x)` with `y ∈ 𝓂[L] ^ (2m)`, each term of which is bounded
separately. -/
private theorem normShift_of_finrank_prime (hℓ : (finrank K L).Prime) : NormShift K L := by
  intro n
  refine Subgroup.map_le_iff_le_comap.2 fun y hy ↦ ?_
  obtain ⟨u, hu, huy⟩ := mem_unitFiltration_iff_exists.1 hy
  set m := psiNat K L n + 1
  obtain ⟨z, hz, hN⟩ := exists_norm_one_add_eq_of_mem_maximalIdeal_pow hℓ hu
  rw [add_sub_cancel] at hN
  have htr : ∀ w ∈ 𝓂[L] ^ m, Algebra.trace 𝒪[K] 𝒪[L] w ∈ 𝓂[K] ^ (n + 1) := fun w hw ↦ by
    rw [← Algebra.intTrace_eq_trace]
    exact intTrace_mem_maximalIdeal_pow_succ_of_mem_psiNat hw
  have hnorm : Algebra.norm 𝒪[K] ((u : 𝒪[L]) - 1) ∈ 𝓂[K] ^ (n + 1) := by
    have hf := inertiaDegree_pos (K := K) (L := L)
    have hn : n + 1 ≤ m := Nat.succ_le_succ (self_le_psiNat K L n)
    have h := norm_mem_maximalIdeal_pow_of_mem K hu
    exact Ideal.pow_le_pow_right (by nlinarith) h
  have hz' : z ∈ 𝓂[L] ^ m := Ideal.pow_le_pow_right (by omega) hz
  refine mem_unitFiltration_iff_exists.2 ⟨Algebra.normUnits 𝒪[K] u, ?_, ?_⟩
  · convert add_mem (add_mem (htr _ hu) (htr _ hz')) hnorm using 1
    rw [Algebra.coe_normUnits, hN]
    ring
  · rw [Algebra.coe_normUnits, Algebra.coe_normUnits, coe_norm_integerRing, huy]

/-- The Herbrand-shifted inclusion passes up a tower `L/F/K` in which `F/K` is Galois: the norm is
transitive, `N_{L/K} = N_{F/K} ∘ N_{L/F}`, and so is the integral inverse Herbrand function,
`ψℕ_{L/K} = ψℕ_{L/F} ∘ ψℕ_{F/K}`. -/
private theorem NormShift.trans {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F] [Module.Finite K F]
    [IsGalois K F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L] [IsGalois F L]
    [IsScalarTower K F L] (hKF : NormShift K F)
    (hFL : NormShift F L) : NormShift K L := by
  intro n
  refine Subgroup.map_le_iff_le_comap.2 fun y hy ↦ ?_
  rw [congrFun (psiNat_tower K F L) n, Function.comp_apply] at hy
  have h := hKF n (Subgroup.mem_map_of_mem _ (hFL _ (Subgroup.mem_map_of_mem _ hy)))
  have hnorm : Algebra.normUnits K (Algebra.normUnits F y) = Algebra.normUnits K y :=
    Units.ext (by simp [Algebra.norm_norm])
  rwa [hnorm] at h

/-- The induction step: if the Herbrand-shifted inclusion holds for `L` over every local field
over which `L` has smaller degree than over `K`, it holds for `L/K`. A trivial Galois group makes
`L/K` unramified, where `ψℕ_{L/K}` is the identity; otherwise the Galois group, being solvable, has
a normal subgroup of prime index, and its fixed field `F` gives a tower `L/F/K` with `F/K` Galois
of prime degree. -/
private theorem normShift_of_forall_finrank_lt
    (ih : ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L < finrank K L → NormShift F L) :
    NormShift K L := by
  rcases subsingleton_or_nontrivial (L ≃ₐ[K] L) with hG | hG
  · -- A trivial Galois group: `ψℕ_{L/K}` is the identity and `e(L/K) = 1`.
    intro n
    have hψ : psiNat K L n = n := (psiNat_eq_self_iff K L).2 (Subsingleton.elim _ _)
    have he : ramificationIndex K L = 1 := by
      rw [← natCard_lowerRamificationGroup_zero K L,
        Subgroup.eq_bot_of_subsingleton (lowerRamificationGroup K L 0), Subgroup.card_bot]
    simpa [hψ, he] using map_normUnits_unitFiltration_le K L (n + 1)
  · obtain ⟨F, hGalois, hp, hlt⟩ := exists_prime_degree_intermediateField K L
    let _ := finiteIntermediateFieldValuativeRel K L F
    let _ := finiteIntermediateFieldTopology K L F
    have := finiteIntermediateField_isNonarchimedeanLocalField K L F
    have := finiteIntermediateField_valuativeExtension K L F
    have := hGalois
    have := IsGalois.tower_top_of_isGalois K F L
    exact NormShift.trans (normShift_of_finrank_prime hp) (ih F hlt)

/-- The Herbrand-shifted inclusion for every finite Galois extension `L/F` with `F` in the
universe of `L` and `[L : F] ≤ d`, by induction on `d`. -/
private theorem normShift_of_finrank_le (d : ℕ) :
    ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L ≤ d → NormShift F L :=
  finiteGaloisLocalField_induction_finrank_le L
    (fun F _ _ _ _ _ _ _ _ ↦ NormShift F L)
    (fun F _ _ _ _ _ _ _ _ ↦ normShift_of_forall_finrank_lt (K := F)) d

variable (K L) in
/-- **The norm on the unit filtration, with the Herbrand shift.** For a finite Galois extension
`L/K` of nonarchimedean local fields, `N_{L/K}(U(L, ψℕ_{L/K}(n) + 1)) ⊆ U(K, n + 1)`. -/
theorem map_normUnits_unitFiltration_psiNat_add_one_le (n : ℕ) :
    (unitFiltration L (psiNat K L n + 1)).map (Algebra.normUnits K) ≤
      unitFiltration K (n + 1) :=
  normShift_of_forall_finrank_lt (fun F _ _ _ _ _ _ _ _ _ ↦ normShift_of_finrank_le _ F le_rfl) n

variable (K L) in
/-- **The norm on the unit filtration, with the Herbrand shift.** For a finite Galois extension
`L/K` of nonarchimedean local fields, `N_{L/K}(U(L, ψℕ_{L/K}(n))) ⊆ U(K, n)`. Without the shift
the inclusion `N_{L/K}(U(L, n)) ⊆ U(K, n)` fails in general for ramified extensions. -/
theorem map_normUnits_unitFiltration_psiNat_le (n : ℕ) :
    (unitFiltration L (psiNat K L n)).map (Algebra.normUnits K) ≤ unitFiltration K n := by
  cases n with
  | zero => simpa using map_normUnits_unitFiltration_le K L 0
  | succ n =>
    exact (Subgroup.map_mono (unitFiltration_antitone
      (Nat.succ_le_of_lt (psiNat_strictMono K L n.lt_succ_self)))).trans
      (map_normUnits_unitFiltration_psiNat_add_one_le K L n)

variable (K L) in
/-- **The norm on the unit filtration, without the Herbrand shift.** For a finite Galois extension
`L/K` of nonarchimedean local fields, `N_{L/K}(U(L, i)) ⊆ U(K, ⌊φ_{L/K}(i)⌋)` for every `i : ℕ`.
This is the shifted inclusion at depth `⌊φ_{L/K}(i)⌋`, since `ψℕ_{L/K}(⌊φ_{L/K}(i)⌋) ≤ i`. The
target depth cannot be raised to `i` in general: by `TauCeti.not_map_normUnits_unitFiltration_le`,
`N_{L/K}(U(L,i)) ⊄ U(K,i)` for `i ≥ 2` when `L/K` is ramified of degree prime to the residue
characteristic. -/
theorem map_normUnits_unitFiltration_le_floor_herbrand (i : ℕ) :
    (unitFiltration L i).map (Algebra.normUnits K) ≤
      unitFiltration K ⌊(herbrand K L ⟨i, Nat.cast_mem_ramificationIndexDomain i⟩ : ℝ)⌋₊ :=
  (Subgroup.map_mono (unitFiltration_antitone
    ((psiNat_le_iff_le_floor_herbrand K L).2 le_rfl))).trans
    (map_normUnits_unitFiltration_psiNat_le K L _)

/-- If `G_{v+1} = Gal(L/K)` in prime degree and `z ∈ 𝓂[L]^v`, then
`N(1 + z) ≡ 1 + N(z)` modulo `𝓂[K]^(v+1)`. -/
theorem norm_one_add_sub_one_sub_norm_mem_maximalIdeal_pow_succ
    (hℓ : (finrank K L).Prime) {v : ℕ}
    (hG : lowerRamificationGroup K L (v + 1) = ⊤) {z : 𝒪[L]} (hz : z ∈ 𝓂[L] ^ v) :
    Algebra.norm 𝒪[K] (1 + z) - 1 - Algebra.norm 𝒪[K] z ∈ 𝓂[K] ^ (v + 1) := by
  obtain ⟨w, hw, hN⟩ := exists_norm_one_add_eq_of_mem_maximalIdeal_pow hℓ hz
  have heq : Algebra.norm 𝒪[K] (1 + z) - 1 - Algebra.norm 𝒪[K] z =
      Algebra.trace 𝒪[K] 𝒪[L] z + Algebra.trace 𝒪[K] 𝒪[L] w := by
    rw [hN]
    ring
  rw [heq]
  exact add_mem (trace_mem_maximalIdeal_pow_succ hℓ.two_le hG hz)
    (trace_mem_maximalIdeal_pow_succ hℓ.two_le hG
      (Ideal.pow_le_pow_right (show v ≤ 2 * v by omega) hw))

/-- In prime degree, the norm is additive modulo `𝓂[K] ^ r` whenever
`e(L/K) * r ≤ d(L/K)`. -/
theorem norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_mul_le_differentExponent
    (hℓ : (finrank K L).Prime) {r : ℕ}
    (hr : ramificationIndex K L * r ≤ differentExponent K L) (α β : 𝒪[L]) :
    Algebra.norm 𝒪[K] (α + β) - Algebra.norm 𝒪[K] α - Algebra.norm 𝒪[K] β ∈ 𝓂[K] ^ r := by
  have htrace (z : 𝒪[L]) : Algebra.trace 𝒪[K] 𝒪[L] z ∈ 𝓂[K] ^ r := by
    rw [← Algebra.intTrace_eq_trace]
    exact intTrace_mem_maximalIdeal_pow_of_mem (m := 0) (by simp) (by simpa only [zero_add])
  have hdvd {a b : 𝒪[L]} (hab : a ∣ b) :
      Algebra.norm 𝒪[K] (a + b) - Algebra.norm 𝒪[K] a - Algebra.norm 𝒪[K] b ∈
        𝓂[K] ^ r := by
    obtain ⟨z, rfl⟩ := hab
    obtain ⟨w, -, hN⟩ := exists_norm_one_add_eq_of_mem_maximalIdeal_pow hℓ
      (m := 0) (x := z) (by simp)
    have hfactor : a + a * z = a * (1 + z) := by rw [mul_add, mul_one]
    have heq : Algebra.norm 𝒪[K] (a + a * z) - Algebra.norm 𝒪[K] a -
        Algebra.norm 𝒪[K] (a * z) =
        Algebra.norm 𝒪[K] a * (Algebra.trace 𝒪[K] 𝒪[L] z + Algebra.trace 𝒪[K] 𝒪[L] w) := by
      simp only [hfactor, map_mul, hN]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (add_mem (htrace z) (htrace w))
  rcases ValuationRing.dvd_total α β with hab | hba
  · exact hdvd hab
  · simpa only [add_comm β α, sub_sub, add_comm (Algebra.norm 𝒪[K] β) (Algebra.norm 𝒪[K] α)]
      using hdvd hba

/-- In a Galois extension of prime degree `ℓ`, if `G^u = Gal(L/K)`, the valuation of
`N(α + β) - N(α) - N(β)` is at least `(ℓ - 1) * u / ℓ` for integral `α` and `β`. This is
Wintenberger (1983), Lemma 2.2.2.3, the base of the induction on the degree below. -/
private theorem norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_finrank_prime
    (hℓ : (finrank K L).Prime)
    {u : RamificationIndexDomain} (hu : upperRamificationGroup K L u = ⊤) (α β : 𝒪[L]) :
    Algebra.norm 𝒪[K] (α + β) - Algebra.norm 𝒪[K] α - Algebra.norm 𝒪[K] β ∈
      𝓂[K] ^ ⌈((finrank K L : ℝ) - 1) * (u : ℝ) / finrank K L⌉₊ := by
  let p := finrank K L
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hℓ.pos, Nat.cast_one]
  by_cases hu0 : (u : ℝ) ≤ 0
  · have hceil : ⌈((finrank K L : ℝ) - 1) * (u : ℝ) / finrank K L⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr <|
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by rw [← hcast]; positivity)
        hu0) (Nat.cast_nonneg p)
    simp only [hceil, pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  let t := ⌈(u : ℝ)⌉₊
  simp only [upperRamificationGroup_def,
    inverseHerbrand_eq_self_of_upperRamificationGroup_eq_top K L hu,
    lowerRamificationGroupReal_def, ← Int.natCast_ceil_eq_ceil (le_of_not_ge hu0)] at hu
  have he : ramificationIndex K L = p :=
    (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).1 <|
      isTotallyRamified_of_lowerRamificationGroup_eq_top (Int.natCast_nonneg t) hu
  have hd : (t + 1) * (p - 1) ≤ differentExponent K L :=
    succ_mul_finrank_sub_one_le_differentExponent_of_lowerRamificationGroup_eq_top K L hu
  have hround : p * ⌈((p : ℝ) - 1) * (u : ℝ) / p⌉₊ ≤ (t + 1) * (p - 1) := by
    simpa only [hcast, add_mul, one_mul, mul_comm t] using
      Nat.mul_ceil_mul_div_le (p - 1) p (u : ℝ)
  exact norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_mul_le_differentExponent hℓ
    (by simpa only [he] using hround.trans hd) α β

/-- The exponent `⌈(p - 1) u / p⌉₊` of the additivity estimate vanishes for `u ≤ 0`. -/
private theorem ceil_sub_one_mul_div_eq_zero (p : ℕ) {u : ℝ} (hu : u ≤ 0) :
    ⌈((p : ℝ) - 1) * u / p⌉₊ = 0 := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  exact Nat.ceil_eq_zero.2 <| div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by exact_mod_cast hp)) hu) (Nat.cast_nonneg p)

variable (K L) in
/-- The additivity estimate for `L/K`, for every residue characteristic `p` of `K`, as a
proposition about the extension `L/K`; the induction on the degree runs through it. -/
private def NormAddEstimate : Prop :=
  ∀ (p : ℕ) [CharP 𝓀[K] p] (u : RamificationIndexDomain), upperRamificationGroup K L u = ⊤ →
    ∀ α β : 𝒪[L], Algebra.norm 𝒪[K] (α + β) - Algebra.norm 𝒪[K] α - Algebra.norm 𝒪[K] β ∈
      𝓂[K] ^ ⌈((p : ℝ) - 1) * (u : ℝ) / p⌉₊

/-- The induction step: if the additivity estimate holds for `L` over every local field over
which `L` has smaller degree than over `K`, it holds for `L/K`. For `u ≤ 0` there is nothing to
prove, and a trivial Galois group makes the norm the identity. Otherwise the Galois group is the
`p`-group `G^u`, so a normal subgroup of prime index gives a tower `L/F/K` with `F/K` Galois of
degree `p`. Both steps inherit `G^u = Gal`, and writing `N_{L/F}(α + β) = N(α) + N(β) + γ`, the
estimates for `F/K` and for `L/F` bound the three terms of
`N_{F/K}(N(α) + N(β) + γ) - N_{F/K}(N(α)) - N_{F/K}(N(β))`. -/
private theorem normAddEstimate_of_forall_finrank_lt
    (ih : ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L < finrank K L → NormAddEstimate F L) :
    NormAddEstimate K L := by
  intro p _ u hu α β
  by_cases hu0 : (u : ℝ) ≤ 0
  · rw [ceil_sub_one_mul_div_eq_zero p hu0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  rcases subsingleton_or_nontrivial (L ≃ₐ[K] L) with hG | hG
  · -- A trivial Galois group: the norm, the product of the conjugates, is the identity.
    have hN (x : 𝒪[L]) : algebraMap 𝒪[K] 𝒪[L] (Algebra.norm 𝒪[K] x) = x := by
      rw [algebraMap_norm_integerRing_eq_prod_automorphisms, Fintype.prod_subsingleton _ 1,
        one_smul]
    have h0 : Algebra.norm 𝒪[K] (α + β) - Algebra.norm 𝒪[K] α - Algebra.norm 𝒪[K] β = 0 :=
      FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L] (by simp [hN])
    rw [h0]
    exact zero_mem _
  obtain ⟨F, hGalois, hℓ, hlt⟩ := exists_prime_degree_intermediateField K L
  let _ := finiteIntermediateFieldValuativeRel K L F
  let _ := finiteIntermediateFieldTopology K L F
  have := finiteIntermediateField_isNonarchimedeanLocalField K L F
  have := finiteIntermediateField_valuativeExtension K L F
  have := hGalois
  have := IsGalois.tower_top_of_isGalois K F L
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[K] p⟩
  have : CharP 𝓀[L] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective p
  have : CharP 𝓀[F] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[F]).injective p
  -- The Galois group is the `p`-group `G^u`, so the prime `[F : K]` is `p`.
  have hp : finrank K F = p := by
    have hpG := isPGroup_upperRamificationGroup_of_pos K L p (not_le.1 hu0)
    rw [hu] at hpG
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hpG
    rw [Subgroup.card_top, IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank K F L] at hk
    have hdvd : finrank K F ∣ p ^ k := hk ▸ dvd_mul_right _ _
    exact (Nat.prime_dvd_prime_iff_eq hℓ Fact.out).1 (hℓ.dvd_of_dvd_pow hdvd)
  -- Both steps of the tower inherit `G^u = Gal`.
  have hF := upperRamificationGroup_eq_top_tower_bot K F L hu
  have hL := upperRamificationGroup_eq_top_tower_top K F L hu
  have hKF := norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_finrank_prime hℓ hF
  rw [hp] at hKF
  set r := ⌈((p : ℝ) - 1) * (u : ℝ) / p⌉₊
  set γ := Algebra.norm 𝒪[F] (α + β) - Algebra.norm 𝒪[F] α - Algebra.norm 𝒪[F] β
  have hγ : Algebra.norm 𝒪[K] γ ∈ 𝓂[K] ^ r :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left r (inertiaDegree_pos (K := K) (L := F)))
      (norm_mem_maximalIdeal_pow_of_mem K (ih F hlt p u hL α β))
  have hsum : Algebra.norm 𝒪[F] (α + β) = Algebra.norm 𝒪[F] α + Algebra.norm 𝒪[F] β + γ := by
    ring
  let _ := isScalarTower_integerRing K F L
  rw [← Algebra.norm_norm (S := 𝒪[F]) (a := α + β), ← Algebra.norm_norm (S := 𝒪[F]) (a := α),
    ← Algebra.norm_norm (S := 𝒪[F]) (a := β), hsum]
  convert add_mem (add_mem (hKF (Algebra.norm 𝒪[F] α + Algebra.norm 𝒪[F] β) γ)
    (hKF (Algebra.norm 𝒪[F] α) (Algebra.norm 𝒪[F] β))) hγ using 1
  ring

/-- The additivity estimate for every finite Galois extension `L/F` with `F` in the universe of
`L` and `[L : F] ≤ d`, by induction on `d`. -/
private theorem normAddEstimate_of_finrank_le (d : ℕ) :
    ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [Algebra F L] [ValuativeExtension F L] [Module.Finite F L]
      [IsGalois F L], finrank F L ≤ d → NormAddEstimate F L :=
  finiteGaloisLocalField_induction_finrank_le L
    (fun F _ _ _ _ _ _ _ _ ↦ NormAddEstimate F L)
    (fun F _ _ _ _ _ _ _ _ ↦ normAddEstimate_of_forall_finrank_lt (K := F)) d

/-- **Wintenberger's additivity estimate for the norm.** Let `L/K` be a finite Galois extension of
nonarchimedean local fields whose residue field has characteristic `p`. If the upper ramification
group `G^u` is the whole Galois group, then the valuation of `N(α + β) - N(α) - N(β)` is at least
`(p - 1) * u / p` for all integers `α` and `β` of `L`. For `u > 0` the hypothesis forces `L/K` to
be totally ramified of `p`-power degree. This is Wintenberger (1983), Proposition 2.2.1 (i), in
the Galois case. -/
theorem norm_add_sub_norm_sub_norm_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top
    (p : ℕ) [CharP 𝓀[K] p] {u : RamificationIndexDomain}
    (hu : upperRamificationGroup K L u = ⊤) (α β : 𝒪[L]) :
    Algebra.norm 𝒪[K] (α + β) - Algebra.norm 𝒪[K] α - Algebra.norm 𝒪[K] β ∈
      𝓂[K] ^ ⌈((p : ℝ) - 1) * (u : ℝ) / p⌉₊ :=
  normAddEstimate_of_forall_finrank_lt
    (fun F _ _ _ _ _ _ _ _ _ ↦ normAddEstimate_of_finrank_le _ F le_rfl) p u hu α β

end Norm

end TauCeti
