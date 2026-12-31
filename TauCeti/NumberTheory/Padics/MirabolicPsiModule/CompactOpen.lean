/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Compacts
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule.Clopen
public import TauCeti.Topology.Algebra.Group.CompactOpens
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Restriction to compact open subsets of `ℚ_p` on `M ⊠ ℚ_p`

Let `M` be a `(P(ℤ_p), φ, ψ)`-module (`TauCeti.MirabolicPhiPsiModule`). On `M` itself there are
restrictions `Res_V` to the clopen subsets `V ⊆ ℤ_p` (`TauCeti.MirabolicPhiPsiModule.resClopen`).
This file transports them by the action of `P(ℚ_p)` to restrictions `Res_U` on `M ⊠ ℚ_p` for all
compact open subsets `U ⊆ ℚ_p` (`TauCeti.MirabolicPhiPsiModule.resCompactOpen`), following
Colmez.

A compact open `U` lies in some `p⁻ᵏℤ_p`, and then `pᵏU` is a clopen subset of `ℤ_p`. Recall that
the `k`-th coordinate of `x ∈ M ⊠ ℚ_p` is the zeroth coordinate of `diag(pᵏ, 1) x`; for measures it
is the restriction of the measure to `p⁻ᵏℤ_p`, transported to `ℤ_p`. We put
`Res_U x = diag(p⁻ᵏ, 1) ι(Res_{pᵏU}(x_k))`, where `ι : M → M ⊠ ℚ_p` is Colmez's embedding
`z ↦ (φⁿ z)ₙ`; this does not depend on `k`. The restrictions satisfy

* `Res_∅ = 0` and `Res_{U ∩ V} = Res_U Res_V`, so the `Res_U` are commuting idempotents;
* `Res_{U ∪ V} + Res_{U ∩ V} = Res_U + Res_V`, so `Res` is additive on disjoint compact opens;
* `g Res_U = Res_{g • U} g` for every `g ∈ P(ℚ_p)`;
* for `U ⊆ ℤ_p`, `Res_U x = ι(Res_U(x_0))`, and `Res_{ℤ_p}` is the projection
  `TauCeti.MirabolicPhiPsiModule.resZp` onto `M ⊠ ℤ_p`.

## Main definitions

* `TauCeti.MirabolicPhiPsiModule.resCompactOpen`: the restriction `Res_U` on `M ⊠ ℚ_p` to a
  compact open `U ⊆ ℚ_p`.

## Main results

* `TauCeti.MirabolicPhiPsiModule.resCompactOpen_inf`: `Res_{U ∩ V} = Res_U Res_V`.
* `TauCeti.MirabolicPhiPsiModule.resCompactOpen_sup_of_disjoint`: additivity on disjoint compact
  opens.
* `TauCeti.MirabolicPhiPsiModule.boxtimesRep_comp_resCompactOpen`: `g Res_U = Res_{g • U} g` for
  every `g ∈ P(ℚ_p)`.
* `TauCeti.MirabolicPhiPsiModule.resCompactOpen_apply`: `Res_U x = diag(p⁻ᵏ, 1) ι(Res_{pᵏU}(x_k))`
  whenever `U ⊆ p⁻ᵏℤ_p`.
* `TauCeti.MirabolicPhiPsiModule.resCompactOpen_apply_of_norm_le_one`: for `U ⊆ ℤ_p`,
  `Res_U x = ι(Res_U(x_0))`.
* `TauCeti.MirabolicPhiPsiModule.resCompactOpen_eq_resZp`: `Res_{ℤ_p}` is
  `TauCeti.MirabolicPhiPsiModule.resZp`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  §I.3.3–I.3.4.
-/

public noncomputable section

namespace TauCeti

namespace MirabolicPhiPsiModule

open AffineGroup TopologicalSpace
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (D : MirabolicPhiPsiModule p R M)

/-! ### Bounded compact opens and their rescalings -/

/-- `U ⊆ p⁻ᵏℤ_p`. -/
private def IsBdd (U : CompactOpens ℚ_[p]) (k : ℕ) : Prop :=
  ∀ x ∈ U, ‖padicPhi p ^ k • x‖ ≤ 1

private theorem IsBdd.succ {U : CompactOpens ℚ_[p]} {k : ℕ} (h : IsBdd U k) : IsBdd U (k + 1) :=
  fun x hx ↦ by
    have hx' := h x hx
    rw [padicPhi_pow_smul] at hx' ⊢
    rw [pow_succ', mul_assoc, norm_mul]
    exact (mul_le_mul_of_nonneg_right Padic.norm_p_lt_one.le (norm_nonneg _)).trans
      (by rwa [one_mul])

private theorem IsBdd.inf {U : CompactOpens ℚ_[p]} {k : ℕ} (h : IsBdd U k)
    (V : CompactOpens ℚ_[p]) : IsBdd (U ⊓ V) k := fun x hx ↦ by
  rw [← SetLike.mem_coe, CompactOpens.coe_inf] at hx
  exact h x hx.1

private theorem IsBdd.sup {U V : CompactOpens ℚ_[p]} {k : ℕ} (hU : IsBdd U k) (hV : IsBdd V k) :
    IsBdd (U ⊔ V) k := fun x hx ↦ by
  rw [← SetLike.mem_coe, CompactOpens.coe_sup] at hx
  exact hx.elim (hU x) (hV x)

private theorem isBdd_bot (k : ℕ) : IsBdd (⊥ : CompactOpens ℚ_[p]) k := fun x hx ↦ by
  rw [← SetLike.mem_coe, CompactOpens.coe_bot] at hx
  exact hx.elim

private theorem IsBdd.of_le {U : CompactOpens ℚ_[p]} {k k' : ℕ} (h : IsBdd U k) (hk : k ≤ k') :
    IsBdd U k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A compact open subset of `ℚ_p` lies in some `p⁻ᵏℤ_p`. -/
private theorem exists_isBdd (U : CompactOpens ℚ_[p]) : ∃ k, IsBdd U k := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp U.isCompact.isBounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r
    (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨k, fun x hx ↦ ?_⟩
  have hx' : ‖x‖ ≤ r := by simpa using hr hx
  rw [padicPhi_pow_smul, norm_mul, norm_pow, Padic.norm_p, inv_pow,
    inv_mul_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k), mul_one]
  linarith

/-- The clopen subset `{z ∈ ℤ_p | p⁻ᵏ z ∈ U}` of `ℤ_p`, whose image in `ℚ_p` is `pᵏU ∩ ℤ_p`. -/
private def scaled (U : CompactOpens ℚ_[p]) (k : ℕ) : Clopens ℤ_[p] :=
  U.toClopens.comap ⟨fun z : ℤ_[p] ↦ (padicPhi p ^ k)⁻¹ • (z : ℚ_[p]),
    ((padicPhi p ^ k)⁻¹.toContinuousMap.continuous.comp
      PadicInt.isOpenEmbedding_coe.continuous).congr fun _ ↦ toContinuousMap_apply _ _⟩

private theorem mem_scaled {U : CompactOpens ℚ_[p]} {k : ℕ} {z : ℤ_[p]} :
    z ∈ scaled U k ↔ (padicPhi p ^ k)⁻¹ • (z : ℚ_[p]) ∈ U := by
  rw [← SetLike.mem_coe, scaled, Clopens.coe_comap]
  -- The preimage under the bundled map `z ↦ p⁻ᵏ z` and membership in `U.toClopens` unfold to
  -- the right-hand side; `ContinuousMap.coe_mk` does not rewrite here, since the coercion
  -- `ℤ_p → ℚ_p` is elaborated on the underlying subring.
  exact Iff.rfl

private theorem scaled_inf (U V : CompactOpens ℚ_[p]) (k : ℕ) :
    scaled (U ⊓ V) k = scaled U k ⊓ scaled V k :=
  Clopens.comap_inf _ U.toClopens V.toClopens

private theorem scaled_sup (U V : CompactOpens ℚ_[p]) (k : ℕ) :
    scaled (U ⊔ V) k = scaled U k ⊔ scaled V k :=
  Clopens.comap_sup _ U.toClopens V.toClopens

private theorem scaled_bot (k : ℕ) : scaled (⊥ : CompactOpens ℚ_[p]) k = ⊥ :=
  Clopens.comap_bot (X := ℚ_[p]) _

/-- `p⁻¹(pᵏ⁺¹U) = pᵏU`. -/
private theorem comap_scaled_succ (U : CompactOpens ℚ_[p]) (k : ℕ) :
    (scaled U (k + 1)).comap (ContinuousMap.mulLeft (p : ℤ_[p])) = scaled U k :=
  Clopens.ext (Set.ext fun z ↦ by
    rw [Clopens.coe_comap, ContinuousMap.coe_mulLeft, Set.mem_preimage, SetLike.mem_coe,
      SetLike.mem_coe, mem_scaled, mem_scaled, PadicInt.coe_mul, PadicInt.coe_natCast,
      ← padicPhi_smul, smul_smul]
    rw [show (padicPhi p ^ (k + 1))⁻¹ * padicPhi p = (padicPhi p ^ k)⁻¹ by group])

/-- If `U ⊆ p⁻ᵏℤ_p`, then `pᵏ⁺¹U ⊆ pℤ_p`. -/
private theorem dvd_of_mem_scaled_succ {U : CompactOpens ℚ_[p]} {k : ℕ} (hU : IsBdd U k)
    {z : ℤ_[p]} (hz : z ∈ scaled U (k + 1)) : (p : ℤ_[p]) ∣ z := by
  rw [mem_scaled] at hz
  have h := hU _ hz
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def]
  have hz' : (z : ℚ_[p]) = (p : ℚ_[p]) * (padicPhi p ^ k • (padicPhi p ^ (k + 1))⁻¹ • (z : ℚ_[p]))
      := by
    rw [← padicPhi_smul, smul_smul, smul_smul,
      show padicPhi p * padicPhi p ^ k * (padicPhi p ^ (k + 1))⁻¹ = 1 by group, one_smul]
  rw [hz', norm_mul]
  calc ‖(p : ℚ_[p])‖ * ‖padicPhi p ^ k • (padicPhi p ^ (k + 1))⁻¹ • (z : ℚ_[p])‖
      ≤ ‖(p : ℚ_[p])‖ * 1 := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact Padic.norm_p_lt_one

/-! ### Restriction at a level -/

/-- `Res_U` computed at the level `k`: `x ↦ diag(p⁻ᵏ, 1) ι(Res_{pᵏU}(x_k))`. -/
private def resAt (U : CompactOpens ℚ_[p]) (k : ℕ) : D.boxtimesQp →ₗ[R] D.boxtimesQp :=
  D.boxtimesRep (padicPhi p ^ k)⁻¹ ∘ₗ D.toBoxtimesQp ∘ₗ D.resClopen (scaled U k) ∘ₗ
    LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ M) k ∘ₗ D.boxtimesQp.subtype

private theorem resAt_apply (U : CompactOpens ℚ_[p]) (k : ℕ) (x : D.boxtimesQp) :
    D.resAt U k x = D.boxtimesRep (padicPhi p ^ k)⁻¹
      (D.toBoxtimesQp (D.resClopen (scaled U k) ((x : ℕ → M) k))) :=
  (rfl)

/-- The level does not matter once `U ⊆ p⁻ᵏℤ_p`. -/
private theorem resAt_succ {U : CompactOpens ℚ_[p]} {k : ℕ} (hU : IsBdd U k) :
    D.resAt U (k + 1) = D.resAt U k := by
  ext x
  rw [resAt_apply, resAt_apply,
    D.resClopen_eq_φ_comp_resClopen_comp_ψ fun z hz ↦ dvd_of_mem_scaled_succ hU hz,
    comap_scaled_succ, LinearMap.comp_apply, LinearMap.comp_apply,
    MirabolicPsiModule.ψ_boxtimesQp_coe_succ, ← boxtimesRep_padicPhi_toBoxtimesQp,
    ← mul_apply_eq_comp, ← map_mul,
    show (padicPhi p ^ (k + 1))⁻¹ * padicPhi p = (padicPhi p ^ k)⁻¹ by group]

private theorem resAt_of_le {U : CompactOpens ℚ_[p]} {k k' : ℕ} (hU : IsBdd U k) (hk : k ≤ k') :
    D.resAt U k' = D.resAt U k := by
  induction hk with
  | refl => rfl
  | step hle ih => rw [D.resAt_succ (hU.of_le hle), ih]

/-! ### Restriction to a compact open subset -/

/-- **Colmez's restriction `Res_U` on `M ⊠ ℚ_p` to a compact open `U ⊆ ℚ_p`**: if
`U ⊆ p⁻ᵏℤ_p`, then `Res_U x = diag(p⁻ᵏ, 1) ι(Res_{pᵏU}(x_k))`, where `Res_{pᵏU}` is the
restriction on `M` to the clopen subset `pᵏU` of `ℤ_p` (`TauCeti.MirabolicPhiPsiModule.resClopen`)
and `ι` is `TauCeti.MirabolicPhiPsiModule.toBoxtimesQp`. This does not depend on `k`
(`TauCeti.MirabolicPhiPsiModule.resCompactOpen_apply`). -/
def resCompactOpen (U : CompactOpens ℚ_[p]) : D.boxtimesQp →ₗ[R] D.boxtimesQp :=
  D.resAt U (exists_isBdd U).choose

private theorem resCompactOpen_eq_resAt {U : CompactOpens ℚ_[p]} {k : ℕ} (hU : IsBdd U k) :
    D.resCompactOpen U = D.resAt U k := by
  have h := (exists_isBdd U).choose_spec
  rw [resCompactOpen, ← D.resAt_of_le h (le_max_left _ k), D.resAt_of_le hU (le_max_right _ k)]

/-- Two compact open subsets lie in a common `p⁻ᵏℤ_p`. -/
private theorem exists_isBdd₂ (U V : CompactOpens ℚ_[p]) : ∃ k, IsBdd U k ∧ IsBdd V k := by
  obtain ⟨k, hk⟩ := exists_isBdd U
  obtain ⟨k', hk'⟩ := exists_isBdd V
  exact ⟨max k k', hk.of_le (le_max_left _ _), hk'.of_le (le_max_right _ _)⟩

/-- Restriction to the empty set is zero. -/
@[simp]
theorem resCompactOpen_bot : D.resCompactOpen (⊥ : CompactOpens ℚ_[p]) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [D.resCompactOpen_eq_resAt (isBdd_bot 0), resAt_apply, scaled_bot, resClopen_bot]
  simp

/-- **`Res_{U ∩ V} = Res_U Res_V`**. -/
theorem resCompactOpen_inf (U V : CompactOpens ℚ_[p]) :
    D.resCompactOpen (U ⊓ V) = D.resCompactOpen U ∘ₗ D.resCompactOpen V := by
  obtain ⟨k, hU, hV⟩ := exists_isBdd₂ U V
  have hcoord (y : D.boxtimesQp) :
      (D.boxtimesRep (padicPhi p ^ k)⁻¹ y : ℕ → M) k = (y : ℕ → M) 0 := by
    simpa using MirabolicPsiModule.boxtimesRep_padicPhi_pow_inv_apply_coe_add k y 0
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, D.resCompactOpen_eq_resAt hU, D.resCompactOpen_eq_resAt hV,
    D.resCompactOpen_eq_resAt (hU.inf V), resAt_apply, resAt_apply,
    resAt_apply, hcoord, coe_toBoxtimesQp_apply, pow_zero,
    one_apply_eq_self, ← LinearMap.comp_apply (D.resClopen (scaled U k)), ← resClopen_inf,
    scaled_inf]

/-- Restrictions to compact open subsets commute. -/
theorem resCompactOpen_comp_resCompactOpen_comm (U V : CompactOpens ℚ_[p]) :
    D.resCompactOpen U ∘ₗ D.resCompactOpen V = D.resCompactOpen V ∘ₗ D.resCompactOpen U := by
  rw [← resCompactOpen_inf, ← resCompactOpen_inf, inf_comm]

/-- Restriction to a compact open subset is idempotent. -/
@[simp]
theorem resCompactOpen_resCompactOpen_apply (U : CompactOpens ℚ_[p]) (x : D.boxtimesQp) :
    D.resCompactOpen U (D.resCompactOpen U x) = D.resCompactOpen U x := by
  rw [← LinearMap.comp_apply, ← resCompactOpen_inf, inf_idem]

/-- **Inclusion–exclusion**: `Res_{U ∪ V} + Res_{U ∩ V} = Res_U + Res_V`. -/
theorem resCompactOpen_sup_add_resCompactOpen_inf (U V : CompactOpens ℚ_[p]) :
    D.resCompactOpen (U ⊔ V) + D.resCompactOpen (U ⊓ V) =
      D.resCompactOpen U + D.resCompactOpen V := by
  obtain ⟨k, hU, hV⟩ := exists_isBdd₂ U V
  rw [D.resCompactOpen_eq_resAt hU, D.resCompactOpen_eq_resAt hV,
    D.resCompactOpen_eq_resAt (hU.inf V), D.resCompactOpen_eq_resAt (hU.sup hV)]
  refine LinearMap.ext fun x ↦ ?_
  have h := LinearMap.congr_fun (D.resClopen_sup_add_resClopen_inf (scaled U k) (scaled V k))
    ((x : ℕ → M) k)
  simp only [LinearMap.add_apply] at h
  simp only [LinearMap.add_apply, resAt_apply, ← map_add, scaled_sup, scaled_inf, h]

/-- **Additivity**: `Res_{U ∪ V} = Res_U + Res_V` for disjoint compact open subsets `U, V`. -/
theorem resCompactOpen_sup_of_disjoint {U V : CompactOpens ℚ_[p]} (h : Disjoint U V) :
    D.resCompactOpen (U ⊔ V) = D.resCompactOpen U + D.resCompactOpen V := by
  rw [← D.resCompactOpen_sup_add_resCompactOpen_inf, h.eq_bot, resCompactOpen_bot, add_zero]

/-- **The formula for `Res_U`**: if `U ⊆ p⁻ᵏℤ_p` and `V = pᵏU`, viewed as a clopen subset of `ℤ_p`,
then `Res_U x = diag(p⁻ᵏ, 1) ι(Res_V(x_k))`. -/
theorem resCompactOpen_apply {U : CompactOpens ℚ_[p]} {k : ℕ}
    (hU : ∀ x ∈ U, ‖padicPhi p ^ k • x‖ ≤ 1) {V : Clopens ℤ_[p]}
    (hV : ∀ z : ℤ_[p], z ∈ V ↔ (padicPhi p ^ k)⁻¹ • (z : ℚ_[p]) ∈ U) (x : D.boxtimesQp) :
    D.resCompactOpen U x =
      D.boxtimesRep (padicPhi p ^ k)⁻¹ (D.toBoxtimesQp (D.resClopen V ((x : ℕ → M) k))) := by
  have hV' : scaled U k = V := Clopens.ext (Set.ext fun z ↦ mem_scaled.trans (hV z).symm)
  rw [D.resCompactOpen_eq_resAt hU, resAt_apply, hV']

/-- **Restriction to a compact open subset of `ℤ_p`**: if `U ⊆ ℤ_p` and `V` is `U`, viewed as a
clopen subset of `ℤ_p`, then `Res_U x = ι(Res_V(x_0))`. -/
theorem resCompactOpen_apply_of_norm_le_one {U : CompactOpens ℚ_[p]}
    (hU : ∀ x ∈ U, ‖x‖ ≤ 1) {V : Clopens ℤ_[p]} (hV : ∀ z : ℤ_[p], z ∈ V ↔ (z : ℚ_[p]) ∈ U)
    (x : D.boxtimesQp) :
    D.resCompactOpen U x = D.toBoxtimesQp (D.resClopen V ((x : ℕ → M) 0)) := by
  rw [D.resCompactOpen_apply (k := 0) (fun x hx ↦ by simpa using hU x hx)
    (fun z ↦ by rw [hV, pow_zero, inv_one, one_smul]), pow_zero, inv_one, map_one,
    one_apply_eq_self]

/-- **Restriction to `ℤ_p`** on `M ⊠ ℚ_p` is the projection `Res_{ℤ_p}(x) = ι(x_0)` onto
`M ⊠ ℤ_p` (`TauCeti.MirabolicPhiPsiModule.resZp`). -/
theorem resCompactOpen_eq_resZp {U : CompactOpens ℚ_[p]}
    (hU : (U : Set ℚ_[p]) = Metric.closedBall 0 1) : D.resCompactOpen U = D.resZp := by
  have hU' (x : ℚ_[p]) : x ∈ U ↔ ‖x‖ ≤ 1 := by
    rw [← SetLike.mem_coe, hU, Metric.mem_closedBall, dist_zero_right]
  refine LinearMap.ext fun x ↦ ?_
  rw [D.resCompactOpen_apply_of_norm_le_one (V := ⊤) (fun x hx ↦ (hU' x).mp hx)
    (fun z ↦ iff_of_true (by rw [← SetLike.mem_coe, Clopens.coe_top]; trivial)
      ((hU' _).mpr (PadicInt.norm_le_one z))), resClopen_top, LinearMap.id_apply,
    resZp_apply]

/-- On `ι(M) = M ⊠ ℤ_p`, restriction to a compact open `U ⊆ ℚ_p` is the restriction on `M` to
`V = U ∩ ℤ_p`, viewed as a clopen subset of `ℤ_p`. -/
theorem resCompactOpen_toBoxtimesQp {U : CompactOpens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hV : ∀ z : ℤ_[p], z ∈ V ↔ (z : ℚ_[p]) ∈ U) (z : M) :
    D.resCompactOpen U (D.toBoxtimesQp z) = D.toBoxtimesQp (D.resClopen V z) := by
  obtain ⟨B, hBc⟩ : ∃ B : CompactOpens ℚ_[p], (B : Set ℚ_[p]) = Metric.closedBall 0 1 :=
    ⟨⟨⟨Metric.closedBall 0 1, isCompact_closedBall 0 1⟩,
      IsUltrametricDist.isOpen_closedBall 0 one_ne_zero⟩,
      by rw [CompactOpens.coe_mk, Compacts.coe_mk]⟩
  have hB (x : ℚ_[p]) : x ∈ B ↔ ‖x‖ ≤ 1 := by
    rw [← SetLike.mem_coe, hBc, mem_closedBall_zero_iff]
  have hUB (x : ℚ_[p]) : x ∈ U ⊓ B ↔ x ∈ U ∧ x ∈ B := by
    rw [← SetLike.mem_coe, CompactOpens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      SetLike.mem_coe]
  have hz : D.resCompactOpen B (D.toBoxtimesQp z) = D.toBoxtimesQp z := by
    rw [D.resCompactOpen_eq_resZp hBc, resZp_apply, coe_toBoxtimesQp_apply, pow_zero,
      one_apply_eq_self]
  rw [← hz, ← LinearMap.comp_apply, ← resCompactOpen_inf,
    D.resCompactOpen_apply_of_norm_le_one (V := V) (fun x hx ↦ (hB x).mp ((hUB x).mp hx).2)
      (fun y ↦ (hV y).trans
        ((and_iff_left ((hB _).mpr (PadicInt.norm_le_one y))).symm.trans (hUB _).symm)),
    coe_toBoxtimesQp_apply, pow_zero, one_apply_eq_self]

/-! ### Equivariance -/

/-- `diag(p, 1) Res_U = Res_{p U} diag(p, 1)`. -/
private theorem boxtimesRep_padicPhi_resCompactOpen_apply (U : CompactOpens ℚ_[p])
    (x : D.boxtimesQp) :
    D.boxtimesRep (padicPhi p) (D.resCompactOpen U x) =
      D.resCompactOpen (padicPhi p • U) (D.boxtimesRep (padicPhi p) x) := by
  obtain ⟨k, hU⟩ := exists_isBdd U
  set V := padicPhi p • U
  have hV : IsBdd V k := fun y hy ↦ by
    have h := hU.succ _ (CompactOpens.mem_smul_iff_inv_smul_mem.mp hy)
    rwa [pow_succ, mul_smul, smul_inv_smul] at h
  have hscaled : scaled V k = scaled U (k + 1) :=
    Clopens.ext (Set.ext fun z ↦ by
      rw [SetLike.mem_coe, SetLike.mem_coe, mem_scaled, mem_scaled,
        CompactOpens.mem_smul_iff_inv_smul_mem, smul_smul,
        show (padicPhi p)⁻¹ * (padicPhi p ^ k)⁻¹ = (padicPhi p ^ (k + 1))⁻¹ by group])
  rw [D.resCompactOpen_eq_resAt hU.succ, D.resCompactOpen_eq_resAt hV, resAt_apply, resAt_apply,
    hscaled, MirabolicPsiModule.boxtimesRep_padicPhi_apply_coe, ← mul_apply_eq_comp,
    ← map_mul]
  congr 2
  group

/-- `h Res_U = Res_{h U} h` for `h ∈ P(ℤ_p)`. -/
private theorem boxtimesRep_map_resCompactOpen_apply (h : AffineGroup ℤ_[p])
    (U : CompactOpens ℚ_[p]) (x : D.boxtimesQp) :
    D.boxtimesRep (map PadicInt.Coe.ringHom h) (D.resCompactOpen U x) =
      D.resCompactOpen (map PadicInt.Coe.ringHom h • U)
        (D.boxtimesRep (map PadicInt.Coe.ringHom h) x) := by
  obtain ⟨k, hU⟩ := exists_isBdd U
  set g := map PadicInt.Coe.ringHom h
  set V := g • U
  -- `hₖ = diag(pᵏ, 1) h diag(p⁻ᵏ, 1)`
  set hk : AffineGroup ℤ_[p] := ⟨.ofAdd ((p : ℤ_[p]) ^ k * h.left.toAdd), h.right⟩
  have hhk : map PadicInt.Coe.ringHom hk = padicPhi p ^ k * g * (padicPhi p ^ k)⁻¹ :=
    (padicPhi_pow_mul_map_mul_inv_pow k h.left.toAdd h.right).symm
  have hV : IsBdd V k := fun y hy ↦ by
    have h := (norm_map_smul_le_one_iff hk (padicPhi p ^ k • g⁻¹ • y)).mpr
      (hU _ (CompactOpens.mem_smul_iff_inv_smul_mem.mp hy))
    rwa [hhk, smul_smul, smul_smul, show padicPhi p ^ k * g * (padicPhi p ^ k)⁻¹ *
      padicPhi p ^ k * g⁻¹ = padicPhi p ^ k by group] at h
  have hscaled : scaled V k = (scaled U k).comap hk⁻¹.toContinuousMap :=
    Clopens.ext (Set.ext fun z ↦ by
      have hz : ((hk⁻¹ • z : ℤ_[p]) : ℚ_[p]) = (map PadicInt.Coe.ringHom hk)⁻¹ • (z : ℚ_[p]) := by
        rw [← map_inv]
        exact (AffineGroup.map_smul PadicInt.Coe.ringHom hk⁻¹ z).symm
      rw [SetLike.mem_coe, Clopens.coe_comap, Set.mem_preimage, SetLike.mem_coe, mem_scaled,
        mem_scaled, CompactOpens.mem_smul_iff_inv_smul_mem, toContinuousMap_apply, hz, hhk,
        smul_smul, smul_smul, show g⁻¹ * (padicPhi p ^ k)⁻¹ =
        (padicPhi p ^ k)⁻¹ * (padicPhi p ^ k * g * (padicPhi p ^ k)⁻¹)⁻¹ by group])
  have hcoord : (D.boxtimesRep g x : ℕ → M) k = D.ρ hk ((x : ℕ → M) k) :=
    D.boxtimesRep_apply_coe_of_eq g x hhk
  rw [D.resCompactOpen_eq_resAt hU, D.resCompactOpen_eq_resAt hV, resAt_apply, resAt_apply,
    hscaled, hcoord, ← LinearMap.comp_apply (D.resClopen _), ← ρ_comp_resClopen,
    LinearMap.comp_apply, ← boxtimesRep_map_toBoxtimesQp, hhk, ← mul_apply_eq_comp,
    ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  group

/-- **`g Res_U = Res_{g • U} g` for every `g ∈ P(ℚ_p)`**, where `g • U` is the image of `U` under
`x ↦ g • x`. -/
theorem boxtimesRep_comp_resCompactOpen (g : AffineGroup ℚ_[p]) (U : CompactOpens ℚ_[p]) :
    D.boxtimesRep g ∘ₗ D.resCompactOpen U = D.resCompactOpen (g • U) ∘ₗ D.boxtimesRep g := by
  -- The elements of `P(ℚ_p)` with this property form a subgroup.
  let S : Subgroup (AffineGroup ℚ_[p]) :=
    { carrier := {g | ∀ (U : CompactOpens ℚ_[p]) (x : D.boxtimesQp),
        D.boxtimesRep g (D.resCompactOpen U x) = D.resCompactOpen (g • U) (D.boxtimesRep g x)}
      mul_mem' := fun {g g'} hg hg' U x ↦ by
        rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hg', hg, smul_smul]
      one_mem' := fun U x ↦ by
        rw [map_one, one_apply_eq_self, one_apply_eq_self, one_smul]
      inv_mem' := fun {g} hg U x ↦ by
        have h := hg (g⁻¹ • U) (D.boxtimesRep g⁻¹ x)
        rw [smul_inv_smul, Representation.self_inv_apply] at h
        rw [← h, Representation.inv_self_apply] }
  have hφ : padicPhi p ∈ S := D.boxtimesRep_padicPhi_resCompactOpen_apply
  have hmap (h : AffineGroup ℤ_[p]) : map PadicInt.Coe.ringHom h ∈ S :=
    D.boxtimesRep_map_resCompactOpen_apply h
  obtain ⟨m, l, h, -, hh⟩ := exists_map_eq_padicPhi_pow_mul_mul_inv_pow g 0
  have hg : g = (padicPhi p ^ m)⁻¹ * map PadicInt.Coe.ringHom h * padicPhi p ^ l := by
    rw [hh]
    group
  have hgS : g ∈ S := by
    rw [hg]
    exact S.mul_mem (S.mul_mem (S.inv_mem (S.pow_mem hφ m)) (hmap h)) (S.pow_mem hφ l)
  exact LinearMap.ext fun x ↦ hgS U x

end MirabolicPhiPsiModule

end TauCeti
