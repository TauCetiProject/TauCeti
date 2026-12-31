/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Topology
public import TauCeti.NumberTheory.Padics.Clopens
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule.Restriction
public import TauCeti.NumberTheory.Padics.UnitLocus
public import TauCeti.Topology.Algebra.Group.Clopens
public import TauCeti.Topology.MetricSpace.Ultra.CompactOpens
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.QuotientTower
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Order.Disjoint

/-!
# Restriction to compact open subsets of `ℚ_p`

Let `M` be a `(P(ℤ_p), φ, ψ)`-module (`TauCeti.MirabolicPhiPsiModule`). This file attaches to every
compact open subset `U` of `ℚ_p` an endomorphism `Res_U` of `M ⊠ ℚ_p`, whose image is the submodule
`M ⊠ U`, and proves Colmez's rules of calculus: `Res_U Res_V = Res_{U ∩ V}`, additivity for
disjoint unions and `g Res_U = Res_{gU} g` for every `g ∈ P(ℚ_p)`.

On `M` itself, a clopen subset `V` of `ℤ_p` is a union of residue balls `a + pⁿℤ_p` for `n` large,
and `Res_V` is the sum of the operators `Res_{a + pⁿℤ_p} = u(a) φⁿ ψⁿ u(-a)` over these balls. On
`M ⊠ ℚ_p`, the coordinate `x_n` plays the role of the restriction of `x` to `p^{-n} ℤ_p`,
transported to `ℤ_p` by `x ↦ p^n x`, so the `n`-th coordinate of `Res_U(x)` is `Res_V(x_n)` for
`V = p^n U ∩ ℤ_p` (`TopologicalSpace.Clopens.padicIntTrace`). For `U = a + p^m ℤ_p` this is the
transport of `Res_{ℤ_p}` by `u(a) φ^m`, so `Res_U` is the sum of such transports over any finite
partition of `U` into balls.

The construction needs only that `U` is closed and open, so subsets are elements of
`TopologicalSpace.Clopens`; this includes `ℚ_p` itself and the complements of compact open subsets.
Every compact open subset `K` of `ℚ_p` or `ℤ_p` is clopen, through
`TopologicalSpace.CompactOpens.toClopens`. Translates `g • U` are taken for the pointwise action of
the affine group on clopen subsets.

## Main definitions

* `TauCeti.MirabolicPhiPsiModule.res`: `Res_U` on `M`, for a clopen subset `U` of `ℤ_p`.
* `TauCeti.MirabolicPhiPsiModule.resQp`: `Res_U` on `M ⊠ ℚ_p`, for a clopen subset `U` of `ℚ_p`.
* `TauCeti.MirabolicPhiPsiModule.boxtimes`: the submodule `M ⊠ U` of `M ⊠ ℚ_p`.

## Main results

* `TauCeti.MirabolicPhiPsiModule.res_eq_sum`: `Res_U` on `M` is the sum over the residue balls of
  any sufficiently large depth contained in `U`.
* `TauCeti.MirabolicPhiPsiModule.ψ_res_apply`, `TauCeti.MirabolicPhiPsiModule.φ_res_comap_apply`:
  `ψ Res_U = Res_{p⁻¹U ∩ ℤ_p} ψ` and `φ Res_{p⁻¹U ∩ ℤ_p} = Res_U φ`.
* `TauCeti.MirabolicPhiPsiModule.range_res_unitsClopen`: the image of `Res_{ℤ_pˣ}` is `ker ψ`.
* `TauCeti.MirabolicPhiPsiModule.coe_resQp_apply`: the coordinates of `Res_U(x)`.
* `TauCeti.MirabolicPhiPsiModule.resQp_resQp_apply`,
  `TauCeti.MirabolicPhiPsiModule.resQp_finset_sup`,
  `TauCeti.MirabolicPhiPsiModule.boxtimesRep_resQp_apply`: the rules `Res_U Res_V = Res_{U ∩ V}`,
  additivity for finite disjoint unions and `g Res_U = Res_{gU} g` on `M ⊠ ℚ_p`.
* `TauCeti.MirabolicPhiPsiModule.resQp_closedBall_apply`: `Res_U` for a ball `U` of `ℚ_p` is a
  transport of `Res_{ℤ_p}`.
* `TauCeti.MirabolicPhiPsiModule.continuous_resQp`: `Res_U` is continuous if addition on `M`, the
  operators `φ` and `ψ` and the translations `u(b)`, `b ∈ ℤ_p`, are continuous.
* `TauCeti.MirabolicPhiPsiModule.isProj_resQp`,
  `TauCeti.MirabolicPhiPsiModule.map_boxtimesRep_boxtimes`: `Res_U` projects onto `M ⊠ U`, and
  `g (M ⊠ U) = M ⊠ gU`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  §I.3.3–I.3.4.
-/

public noncomputable section

open TopologicalSpace
open scoped Pointwise

namespace TauCeti

open AffineGroup

namespace MirabolicPhiPsiModule

variable {p : ℕ} [Fact p.Prime] {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable (D : MirabolicPhiPsiModule p R M)

/-! ### Restriction on `M` to a clopen subset of `ℤ_p` -/

open scoped Classical in
/-- If `U` is a union of residue balls of depth `n`, the sum of the restrictions to the residue
balls of depth `n` contained in `U` fixes the image of the restriction to a deeper ball contained in
`U`, and kills that of a deeper ball not contained in `U`. -/
private theorem sum_resBall_resBall_apply {n m : ℕ} (hnm : n ≤ m) {U : Clopens ℤ_[p]}
    (hU : ∀ a b, PadicInt.toZModPow n a = PadicInt.toZModPow n b → a ∈ U → b ∈ U)
    (a : ℤ_[p]) (z : M) :
    ∑ i ∈ Finset.range (p ^ n) with (Nat.cast i : ℤ_[p]) ∈ U, D.resBall n i (D.resBall m a z) =
      if a ∈ U then D.resBall m a z else 0 := by
  have hterm (i : ℕ) : D.resBall n i (D.resBall m a z) =
      if PadicInt.toZModPow n i = PadicInt.toZModPow n a then D.resBall m a z else 0 := by
    rw [← LinearMap.comp_apply, resBall_comp_resBall_of_le D hnm]
    split_ifs <;> rfl
  split_ifs with ha
  · rw [Finset.sum_filter_of_ne fun i _ hi ↦ hU _ _ (of_not_not fun h ↦ hi <| by
      rw [hterm, ite_eq_right (Ne.symm h)]) ha, ← LinearMap.sum_apply, D.sum_resBall n,
      LinearMap.id_apply]
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hterm, ite_eq_right fun h ↦ ha (hU _ _ h (Finset.mem_filter.1 hi).2)]

open scoped Classical in
/-- **Restriction to a clopen subset `U` of `ℤ_p`** on a `(P(ℤ_p), φ, ψ)`-module: the sum of the
restrictions `Res_{a + pⁿℤ_p}` to the residue balls contained in `U`, for any depth `n` such that
`U` is a union of residue balls of depth `n` (`TauCeti.MirabolicPhiPsiModule.res_eq_sum`). -/
def res (U : Clopens ℤ_[p]) : M →ₗ[R] M :=
  let n := U.exists_forall_mem_of_toZModPow_eq.choose
  ∑ i ∈ Finset.range (p ^ n) with (Nat.cast i : ℤ_[p]) ∈ U, D.resBall n i

open scoped Classical in
/-- **`Res_U` as a sum over residue balls**, for any depth `n` such that `U` is a union of residue
balls of depth `n`. -/
theorem res_eq_sum {n : ℕ} {U : Clopens ℤ_[p]}
    (hU : ∀ a b, PadicInt.toZModPow n a = PadicInt.toZModPow n b → a ∈ U → b ∈ U) :
    D.res U = ∑ i ∈ Finset.range (p ^ n) with (Nat.cast i : ℤ_[p]) ∈ U, D.resBall n i := by
  refine D.linearMap_ext_resBall (max n U.exists_forall_mem_of_toZModPow_eq.choose) fun a z ↦ ?_
  rw [res, LinearMap.sum_apply, LinearMap.sum_apply,
    D.sum_resBall_resBall_apply (le_max_left _ _) hU,
    D.sum_resBall_resBall_apply (le_max_right _ _)
      (U.exists_forall_mem_of_toZModPow_eq.choose_spec _ le_rfl)]

open scoped Classical in
/-- If `U` is a union of residue balls of depth `n`, then `Res_U` fixes the image of the restriction
to a residue ball of depth `n` contained in `U`, and kills that of one disjoint from `U`. This is
the special case of `res_resBall_apply` used to construct the calculus. -/
private theorem res_resBall_apply_of_forall {n : ℕ} {U : Clopens ℤ_[p]}
    (hU : ∀ a b, PadicInt.toZModPow n a = PadicInt.toZModPow n b → a ∈ U → b ∈ U)
    (a : ℤ_[p]) (z : M) :
    D.res U (D.resBall n a z) = if a ∈ U then D.resBall n a z else 0 := by
  rw [D.res_eq_sum hU, LinearMap.sum_apply, D.sum_resBall_resBall_apply le_rfl hU]

/-- On a residue class, `Res_U` is the restriction to the corresponding residue ball. -/
@[simp]
theorem res_residueClopen (n : ℕ) (a : ℤ_[p]) :
    D.res (PadicInt.residueClopen n (PadicInt.toZModPow n a)) = D.resBall n a := by
  classical
  refine D.linearMap_ext_resBall n fun b z ↦ ?_
  rw [D.res_resBall_apply_of_forall (by simp_all), ← LinearMap.comp_apply, resBall_comp_resBall]
  simp only [PadicInt.mem_residueClopen, eq_comm (a := PadicInt.toZModPow n b)]
  split_ifs with h
  · rw [D.resBall_eq_resBall h]
  · rfl

/-- Restriction to the empty set is zero. -/
@[simp]
theorem res_bot : D.res ⊥ = 0 := by
  classical
  refine D.linearMap_ext_resBall 0 fun a z ↦ ?_
  rw [D.res_resBall_apply_of_forall fun _ _ _ h ↦ h, ite_eq_right Clopens.mem_bot.1,
    LinearMap.zero_apply]

/-- Restriction to `ℤ_p` is the identity. -/
@[simp]
theorem res_top : D.res ⊤ = LinearMap.id := by
  classical
  refine D.linearMap_ext_resBall 0 fun a z ↦ ?_
  rw [D.res_resBall_apply_of_forall fun _ _ _ h ↦ h, ite_eq_left (Clopens.mem_top a),
    LinearMap.id_apply]

/-- **`Res_U Res_V = Res_{U ∩ V}`** for clopen subsets `U`, `V` of `ℤ_p`. -/
@[simp]
theorem res_res_apply (U V : Clopens ℤ_[p]) (z : M) : D.res U (D.res V z) = D.res (U ⊓ V) z := by
  classical
  obtain ⟨n₁, h₁⟩ := U.exists_forall_mem_of_toZModPow_eq
  obtain ⟨n₂, h₂⟩ := V.exists_forall_mem_of_toZModPow_eq
  refine LinearMap.congr_fun
    (D.linearMap_ext_resBall (f := D.res U ∘ₗ D.res V) (max n₁ n₂) fun a z ↦ ?_) z
  have hU := h₁ _ (le_max_left n₁ n₂)
  have hV := h₂ _ (le_max_right n₁ n₂)
  rw [LinearMap.comp_apply, D.res_resBall_apply_of_forall hV,
    D.res_resBall_apply_of_forall (U := U ⊓ V) fun a b h hab ↦ ⟨hU a b h hab.1, hV a b h hab.2⟩]
  by_cases haV : a ∈ V <;> by_cases haU : a ∈ U <;>
    simp [haU, haV, D.res_resBall_apply_of_forall hU]

open scoped Classical in
/-- If the residue ball `a + pⁿℤ_p` is contained in `U` or disjoint from `U`, then `Res_U` fixes the
image of the restriction to this ball in the first case and kills it in the second. -/
theorem res_resBall_apply {n : ℕ} {U : Clopens ℤ_[p]} {a : ℤ_[p]}
    (hU : ∀ b, PadicInt.toZModPow n b = PadicInt.toZModPow n a → (b ∈ U ↔ a ∈ U)) (z : M) :
    D.res U (D.resBall n a z) = if a ∈ U then D.resBall n a z else 0 := by
  rw [← res_residueClopen, res_res_apply]
  split_ifs with ha
  · rw [inf_eq_right.2 fun b hb ↦ (hU b ((PadicInt.mem_residueClopen ..).1 hb)).2 ha]
  · rw [show U ⊓ PadicInt.residueClopen n (PadicInt.toZModPow n a) = ⊥ from
      SetLike.ext fun b ↦ by
        rw [Clopens.mem_inf, PadicInt.mem_residueClopen, Clopens.mem_bot, iff_false]
        exact fun hb ↦ ha ((hU b hb.2).1 hb.1),
      res_bot, LinearMap.zero_apply]

/-- Restriction is modular: `Res_{U ∪ V} + Res_{U ∩ V} = Res_U + Res_V`. -/
theorem res_sup_add_res_inf (U V : Clopens ℤ_[p]) :
    D.res (U ⊔ V) + D.res (U ⊓ V) = D.res U + D.res V := by
  classical
  obtain ⟨n₁, h₁⟩ := U.exists_forall_mem_of_toZModPow_eq
  obtain ⟨n₂, h₂⟩ := V.exists_forall_mem_of_toZModPow_eq
  refine D.linearMap_ext_resBall (max n₁ n₂) fun a z ↦ ?_
  have hU := h₁ _ (le_max_left n₁ n₂)
  have hV := h₂ _ (le_max_right n₁ n₂)
  rw [LinearMap.add_apply, LinearMap.add_apply, D.res_resBall_apply_of_forall hU,
    D.res_resBall_apply_of_forall hV,
    D.res_resBall_apply_of_forall (U := U ⊓ V) fun a b h hab ↦ ⟨hU a b h hab.1, hV a b h hab.2⟩,
    D.res_resBall_apply_of_forall (U := U ⊔ V) fun a b h hab ↦ hab.imp (hU a b h) (hV a b h)]
  by_cases haV : a ∈ V <;> by_cases haU : a ∈ U <;> simp [haU, haV]

/-- **Additivity**: `Res_{U ∪ V} = Res_U + Res_V` for disjoint clopen subsets `U`, `V` of
`ℤ_p`. -/
theorem res_sup_of_disjoint {U V : Clopens ℤ_[p]} (h : Disjoint U V) :
    D.res (U ⊔ V) = D.res U + D.res V := by
  rw [← res_sup_add_res_inf, h.eq_bot, res_bot, add_zero]

/-- **Additivity over finite disjoint unions**: restriction to a finite union of pairwise disjoint
clopen subsets of `ℤ_p` is the sum of the restrictions. -/
theorem res_finset_sup {ι : Type*} {s : Finset ι} {U : ι → Clopens ℤ_[p]}
    (h : (s : Set ι).PairwiseDisjoint U) : D.res (s.sup U) = ∑ i ∈ s, D.res (U i) :=
  h.map_finset_sup D.res D.res_bot fun _ _ ↦ D.res_sup_of_disjoint

/-- **`g Res_U = Res_{gU} g`** for `g ∈ P(ℤ_p)` and a clopen subset `U` of `ℤ_p`. -/
theorem ρ_res_apply (g : AffineGroup ℤ_[p]) (U : Clopens ℤ_[p]) (z : M) :
    D.ρ g (D.res U z) = D.res (g • U) (D.ρ g z) := by
  classical
  obtain ⟨n₁, h₁⟩ := U.exists_forall_mem_of_toZModPow_eq
  obtain ⟨n₂, h₂⟩ := (g • U).exists_forall_mem_of_toZModPow_eq
  refine LinearMap.congr_fun
    (D.linearMap_ext_resBall (f := D.ρ g ∘ₗ D.res U) (g := D.res (g • U) ∘ₗ D.ρ g) (max n₁ n₂)
      fun a z ↦ ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    D.res_resBall_apply_of_forall (h₁ _ (le_max_left _ _)), ρ_resBall_apply,
    D.res_resBall_apply_of_forall (h₂ _ (le_max_right _ _)),
    apply_ite (D.ρ g), map_zero, ρ_resBall_apply]
  simp only [Clopens.smul_mem_smul_iff]

/-- **`ψ Res_U = Res_{p⁻¹U ∩ ℤ_p} ψ`** for a clopen subset `U` of `ℤ_p`. -/
theorem ψ_res_apply (U : Clopens ℤ_[p]) (z : M) :
    D.ψ (D.res U z) = D.res (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))) (D.ψ z) := by
  classical
  obtain ⟨n₁, h₁⟩ := U.exists_forall_mem_of_toZModPow_eq
  obtain ⟨n₂, h₂⟩ := (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))).exists_forall_mem_of_toZModPow_eq
  refine LinearMap.congr_fun (D.linearMap_ext_resBall (f := D.ψ ∘ₗ D.res U)
    (g := D.res (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))) ∘ₗ D.ψ) (max n₁ n₂ + 1)
      fun a z ↦ ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.res_resBall_apply_of_forall (h₁ _ (by omega)),
    apply_ite D.ψ, map_zero]
  by_cases ha : IsUnit a
  · rw [ψ_resBall_succ_apply_of_isUnit D _ ha, map_zero, ite_self]
  · obtain ⟨b, rfl⟩ := PadicInt.not_isUnit_iff_dvd.1 ha
    rw [ψ_resBall_succ_mul_apply, D.res_resBall_apply_of_forall (h₂ _ (by omega))]
    simp only [Clopens.mem_comap, ContinuousMap.coe_mulLeft]

/-- **`φ Res_{p⁻¹U ∩ ℤ_p} = Res_U φ`** for a clopen subset `U` of `ℤ_p`. -/
theorem φ_res_comap_apply (U : Clopens ℤ_[p]) (z : M) :
    D.φ (D.res (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))) z) = D.res U (D.φ z) := by
  classical
  obtain ⟨n₁, h₁⟩ := U.exists_forall_mem_of_toZModPow_eq
  obtain ⟨n₂, h₂⟩ := (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))).exists_forall_mem_of_toZModPow_eq
  refine LinearMap.congr_fun (D.linearMap_ext_resBall
    (f := D.φ ∘ₗ D.res (U.comap (ContinuousMap.mulLeft (p : ℤ_[p]))))
    (g := D.res U ∘ₗ D.φ) (max n₁ n₂) fun a z ↦ ?_) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, D.res_resBall_apply_of_forall (h₂ _ (by omega)),
    φ_resBall_apply, D.res_resBall_apply_of_forall (h₁ _ (by omega)), apply_ite D.φ, map_zero,
    φ_resBall_apply]
  simp only [Clopens.mem_comap, ContinuousMap.coe_mulLeft]

/-- **`Res_{ℤ_pˣ}`** is the sum of the restrictions to the nonzero residue classes modulo `p`. -/
theorem res_unitsClopen :
    D.res (PadicInt.unitsClopen p) = ∑ i ∈ Finset.Ico 1 p, D.resBall 1 (i : ℤ_[p]) := by
  classical
  have hU (a b : ℤ_[p]) (hab : PadicInt.toZModPow 1 a = PadicInt.toZModPow 1 b)
      (ha : a ∈ PadicInt.unitsClopen p) : b ∈ PadicInt.unitsClopen p := by
    rw [PadicInt.mem_unitsClopen, ← not_not (a := IsUnit _), PadicInt.not_isUnit_iff_dvd] at ha ⊢
    rw [PadicInt.toZModPow_eq_iff_dvd_sub, pow_one] at hab
    exact fun hb ↦ ha ((dvd_sub_right hb).1 hab)
  rw [D.res_eq_sum hU]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, PadicInt.mem_unitsClopen,
    PadicInt.isUnit_natCast_iff, pow_one, and_comm, Nat.one_le_iff_ne_zero]
  refine and_congr_left fun hi ↦ not_congr ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h hi, ?_⟩
  rintro rfl
  exact dvd_zero p

/-- **`M ⊠ ℤ_pˣ = M^{ψ = 0}`**: the image of the restriction to `ℤ_pˣ` is the kernel of `ψ`. -/
theorem range_res_unitsClopen :
    LinearMap.range (D.res (PadicInt.unitsClopen p)) = LinearMap.ker D.ψ := by
  rw [res_unitsClopen, range_sum_Ico_resBall_one]

/-- If addition on `M`, the operators `φ` and `ψ` and the translations `u(b)`, `b ∈ ℤ_p`, are
continuous, then restriction to a clopen subset of `ℤ_p` is continuous. -/
theorem continuous_res [TopologicalSpace M] [ContinuousAdd M] (hφ : Continuous D.φ)
    (hψ : Continuous D.ψ) (hρ : ∀ b : ℤ_[p], Continuous (D.ρ ⟨.ofAdd b, 1⟩))
    (U : Clopens ℤ_[p]) : Continuous (D.res U) := by
  simp only [res, LinearMap.coe_sum, Finset.sum_fn]
  exact continuous_finsetSum _ fun i _ ↦ D.continuous_resBall hφ hψ hρ _ _

/-! ### Restriction on `M ⊠ ℚ_p` to a clopen subset of `ℚ_p` -/

/-- **Restriction to a clopen subset `U` of `ℚ_p`** on `M ⊠ ℚ_p`: the `n`-th coordinate of
`Res_U(x)` is the restriction of `x_n` to `p^n U ∩ ℤ_p`
(`TauCeti.MirabolicPhiPsiModule.coe_resQp_apply`). Every compact open subset `K` of `ℚ_p` is
clopen, and `Res_K` is `D.resQp K.toClopens`. -/
def resQp (U : Clopens ℚ_[p]) : D.boxtimesQp →ₗ[R] D.boxtimesQp :=
  (LinearEquiv.ofEq _ _ D.boxtimesQp_eq_inverseLimit).symm ∘ₗ Module.End.inverseLimitLift D.ψ
    (fun n ↦ D.res (U.padicIntTrace n) ∘ₗ
      LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ M) n ∘ₗ D.boxtimesQp.subtype)
    fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
      rw [ψ_res_apply, Clopens.comap_mulLeft_padicIntTrace_succ,
        MirabolicPsiModule.ψ_boxtimesQp_coe_succ]

/-- **The coordinates of `Res_U(x)`**: the `n`-th coordinate of `Res_U(x)` is `Res_V(x_n)` for
`V = p^n U ∩ ℤ_p`. -/
@[simp]
theorem coe_resQp_apply (U : Clopens ℚ_[p]) (x : D.boxtimesQp) (n : ℕ) :
    (D.resQp U x : ℕ → M) n = D.res (U.padicIntTrace n) ((x : ℕ → M) n) := by
  rw [resQp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, Module.End.coe_inverseLimitLift]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]

/-- Restriction to the empty set is zero. -/
@[simp]
theorem resQp_bot : D.resQp ⊥ = 0 := by
  ext x n : 3
  rw [coe_resQp_apply, Clopens.padicIntTrace_bot, res_bot]
  rfl

/-- Restriction to `ℚ_p` is the identity. -/
@[simp]
theorem resQp_top : D.resQp ⊤ = LinearMap.id := by
  ext x n : 3
  rw [coe_resQp_apply, Clopens.padicIntTrace_top, res_top]
  rfl

/-- **`Res_U Res_V = Res_{U ∩ V}`** for clopen subsets `U`, `V` of `ℚ_p`. -/
@[simp]
theorem resQp_resQp_apply (U V : Clopens ℚ_[p]) (x : D.boxtimesQp) :
    D.resQp U (D.resQp V x) = D.resQp (U ⊓ V) x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [coe_resQp_apply, coe_resQp_apply, coe_resQp_apply, res_res_apply, Clopens.padicIntTrace_inf]

/-- Restriction is modular: `Res_{U ∪ V} + Res_{U ∩ V} = Res_U + Res_V`. -/
theorem resQp_sup_add_resQp_inf (U V : Clopens ℚ_[p]) :
    D.resQp (U ⊔ V) + D.resQp (U ⊓ V) = D.resQp U + D.resQp V := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, coe_resQp_apply,
    Clopens.padicIntTrace_sup, Clopens.padicIntTrace_inf]
  exact LinearMap.congr_fun (D.res_sup_add_res_inf _ _) _

/-- **Additivity**: `Res_{U ∪ V} = Res_U + Res_V` for disjoint clopen subsets `U`, `V` of
`ℚ_p`. -/
theorem resQp_sup_of_disjoint {U V : Clopens ℚ_[p]} (h : Disjoint U V) :
    D.resQp (U ⊔ V) = D.resQp U + D.resQp V := by
  rw [← resQp_sup_add_resQp_inf, h.eq_bot, resQp_bot, add_zero]

/-- **Additivity over finite disjoint unions**: restriction to a finite union of pairwise disjoint
clopen subsets of `ℚ_p` is the sum of the restrictions. With
`TauCeti.MirabolicPhiPsiModule.resQp_closedBall_apply`, this computes `Res_U` from any
decomposition of `U` into finitely many disjoint balls. -/
theorem resQp_finset_sup {ι : Type*} {s : Finset ι} {U : ι → Clopens ℚ_[p]}
    (h : (s : Set ι).PairwiseDisjoint U) : D.resQp (s.sup U) = ∑ i ∈ s, D.resQp (U i) :=
  h.map_finset_sup D.resQp D.resQp_bot fun _ _ ↦ D.resQp_sup_of_disjoint

/-- If `φ^m g φ^{-l} = h` for some `h ∈ P(ℤ_p)`, then `h` carries `p^l U ∩ ℤ_p` to
`p^m (g U) ∩ ℤ_p`. -/
private theorem smul_padicIntTrace {g : AffineGroup ℚ_[p]} {m l : ℕ} {h : AffineGroup ℤ_[p]}
    (hh : map PadicInt.Coe.ringHom h = padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹)
    (U : Clopens ℚ_[p]) : h • U.padicIntTrace l = (g • U).padicIntTrace m := by
  have hφ (k : ℕ) (y : ℚ_[p]) : ((p : ℚ_[p]) ^ k)⁻¹ * y = (padicPhi p ^ k)⁻¹ • y := by
    rw [eq_inv_smul_iff, padicPhi_pow_smul, mul_inv_cancel_left₀
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  refine SetLike.ext fun y ↦ ?_
  have hy : ((h⁻¹ • y : ℤ_[p]) : ℚ_[p]) = (map PadicInt.Coe.ringHom h)⁻¹ • (y : ℚ_[p]) := by
    rw [← map_inv]
    simpa using (AffineGroup.map_smul PadicInt.Coe.ringHom h⁻¹ y).symm
  rw [Clopens.mem_smul_iff_inv_smul_mem, Clopens.mem_padicIntTrace, Clopens.mem_padicIntTrace,
    Clopens.mem_smul_iff_inv_smul_mem, hy, hφ, hφ, hh, smul_smul, smul_smul]
  congr! 2
  group

/-- **`g Res_U = Res_{gU} g`** for every `g ∈ P(ℚ_p)` and every clopen subset `U` of `ℚ_p`. -/
theorem boxtimesRep_resQp_apply (g : AffineGroup ℚ_[p]) (U : Clopens ℚ_[p]) (x : D.boxtimesQp) :
    D.boxtimesRep g (D.resQp U x) = D.resQp (g • U) (D.boxtimesRep g x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, l, h, hnm, hh⟩ := exists_map_eq_padicPhi_pow_mul_mul_inv_pow g n
  rw [MirabolicPsiModule.boxtimesRep_apply_coe g _ hnm hh,
    ← MirabolicPsiModule.ψ_pow_sub_boxtimesQp_coe (D.resQp (g • U) _) hnm, coe_resQp_apply,
    coe_resQp_apply, MirabolicPsiModule.boxtimesRep_apply_coe_of_eq g x hh, ρ_res_apply,
    smul_padicIntTrace hh]

/-- **Restriction to `ℤ_p`** is `Res_{ℤ_p}(x) = ι(x₀)`. -/
@[simp]
theorem resQp_closedBall_zero_one :
    D.resQp (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens = D.resZp := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  have hV : (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens.padicIntTrace n =
      PadicInt.residueClopen n (PadicInt.toZModPow n 0) := SetLike.ext fun y ↦ by
    rw [Clopens.mem_padicIntTrace, PadicInt.mem_residueClopen,
      ← PadicInt.dist_le_pow_iff_toZModPow_eq, dist_zero_right, ← SetLike.mem_coe,
      CompactOpens.coe_toClopens, CompactOpens.coe_closedBall, mem_closedBall_zero_iff,
      ← zpow_natCast, ← zpow_neg, Padic.norm_p_zpow_mul_le_one_iff, PadicInt.norm_coe]
  rw [coe_resQp_apply, hV, res_residueClopen, resZp_apply, coe_toBoxtimesQp_apply,
    ← MirabolicPsiModule.ψ_pow_boxtimesQp_coe_add x 0 n, zero_add]
  simp [resBall_apply]

/-- **Restriction to the ball `a + p^m ℤ_p` of `ℚ_p`** is the transport `g Res_{ℤ_p} g⁻¹` of
`Res_{ℤ_p}` by `g = u(a) φ^m`, which maps `ℤ_p` onto `a + p^m ℤ_p`. -/
theorem resQp_closedBall_apply (a : ℚ_[p]) (m : ℤ) (x : D.boxtimesQp) :
    D.resQp (CompactOpens.closedBall (r := (p : ℝ) ^ (-m)) a
        (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne').toClopens x =
      D.boxtimesRep (SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m)
        (D.resZp (D.boxtimesRep (SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m)⁻¹ x)) := by
  set g : AffineGroup ℚ_[p] := SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m with hg
  have hp' : (0 : ℝ) < (p : ℝ) ^ (-m) := zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have hU : (CompactOpens.closedBall a hp'.ne').toClopens =
      g • (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens := by
    have hy (y : ℚ_[p]) : g • y = a + (p : ℚ_[p]) ^ m * y := by
      rw [hg, mul_smul, smul_def, smul_def, coe_padicPhi_zpow_right, padicPhi_zpow_left]
      simp
    refine SetLike.ext fun y ↦ ?_
    obtain ⟨z, rfl⟩ := MulAction.surjective g y
    rw [Clopens.smul_mem_smul_iff, ← SetLike.mem_coe, ← SetLike.mem_coe]
    simp [hy, norm_mul, -zpow_neg, hp']
  rw [hU, ← resQp_closedBall_zero_one, boxtimesRep_resQp_apply,
    ← mul_apply_eq_comp (D.boxtimesRep g), ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **Restriction of `ι(z)`**: if `V = U ∩ ℤ_p`, then `Res_U(ι(z)) = ι(Res_V(z))`. -/
theorem resQp_toBoxtimesQp {U : Clopens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hV : ∀ y : ℤ_[p], y ∈ V ↔ (y : ℚ_[p]) ∈ U) (z : M) :
    D.resQp U (D.toBoxtimesQp z) = D.toBoxtimesQp (D.res V z) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [coe_resQp_apply, coe_toBoxtimesQp_apply, coe_toBoxtimesQp_apply]
  induction n with
  | zero =>
    rw [pow_zero, one_apply_eq_self, one_apply_eq_self,
      show U.padicIntTrace 0 = V from SetLike.ext fun y ↦ by
        rw [Clopens.mem_padicIntTrace, hV, pow_zero, inv_one, one_mul]]
  | succ n ih =>
    rw [pow_succ' D.φ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih, ← φ_res_comap_apply,
      Clopens.comap_mulLeft_padicIntTrace_succ]

/-- If addition on `M`, the operators `φ` and `ψ` and the translations `u(b)`, `b ∈ ℤ_p`, are
continuous, then `Res_U` is continuous on `M ⊠ ℚ_p`, with the topology induced from the product
topology on sequences. -/
theorem continuous_resQp [TopologicalSpace M] [ContinuousAdd M] (hφ : Continuous D.φ)
    (hψ : Continuous D.ψ) (hρ : ∀ b : ℤ_[p], Continuous (D.ρ ⟨.ofAdd b, 1⟩))
    (U : Clopens ℚ_[p]) : Continuous (D.resQp U) :=
  continuous_induced_rng.mpr <| continuous_pi fun n ↦ by
    simp only [Function.comp_apply, coe_resQp_apply]
    exact (D.continuous_res hφ hψ hρ _).comp ((continuous_apply n).comp continuous_subtypeVal)

/-! ### The submodules `M ⊠ U` -/

/-- The submodule `M ⊠ U` of `M ⊠ ℚ_p` for a clopen subset `U` of `ℚ_p`: the image of `Res_U`. -/
def boxtimes (U : Clopens ℚ_[p]) : Submodule R D.boxtimesQp :=
  LinearMap.range (D.resQp U)

/-- The image of `Res_U` is `M ⊠ U`. -/
theorem range_resQp (U : Clopens ℚ_[p]) : LinearMap.range (D.resQp U) = D.boxtimes U :=
  (rfl)

/-- An element of `M ⊠ ℚ_p` lies in `M ⊠ U` exactly when `Res_U` fixes it. -/
theorem mem_boxtimes_iff {U : Clopens ℚ_[p]} {x : D.boxtimesQp} :
    x ∈ D.boxtimes U ↔ D.resQp U x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  rw [resQp_resQp_apply, inf_idem]

/-- `Res_U` takes values in `M ⊠ U`. -/
@[simp]
theorem resQp_mem_boxtimes (U : Clopens ℚ_[p]) (x : D.boxtimesQp) : D.resQp U x ∈ D.boxtimes U :=
  LinearMap.mem_range_self _ x

/-- **`Res_U` is a projection of `M ⊠ ℚ_p` onto `M ⊠ U`.** -/
theorem isProj_resQp (U : Clopens ℚ_[p]) : LinearMap.IsProj (D.boxtimes U) (D.resQp U) where
  map_mem := D.resQp_mem_boxtimes U
  map_id _ := D.mem_boxtimes_iff.1

/-- `M ⊠ ∅ = 0`. -/
@[simp]
theorem boxtimes_bot : D.boxtimes ⊥ = ⊥ := by
  rw [← range_resQp, resQp_bot, LinearMap.range_zero]

/-- `M ⊠ U` for `U = ℚ_p` is all of `M ⊠ ℚ_p`. -/
@[simp]
theorem boxtimes_top : D.boxtimes ⊤ = ⊤ := by
  rw [← range_resQp, resQp_top, LinearMap.range_id]

/-- `M ⊠ U` for `U = ℤ_p` is the image `M ⊠ ℤ_p` of `ι`. -/
@[simp]
theorem boxtimes_closedBall_zero_one :
    D.boxtimes (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens = D.boxtimesZp := by
  rw [← range_resQp, resQp_closedBall_zero_one, D.isProj_resZp.range]

/-- `M ⊠ (U ∩ V) = (M ⊠ U) ∩ (M ⊠ V)`. -/
@[simp]
theorem boxtimes_inf (U V : Clopens ℚ_[p]) :
    D.boxtimes (U ⊓ V) = D.boxtimes U ⊓ D.boxtimes V := by
  ext x
  rw [Submodule.mem_inf, mem_boxtimes_iff, mem_boxtimes_iff, mem_boxtimes_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by rw [← resQp_resQp_apply, h.2, h.1]⟩ <;> rw [← h]
  · rw [resQp_resQp_apply, ← inf_assoc, inf_idem]
  · rw [resQp_resQp_apply, inf_left_comm, inf_idem]

/-- `M ⊠ U` grows with `U`. -/
theorem boxtimes_mono : Monotone D.boxtimes := fun U V h ↦ by
  rw [← inf_eq_left.2 h, boxtimes_inf]
  exact inf_le_right

/-- `M ⊠ (U ∪ V) = (M ⊠ U) + (M ⊠ V)`. -/
@[simp]
theorem boxtimes_sup (U V : Clopens ℚ_[p]) :
    D.boxtimes (U ⊔ V) = D.boxtimes U ⊔ D.boxtimes V := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (D.boxtimes_mono le_sup_left) (D.boxtimes_mono le_sup_right))
  rw [mem_boxtimes_iff, ← sup_sdiff_self_right, D.resQp_sup_of_disjoint disjoint_sdiff_self_right,
    LinearMap.add_apply] at hx
  rw [← hx]
  exact Submodule.add_mem_sup (D.resQp_mem_boxtimes U x)
    (D.boxtimes_mono sdiff_le (D.resQp_mem_boxtimes _ x))

/-- **`M ⊠ U` for `U ⊆ ℤ_p`** is the image under `ι` of the image of `Res_U` on `M`. -/
theorem boxtimes_eq_map_range_res {U : Clopens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hU : ∀ x ∈ U, ‖x‖ ≤ 1) (hV : ∀ y : ℤ_[p], y ∈ V ↔ (y : ℚ_[p]) ∈ U) :
    D.boxtimes U = (LinearMap.range (D.res V)).map D.toBoxtimesQp := by
  have hle : U ≤ (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens := fun x hx ↦ by
    simpa [← SetLike.mem_coe] using hU x hx
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · refine ⟨_, LinearMap.mem_range_self _ ((x : ℕ → M) 0), ?_⟩
    rw [← D.resQp_toBoxtimesQp hV, ← resZp_apply, ← resQp_closedBall_zero_one, resQp_resQp_apply,
      inf_eq_left.2 hle, ← mem_boxtimes_iff]
    exact hx
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [← D.resQp_toBoxtimesQp hV]
    exact D.resQp_mem_boxtimes U _

/-- `M ⊠ U` and `M ⊠ V` are independent when `U` and `V` are disjoint. -/
theorem disjoint_boxtimes {U V : Clopens ℚ_[p]} (h : Disjoint U V) :
    Disjoint (D.boxtimes U) (D.boxtimes V) := by
  rw [disjoint_iff, ← boxtimes_inf, h.eq_bot, boxtimes_bot]

/-- **`g (M ⊠ U) = M ⊠ gU`** for every `g ∈ P(ℚ_p)`. -/
theorem map_boxtimesRep_boxtimes (g : AffineGroup ℚ_[p]) (U : Clopens ℚ_[p]) :
    (D.boxtimes U).map (D.boxtimesRep g) = D.boxtimes (g • U) := by
  rw [← range_resQp, ← range_resQp]
  exact (D.resQp U).map_range_eq_range_of_comp_eq (D.boxtimesRep.apply_bijective g).surjective
    (LinearMap.ext fun x ↦ (D.boxtimesRep_resQp_apply g U x).symm)

end MirabolicPhiPsiModule

end TauCeti
