/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Clopens
public import TauCeti.NumberTheory.Padics.MirabolicPsiModule.CompactOpen
public import TauCeti.Topology.MetricSpace.Ultra.CompactOpens
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.Order.Disjoint

/-!
# Restriction to clopen subsets of `ℚ_p` on `M ⊠ ℚ_p`

Let `M` be a `(P(ℤ_p), φ, ψ)`-module (`TauCeti.MirabolicPhiPsiModule`). This file attaches to every
clopen subset `U` of `ℚ_p` an endomorphism `Res_U` of `M ⊠ ℚ_p`, whose image is the submodule
`M ⊠ U`, and proves Colmez's rules of calculus: `Res_U Res_V = Res_{U ∩ V}`, additivity for
disjoint unions and `g Res_U = Res_{gU} g` for every `g ∈ P(ℚ_p)`.

The coordinate `x_n` of `x ∈ M ⊠ ℚ_p` plays the role of the restriction of `x` to `p^{-n} ℤ_p`,
transported to `ℤ_p` by `x ↦ p^n x`, so the `n`-th coordinate of `Res_U(x)` is `Res_V(x_n)` for
`V = p^n U ∩ ℤ_p` (`TopologicalSpace.Clopens.padicIntTrace`), where `Res_V` is the restriction on
`M` to a clopen subset of `ℤ_p` (`TauCeti.MirabolicPhiPsiModule.resClopen`). For `U = a + p^m ℤ_p`
this is the transport of `Res_{ℤ_p}` by `u(a) φ^m`, so for compact `U` it is the sum of such
transports over any finite partition of `U` into balls.

Clopen subsets include `ℚ_p` itself and the complements of compact open subsets. Every compact open
subset `K` of `ℚ_p` is clopen, through `TopologicalSpace.CompactOpens.toClopens`, and there `Res_K`
is the operator `TauCeti.MirabolicPhiPsiModule.resCompactOpen`. Translates `g • U` are taken for the
pointwise action of the affine group on clopen subsets.

## Main definitions

* `TauCeti.MirabolicPhiPsiModule.resQp`: `Res_U` on `M ⊠ ℚ_p`, for a clopen subset `U` of `ℚ_p`.
* `TauCeti.MirabolicPhiPsiModule.boxtimes`: the submodule `M ⊠ U` of `M ⊠ ℚ_p`.

## Main results

* `TauCeti.MirabolicPhiPsiModule.coe_resQp_apply`: the coordinates of `Res_U(x)`.
* `TauCeti.MirabolicPhiPsiModule.resQp_resQp_apply`,
  `TauCeti.MirabolicPhiPsiModule.resQp_finset_sup`,
  `TauCeti.MirabolicPhiPsiModule.boxtimesRep_resQp_apply`: the rules `Res_U Res_V = Res_{U ∩ V}`,
  additivity for finite disjoint unions and `g Res_U = Res_{gU} g` on `M ⊠ ℚ_p`.
* `TauCeti.MirabolicPhiPsiModule.resQp_closedBall_apply`: `Res_U` for a ball `U` of `ℚ_p` is a
  transport of `Res_{ℤ_p}`.
* `TauCeti.MirabolicPhiPsiModule.resQp_toClopens`: for compact open subsets, `Res_U` is
  `TauCeti.MirabolicPhiPsiModule.resCompactOpen`.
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

/-! ### Restriction on `M ⊠ ℚ_p` to a clopen subset of `ℚ_p` -/

/-- **Restriction to a clopen subset `U` of `ℚ_p`** on `M ⊠ ℚ_p`: the `n`-th coordinate of
`Res_U(x)` is the restriction of `x_n` to `p^n U ∩ ℤ_p`
(`TauCeti.MirabolicPhiPsiModule.coe_resQp_apply`). Every compact open subset `K` of `ℚ_p` is
clopen, and `Res_K` is `TauCeti.MirabolicPhiPsiModule.resCompactOpen`
(`TauCeti.MirabolicPhiPsiModule.resQp_toClopens`). -/
def resQp (U : Clopens ℚ_[p]) : D.boxtimesQp →ₗ[R] D.boxtimesQp :=
  (LinearEquiv.ofEq _ _ D.boxtimesQp_eq_inverseLimit).symm ∘ₗ Module.End.inverseLimitLift D.ψ
    (fun n ↦ D.resClopen (U.padicIntTrace n) ∘ₗ
      LinearMap.proj (R := R) (φ := fun _ : ℕ ↦ M) n ∘ₗ D.boxtimesQp.subtype)
    fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
      rw [ψ_resClopen_apply, Clopens.comap_mulLeft_padicIntTrace_succ,
        MirabolicPsiModule.ψ_boxtimesQp_coe_succ]

/-- **The coordinates of `Res_U(x)`**: the `n`-th coordinate of `Res_U(x)` is `Res_V(x_n)` for
`V = p^n U ∩ ℤ_p`. -/
@[simp]
theorem coe_resQp_apply (U : Clopens ℚ_[p]) (x : D.boxtimesQp) (n : ℕ) :
    (D.resQp U x : ℕ → M) n = D.resClopen (U.padicIntTrace n) ((x : ℕ → M) n) := by
  rw [resQp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply, Module.End.coe_inverseLimitLift]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]

/-- Restriction to the empty set is zero. -/
@[simp]
theorem resQp_bot : D.resQp ⊥ = 0 := by
  ext x n : 3
  rw [coe_resQp_apply, Clopens.padicIntTrace_bot, resClopen_bot]
  simp only [LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]

/-- Restriction to `ℚ_p` is the identity. -/
@[simp]
theorem resQp_top : D.resQp ⊤ = LinearMap.id := by
  ext x n : 3
  rw [coe_resQp_apply, Clopens.padicIntTrace_top, resClopen_top]
  simp only [LinearMap.id_apply]

/-- **`Res_U Res_V = Res_{U ∩ V}`** for clopen subsets `U`, `V` of `ℚ_p`. -/
@[simp]
theorem resQp_resQp_apply (U V : Clopens ℚ_[p]) (x : D.boxtimesQp) :
    D.resQp U (D.resQp V x) = D.resQp (U ⊓ V) x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  simp only [coe_resQp_apply, resClopen_resClopen_apply, Clopens.padicIntTrace_inf]

/-- Restriction is modular: `Res_{U ∪ V} + Res_{U ∩ V} = Res_U + Res_V`. -/
theorem resQp_sup_add_resQp_inf (U V : Clopens ℚ_[p]) :
    D.resQp (U ⊔ V) + D.resQp (U ⊓ V) = D.resQp U + D.resQp V := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, coe_resQp_apply,
    Clopens.padicIntTrace_sup, Clopens.padicIntTrace_inf]
  exact LinearMap.congr_fun (D.resClopen_sup_add_resClopen_inf _ _) _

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

/-- **`g Res_U = Res_{gU} g`** for every `g ∈ P(ℚ_p)` and every clopen subset `U` of `ℚ_p`. -/
theorem boxtimesRep_resQp_apply (g : AffineGroup ℚ_[p]) (U : Clopens ℚ_[p]) (x : D.boxtimesQp) :
    D.boxtimesRep g (D.resQp U x) = D.resQp (g • U) (D.boxtimesRep g x) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨m, l, h, hnm, hh⟩ := exists_map_eq_padicPhi_pow_mul_mul_inv_pow g n
  rw [MirabolicPsiModule.boxtimesRep_apply_coe g _ hnm hh,
    ← MirabolicPsiModule.ψ_pow_sub_boxtimesQp_coe (D.resQp (g • U) _) hnm, coe_resQp_apply,
    coe_resQp_apply, MirabolicPsiModule.boxtimesRep_apply_coe_of_eq g x hh, ρ_resClopen_apply,
    U.smul_padicIntTrace hh]

/-- **Restriction to `ℤ_p`** is `Res_{ℤ_p}(x) = ι(x₀)`. -/
@[simp]
theorem resQp_closedBall_zero_one :
    D.resQp (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens = D.resZp := by
  refine LinearMap.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  rw [coe_resQp_apply, Clopens.padicIntTrace_closedBall_zero_one,
    ← map_zero (PadicInt.toZModPow n), resClopen_residueClopen_toZModPow, resZp_apply,
    coe_toBoxtimesQp_apply, ← MirabolicPsiModule.ψ_pow_boxtimesQp_coe_add x 0 n, zero_add]
  simp [resBall_apply]

/-- **Restriction to the ball `a + p^m ℤ_p` of `ℚ_p`** is the transport `g Res_{ℤ_p} g⁻¹` of
`Res_{ℤ_p}` by `g = u(a) φ^m`, which maps `ℤ_p` onto `a + p^m ℤ_p`. -/
theorem resQp_closedBall_apply (a : ℚ_[p]) (m : ℤ) (x : D.boxtimesQp) :
    D.resQp (CompactOpens.closedBall (r := (p : ℝ) ^ (-m)) a
        (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne').toClopens x =
      D.boxtimesRep (SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m)
        (D.resZp (D.boxtimesRep (SemidirectProduct.inl (.ofAdd a) * padicPhi p ^ m)⁻¹ x)) := by
  rw [← Clopens.smul_closedBall_zero_one, ← resQp_closedBall_zero_one, boxtimesRep_resQp_apply,
    Representation.self_inv_apply]

/-- **Restriction of `ι(z)`**: if `V = U ∩ ℤ_p`, then `Res_U(ι(z)) = ι(Res_V(z))`. -/
theorem resQp_toBoxtimesQp {U : Clopens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hV : ∀ y : ℤ_[p], y ∈ V ↔ (y : ℚ_[p]) ∈ U) (z : M) :
    D.resQp U (D.toBoxtimesQp z) = D.toBoxtimesQp (D.resClopen V z) := by
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [coe_resQp_apply, coe_toBoxtimesQp_apply, coe_toBoxtimesQp_apply]
  induction n with
  | zero =>
    have hV₀ : U.padicIntTrace 0 = V := SetLike.ext fun y ↦ by
      simp only [Clopens.mem_padicIntTrace, hV, pow_zero, inv_one, one_mul]
    simp only [pow_zero, one_apply_eq_self, hV₀]
  | succ n ih =>
    simp only [pow_succ' D.φ, mul_apply_eq_comp]
    rw [← ih, ← U.comap_mulLeft_padicIntTrace_succ n]
    exact LinearMap.congr_fun (D.resClopen_comp_φ (U.padicIntTrace (n + 1))) _

/-- **Restriction to a clopen subset of `ℤ_p`**: if `U ⊆ ℤ_p` and `V` is `U`, viewed as a clopen
subset of `ℤ_p`, then `Res_U(x) = ι(Res_V(x₀))`. -/
theorem resQp_apply_of_norm_le_one {U : Clopens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hU : ∀ x ∈ U, ‖x‖ ≤ 1) (hV : ∀ y : ℤ_[p], y ∈ V ↔ (y : ℚ_[p]) ∈ U) (x : D.boxtimesQp) :
    D.resQp U x = D.toBoxtimesQp (D.resClopen V ((x : ℕ → M) 0)) := by
  have hle : U ≤ (CompactOpens.closedBall (0 : ℚ_[p]) one_ne_zero).toClopens := fun x hx ↦ by
    simpa [← SetLike.mem_coe] using hU x hx
  rw [← D.resQp_toBoxtimesQp hV, ← resZp_apply, ← resQp_closedBall_zero_one, resQp_resQp_apply,
    inf_eq_left.2 hle]

/-- **Compatibility with compact open subsets**: for a compact open subset `K` of `ℚ_p`, regarded
as a clopen subset, `Res_K` is `TauCeti.MirabolicPhiPsiModule.resCompactOpen`. -/
theorem resQp_toClopens (K : CompactOpens ℚ_[p]) : D.resQp K.toClopens = D.resCompactOpen K := by
  -- Both sides are equivariant, so we may move `K` into `ℤ_p`, where both are `ι(Res_V(x₀))`.
  obtain ⟨k, hk⟩ := exists_forall_norm_padicPhi_pow_smul_le_one K.isCompact
  set g : AffineGroup ℚ_[p] := padicPhi p ^ k
  have hgK (y : ℚ_[p]) (hy : y ∈ g • K) : ‖y‖ ≤ 1 := by
    simpa only [smul_inv_smul] using hk _ (CompactOpens.mem_smul_iff_inv_smul_mem.1 hy)
  have hmem (y : ℚ_[p]) : y ∈ (g • K).toClopens ↔ y ∈ g • K := by
    rw [← SetLike.mem_coe, CompactOpens.coe_toClopens, SetLike.mem_coe]
  have hV (y : ℤ_[p]) : y ∈ padicIntPreimage 1 (g • K) ↔ (y : ℚ_[p]) ∈ g • K := by
    rw [mem_padicIntPreimage, one_smul]
  refine LinearMap.ext fun x ↦ (D.boxtimesRep.apply_bijective g).injective ?_
  rw [boxtimesRep_resQp_apply, ← CompactOpens.toClopens_smul,
    D.resQp_apply_of_norm_le_one (fun y hy ↦ hgK y ((hmem y).1 hy))
      (fun y ↦ (hV y).trans (hmem _).symm),
    ← D.resCompactOpen_apply_of_norm_le_one hgK hV, ← LinearMap.comp_apply (f := D.boxtimesRep g),
    boxtimesRep_comp_resCompactOpen, LinearMap.comp_apply]

/-- If addition on `M`, the operators `φ` and `ψ` and the translations `u(b)`, `b ∈ ℤ_p`, are
continuous, then `Res_U` is continuous on `M ⊠ ℚ_p`, with the topology induced from the product
topology on sequences. -/
theorem continuous_resQp [TopologicalSpace M] [ContinuousAdd M] (hφ : Continuous D.φ)
    (hψ : Continuous D.ψ) (hρ : ∀ b : ℤ_[p], Continuous (D.ρ ⟨.ofAdd b, 1⟩))
    (U : Clopens ℚ_[p]) : Continuous (D.resQp U) :=
  continuous_induced_rng.mpr <| continuous_pi fun n ↦ by
    simp only [Function.comp_apply, coe_resQp_apply]
    exact (D.continuous_resClopen hφ hψ hρ _).comp ((continuous_apply n).comp continuous_subtypeVal)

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
  simp only [Submodule.mem_inf, mem_boxtimes_iff]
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
theorem boxtimes_eq_map_range_resClopen {U : Clopens ℚ_[p]} {V : Clopens ℤ_[p]}
    (hU : ∀ x ∈ U, ‖x‖ ≤ 1) (hV : ∀ y : ℤ_[p], y ∈ V ↔ (y : ℚ_[p]) ∈ U) :
    D.boxtimes U = (LinearMap.range (D.resClopen V)).map D.toBoxtimesQp := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · refine ⟨_, LinearMap.mem_range_self _ ((x : ℕ → M) 0), ?_⟩
    rw [← D.resQp_apply_of_norm_le_one hU hV, ← mem_boxtimes_iff]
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
