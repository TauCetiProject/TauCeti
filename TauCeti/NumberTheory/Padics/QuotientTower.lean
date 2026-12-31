/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti AI contributors
-/
module

public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Profinite.QuotientTower
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The congruence towers of `ℤ_pˣ` and `ℤ_p`

The reductions modulo `p ^ n` present both the units `ℤ_pˣ` and the additive group `ℤ_p` as
towers of finite quotients (`TauCeti.FiniteQuotientTower`).

* `TauCeti.FiniteQuotientTower.unitTower p`: the reductions
  `PadicInt.unitsToZModPow n : ℤ_pˣ → (ℤ/p^nℤ)ˣ` with transition maps `ZMod.unitsMap`. Its
  kernels are the principal unit groups `U^(n) = 1 + p^n ℤ_p` (`ker_unitTower`).
* `TauCeti.FiniteQuotientTower.padicTower p`: the truncations `PadicInt.toZModPow n` of `ℤ_p`,
  written multiplicatively as homomorphisms `Multiplicative ℤ_p → Multiplicative (ℤ/p^nℤ)` (the
  form in which `ℤ_p` is a group for convolution and for the completed group algebra), with
  transition maps the reductions `ZMod.castHom`.

Both towers include `p = 2` and the trivial level `n = 0`.

Every locally constant function on `ℤ_p` factors through one of the truncations
(`IsLocallyConstant.exists_comp_toZModPow_eq`); in particular every clopen subset of `ℤ_p` is a
union of residue classes modulo some `p ^ n` (`IsClopen.exists_toZModPow_preimage_eq`), hence
modulo `p ^ m` for all large `m` (`TopologicalSpace.Clopens.exists_forall_mem_of_toZModPow_eq`).

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Ann. Math. Qué.
  (2024), Remarks 3.11–3.12 and Proposition 3.16.
-/

public section

namespace TauCeti

namespace FiniteQuotientTower

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The units -/

/-- The **congruence tower of `ℤ_pˣ`**: the reductions `ℤ_pˣ → (ℤ/p^nℤ)ˣ` modulo `p ^ n`, with
the reductions `(ℤ/p^nℤ)ˣ → (ℤ/p^mℤ)ˣ` for `m ≤ n` as transition maps. -/
noncomputable def unitTower : FiniteQuotientTower ℤ_[p]ˣ fun n ↦ (ZMod (p ^ n))ˣ where
  q := PadicInt.unitsToZModPow
  surjective_q := PadicInt.unitsToZModPow_surjective
  t h := ZMod.unitsMap (pow_dvd_pow p h)
  t_q _ := PadicInt.unitsMap_unitsToZModPow _
  separates {u} hu := by
    by_contra! h
    refine hu ((Subgroup.mem_bot).mp ?_)
    rw [← iInf_unitsPrincipal_eq_bot (p := p), Subgroup.mem_iInf]
    exact fun n ↦ unitsToZModPow_eq_one_iff.mp (h n)

variable {p}

/-- The projections of the congruence tower of `ℤ_pˣ` are the reductions modulo `p ^ n`. -/
@[simp]
theorem unitTower_q (n : ℕ) : (unitTower p).q n = PadicInt.unitsToZModPow n :=
  (rfl)

/-- The transition maps of the congruence tower of `ℤ_pˣ` are the reductions of units. -/
@[simp]
theorem unitTower_t {m n : ℕ} (h : m ≤ n) :
    (unitTower p).t h = ZMod.unitsMap (pow_dvd_pow p h) :=
  (rfl)

/-- The kernels of the congruence tower of `ℤ_pˣ` are the principal unit groups
`U^(n) = 1 + p^n ℤ_p`. -/
theorem ker_unitTower (n : ℕ) : ((unitTower p).ker n : Subgroup ℤ_[p]ˣ) = unitsPrincipal p n :=
  (toSubgroup_ker _ n).trans (ker_unitsToZModPow p n)

/-- A unit lies in the `n`-th kernel of the congruence tower of `ℤ_pˣ` exactly when it is a
principal unit of level `n`. -/
theorem mem_ker_unitTower {n : ℕ} {u : ℤ_[p]ˣ} :
    u ∈ (unitTower p).ker n ↔ u ∈ unitsPrincipal p n :=
  (unitTower p).mem_ker.trans unitsToZModPow_eq_one_iff

/-! ### The additive group -/

variable (p) in
/-- The **congruence tower of `ℤ_p`**, written multiplicatively: the truncations
`ℤ_p → ℤ/p^nℤ` modulo `p ^ n`, with the reductions `ℤ/p^nℤ → ℤ/p^mℤ` for `m ≤ n` as transition
maps. -/
noncomputable def padicTower :
    FiniteQuotientTower (Multiplicative ℤ_[p]) fun n ↦ Multiplicative (ZMod (p ^ n)) where
  q n :=
    { toMonoidHom := AddMonoidHom.toMultiplicative (PadicInt.toZModPow n : ℤ_[p] →+* _)
      continuous_toFun := PadicInt.continuous_toZModPow n }
  surjective_q n := ZMod.ringHom_surjective (PadicInt.toZModPow n)
  t {m n} h := AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))
  t_q {m n} h x := PadicInt.cast_toZModPow m n h x.toAdd
  separates {x} hx := by
    by_contra! h
    refine hx (Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.mp fun n ↦ ?_))
    rw [toAdd_one, map_zero]
    -- The `n`-th projection is `toZModPow n` read through `Multiplicative`.
    exact congrArg Multiplicative.toAdd (h n)

/-- The projections of the congruence tower of `ℤ_p` are the truncations modulo `p ^ n`. -/
@[simp]
theorem padicTower_q_apply (n : ℕ) (x : Multiplicative ℤ_[p]) :
    ((padicTower p).q n x).toAdd = PadicInt.toZModPow n x.toAdd :=
  (rfl)

/-- The projections of the congruence tower of `ℤ_p` send `a ∈ ℤ_p` to its truncation modulo
`p ^ n`. -/
@[simp]
theorem padicTower_q_ofAdd (n : ℕ) (a : ℤ_[p]) :
    (padicTower p).q n (Multiplicative.ofAdd a) = Multiplicative.ofAdd (PadicInt.toZModPow n a) :=
  (rfl)

/-- The transition maps of the congruence tower of `ℤ_p` are the reductions `ZMod.cast`. -/
@[simp]
theorem padicTower_t_apply {m n : ℕ} (h : m ≤ n) (a : Multiplicative (ZMod (p ^ n))) :
    ((padicTower p).t h a).toAdd = ZMod.cast a.toAdd :=
  (rfl)

/-- The kernels of the congruence tower of `ℤ_p` are the ideals `p ^ n ℤ_p`. -/
theorem mem_ker_padicTower {n : ℕ} {x : Multiplicative ℤ_[p]} :
    x ∈ (padicTower p).ker n ↔ x.toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  rw [mem_ker, ← PadicInt.ker_toZModPow, RingHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff,
    padicTower_q_apply, toAdd_one]

end FiniteQuotientTower

end TauCeti

namespace IsLocallyConstant

variable {p : ℕ} [Fact p.Prime] {A : Type*}

/-- **Descent of locally constant functions on `ℤ_p`.** Every locally constant function on `ℤ_p`,
with values in any type, factors through truncation modulo `p ^ n` for some `n`. -/
theorem exists_comp_toZModPow_eq {f : ℤ_[p] → A} (hf : IsLocallyConstant f) :
    ∃ n, ∃ g : ZMod (p ^ n) → A, g ∘ PadicInt.toZModPow n = f := by
  obtain ⟨n, g, hg⟩ := (TauCeti.FiniteQuotientTower.padicTower p).exists_comp_q_eq
    (hf.comp_continuous continuous_toAdd)
  refine ⟨n, g ∘ Multiplicative.ofAdd, funext fun x ↦ ?_⟩
  simpa only [Function.comp_apply, TauCeti.FiniteQuotientTower.padicTower_q_ofAdd,
    toAdd_ofAdd] using congrFun hg (Multiplicative.ofAdd x)

end IsLocallyConstant

namespace IsClopen

variable {p : ℕ} [Fact p.Prime]

/-- **Clopen subsets of `ℤ_p` are unions of residue classes**: every clopen subset of `ℤ_p` is the
preimage of a set of residues modulo some `p ^ n`. -/
theorem exists_toZModPow_preimage_eq {s : Set ℤ_[p]} (hs : IsClopen s) :
    ∃ n, ∃ t : Set (ZMod (p ^ n)), PadicInt.toZModPow n ⁻¹' t = s := by
  classical
  obtain ⟨n, g, hg⟩ :=
    (LocallyConstant.ofIsClopen hs).isLocallyConstant.exists_comp_toZModPow_eq
  refine ⟨n, g ⁻¹' {0}, ?_⟩
  rw [← Set.preimage_comp, hg]
  exact LocallyConstant.ofIsClopen_fiber_zero hs

end IsClopen

/-- **Descent of clopen subsets of `ℤ_p`.** Every clopen subset of `ℤ_p` is a union of residue
classes modulo `p ^ m`, for all large `m`: whether `a` lies in it depends only on `a` modulo
`p ^ m`. -/
theorem TopologicalSpace.Clopens.exists_forall_mem_of_toZModPow_eq {p : ℕ} [Fact p.Prime]
    (U : TopologicalSpace.Clopens ℤ_[p]) :
    ∃ n, ∀ m, n ≤ m → ∀ a b, PadicInt.toZModPow m a = PadicInt.toZModPow m b → a ∈ U → b ∈ U := by
  obtain ⟨n, t, ht⟩ := U.isClopen.exists_toZModPow_preimage_eq
  refine ⟨n, fun m hnm a b hab ha ↦ ?_⟩
  rw [← SetLike.mem_coe, ← ht, Set.mem_preimage] at ha ⊢
  rwa [← PadicInt.cast_toZModPow n m hnm, ← hab, PadicInt.cast_toZModPow n m hnm]
