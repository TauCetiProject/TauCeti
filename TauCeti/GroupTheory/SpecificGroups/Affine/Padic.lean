/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.GroupTheory.SpecificGroups.Affine.Topology
import TauCeti.NumberTheory.Padics.Measure.RationalTests
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Sets.Clopens

/-!
# The `p`-adic affine groups `P(ℤ_p) ⊆ P(ℚ_p)`

Write `P(R)` for the affine group `TauCeti.AffineGroup R` of a ring `R`, the mirabolic group of
matrices `(a b; 0 1)`. This file studies `P(ℤ_p)` inside `P(ℚ_p)`, through the element
`φ = diag(p, 1)`, the dilation `x ↦ p x` of `ℚ_p`.

An element of `P(ℚ_p)` comes from `P(ℤ_p)` exactly when its translation part is integral and its
linear part is a `p`-adic unit. Conjugation by `φ` multiplies translation parts by `p`, and every
`g ∈ P(ℚ_p)` is brought into `P(ℤ_p)` by multiplying by suitable powers of `φ` on both sides.

## Main definitions

* `TauCeti.AffineGroup.padicPhi`: the element `φ = diag(p, 1)` of `P(ℚ_p)`.
* `TauCeti.AffineGroup.padicIntPreimage`: the clopen subset `{z | g • z ∈ U}` of `ℤ_p`, for
  `g ∈ P(ℚ_p)` and a compact open `U ⊆ ℚ_p`.

## Main results

* `TauCeti.AffineGroup.exists_map_padicInt_eq_iff`: the integrality criterion for `P(ℤ_p)`.
* `TauCeti.AffineGroup.norm_map_smul_le_one_iff`: elements of `P(ℤ_p)` preserve `ℤ_p ⊆ ℚ_p`.
* `TauCeti.AffineGroup.exists_smul_natCast_val_eq`: `P(ℤ_p)` acts on residues modulo `p` through
  its reduction.
* `TauCeti.AffineGroup.exists_forall_norm_padicPhi_pow_smul_le_one`: some `φ^k` carries a given
  compact subset of `ℚ_p` into `ℤ_p`.
* `TauCeti.AffineGroup.exists_clopens_mem_iff_padicPhi_pow_inv_smul_mem`: some `φ^k` carries a
  given compact open subset of `ℚ_p` onto a clopen subset of `ℤ_p`.
* `TauCeti.AffineGroup.padicPhi_pow_mul_map_mul_inv_pow`: `φ^k (b, a) φ^{-k} = (p^k b, a)`.
* `TauCeti.AffineGroup.exists_map_eq_padicPhi_pow_mul_mul_inv_pow`: for every `g ∈ P(ℚ_p)` and
  `n`, some `φ^m g φ^{-l}` with `n ≤ m` lies in `P(ℤ_p)`.
* `TauCeti.AffineGroup.exists_eq_inl_mul_inr_mul_padicPhi_zpow`: every `g ∈ P(ℚ_p)` is
  `u(b) diag(a, 1) φ^j` with `‖a‖ = 1`.
-/

public noncomputable section

namespace TauCeti.AffineGroup

variable (p : ℕ) [hp : Fact p.Prime]

/-- The element `φ = diag(p, 1)` of `P(ℚ_p)`, the dilation `x ↦ p x`. -/
def padicPhi : AffineGroup ℚ_[p] :=
  SemidirectProduct.inr (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- `φ` has no translation part. -/
@[simp]
theorem padicPhi_left : (padicPhi p).left = 1 :=
  (rfl)

/-- `φ` is the dilation by `p`. -/
@[simp]
theorem coe_padicPhi_right : ((padicPhi p).right : ℚ_[p]) = p :=
  (rfl)

/-- `φ` acts on `ℚ_p` by `x ↦ p x`. -/
@[simp]
theorem padicPhi_smul (x : ℚ_[p]) : padicPhi p • x = (p : ℚ_[p]) * x := by
  simp [smul_def]

/-- `φ^k` has no translation part. -/
theorem padicPhi_pow_left (k : ℕ) : (padicPhi p ^ k).left = 1 := by
  simp [padicPhi, ← map_pow]

/-- `φ^k` is the dilation by `p^k`. -/
theorem coe_padicPhi_pow_right (k : ℕ) : ((padicPhi p ^ k).right : ℚ_[p]) = (p : ℚ_[p]) ^ k := by
  simp [padicPhi, ← map_pow]

/-- `φ^m` has no translation part, for every integer `m`. -/
@[simp]
theorem padicPhi_zpow_left (m : ℤ) : (padicPhi p ^ m).left = 1 := by
  simp [padicPhi, ← map_zpow]

/-- `φ^m` is the dilation by `p^m`, for every integer `m`. -/
theorem coe_padicPhi_zpow_right (m : ℤ) :
    ((padicPhi p ^ m).right : ℚ_[p]) = (p : ℚ_[p]) ^ m := by
  simp [padicPhi, ← map_zpow]

open SemidirectProduct Multiplicative in
/-- Conjugation by `φ^m` multiplies the displacement of a translation by `p^m`. -/
theorem semiconjBy_padicPhi_zpow_inl (m : ℤ) (x : ℚ_[p]) :
    SemiconjBy (padicPhi p ^ m) (inl (ofAdd x)) (inl (ofAdd ((p : ℚ_[p]) ^ m * x))) := by
  have h := inl_left_mul_inr_right (padicPhi p ^ m)
  rw [padicPhi_zpow_left, map_one, one_mul] at h
  simpa only [h, coe_padicPhi_zpow_right] using semiconjBy_inr_inl (padicPhi p ^ m).right x

/-- `φ^k` acts on `ℚ_p` by `x ↦ p^k x`. -/
@[simp]
theorem padicPhi_pow_smul (k : ℕ) (x : ℚ_[p]) : padicPhi p ^ k • x = (p : ℚ_[p]) ^ k * x := by
  simp [smul_def]

variable {p}

/-- A compact subset of `ℚ_p` lies in some `p^{-k}ℤ_p`: some `φ^k` carries it into `ℤ_p`. -/
theorem exists_forall_norm_padicPhi_pow_smul_le_one {K : Set ℚ_[p]} (hK : IsCompact K) :
    ∃ k : ℕ, ∀ x ∈ K, ‖padicPhi p ^ k • x‖ ≤ 1 := by
  have := isCompact_iff_compactSpace.mp hK
  obtain ⟨k, g, hg⟩ := exists_prime_pow_smul_eq_padicInt_test p (ContinuousMap.subtypeVal K)
  refine ⟨k, fun x hx ↦ ?_⟩
  have h := DFunLike.congr_fun hg ⟨x, hx⟩
  rw [smul_apply, ContinuousMap.subtypeVal_apply, smul_eq_mul] at h
  rw [padicPhi_pow_smul, ← h]
  -- `ℤ_[p]` is the subtype underlying `PadicInt.subring p`, so the value of `subtypeVal.comp g`
  -- is the coercion of the `p`-adic integer `g ⟨x, hx⟩`.
  exact PadicInt.norm_le_one (g ⟨x, hx⟩)

section CompactOpens

open TopologicalSpace

/-- The inclusion `ℤ_p → ℚ_p` is continuous. -/
private theorem continuous_coeRingHom : Continuous (PadicInt.Coe.ringHom (p := p)) :=
  PadicInt.isOpenEmbedding_coe.continuous.congr fun z ↦ (PadicInt.Coe.ringHom_apply z).symm

/-- For `g ∈ P(ℚ_p)` and a compact open `U ⊆ ℚ_p`, the clopen subset `{z | g • z ∈ U}` of
`ℤ_p`. For `g = φ^{-k}` this is `p^k U ∩ ℤ_p`. -/
def padicIntPreimage (g : AffineGroup ℚ_[p]) (U : CompactOpens ℚ_[p]) : Clopens ℤ_[p] :=
  (U.toClopens.comap g.toContinuousMap).comap ⟨PadicInt.Coe.ringHom, continuous_coeRingHom⟩

/-- A `p`-adic integer `z` lies in `padicIntPreimage g U` when `g • z ∈ U`. -/
@[simp]
theorem mem_padicIntPreimage {g : AffineGroup ℚ_[p]} {U : CompactOpens ℚ_[p]} {z : ℤ_[p]} :
    z ∈ padicIntPreimage g U ↔ g • (z : ℚ_[p]) ∈ U := by
  rw [padicIntPreimage, Clopens.mem_comap, ContinuousMap.coe_mk, Clopens.mem_comap,
    toContinuousMap_apply, PadicInt.Coe.ringHom_apply, ← SetLike.mem_coe,
    CompactOpens.coe_toClopens, SetLike.mem_coe]

/-- `padicIntPreimage` takes the empty set to the empty set. -/
@[simp]
theorem padicIntPreimage_bot (g : AffineGroup ℚ_[p]) : padicIntPreimage g ⊥ = ⊥ := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_padicIntPreimage]
  simp only [← SetLike.mem_coe, CompactOpens.coe_bot, Clopens.coe_bot, Set.mem_empty_iff_false]

/-- `padicIntPreimage` preserves intersections. -/
@[simp]
theorem padicIntPreimage_inf (g : AffineGroup ℚ_[p]) (U V : CompactOpens ℚ_[p]) :
    padicIntPreimage g (U ⊓ V) = padicIntPreimage g U ⊓ padicIntPreimage g V := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_padicIntPreimage, ← SetLike.mem_coe, ← SetLike.mem_coe, CompactOpens.coe_inf,
    Clopens.coe_inf]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_padicIntPreimage]

/-- `padicIntPreimage` preserves unions. -/
@[simp]
theorem padicIntPreimage_sup (g : AffineGroup ℚ_[p]) (U V : CompactOpens ℚ_[p]) :
    padicIntPreimage g (U ⊔ V) = padicIntPreimage g U ⊔ padicIntPreimage g V := by
  refine SetLike.ext fun z ↦ ?_
  rw [mem_padicIntPreimage, ← SetLike.mem_coe, ← SetLike.mem_coe, CompactOpens.coe_sup,
    Clopens.coe_sup]
  simp only [Set.mem_union, SetLike.mem_coe, mem_padicIntPreimage]

/-- Some `φ^k` carries a compact open `U ⊆ ℚ_p` onto a clopen subset `V = p^k U` of `ℤ_p`. -/
theorem exists_clopens_mem_iff_padicPhi_pow_inv_smul_mem (U : CompactOpens ℚ_[p]) :
    ∃ (k : ℕ) (V : Clopens ℤ_[p]), (∀ x ∈ U, ‖padicPhi p ^ k • x‖ ≤ 1) ∧
      ∀ z : ℤ_[p], z ∈ V ↔ (padicPhi p ^ k)⁻¹ • (z : ℚ_[p]) ∈ U := by
  obtain ⟨k, hk⟩ := exists_forall_norm_padicPhi_pow_smul_le_one U.isCompact
  exact ⟨k, padicIntPreimage (padicPhi p ^ k)⁻¹ U, hk, fun _ ↦ mem_padicIntPreimage⟩

end CompactOpens

/-- The translation part of `φ^m g φ^{-l}` is `p^m` times that of `g`. -/
theorem toAdd_padicPhi_pow_mul_mul_inv_pow_left (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    (padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).left.toAdd = (p : ℚ_[p]) ^ m * g.left.toAdd := by
  simp [padicPhi, ← map_pow]

/-- The linear part of `φ^m g φ^{-l}` is `p^(m - l)` times that of `g`. -/
theorem coe_padicPhi_pow_mul_mul_inv_pow_right (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    ((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p]) =
      (p : ℚ_[p]) ^ m * g.right * ((p : ℚ_[p]) ^ l)⁻¹ := by
  simp [padicPhi, ← map_pow]

/-- The norm of the linear part of `φ^m g φ^{-l}` is `p^(l - m)` times that of `g`. -/
theorem norm_coe_padicPhi_pow_mul_mul_inv_pow_right (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    ‖((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p])‖ =
      (p : ℝ) ^ ((l : ℤ) - m) * ‖(g.right : ℚ_[p])‖ := by
  rw [coe_padicPhi_pow_mul_mul_inv_pow_right]
  simp [zpow_sub₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℝ) ≠ 0)]
  ring

/-- An element of `P(ℚ_p)` comes from `P(ℤ_p)` exactly when its translation part is integral
and its linear part is a unit of `ℤ_p`. -/
theorem exists_map_padicInt_eq_iff (g : AffineGroup ℚ_[p]) :
    (∃ h : AffineGroup ℤ_[p], map PadicInt.Coe.ringHom h = g) ↔
      ‖g.left.toAdd‖ ≤ 1 ∧ ‖(g.right : ℚ_[p])‖ = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    simp only [toAdd_map_left, PadicInt.Coe.ringHom_apply, coe_map_right]
    exact ⟨PadicInt.norm_le_one _, PadicInt.isUnit_iff.mp h.right.isUnit⟩
  · rintro ⟨hb, ha⟩
    refine ⟨⟨.ofAdd (Padic.lift _ hb), PadicInt.mkUnits ha⟩, ?_⟩
    ext
    · rw [toAdd_map_left, toAdd_ofAdd, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift]
    · rw [coe_map_right, PadicInt.Coe.ringHom_apply, PadicInt.mkUnits_eq]

/-- Elements of `P(ℤ_p)` preserve `ℤ_p ⊆ ℚ_p` in both directions. -/
theorem norm_map_smul_le_one_iff (h : AffineGroup ℤ_[p]) (y : ℚ_[p]) :
    ‖map PadicInt.Coe.ringHom h • y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  have key (h : AffineGroup ℤ_[p]) (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) :
      ‖map PadicInt.Coe.ringHom h • y‖ ≤ 1 := by
    obtain ⟨y, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = y := ⟨Padic.lift y hy, PadicInt.coe_lift hy⟩
    rw [← PadicInt.Coe.ringHom_apply, map_smul]
    exact PadicInt.norm_le_one _
  refine ⟨fun hy ↦ ?_, key h y⟩
  simpa [← mul_smul] using key h⁻¹ _ hy

/-- An element `g ∈ P(ℤ_p)` sends the representative of a residue `i` modulo `p` to that of
`gbar • i`, up to an element of `pℤ_p`, where `gbar` is the reduction of `g` modulo `p`. -/
theorem exists_smul_natCast_val_eq (g : AffineGroup ℤ_[p]) (i : ZMod p) :
    ∃ c : ℤ_[p], g • (i.val : ℤ_[p]) =
      ((map PadicInt.toZMod g • i).val : ℤ_[p]) + p * c := by
  have h : PadicInt.toZMod (g • (i.val : ℤ_[p]) -
      ((map PadicInt.toZMod g • i).val : ℤ_[p])) = 0 := by
    rw [map_sub, ← AffineGroup.map_smul, map_natCast, map_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨c, hc⟩ := (PadicInt.toZMod_eq_zero_iff_dvd _).mp h
  exact ⟨c, by rw [← hc]; ring⟩

/-- Conjugation by `φ^k` multiplies translation parts by `p^k`: for `h = (b, a)`,
`φ^k h φ^{-k} = (p^k b, a)`. -/
theorem padicPhi_pow_mul_map_mul_inv_pow (k : ℕ) (h : AffineGroup ℤ_[p]) :
    padicPhi p ^ k * map PadicInt.Coe.ringHom h * (padicPhi p ^ k)⁻¹ =
      map PadicInt.Coe.ringHom ⟨.ofAdd ((p : ℤ_[p]) ^ k * h.left.toAdd), h.right⟩ := by
  ext
  · rw [toAdd_padicPhi_pow_mul_mul_inv_pow_left]
    simp
  · rw [coe_padicPhi_pow_mul_mul_inv_pow_right, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_mul]
    simp

/-- Conjugation by `φ` multiplies translation parts by `p`: for `h = (b, a)`,
`φ h φ⁻¹ = (p b, a)`. -/
theorem padicPhi_mul_map_mul_inv (h : AffineGroup ℤ_[p]) :
    padicPhi p * map PadicInt.Coe.ringHom h * (padicPhi p)⁻¹ =
      map PadicInt.Coe.ringHom ⟨.ofAdd ((p : ℤ_[p]) * h.left.toAdd), h.right⟩ := by
  simpa only [pow_one] using padicPhi_pow_mul_map_mul_inv_pow 1 h

/-- A power `φ^m φ^{-l}` comes from `P(ℤ_p)` only when `m = l`. -/
theorem eq_of_map_eq_padicPhi_pow_mul_inv_pow {m l : ℕ} {h : AffineGroup ℤ_[p]}
    (hh : map PadicInt.Coe.ringHom h = padicPhi p ^ m * (padicPhi p ^ l)⁻¹) : m = l := by
  have hnorm := ((exists_map_padicInt_eq_iff (p := p) _).mp ⟨h, hh⟩).2
  rw [← mul_one (padicPhi p ^ m), norm_coe_padicPhi_pow_mul_mul_inv_pow_right] at hnorm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').mp (by simpa using hnorm)
  omega

/-- For every `g ∈ P(ℚ_p)` and `n`, some `φ^m g φ^{-l}` with `n ≤ m` comes from `P(ℤ_p)`. -/
theorem exists_map_eq_padicPhi_pow_mul_mul_inv_pow (g : AffineGroup ℚ_[p]) (n : ℕ) :
    ∃ m l : ℕ, ∃ h : AffineGroup ℤ_[p], n ≤ m ∧
      map PadicInt.Coe.ringHom h = padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹ := by
  set e := Padic.valuation (g.right : ℚ_[p])
  set f := Padic.valuation g.left.toAdd
  set m := n + (-e).toNat + (-f).toNat
  set l := (m + e).toNat
  have hl : (l : ℤ) = m + e := Int.toNat_of_nonneg (by omega)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hleft : ‖(padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).left.toAdd‖ ≤ 1 := by
    rw [toAdd_padicPhi_pow_mul_mul_inv_pow_left, norm_mul, Padic.norm_p_pow]
    by_cases hb : g.left.toAdd = 0
    · simp [hb]
    rw [Padic.norm_eq_zpow_neg_valuation hb, ← zpow_add₀ hp0]
    exact zpow_le_one_of_nonpos₀ hp1 (by omega)
  have hright : ‖((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p])‖ = 1 := by
    rw [norm_coe_padicPhi_pow_mul_mul_inv_pow_right,
      Padic.norm_eq_zpow_neg_valuation g.right.ne_zero, ← zpow_add₀ hp0, hl]
    convert zpow_zero (p : ℝ) using 2
    ring
  obtain ⟨h, hh⟩ := (exists_map_padicInt_eq_iff _).mpr ⟨hleft, hright⟩
  exact ⟨m, l, h, by omega, hh⟩

/-- Every `g ∈ P(ℚ_p)` is `u(b) diag(a, 1) φ^j` with `u(b)` its translation part, `‖a‖ = 1` and
`j` the valuation of its linear part. -/
theorem exists_eq_inl_mul_inr_mul_padicPhi_zpow (g : AffineGroup ℚ_[p]) :
    ∃ a : ℚ_[p]ˣ, ‖(a : ℚ_[p])‖ = 1 ∧
      g = SemidirectProduct.inl g.left * SemidirectProduct.inr a *
        padicPhi p ^ Padic.valuation (g.right : ℚ_[p]) := by
  refine ⟨g.right * (padicPhi p ^ Padic.valuation (g.right : ℚ_[p])).right⁻¹, ?_, ?_⟩
  · simpa [zpow_neg] using Padic.norm_mul_zpow_neg_valuation g.right.ne_zero
  · ext <;> simp [-map_zpow]

end TauCeti.AffineGroup
