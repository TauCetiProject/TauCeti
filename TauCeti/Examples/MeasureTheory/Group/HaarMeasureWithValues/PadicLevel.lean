/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Examples.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.NormalizedIndicator
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.UnitProOrder

/-!
# Examples: the Hecke algebra of `ℚ_p` normalised on `ℤ_p`

Let `A` be a commutative semiring in which `p` is a unit, for instance `ℤ[1/p]`, and let `μ` be the
`A`-valued Haar measure on `ℚ_p` normalised by `μ(ℤ_p) = 1`. The compact open subgroup `p^m ℤ_p`
has index `p^m` in `ℤ_p`, so its volume is `p^{-m}`. In the Hecke algebra `H(ℚ_p, A)`:

* `1_{p^m ℤ_p} * 1_{p^m ℤ_p} = p^{-m} • 1_{p^m ℤ_p}`;
* the normalised idempotent of `p^m ℤ_p` is `e_{p^m ℤ_p} = p^m • 1_{p^m ℤ_p}`.

For `m = 1` and `A = ℤ[1/p]` these read `1_{pℤ_p} * 1_{pℤ_p} = p⁻¹ • 1_{pℤ_p}` and
`e_{pℤ_p} = p • 1_{pℤ_p}`. The group `ℚ_p` is written multiplicatively, and `ℤ_p` is
the open subgroup `TauCeti.Examples.SmoothDual.padicIntOpenSubgroup`.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.Examples.PadicHecke

open SmoothDual

variable (p : ℕ) [Fact p.Prime]

/-- The inclusion `ℤ_p → ℚ_p` of additive groups, written multiplicatively. -/
noncomputable def padicIntToPadic : Multiplicative ℤ_[p] →* Multiplicative ℚ_[p] :=
  (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative

/-- The inclusion `ℤ_p → ℚ_p` sends `x` to `x` viewed in `ℚ_p`. -/
@[simp]
theorem padicIntToPadic_apply (x : Multiplicative ℤ_[p]) :
    padicIntToPadic p x = Multiplicative.ofAdd (x.toAdd : ℚ_[p]) :=
  (rfl)

/-- The inclusion `ℤ_p → ℚ_p` is an open embedding. -/
theorem isOpenEmbedding_padicIntToPadic : Topology.IsOpenEmbedding (padicIntToPadic p) :=
  PadicInt.isOpenEmbedding_coe

/-- The inclusion `ℤ_p → ℚ_p` lands in `ℤ_p`. -/
theorem padicIntToPadic_mem (x : Multiplicative ℤ_[p]) :
    padicIntToPadic p x ∈ padicIntOpenSubgroup p :=
  (mem_padicIntOpenSubgroup_iff p).2 x.toAdd.norm_le_one

/-- `ℤ_p` is the image of the inclusion `ℤ_p → ℚ_p`. -/
theorem map_top_padicIntToPadic :
    (⊤ : Subgroup (Multiplicative ℤ_[p])).map (padicIntToPadic p) = padicIntOpenSubgroup p := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, padicIntToPadic_apply,
    OpenSubgroup.mem_toSubgroup, mem_padicIntOpenSubgroup_iff]
  refine ⟨?_, fun hx ↦ ⟨Multiplicative.ofAdd ⟨x.toAdd, hx⟩, rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.toAdd.norm_le_one

/-- The open subgroup `p^m ℤ_p` of `ℚ_p`, written multiplicatively. -/
noncomputable def levelOpenSubgroup (m : ℕ) : OpenSubgroup (Multiplicative ℚ_[p]) where
  toSubgroup := (padicIntLevel p m).toSubgroup.map (padicIntToPadic p)
  isOpen' := (isOpenEmbedding_padicIntToPadic p).isOpenMap _ (padicIntLevel p m).isOpen

/-- The subgroup underlying `p^m ℤ_p` is the image of the level `p^m ℤ_p` of `ℤ_p`. -/
@[simp]
theorem toSubgroup_levelOpenSubgroup (m : ℕ) :
    (levelOpenSubgroup p m : Subgroup (Multiplicative ℚ_[p])) =
      (padicIntLevel p m).toSubgroup.map (padicIntToPadic p) :=
  (rfl)

/-- An element of `ℚ_p` lies in `p^m ℤ_p` exactly when its norm is at most `p^{-m}`. -/
@[simp]
theorem mem_levelOpenSubgroup_iff {m : ℕ} {x : Multiplicative ℚ_[p]} :
    x ∈ levelOpenSubgroup p m ↔ ‖x.toAdd‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  rw [← OpenSubgroup.mem_toSubgroup, toSubgroup_levelOpenSubgroup]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2
      (Ideal.mem_span_singleton.2 ((mem_padicIntLevel_iff p m).1 hy))
  · intro hx
    have h1 : ‖x.toAdd‖ ≤ 1 :=
      hx.trans (zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
        (by omega))
    refine ⟨Multiplicative.ofAdd ⟨x.toAdd, h1⟩, (mem_padicIntLevel_iff p m).2 ?_, rfl⟩
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ m).1 hx)

/-- `p^m ℤ_p ≤ ℤ_p`. -/
theorem levelOpenSubgroup_le (m : ℕ) : levelOpenSubgroup p m ≤ padicIntOpenSubgroup p := by
  rintro _ ⟨y, -, rfl⟩
  exact padicIntToPadic_mem p y

/-- `p^m ℤ_p` has index `p^m` in `ℤ_p`. -/
theorem relIndex_levelOpenSubgroup (m : ℕ) :
    (levelOpenSubgroup p m : Subgroup (Multiplicative ℚ_[p])).relIndex
      (padicIntOpenSubgroup p) = p ^ m := by
  have hinj := (isOpenEmbedding_padicIntToPadic p).injective
  rw [toSubgroup_levelOpenSubgroup, ← map_top_padicIntToPadic,
    Subgroup.relIndex_map_map_of_injective _ _ hinj, Subgroup.relIndex_top_right,
    index_padicIntLevel]

/-- `ℤ_p` has invertible pro-order in every semiring in which `p` is a unit. -/
theorem hasUnitProOrder_padicIntOpenSubgroup {A : Type*} [Semiring A] (hp : IsUnit (p : A)) :
    HasUnitProOrder A (padicIntOpenSubgroup p) := by
  refine ((hasUnitProOrder_multiplicative_padicInt_iff p A).2 hp).of_surjective
    ((padicIntToPadic p).codRestrict _ (padicIntToPadic_mem p))
    (((isOpenEmbedding_padicIntToPadic p).continuous).subtype_mk _) fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨y, -, rfl⟩ : x ∈ (⊤ : Subgroup (Multiplicative ℤ_[p])).map (padicIntToPadic p) := by
    rw [map_top_padicIntToPadic]
    exact hx
  exact ⟨y, rfl⟩

section Semiring

variable {A : Type*} [Semiring A] (hp : IsUnit (p : A))

/-- The `A`-valued Haar measure on `ℚ_p` normalised by `μ(ℤ_p) = 1`. -/
noncomputable def haar : HaarMeasureWithValues A (Multiplicative ℚ_[p]) :=
  HaarMeasureWithValues.normalized A (padicIntOpenSubgroup p) (isCompact_padicIntOpenSubgroup p)
    (hasUnitProOrder_padicIntOpenSubgroup p hp)

/-- `haar` is normalised by `μ(ℤ_p) = 1`. -/
@[simp]
theorem haar_padicIntOpenSubgroup :
    haar p hp ((padicIntOpenSubgroup p).toCompactOpens (isCompact_padicIntOpenSubgroup p)) = 1 :=
  HaarMeasureWithValues.normalized_apply_self _ _

/-- `p^m ℤ_p` is compact. -/
theorem isCompact_levelOpenSubgroup (m : ℕ) :
    IsCompact (levelOpenSubgroup p m : Set (Multiplicative ℚ_[p])) :=
  (isCompact_padicIntOpenSubgroup p).of_isClosed_subset (levelOpenSubgroup p m).isClosed
    (levelOpenSubgroup_le p m)

/-- The volume of `p^m ℤ_p` is `p^{-m}`. -/
@[simp]
theorem haar_levelOpenSubgroup (m : ℕ) :
    haar p hp ((levelOpenSubgroup p m).toCompactOpens (isCompact_levelOpenSubgroup p m)) =
      Ring.inverse ((p : A) ^ m) := by
  rw [HaarMeasureWithValues.apply_toCompactOpens_eq_inverse_mul _
      (isCompact_padicIntOpenSubgroup p) (hasUnitProOrder_padicIntOpenSubgroup p hp)
      (levelOpenSubgroup_le p m),
    haar_padicIntOpenSubgroup, mul_one, relIndex_levelOpenSubgroup,
    Nat.cast_pow]

/-- The volume of `p^m ℤ_p` is a unit. -/
theorem isUnit_haar_levelOpenSubgroup (m : ℕ) :
    IsUnit (haar p hp
      ((levelOpenSubgroup p m).toCompactOpens (isCompact_levelOpenSubgroup p m))) := by
  rw [haar_levelOpenSubgroup]
  exact (hp.pow m).ringInverse

end Semiring

variable {A : Type*} [CommSemiring A] (hp : IsUnit (p : A))

/-- The indicator function `1_{p^m ℤ_p}` as a compactly supported locally constant function. -/
noncomputable def levelIndicator (m : ℕ) :
    compactlySupported A (Multiplicative ℚ_[p]) A :=
  ⟨compactOpenIndicator ((levelOpenSubgroup p m).toCompactOpens (isCompact_levelOpenSubgroup p m))
    1, compactOpenIndicator_mem_compactlySupported _ 1⟩

/-- The function underlying `levelIndicator p m` is the indicator of `p^m ℤ_p`. -/
@[simp]
theorem coe_levelIndicator (m : ℕ) :
    ((levelIndicator (A := A) p m : LocallyConstant (Multiplicative ℚ_[p]) A)) =
      compactOpenIndicator ((levelOpenSubgroup p m).toCompactOpens
        (isCompact_levelOpenSubgroup p m)) 1 :=
  (rfl)

/-- `levelIndicator p m` takes the value `1` on `p^m ℤ_p` and `0` off it. -/
theorem levelIndicator_apply (m : ℕ) (x : Multiplicative ℚ_[p]) :
    (levelIndicator (A := A) p m : LocallyConstant (Multiplicative ℚ_[p]) A) x =
      (levelOpenSubgroup p m : Set (Multiplicative ℚ_[p])).indicator 1 x := by
  rw [coe_levelIndicator, coe_compactOpenIndicator, OpenSubgroup.coe_toCompactOpens, Pi.one_def]

/-- **`1_{p^m ℤ_p} * 1_{p^m ℤ_p} = p^{-m} • 1_{p^m ℤ_p}`** in `H(ℚ_p, A)` normalised on `ℤ_p`. -/
theorem convolution_levelIndicator_self (m : ℕ) :
    (haar p hp).convolution (levelIndicator p m) (levelIndicator p m) =
      Ring.inverse ((p : A) ^ m) • levelIndicator p m := by
  rw [levelIndicator, HaarMeasureWithValues.convolution_compactOpenIndicator_self,
    haar_levelOpenSubgroup]

/-- **`e_{p^m ℤ_p} = p^m • 1_{p^m ℤ_p}`**: the normalised idempotent of `p^m ℤ_p` in `H(ℚ_p, A)`
normalised on `ℤ_p`. -/
theorem normalizedIndicator_levelOpenSubgroup (m : ℕ) :
    HeckeAlgebra.normalizedIndicator (haar p hp) (levelOpenSubgroup p m)
        (isCompact_levelOpenSubgroup p m) (isUnit_haar_levelOpenSubgroup p hp m) =
      (p : A) ^ m • HeckeAlgebra.ofCompactlySupported (levelIndicator p m) := by
  rw [HeckeAlgebra.normalizedIndicator_eq_smul, levelIndicator]
  congr 1
  set h := isUnit_haar_levelOpenSubgroup p hp m
  have hval : (h.unit : A) = Ring.inverse ((p : A) ^ m) := by
    rw [IsUnit.unit_spec, haar_levelOpenSubgroup]
  exact Units.inv_eq_of_mul_eq_one_left (by rw [hval]; exact Ring.mul_inverse_cancel _ (hp.pow m))

/-! ### The checks for `m = 1` over `ℤ[1/p]` -/

omit [Fact p.Prime] in
/-- `p` is a unit in `ℤ[1/p]`. -/
private theorem isUnit_natCast_away : IsUnit (p : Localization.Away (p : ℤ)) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : ℤ)) (p : ℤ)

/-- In `H(ℚ_p, ℤ[1/p])` normalised on `ℤ_p`, `1_{pℤ_p} * 1_{pℤ_p} = p⁻¹ • 1_{pℤ_p}`. -/
example : (haar p (isUnit_natCast_away p)).convolution (levelIndicator p 1) (levelIndicator p 1) =
    Ring.inverse (p : Localization.Away (p : ℤ)) • levelIndicator p 1 := by
  simpa using convolution_levelIndicator_self p (isUnit_natCast_away p) 1

/-- In `H(ℚ_p, ℤ[1/p])` normalised on `ℤ_p`, `e_{pℤ_p} = p • 1_{pℤ_p}`. -/
example : HeckeAlgebra.normalizedIndicator (haar p (isUnit_natCast_away p)) (levelOpenSubgroup p 1)
      (isCompact_levelOpenSubgroup p 1) (isUnit_haar_levelOpenSubgroup p _ 1) =
    (p : Localization.Away (p : ℤ)) • HeckeAlgebra.ofCompactlySupported (levelIndicator p 1) := by
  simpa using normalizedIndicator_levelOpenSubgroup p (isUnit_natCast_away p) 1

end TauCeti.Examples.PadicHecke
