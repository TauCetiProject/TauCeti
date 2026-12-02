/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.GaussSum
public import TauCeti.NumberTheory.Padics.PruferQuotient
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# The Weil index of `x²` over `ℚ₂`

Check of the Weil index `AddChar.weilIndex`: for the character `ψ₂(t) = exp(-2πi frac₂(t))` of
`ℚ₂`, the Weil index of the quadratic form `x²` is `γ(x²) = (1 - i)/√2`.

The character is `ψ_p(x) = exp(-2πi {x})`, where `{x} ∈ ℚ_p/ℤ_p` is read in `ℚ/ℤ` through the
identification of `ℚ_p/ℤ_p` with the `p`-primary part of `ℚ/ℤ`
(`TauCeti.ratCirclePrimaryEquivPadicQuotient`). Its kernel is `ℤ_p`, so it is continuous and
nontrivial, and `ψ₂(1/4) = exp(-πi/2) = -i`.

For `Q(x) = x²` on `ℚ₂` the polar form is `B_Q(x, y) = 2xy`. The form `ψ₂ ∘ Q` is trivial on
`L = ℤ₂`, whose dual lattice for `ψ₂ ∘ B_Q` is `L' = ½ℤ₂`. The quotient `L'/L` has the two classes
of `0` and `½`, with `ψ₂(0²) = 1` and `ψ₂((½ + z)²) = ψ₂(¼) = -i` for `z ∈ ℤ₂`. So the Gauss sum
is `S = 1 - i`, and `γ(x²) = S/|S| = (1 - i)/√2`
(`AddChar.weilIndex_eq_finsum_div_norm`).
-/

public section

noncomputable section

open Complex

namespace TauCeti.WeilIndexDyadicExamples

variable (p : ℕ) [Fact p.Prime]

/-- A `p`-adic number lies in `ℤ_p`, as the submodule `1` of `ℚ_p`, exactly when its norm is at
most one. -/
theorem mem_one_iff_norm_le_one {x : ℚ_[p]} : x ∈ (1 : Submodule ℤ_[p] ℚ_[p]) ↔ ‖x‖ ≤ 1 := by
  rw [Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.norm_le_one, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

/-- A product of two `p`-adic integers is a `p`-adic integer. -/
theorem norm_mul_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg a, norm_nonneg b]

/-- The inclusion `ℚ/ℤ → ℝ/ℤ`. -/
def ratCircleToRealCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom fun q hq ↦ by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩

/-- `ℚ/ℤ → ℝ/ℤ` on representatives. -/
theorem ratCircleToRealCircle_coe (q : ℚ) :
    ratCircleToRealCircle (q : AddCircle (1 : ℚ)) = ((q : ℝ) : AddCircle (1 : ℝ)) :=
  (rfl)

/-- `ℚ/ℤ → ℝ/ℤ` is injective. -/
theorem ratCircleToRealCircle_injective : Function.Injective ratCircleToRealCircle := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ratCircleToRealCircle (q : AddCircle (1 : ℚ)) = 0 at hx
  rw [ratCircleToRealCircle_coe, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simpa using (by exact_mod_cast (by simpa using hn : (n : ℝ) = q) : (n : ℚ) = q)⟩

/-- The class `{x}` of a `p`-adic number in `ℚ_p/ℤ_p`, read in `ℝ/ℤ`. -/
def padicFrac : ℚ_[p] →+ AddCircle (1 : ℝ) :=
  ratCircleToRealCircle.comp <| (ratCirclePrimaryComponent p).subtype.comp <|
    (ratCirclePrimaryEquivPadicQuotient p).symm.toAddMonoidHom.comp
      (1 : Submodule ℤ_[p] ℚ_[p]).mkQ.toAddMonoidHom

/-- `{x} = 0` exactly when `x ∈ ℤ_p`. -/
theorem padicFrac_eq_zero_iff {x : ℚ_[p]} : padicFrac p x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [← mem_one_iff_norm_le_one, ← Submodule.Quotient.mk_eq_zero]
  simp only [padicFrac, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddSubgroup.subtype_apply, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply]
  rw [map_eq_zero_iff _ ratCircleToRealCircle_injective, ZeroMemClass.coe_eq_zero,
    AddEquiv.map_eq_zero_iff]

/-- On a rational number whose class in `ℚ/ℤ` is `p`-primary, `{q}` is the class of `q`. -/
theorem padicFrac_ratCast (q : ℚ) (hq : (q : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent p) :
    padicFrac p q = ((q : ℝ) : AddCircle (1 : ℝ)) := by
  simp only [padicFrac, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply,
    ratCirclePrimaryEquivPadicQuotient_symm_mk p q hq, AddSubgroup.subtype_apply,
    ratCircleToRealCircle_coe]

/-- The standard character `ψ_p(x) = exp(-2πi {x})` of `ℚ_p`. -/
def ψ : AddChar ℚ_[p] Circle where
  toFun x := AddCircle.toCircle (-padicFrac p x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, neg_add, AddCircle.toCircle_add]

theorem ψ_apply (x : ℚ_[p]) : ψ p x = AddCircle.toCircle (-padicFrac p x) :=
  (rfl)

/-- The kernel of `ψ_p` is `ℤ_p`. -/
theorem ψ_eq_one_iff {x : ℚ_[p]} : ψ p x = 1 ↔ ‖x‖ ≤ 1 := by
  rw [ψ_apply, ← AddCircle.toCircle_zero (T := 1),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, neg_eq_zero, padicFrac_eq_zero_iff]

/-- `ψ_p` is continuous: it is constant on the cosets of the open subgroup `ℤ_p`. -/
theorem continuous_ψ : Continuous (ψ p) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  rw [← add_sub_cancel x y, AddChar.map_add_eq_mul,
    (ψ_eq_one_iff p (x := y - x)).mpr (by simpa [dist_eq_norm] using hy), mul_one]

/-- `ψ_p` is nontrivial: `ψ_p(1/p) ≠ 1`. -/
theorem ψ_ne_one : ψ p ≠ 1 := fun h ↦ by
  have := (ψ_eq_one_iff p (x := (p : ℚ_[p])⁻¹)).mp (by rw [h, one_apply])
  rw [norm_inv, Padic.norm_p, inv_inv] at this
  exact absurd this (not_le.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- `ψ₂(1/4) = exp(-πi/2) = -i`. -/
theorem ψ_two_quarter : (ψ 2 (1 / 4) : ℂ) = -I := by
  have hq : (((1 / 4 : ℚ)) : AddCircle (1 : ℚ)) ∈ ratCirclePrimaryComponent 2 := by
    refine AddCommGroup.mem_primaryComponent.mpr ⟨2, ?_⟩
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have h : (1 / 4 : ℚ_[2]) = ((1 / 4 : ℚ) : ℚ_[2]) := by push_cast; rfl
  rw [h, ψ_apply, padicFrac_ratCast 2 _ hq, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk,
    Circle.coe_exp]
  have : ((2 * Real.pi / 1 * -((1 / 4 : ℚ) : ℝ) : ℝ) : ℂ) * I = -(Real.pi / 2 * I) := by
    push_cast
    ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-! ### The Weil index of `x²` over `ℚ₂` -/

/-- The quadratic form `Q(x) = x²` on `ℚ₂`, on vectors indexed by `Fin 1`. -/
abbrev Q : QuadraticForm ℚ_[2] (Fin 1 → ℚ_[2]) := QuadraticMap.proj (R := ℚ_[2]) (A := ℚ_[2]) 0 0

theorem Q_apply (x : Fin 1 → ℚ_[2]) : Q x = x 0 * x 0 :=
  QuadraticMap.proj_apply _ _ x

/-- The polar form of `Q` is `B_Q(u, x) = 2ux`. -/
theorem polarBilin_Q_apply (u x : Fin 1 → ℚ_[2]) :
    QuadraticMap.polarBilin Q u x = 2 * (u 0 * x 0) := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Q_apply, Pi.add_apply]
  ring

/-- The polar form of `Q` is nondegenerate. -/
theorem nondegenerate_polarBilin_Q : (QuadraticMap.polarBilin Q).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_
  rw [Matrix.det_unique, LinearMap.BilinForm.toMatrix'_apply, polarBilin_Q_apply]
  simp

/-- The lattice `L = ℤ₂`. -/
def L : AddSubgroup (Fin 1 → ℚ_[2]) :=
  (1 : Submodule ℤ_[2] ℚ_[2]).toAddSubgroup.comap (Pi.evalAddMonoidHom (fun _ ↦ ℚ_[2]) 0)

theorem mem_L {x : Fin 1 → ℚ_[2]} : x ∈ L ↔ ‖x 0‖ ≤ 1 := by
  rw [L, AddSubgroup.mem_comap, Pi.evalAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    mem_one_iff_norm_le_one]

theorem isOpen_L : IsOpen (L : Set (Fin 1 → ℚ_[2])) := by
  have : (L : Set (Fin 1 → ℚ_[2])) = (fun x ↦ x 0) ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp [mem_L]
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (continuous_apply 0)

/-- `ψ₂ ∘ Q` is trivial on `L`. -/
theorem ψ_Q_of_mem_L {x : Fin 1 → ℚ_[2]} (hx : x ∈ L) : ψ 2 (Q x) = 1 := by
  rw [ψ_eq_one_iff, Q_apply]
  exact norm_mul_le_one 2 (mem_L.mp hx) (mem_L.mp hx)

/-- The dual lattice `L'` of `L` for `ψ₂ ∘ B_Q`. -/
abbrev L' : AddSubgroup (Fin 1 → ℚ_[2]) :=
  L.characterAnnihilator (ψ 2) (QuadraticMap.polarBilin Q)

/-- `L' = ½ℤ₂`. -/
theorem mem_L' {x : Fin 1 → ℚ_[2]} : x ∈ L' ↔ ‖2 * x 0‖ ≤ 1 := by
  rw [AddSubgroup.mem_characterAnnihilator]
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · have := h (fun _ ↦ 1) (mem_L.mpr (by simp))
    rwa [polarBilin_Q_apply, ψ_eq_one_iff, one_mul] at this
  · rw [polarBilin_Q_apply, ψ_eq_one_iff, mul_left_comm]
    exact norm_mul_le_one 2 (mem_L.mp hu) h

/-- An element of `½ℤ₂` outside `ℤ₂` lies in `½ + ℤ₂`: the residue field of `ℤ₂` is `𝔽₂`. -/
theorem norm_sub_half_le_one {y : ℚ_[2]} (h2 : ‖2 * y‖ ≤ 1) (hy : ¬‖y‖ ≤ 1) :
    ‖y - 1 / 2‖ ≤ 1 := by
  obtain ⟨n, hn, hw⟩ := PadicInt.exists_mem_range (⟨2 * y, h2⟩ : ℤ_[2])
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp
    (PadicInt.mem_nonunits.mp (IsLocalRing.mem_maximalIdeal _ |>.mp hw))
  have hz' : 2 * y - n = 2 * (z : ℚ_[2]) := by
    have := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hz
    push_cast at this
    exact this
  interval_cases n
  · refine absurd ?_ hy
    rw [show y = z by simpa using hz']
    exact z.norm_le_one
  · rw [show y - 1 / 2 = z by linear_combination hz' / 2]
    exact z.norm_le_one

/-- On `L' = ½ℤ₂`, `ψ₂ ∘ Q` is `1` on `ℤ₂` and `ψ₂(¼) = -i` off it. -/
theorem ψ_Q_of_mem_L' {x : Fin 1 → ℚ_[2]} (hx : x ∈ L') (hxL : x ∉ L) :
    (ψ 2 (Q x) : ℂ) = -I := by
  have hz := norm_sub_half_le_one (mem_L'.mp hx) (mt mem_L.mpr hxL)
  set z := x 0 - 1 / 2
  have hQ : Q x = 1 / 4 + (z + z * z) := by
    rw [Q_apply]
    simp only [z]
    ring
  have hzz : ‖z + z * z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz (norm_mul_le_one 2 hz hz))
  rw [hQ, AddChar.map_add_eq_mul, (ψ_eq_one_iff 2).mpr hzz, mul_one, ψ_two_quarter]

/-- A class of `L'/L` is zero exactly when its representative lies in `L`. -/
theorem out_mem_L_iff (c : L' ⧸ L.addSubgroupOf L') :
    ((c.out : L') : Fin 1 → ℚ_[2]) ∈ L ↔ c = 0 := by
  conv_rhs => rw [← QuotientAddGroup.out_eq' c]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- The class of `½` in `L'/L`. -/
def halfClass : L' ⧸ L.addSubgroupOf L' :=
  QuotientAddGroup.mk ⟨fun _ ↦ 1 / 2, mem_L'.mpr (by norm_num)⟩

theorem norm_half : ‖(1 / 2 : ℚ_[2])‖ = 2 := by
  rw [one_div, norm_inv, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p, inv_inv]
  norm_num

theorem halfClass_ne_zero : halfClass ≠ 0 := by
  rw [halfClass, Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_L]
  change ¬‖(1 / 2 : ℚ_[2])‖ ≤ 1
  rw [norm_half]
  norm_num

/-- `L'/L` has exactly the two classes `0` and `½`. -/
theorem eq_halfClass_of_ne_zero {c : L' ⧸ L.addSubgroupOf L'} (hc : c ≠ 0) : c = halfClass := by
  have hout : ((c.out : L') : Fin 1 → ℚ_[2]) ∉ L := mt (out_mem_L_iff c).mp hc
  have h := norm_sub_half_le_one (mem_L'.mp (c.out).property) (mt mem_L.mpr hout)
  rw [← QuotientAddGroup.out_eq' c, halfClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf,
    mem_L]
  simpa [neg_add_eq_sub, norm_sub_rev] using h

/-- The Borel σ-algebra of `ℚ₂`. -/
@[instance_reducible, local instance] def measurableSpaceQ₂ : MeasurableSpace ℚ_[2] :=
  borel ℚ_[2]

/-- `ℚ₂` with its Borel σ-algebra is a Borel space. -/
@[local instance] theorem borelSpaceQ₂ : BorelSpace ℚ_[2] :=
  ⟨rfl⟩

/-- **Check: the Weil index of `x²` over `ℚ₂`.** For `ψ₂(t) = exp(-2πi frac₂(t))`, the Gauss sum
over `(½ℤ₂)/ℤ₂` is `1 - i`, and `γ(x²) = (1 - i)/√2`. -/
theorem weilIndex_sq : (ψ 2).weilIndex Q = (1 - I) / (Real.sqrt 2 : ℂ) := by
  classical
  have hf₀ : (ψ 2 (Q (((0 : L' ⧸ L.addSubgroupOf L').out : L') : Fin 1 → ℚ_[2])) : ℂ) = 1 := by
    rw [ψ_Q_of_mem_L ((out_mem_L_iff 0).mpr rfl), Circle.coe_one]
  have hf₁ : ∀ c : L' ⧸ L.addSubgroupOf L', c ≠ 0 →
      (ψ 2 (Q ((c.out : L') : Fin 1 → ℚ_[2])) : ℂ) = -I := fun c hc ↦
    ψ_Q_of_mem_L' (c.out).property (mt (out_mem_L_iff c).mp hc)
  have hS : ∑ᶠ c : L' ⧸ L.addSubgroupOf L', (ψ 2 (Q ((c.out : L') : Fin 1 → ℚ_[2])) : ℂ) =
      1 - I := by
    rw [finsum_eq_sum_of_support_subset (s := {0, halfClass}) _ fun c _ ↦ by
      by_cases hc : c = 0
      · simp [hc]
      · simp [eq_halfClass_of_ne_zero hc]]
    rw [Finset.sum_pair halfClass_ne_zero.symm, hf₀, hf₁ _ halfClass_ne_zero, sub_eq_add_neg]
  have hnorm : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  rw [AddChar.weilIndex_eq_finsum_div_norm (continuous_ψ 2) (ψ_ne_one 2)
    nondegenerate_polarBilin_Q isOpen_L fun _ hx ↦ ψ_Q_of_mem_L hx, hS, hnorm]

end TauCeti.WeilIndexDyadicExamples
