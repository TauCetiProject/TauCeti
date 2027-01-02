/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Restriction, limits, zero extension and induction of positive-definite functions

A function `φ : G → 𝕜` on a group, valued in an `RCLike` field `𝕜`, is positive definite when
`∑ᵢ ∑ⱼ conj (cᵢ) cⱼ φ (gᵢ⁻¹ gⱼ) ≥ 0` for all finite families, that is, when the kernel
`(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite in the sense of Mathlib's `Matrix.PosSemidef`.
The value `φ 1` of a positive-definite function is a nonnegative real number, and `φ` vanishes
when `φ 1` does. Positive-definite functions are closed under sums and nonnegative real multiples.
This file also proves that positive-definite functions on discrete groups are stable under the
operations used to pass between a group and its subgroups:

* restriction along a group homomorphism, in particular to a subgroup;
* pointwise limits along any nontrivial filter;
* extension by zero from a subgroup `H` to `G`;
* induction from a subgroup `H` of finite index: for a section `s` of `G → G ⧸ H`, the function
  `g ↦ [G : H]⁻¹ ∑_{x ∈ G ⧸ H} φ₀ ((s (g • x))⁻¹ * g * s x)`, with `φ₀` the extension of `φ`
  by zero. Its arguments `(s (g • x))⁻¹ * g * s x` lie in `H`; it agrees with `φ` at `1`, vanishes
  at infinity when `φ` does, and is uniformly close to `1` on `g` when `φ` is close to `1` at
  the finitely many points `(s (g • x))⁻¹ * g * s x`.

Pointwise products are covered by Mathlib's Schur product theorem
`Matrix.PosSemidef.hadamard`, since the kernel of `φ * ψ` is the Hadamard product of the kernels.

Extension by zero and induction are the two ways a positive-definite function on a subgroup
yields one on the whole group, and they carry vanishing at infinity along. They give the
permanence of the Haagerup property under increasing unions and finite-index overgroups.

## Main declarations

* `Subgroup.posSemidef_ite_mem`: the indicator function of a subgroup.
* `Matrix.PosSemidef.re_apply_one_nonneg`, `Matrix.PosSemidef.ofReal_re_apply_one`,
  `Matrix.PosSemidef.eq_zero_of_apply_one_eq_zero` and
  `Matrix.PosSemidef.norm_apply_le_re_apply_one`: the value at `1`.
* `Matrix.PosSemidef.norm_apply_sub_apply_sq_le`: the estimate
  `‖φ g - φ h‖ ^ 2 ≤ 2 re (φ 1) (re (φ 1) - re (φ (g⁻¹ * h)))`.
* `Matrix.PosSemidef.memℓp_infty`: positive-definite functions are bounded.
* `Matrix.PosSemidef.inv_mul_add` and `Matrix.PosSemidef.inv_mul_smul`: sums and nonnegative
  real multiples.
* `Matrix.PosSemidef.comp_monoidHom`: restriction along a group homomorphism.
* `TauCeti.posSemidef_inv_mul_of_tendsto`: pointwise limits.
* `Matrix.PosSemidef.extend_subtype`: extension by zero from a subgroup.
* `TauCeti.inducedFun`: the function induced from a subgroup of finite index along a section,
  with `TauCeti.posSemidef_inducedFun`, `TauCeti.inducedFun_one`,
  `TauCeti.tendsto_inducedFun_cofinite` and `TauCeti.norm_inducedFun_sub_one_lt`.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §16.1.
* P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg and A. Valette, *Groups with the Haagerup
  property*, Progress in Mathematics 197, Birkhäuser (2001).
* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped ComplexOrder

/-- The indicator function of a subgroup is positive definite. -/
theorem Subgroup.posSemidef_ite_mem {R G : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)] :
    (of fun g h : G ↦ if g⁻¹ * h ∈ H then (1 : R) else 0).PosSemidef := by
  classical
  -- The kernel is the pullback of the identity matrix along `G → G ⧸ H`.
  convert (PosSemidef.one (n := G ⧸ H) (R := R)).submatrix ((↑) : G → G ⧸ H) using 1
  ext g h
  simp only [of_apply, submatrix_apply, Matrix.one_apply, QuotientGroup.eq]

namespace Matrix.PosSemidef

variable {𝕜 G K : Type*} [RCLike 𝕜] [Group G] [Group K]

section ApplyOne

variable {φ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
include hφ

/-- The real part of the value at `1` of a positive-definite function is nonnegative. -/
theorem re_apply_one_nonneg : 0 ≤ RCLike.re (φ 1) := by
  simpa using hφ.re_apply_self_nonneg 1

/-- The value at `1` of a positive-definite function is real. -/
theorem ofReal_re_apply_one : (RCLike.re (φ 1) : 𝕜) = φ 1 := by
  simpa using hφ.isHermitian.coe_re_apply_self 1

/-- A positive-definite function vanishing at `1` vanishes everywhere. -/
theorem eq_zero_of_apply_one_eq_zero (h : φ 1 = 0) : φ = 0 :=
  funext fun g ↦ by
    simpa using hφ.eq_zero_of_apply_self_eq_zero_left (a := 1) (b := g) (by simpa using h)

/-- A positive-definite function is bounded by its value at `1`: `‖φ s‖ ≤ re (φ 1)`. -/
theorem norm_apply_le_re_apply_one (s : G) : ‖φ s‖ ≤ RCLike.re (φ 1) := by
  have h := hφ.normSq_le 1 s
  simp only [of_apply, inv_one, one_mul, inv_mul_cancel] at h
  rw [← sq_le_sq₀ (norm_nonneg _) hφ.re_apply_one_nonneg, ← RCLike.normSq_eq_def', sq]
  exact h

/-- The difference of two values of a positive-definite function is controlled by its real part at
their quotient: `‖φ g - φ h‖ ^ 2 ≤ 2 re (φ 1) (re (φ 1) - re (φ (g⁻¹ * h)))`. -/
theorem norm_apply_sub_apply_sq_le (g h : G) :
    ‖φ g - φ h‖ ^ 2 ≤
      2 * RCLike.re (φ 1) * (RCLike.re (φ 1) - RCLike.re (φ (g⁻¹ * h))) := by
  -- Cauchy–Schwarz for the kernel on `(1, g, h)`, with the vectors `(1, 0, 0)` and `(0, 1, -1)`.
  have h3 := (hφ.submatrix ![1, g, h]).normSq_star_dotProduct_mulVec_le ![1, 0, 0] ![0, 1, -1]
  have hc : RCLike.re (φ (h⁻¹ * g)) = RCLike.re (φ (g⁻¹ * h)) := by
    have := hφ.isHermitian.apply h g
    simp only [of_apply] at this
    rw [← this, RCLike.star_def, RCLike.conj_re]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, hc] at h3
  rw [← RCLike.normSq_eq_def', sub_eq_add_neg]
  linarith

/-- A positive-definite function is bounded. -/
theorem memℓp_infty : Memℓp φ ⊤ :=
  _root_.memℓp_infty ⟨RCLike.re (φ 1), by rintro _ ⟨g, rfl⟩; exact hφ.norm_apply_le_re_apply_one g⟩

end ApplyOne

/-- Sums of positive-definite functions are positive definite. -/
theorem inv_mul_add {φ ψ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (hψ : (of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef) :
    (of fun g h : G ↦ (φ + ψ) (g⁻¹ * h)).PosSemidef := by
  convert hφ.add hψ using 1
  ext
  simp

/-- Nonnegative real multiples of positive-definite functions are positive definite. -/
theorem inv_mul_smul {φ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    {a : ℝ} (ha : 0 ≤ a) : (of fun g h : G ↦ (a • φ) (g⁻¹ * h)).PosSemidef := by
  convert hφ.smul ha using 1
  ext
  simp

/-- The restriction of a positive-definite function on `G` along a group homomorphism `f : K →* G`
is positive definite. In particular, the restriction to a subgroup is positive definite. -/
theorem comp_monoidHom {φ : G → 𝕜} (hφ : (of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (f : K →* G) : (of fun a b : K ↦ φ (f (a⁻¹ * b))).PosSemidef := by
  convert hφ.submatrix f using 1
  ext a b
  simp

/-- **Extension by zero.** The extension by zero of a positive-definite function on a subgroup
`H` is a positive-definite function on `G`. -/
theorem extend_subtype {H : Subgroup G} {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) :
    (of fun g h : G ↦ Function.extend Subtype.val φ 0 (g⁻¹ * h)).PosSemidef := by
  classical
  -- The `H`-coordinate of `g` relative to the chosen representative of the coset `gH`.
  let c : G → H := QuotientGroup.sectionOffset Quotient.out QuotientGroup.out_eq'
  -- The kernel is the Hadamard product of the indicator of `gH = hH` with `φ (c g⁻¹ * c h)`.
  convert (H.posSemidef_ite_mem (R := 𝕜)).hadamard (hφ.submatrix c) using 1
  ext g h
  simp only [of_apply, hadamard_apply, submatrix_apply]
  by_cases hmem : g⁻¹ * h ∈ H
  · have hc : (c g)⁻¹ * c h = ⟨g⁻¹ * h, hmem⟩ := by
      ext
      simp [c, QuotientGroup.eq.mpr hmem, mul_assoc]
    rw [ite_eq_left hmem, one_mul, hc]
    exact Subtype.val_injective.extend_apply φ 0 ⟨g⁻¹ * h, hmem⟩
  · rw [ite_eq_right hmem, zero_mul, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦
      hmem (ha ▸ a.property), Pi.zero_apply]

end Matrix.PosSemidef

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G]

/-- A pointwise limit, along a nontrivial filter, of positive-definite functions on a group is
positive definite. -/
theorem posSemidef_inv_mul_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → G → 𝕜}
    {ψ : G → 𝕜} (hφ : ∀ i, (of fun g h : G ↦ φ i (g⁻¹ * h)).PosSemidef)
    (hψ : ∀ g, Tendsto (fun i ↦ φ i g) l (𝓝 (ψ g))) :
    (of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun g ↦ tendsto_pi_nhds.mpr fun h ↦ hψ (g⁻¹ * h))
    (Eventually.of_forall hφ)

variable {H : Subgroup G}

/-- For a section `s` of the projection `G → G ⧸ H`, the element `(s (g • x))⁻¹ * g * s x` lies in
`H`: both `s (g • x)` and `g * s x` represent the coset `g • x`. -/
theorem inv_mul_mul_mem_of_section {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x) (g : G)
    (x : G ⧸ H) : (s (g • x))⁻¹ * g * s x ∈ H := by
  rw [mul_assoc, ← QuotientGroup.eq, hs]
  nth_rewrite 1 [← hs x]
  exact MulAction.Quotient.smul_mk (H := H) g (s x)

variable [Fintype (G ⧸ H)]

/-- The function induced from a function `φ` on a subgroup `H` of finite index along a map
`s : G ⧸ H → G`, normally a section of the projection `G → G ⧸ H`: its value at `g` is the average
over the cosets `x` of the extension by zero of `φ` at `(s (g • x))⁻¹ * g * s x`. When `s` is a
section and `φ` is positive definite with `φ 1 = 1`, this is the coefficient of the induced unitary
representation at a unit vector spread evenly over the cosets. -/
def inducedFun (s : G ⧸ H → G) (φ : H → 𝕜) (g : G) : 𝕜 :=
  (Fintype.card (G ⧸ H) : 𝕜)⁻¹ * ∑ x, Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x)

/-- The defining formula of `TauCeti.inducedFun`. -/
theorem inducedFun_apply (s : G ⧸ H → G) (φ : H → 𝕜) (g : G) :
    inducedFun s φ g = (Fintype.card (G ⧸ H) : 𝕜)⁻¹ *
      ∑ x, Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x) :=
  (rfl)

/-- The induced function agrees with `φ` at the identity. -/
@[simp]
theorem inducedFun_one (s : G ⧸ H → G) (φ : H → 𝕜) : inducedFun s φ 1 = φ 1 := by
  have h1 : Function.extend Subtype.val φ 0 (1 : G) = φ 1 :=
    Subtype.val_injective.extend_apply φ 0 (1 : H)
  simp [inducedFun_apply, h1]

/-- **Induction.** The function induced from a positive-definite function on a subgroup of finite
index is positive definite, along any map `s : G ⧸ H → G`. -/
theorem posSemidef_inducedFun (s : G ⧸ H → G) {φ : H → 𝕜}
    (hφ : (of fun a b : H ↦ φ (a⁻¹ * b)).PosSemidef) :
    (of fun g h : G ↦ inducedFun s φ (g⁻¹ * h)).PosSemidef := by
  -- After the substitution `x = h⁻¹ • y`, the term of the coset `y` is the kernel of the
  -- extension by zero of `φ` evaluated at `g * s (g⁻¹ • y)` and `h * s (h⁻¹ • y)`.
  convert (posSemidef_sum Finset.univ fun y _ ↦
    hφ.extend_subtype.submatrix fun g ↦ g * s (g⁻¹ • y)).smul
      (by simp : (0 : 𝕜) ≤ (Fintype.card (G ⧸ H) : 𝕜)⁻¹) using 1
  refine Matrix.ext fun g h ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, of_apply, submatrix_apply, inducedFun_apply,
    smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm h : Equiv.Perm (G ⧸ H)) _ _ fun x ↦ ?_
  simp [smul_smul, mul_assoc]

/-- The function induced from a function vanishing at infinity on a subgroup of finite index
vanishes at infinity. -/
theorem tendsto_inducedFun_cofinite (s : G ⧸ H → G) {φ : H → 𝕜}
    (hφ : Tendsto φ cofinite (𝓝 0)) : Tendsto (inducedFun s φ) cofinite (𝓝 0) := by
  -- Each `g ↦ (s (g • x))⁻¹ * g * s x` has finite fibres, since `g` is recovered from its value
  -- `k` as `s (g • x) * k * (s x)⁻¹` and `s` has finite range.
  have hfib (x : G ⧸ H) : Tendsto (fun g ↦ (s (g • x))⁻¹ * g * s x) cofinite cofinite := by
    refine Tendsto.cofinite_of_finite_preimage_singleton fun k ↦ Set.Finite.to_subtype <|
      ((Set.finite_range s).image fun r ↦ r * k * (s x)⁻¹).subset fun g hg ↦ ?_
    refine ⟨s (g • x), Set.mem_range_self _, ?_⟩
    rw [← Set.mem_singleton_iff.mp hg]
    group
  have hext : Tendsto (Function.extend Subtype.val φ 0) cofinite (𝓝 0) :=
    hφ.extend_cofinite Subtype.val (pure_le_nhds 0)
  have h := (tendsto_finsetSum Finset.univ fun x _ ↦ hext.comp (hfib x)).const_mul
    (Fintype.card (G ⧸ H) : 𝕜)⁻¹
  rw [Finset.sum_const_zero, mul_zero] at h
  exact h.congr fun g ↦ (inducedFun_apply s φ g).symm

/-- If `φ` is within `ε` of `1` at the finitely many elements `(s (g • x))⁻¹ * g * s x` of `H`, then
the induced function is within `ε` of `1` at `g`. -/
theorem norm_inducedFun_sub_one_lt {s : G ⧸ H → G} (hs : ∀ x, (s x : G ⧸ H) = x) {φ : H → 𝕜}
    {g : G} {ε : ℝ}
    (hφ : ∀ x, ‖φ ⟨(s (g • x))⁻¹ * g * s x, inv_mul_mul_mem_of_section hs g x⟩ - 1‖ < ε) :
    ‖inducedFun s φ g - 1‖ < ε := by
  have hcard : (Fintype.card (G ⧸ H) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hext (x : G ⧸ H) : Function.extend Subtype.val φ 0 ((s (g • x))⁻¹ * g * s x) =
      φ ⟨_, inv_mul_mul_mem_of_section hs g x⟩ :=
    Subtype.val_injective.extend_apply φ 0 ⟨_, inv_mul_mul_mem_of_section hs g x⟩
  -- `inducedFun s φ g - 1` is the average of the differences `φ (…) - 1`.
  have heq : inducedFun s φ g - 1 = (Fintype.card (G ⧸ H) : 𝕜)⁻¹ *
      ∑ x, (φ ⟨_, inv_mul_mul_mem_of_section hs g x⟩ - 1) := by
    simp only [inducedFun_apply, hext, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hcard]
  rw [heq, norm_mul, norm_inv, RCLike.norm_natCast]
  have hpos : (0 : ℝ) < Fintype.card (G ⧸ H) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_lt_iff₀ hpos]
  calc ‖∑ x, (φ ⟨_, inv_mul_mul_mem_of_section hs g x⟩ - 1)‖
      ≤ ∑ x, ‖φ ⟨_, inv_mul_mul_mem_of_section hs g x⟩ - 1‖ := norm_sum_le _ _
    _ < ∑ _x : G ⧸ H, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hφ x
    _ = Fintype.card (G ⧸ H) * ε := by simp

end TauCeti
