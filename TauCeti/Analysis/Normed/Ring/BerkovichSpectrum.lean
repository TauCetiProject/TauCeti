/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.IsBounded
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm
public import Mathlib.Topology.ContinuousMap.Basic
-- Supplies metrizability of the second countable spectrum of a separable ring.
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order.Compact
public import TauCeti.Analysis.Normed.Ring.Completion

import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Seminorm

/-!
# The Berkovich spectrum of a seminormed ring

For a seminormed ring `A`, the Berkovich spectrum `M(A)` (`TauCeti.Spectrum A`) is the
set of multiplicative seminorms `x` on `A` dominated by the norm, `x a ≤ ‖a‖` for every `a`, with
the topology of pointwise convergence. Points are actual real-valued seminorms, not equivalence
classes, and neither completeness, a base field, nor a multiplicative or nonarchimedean norm is
assumed. The norm is part of the data: `ℤ` with its usual norm and with its trivial norm have the
same discrete topology but different spectra.

This is the spectrum `M(A)` of Berkovich's book. It is not the spectrum of continuous
nonarchimedean seminorms normalized to take the value `1/2` at a topologically nilpotent unit `ϖ`.

A point `x` is coerced to a function `A → ℝ` and is an instance of `MulRingSeminormClass`, so
`map_one`, `map_mul`, `map_zero`, `map_neg_eq_map`, `map_add_le_add` and `apply_nonneg` apply to
it directly.

## Main definitions and results

* `TauCeti.Spectrum A`: the norm-dominated multiplicative seminorms on `A`.
* `TauCeti.Spectrum.isEmpty_of_norm_one_eq_zero`: if `‖1‖ = 0`, `M(A)` is empty.
* `TauCeti.Spectrum.eq_zero_of_isNilpotent`, `TauCeti.Spectrum.map_add_eq_left_of_isNilpotent`,
  `TauCeti.Spectrum.not_exists_apply_eq_norm_of_isNilpotent`: spectrum points vanish on
  nilpotents and are invariant under nilpotent perturbations.
* `TauCeti.Spectrum.apply_le_of_forall_norm_pow_le`: a bound `‖aⁿ‖ ≤ C cⁿ` for all `n` bounds the
  value at `a` of every point by `c`.
* `TauCeti.Spectrum.apply_eq_of_forall_norm_pow_le`: such bounds for a unit with `c` and for its
  inverse with `c⁻¹` give the unit the value `c` at every point.
* `TauCeti.Spectrum.exists_isUnit_apply_lt_apply_lt`: two points with the same value `c < 1` at a
  unit are separated by comparisons with a unit.
* `TauCeti.Spectrum.ofIsBoundedWrt`: a multiplicative seminorm bounded by a constant
  multiple of the norm is a point; by the power trick
  (`RingHom.isBoundedWrt_norm_iff`) the bounded points of Berkovich's definition are exactly
  the dominated ones.
* `TauCeti.Spectrum.isEmbedding_coe`: evaluation embeds `M(A)` into `A → ℝ`, and
  `TauCeti.Spectrum.range_coe` describes the image as the functions underlying multiplicative
  seminorms that are dominated by the norm.
* `TauCeti.Spectrum.isClosed_range_coe`: that image is closed.
* `TauCeti.Spectrum.instCompactSpace`: `M(A)` is compact, since the image lies in
  `∏ₐ [0, ‖a‖]`. No completeness or nontriviality is assumed; the spectrum of a ring with
  `‖1‖ < 1`, the zero ring for instance, is empty.
* `TauCeti.Spectrum.instT2Space`: `M(A)` is Hausdorff.
* `TauCeti.Spectrum.isClosedEmbedding_eval_of_denseRange`: evaluation on any dense family
  embeds `M(A)` as a closed subspace of a product of real lines. For separable `A`, the
  spectrum is second countable and hence metrizable.
* `TauCeti.Spectrum.comap`: a bounded ring homomorphism `f : A →+* B` induces the
  continuous map `M(B) → M(A)`, `x ↦ x ∘ f`, contravariantly functorially.
* `TauCeti.Spectrum.completionHomeomorph`: restriction from the completion `Â` of `A`
  is a homeomorphism `M(Â) ≃ₜ M(A)` that does not change the value at any `a : A`. Its inverse
  extends a point by continuity, which is possible since every point is `1`-Lipschitz
  (`TauCeti.Spectrum.lipschitzWith_one`). Statements about the spectra of complete
  normed rings thus transfer to arbitrary seminormed rings.
* `TauCeti.Spectrum.retractHomeomorph`: homeomorphism `M(B) ≃ₜ M(A)` for a bounded retraction
  modulo nilpotents.
* `TauCeti.Spectrum.normPoint`, `TauCeti.Spectrum.instPartialOrder`,
  `TauCeti.Spectrum.instOrderTop`: the norm of a seminormed ring with multiplicative norm and
  `‖1‖ = 1` is the top point for the pointwise domination order, and for a normed division ring it
  is the only point (`TauCeti.Spectrum.eq_normPoint`).

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.2.
* M. Temkin, *Introduction to Berkovich analytic spaces*, Definition/Exercise 2.1.2.1(i),
  Definition 2.2.2.1(i), Fact 2.2.2.3(i) and Exercise 2.2.2.4(i).
* J. Anschütz, G. Bosco, A.-C. Le Bras, J. E. Rodríguez Camargo and P. Scholze,
  *Analytic de Rham stacks of Fargues–Fontaine curves*, arXiv:2510.15196v2, Remark 3.1.6.
-/

public section

open Set Topology UniformSpace

namespace TauCeti

/-- The Berkovich spectrum `M(A)` of a seminormed ring `A`: the multiplicative seminorms on `A`
that are dominated by the norm of `A`. Its topology, the topology of pointwise convergence, is
`TauCeti.Spectrum.instTopologicalSpace`. -/
structure Spectrum (A : Type*) [SeminormedRing A] where
  /-- The underlying multiplicative seminorm of a point of the Berkovich spectrum. -/
  toMulRingSeminorm : MulRingSeminorm A
  /-- A point of the Berkovich spectrum is dominated by the norm. -/
  apply_le_norm' : ∀ a, toMulRingSeminorm a ≤ ‖a‖

namespace Spectrum

section SeminormedRing

variable {A B C : Type*} [SeminormedRing A] [SeminormedRing B] [SeminormedRing C]

instance : FunLike (Spectrum A) A ℝ where
  coe x := x.toMulRingSeminorm
  coe_injective x y h := by
    obtain ⟨p, _⟩ := x
    obtain ⟨q, _⟩ := y
    congr
    exact DFunLike.coe_injective h

instance : MulRingSeminormClass (Spectrum A) A ℝ where
  map_zero x := map_zero x.toMulRingSeminorm
  map_one x := map_one x.toMulRingSeminorm
  map_mul x := map_mul x.toMulRingSeminorm
  map_add_le_add x := map_add_le_add x.toMulRingSeminorm
  map_neg_eq_map x := map_neg_eq_map x.toMulRingSeminorm

@[simp]
theorem coe_toMulRingSeminorm (x : Spectrum A) : ⇑x.toMulRingSeminorm = ⇑x :=
  (rfl)

@[simp]
theorem coe_mk (p : MulRingSeminorm A) (hp : ∀ a, p a ≤ ‖a‖) :
    ⇑(⟨p, hp⟩ : Spectrum A) = ⇑p :=
  (rfl)

/-- Two points of the Berkovich spectrum with the same values are equal. -/
@[ext]
theorem ext {x y : Spectrum A} (h : ∀ a, x a = y a) : x = y :=
  DFunLike.ext x y h

theorem toMulRingSeminorm_injective :
    Function.Injective (toMulRingSeminorm : Spectrum A → MulRingSeminorm A) :=
  fun x y h => ext fun a => by simp [← coe_toMulRingSeminorm, h]

/-- A point of the Berkovich spectrum is dominated by the norm. -/
theorem apply_le_norm (x : Spectrum A) (a : A) : x a ≤ ‖a‖ :=
  x.apply_le_norm' a

/-- If the norms of the powers of `a` grow at most like `cⁿ`, every point is at most `c` at `a`. -/
theorem apply_le_of_forall_norm_pow_le (x : Spectrum A) {a : A} {c C : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ‖a ^ n‖ ≤ C * c ^ n) : x a ≤ c :=
  le_of_forall_pow_two_pow_le hc fun j ↦ by
    rw [← map_pow]
    exact (x.apply_le_norm _).trans (h _)

/-- A point that is at most `c` at a unit and at most `c⁻¹` at its inverse has the value `c` at the
unit. -/
theorem apply_eq_of_apply_le_of_apply_inv_le (x : Spectrum A) {u : Aˣ} {c : ℝ}
    (h : x (u : A) ≤ c) (h' : x ((u⁻¹ : Aˣ) : A) ≤ c⁻¹) : x (u : A) = c := by
  have hmul : x (u : A) * x ((u⁻¹ : Aˣ) : A) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpos : 0 < x (u : A) :=
    (apply_nonneg x _).lt_of_ne (left_ne_zero_of_mul_eq_one hmul).symm
  refine h.antisymm ((inv_le_inv₀ hpos (hpos.trans_le h)).mp ?_)
  rwa [← eq_inv_of_mul_eq_one_right hmul]

/-- If the norms of the powers of a unit grow at most like `cⁿ`, and those of its inverse at most
like `c⁻ⁿ`, the unit has the value `c` at every point. -/
theorem apply_eq_of_forall_norm_pow_le (x : Spectrum A) {u : Aˣ} {c C D : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ‖(u : A) ^ n‖ ≤ C * c ^ n)
    (h' : ∀ n : ℕ, ‖((u⁻¹ : Aˣ) : A) ^ n‖ ≤ D * c⁻¹ ^ n) : x (u : A) = c :=
  x.apply_eq_of_apply_le_of_apply_inv_le (x.apply_le_of_forall_norm_pow_le hc h)
    (x.apply_le_of_forall_norm_pow_le (inv_pos.mpr hc) h')

/-- Suppose that a unit has the same value `c < 1` at two points `x` and `y`. If `x a < y a`, then
some `b` and some unit `v` satisfy `x b < x v` and `y v < y b`. -/
theorem exists_isUnit_apply_lt_apply_lt {x y : Spectrum A} {u a : A} {c : ℝ} (hu : IsUnit u)
    (hc : c < 1) (hx : x u = c) (hy : y u = c) (h : x a < y a) :
    ∃ b v : A, IsUnit v ∧ x b < x v ∧ y v < y b := by
  have hc₀ : 0 < c := hx ▸ (apply_nonneg x u).lt_of_ne (hu.map x).ne_zero.symm
  obtain ⟨u, rfl⟩ := hu
  have hpow (z : Spectrum A) (hz : z (u : A) = c) (m : ℤ) : z ((u ^ m : Aˣ) : A) = c ^ m := by
    simpa using Units.map_val_zpow (g := z) (v := Units.mk0 c hc₀.ne') hz m
  obtain ⟨n, m, -, hl, hr⟩ := exists_pow_lt_zpow_lt_pow (apply_nonneg x a) h hc₀ hc
  exact ⟨a ^ n, (u ^ m : Aˣ), (u ^ m).isUnit, by rwa [map_pow, hpow x hx],
    by rwa [map_pow, hpow y hy]⟩

/-- A ring with a point in its Berkovich spectrum has `1 ≤ ‖1‖`. -/
theorem one_le_norm_one (x : Spectrum A) : 1 ≤ ‖(1 : A)‖ := by
  simpa using x.apply_le_norm 1

/-- If `‖(1 : A)‖ = 0`, then `Spectrum A` is empty. -/
theorem isEmpty_of_norm_one_eq_zero (h : ‖(1 : A)‖ = 0) : IsEmpty (Spectrum A) :=
  ⟨fun x ↦ absurd (h ▸ x.one_le_norm_one) (not_le_of_gt zero_lt_one)⟩

/-- A ring whose Berkovich spectrum has a point is nontrivial. -/
theorem nontrivial (x : Spectrum A) : Nontrivial A :=
  ⟨⟨1, 0, fun h => by simpa [h] using map_one x⟩⟩

/-- The zero ring has empty Berkovich spectrum. -/
instance [Subsingleton A] : IsEmpty (Spectrum A) :=
  ⟨fun x => not_nontrivial A x.nontrivial⟩

/-- Every point of `Spectrum A` vanishes on nilpotent elements. -/
theorem eq_zero_of_isNilpotent (x : Spectrum A) {a : A} (ha : IsNilpotent a) : x a = 0 :=
  x.toMulRingSeminorm.eq_zero_of_isNilpotent ha

/-- Adding a nilpotent element leaves every point of `Spectrum A` unchanged. -/
theorem map_add_eq_left_of_isNilpotent (x : Spectrum A) (a : A) {b : A} (hb : IsNilpotent b) :
    x (a + b) = x a :=
  map_add_eq_left_of_map_eq_zero x a (x.eq_zero_of_isNilpotent hb)

/-- If a seminormed ring contains a nilpotent element of nonzero norm, no point of `Spectrum A`
equals the ambient norm. -/
theorem not_exists_apply_eq_norm_of_isNilpotent {a : A} (ha : IsNilpotent a)
    (ha_norm : ‖a‖ ≠ 0) : ¬∃ x : Spectrum A, ∀ b, x b = ‖b‖ := by
  rintro ⟨x, hx⟩
  exact ha_norm (by rw [← hx a, x.eq_zero_of_isNilpotent ha])

/-! ### Bounded points -/

/-- A multiplicative seminorm bounded by a constant multiple of the norm, as a point of the
Berkovich spectrum; it is dominated by the norm itself by the power trick. -/
noncomputable def ofIsBoundedWrt (p : MulRingSeminorm A)
    (hp : (RingHom.id A).IsBoundedWrt norm p) : Spectrum A :=
  ⟨p, (RingHom.isBoundedWrt_norm_iff p (RingHom.id A)).mp hp⟩

@[simp]
theorem coe_ofIsBoundedWrt (p : MulRingSeminorm A) (hp : (RingHom.id A).IsBoundedWrt norm p) :
    ⇑(ofIsBoundedWrt p hp) = ⇑p :=
  (rfl)

/-! ### The topology of pointwise convergence -/

/-- The topology of pointwise convergence on the Berkovich spectrum, induced by the evaluation
map `M(A) → (A → ℝ)`. -/
instance instTopologicalSpace : TopologicalSpace (Spectrum A) :=
  .induced (fun x : Spectrum A => (x : A → ℝ)) inferInstance

/-- Evaluation embeds the Berkovich spectrum into the product space `A → ℝ`. -/
theorem isEmbedding_coe : IsEmbedding (fun x : Spectrum A => (x : A → ℝ)) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

/-- A map into the Berkovich spectrum is continuous exactly when each of its evaluations is. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Spectrum A} :
    Continuous f ↔ ∀ a, Continuous fun z => f z a := by
  rw [isEmbedding_coe.isInducing.continuous_iff, continuous_pi_iff]
  rfl

/-- The evaluation map of the Berkovich spectrum is continuous. -/
@[fun_prop, continuity]
theorem continuous_coe : Continuous (fun x : Spectrum A => (x : A → ℝ)) :=
  isEmbedding_coe.continuous

/-- Evaluation at a ring element is continuous on the Berkovich spectrum. -/
@[fun_prop, continuity]
theorem continuous_eval (a : A) : Continuous fun x : Spectrum A => x a :=
  (_root_.continuous_apply a).comp continuous_coe

/-- The image of the evaluation map: the functions underlying multiplicative seminorms
(`MulRingSeminorm.range_coe`) with `v a ≤ ‖a‖` for every `a`. -/
theorem range_coe : range (fun x : Spectrum A => (x : A → ℝ)) =
    range (fun p : MulRingSeminorm A => (p : A → ℝ)) ∩ {v | ∀ a, v a ≤ ‖a‖} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.toMulRingSeminorm, rfl⟩, x.apply_le_norm⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- The image of the evaluation map of the Berkovich spectrum is closed in `A → ℝ`. -/
theorem isClosed_range_coe : IsClosed (range (fun x : Spectrum A => (x : A → ℝ))) := by
  rw [range_coe, ofPred_forall]
  exact MulRingSeminorm.isClosed_range_coe.inter <|
    isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)

/-- The evaluation map of the Berkovich spectrum is a closed embedding. -/
theorem isClosedEmbedding_coe :
    IsClosedEmbedding (fun x : Spectrum A => (x : A → ℝ)) :=
  ⟨isEmbedding_coe, isClosed_range_coe⟩

/-- The image of the evaluation map lies in the product `∏ₐ [0, ‖a‖]`. -/
theorem range_coe_subset_pi :
    range (fun x : Spectrum A => (x : A → ℝ)) ⊆ univ.pi fun a => Icc 0 ‖a‖ := by
  rintro _ ⟨x, rfl⟩ a -
  exact ⟨apply_nonneg x a, x.apply_le_norm a⟩

/-- The Berkovich spectrum of a seminormed ring is compact. -/
instance instCompactSpace : CompactSpace (Spectrum A) :=
  ⟨isEmbedding_coe.isCompact_iff.mpr <| by
    simpa using (isCompact_univ_pi fun a => isCompact_Icc).of_isClosed_subset
      isClosed_range_coe range_coe_subset_pi⟩

/-- The Berkovich spectrum of a seminormed ring is Hausdorff. -/
instance instT2Space : T2Space (Spectrum A) :=
  isEmbedding_coe.t2Space

/-! ### Pullback along bounded homomorphisms -/

/-- The continuous map of Berkovich spectra `M(B) → M(A)`, `x ↦ x ∘ f`, induced by a bounded ring
homomorphism `f : A →+* B`. -/
noncomputable def comap (f : A →+* B) (hf : f.IsBounded) :
    C(Spectrum B, Spectrum A) where
  toFun x := ⟨x.toMulRingSeminorm.comp f, by
    obtain ⟨C, hC, hfC⟩ := hf
    simpa using (RingHom.isBoundedWrt_norm_iff x f).mp
      ⟨C, hC, fun a => (x.apply_le_norm (f a)).trans (hfC a)⟩⟩
  continuous_toFun := continuous_iff.mpr fun a => by simpa using continuous_eval (f a)

@[simp]
theorem comap_apply (f : A →+* B) (hf : f.IsBounded) (x : Spectrum B) (a : A) :
    comap f hf x a = x (f a) := by
  simp [comap]

@[simp]
theorem comap_id : comap (RingHom.id A) RingHom.isBounded_id = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => ext fun a => by simp

theorem comap_comp (g : B →+* C) (f : A →+* B) (hg : g.IsBounded) (hf : f.IsBounded) :
    comap (g.comp f) (hg.comp hf) = (comap f hf).comp (comap g hg) :=
  ContinuousMap.ext fun x => ext fun a => by simp

/-! ### Lipschitz continuity and the completion -/

/-- A point of the Berkovich spectrum is `1`-Lipschitz: `|x a - x b| ≤ x (a - b) ≤ ‖a - b‖`. -/
theorem lipschitzWith_one (x : Spectrum A) : LipschitzWith 1 x :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simpa [Real.dist_eq, dist_eq_norm] using
      (abs_sub_map_le_sub x a b).trans (x.apply_le_norm (a - b))

/-- A point of the Berkovich spectrum is uniformly continuous. -/
theorem uniformContinuous (x : Spectrum A) : UniformContinuous x :=
  x.lipschitzWith_one.uniformContinuous

/-- A point of the Berkovich spectrum is continuous. -/
protected theorem continuous (x : Spectrum A) : Continuous x :=
  x.lipschitzWith_one.continuous

/-- Evaluation on a dense family is a closed embedding of the spectrum. -/
theorem isClosedEmbedding_eval_of_denseRange {ι : Type*} {u : ι → A} (hu : DenseRange u) :
    IsClosedEmbedding (fun x : Spectrum A ↦ fun i ↦ x (u i)) :=
  (continuous_pi fun i ↦ continuous_eval (u i)).isClosedEmbedding fun x y h ↦
    DFunLike.coe_injective (hu.equalizer x.continuous y.continuous h)

/-- The spectrum of a separable ring is second countable. -/
instance [TopologicalSpace.SeparableSpace A] : SecondCountableTopology (Spectrum A) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq A
  exact (isClosedEmbedding_eval_of_denseRange hu).isEmbedding.secondCountableTopology

/-- The extension by continuity of a point of `M(A)` to the completion of `A`, a point of the
Berkovich spectrum of the completion. -/
noncomputable def extendCompletion (x : Spectrum A) :
    Spectrum (Completion A) where
  toMulRingSeminorm := x.toMulRingSeminorm.completion x.uniformContinuous
  apply_le_norm' a := by
    induction a using Completion.induction_on with
    | hp => exact isClosed_le (MulRingSeminorm.continuous_completion _ _) continuous_norm
    | ih a => simpa using x.apply_le_norm a

@[simp]
theorem extendCompletion_coe (x : Spectrum A) (a : A) :
    x.extendCompletion a = x a := by
  simp [extendCompletion, ← coe_toMulRingSeminorm]

/-- Restriction to `A`, as an equivalence between the Berkovich spectrum of the completion of
`A` and that of `A`. -/
private noncomputable def completionEquiv :
    Spectrum (Completion A) ≃ Spectrum A where
  toFun := comap Completion.coeRingHom Completion.isBounded_coeRingHom
  invFun := extendCompletion
  left_inv y := ext <| Completion.ext' (Spectrum.continuous _) y.continuous
    fun a => by simp
  right_inv x := ext fun a => by simp

private theorem coe_completionEquiv :
    ⇑(completionEquiv : Spectrum (Completion A) ≃ Spectrum A) =
      ⇑(comap Completion.coeRingHom Completion.isBounded_coeRingHom) :=
  (rfl)

/-- Restriction to `A` is a homeomorphism from the Berkovich spectrum of the completion of `A`
onto that of `A`; its inverse extends a point by continuity. -/
noncomputable def completionHomeomorph :
    Spectrum (Completion A) ≃ₜ Spectrum A :=
  Continuous.homeoOfEquivCompactToT2 (f := completionEquiv) <| by
    rw [coe_completionEquiv]
    exact ContinuousMap.continuous _

@[simp]
theorem completionHomeomorph_apply (x : Spectrum (Completion A)) (a : A) :
    completionHomeomorph x a = x a := by
  simp [completionHomeomorph, ← Homeomorph.coe_toEquiv, coe_completionEquiv]

/-- The inverse of `completionHomeomorph` extends a point by continuity. -/
@[simp]
theorem completionHomeomorph_symm_apply (x : Spectrum A) :
    completionHomeomorph.symm x = x.extendCompletion :=
  (rfl)

theorem completionHomeomorph_symm_apply_coe (x : Spectrum A) (a : A) :
    completionHomeomorph.symm x a = x a := by
  simp

/-- If `φ : A →+* B` and `ψ : B →+* A` are bounded ring homomorphisms with `ψ ∘ φ = id` such that
`b - φ (ψ b)` is nilpotent for every `b : B`, then `comap φ` and `comap ψ` form a homeomorphism
`Spectrum B ≃ₜ Spectrum A`. -/
noncomputable def retractHomeomorph (φ : A →+* B) (hφ : φ.IsBounded) (ψ : B →+* A)
    (hψ : ψ.IsBounded) (hψφ : ∀ a : A, ψ (φ a) = a)
    (hnil : ∀ b : B, IsNilpotent (b - φ (ψ b))) :
    Spectrum B ≃ₜ Spectrum A where
  toFun := comap φ hφ
  invFun := comap ψ hψ
  left_inv y := ext fun b ↦ by
    simp only [comap_apply]
    conv_rhs => rw [(add_sub_cancel (φ (ψ b)) b).symm]
    exact (y.map_add_eq_left_of_isNilpotent (φ (ψ b)) (hnil b)).symm
  right_inv x := ext fun a ↦ by simp [hψφ a]
  continuous_toFun := (comap φ hφ).continuous
  continuous_invFun := (comap ψ hψ).continuous

/-- Applying `retractHomeomorph` pulls back along `φ`. -/
@[simp]
theorem retractHomeomorph_apply (φ : A →+* B) (hφ : φ.IsBounded) (ψ : B →+* A)
    (hψ : ψ.IsBounded) (hψφ : ∀ a : A, ψ (φ a) = a)
    (hnil : ∀ b : B, IsNilpotent (b - φ (ψ b))) (y : Spectrum B) (a : A) :
    retractHomeomorph φ hφ ψ hψ hψφ hnil y a = y (φ a) :=
  comap_apply φ hφ y a

/-- Applying `(retractHomeomorph ...).symm` pulls back along `ψ`. -/
@[simp]
theorem retractHomeomorph_symm_apply (φ : A →+* B) (hφ : φ.IsBounded) (ψ : B →+* A)
    (hψ : ψ.IsBounded) (hψφ : ∀ a : A, ψ (φ a) = a)
    (hnil : ∀ b : B, IsNilpotent (b - φ (ψ b))) (x : Spectrum A) (b : B) :
    (retractHomeomorph φ hφ ψ hψ hψφ hnil).symm x b = x (ψ b) :=
  comap_apply ψ hψ x b

end SeminormedRing

/-! ### The norm point -/

section NormPoint

variable {A : Type*} [SeminormedRing A] [NormOneClass A] [NormMulClass A]

/-- The norm of a seminormed ring with multiplicative norm and `‖1‖ = 1`, as a point of its
Berkovich spectrum. -/
noncomputable def normPoint : Spectrum A where
  toMulRingSeminorm :=
    { normRingSeminorm A with
      map_one' := norm_one
      map_mul' := norm_mul }
  apply_le_norm' _ := le_rfl

@[simp]
theorem coe_normPoint : ⇑(normPoint : Spectrum A) = norm :=
  (rfl)

theorem normPoint_apply (a : A) : (normPoint : Spectrum A) a = ‖a‖ :=
  (rfl)

/-- The multiplicative map underlying the norm point is `normHom`. -/
@[simp]
theorem toMonoidWithZeroHom_toMulRingSeminorm_normPoint :
    (normPoint : Spectrum A).toMulRingSeminorm.toMonoidWithZeroHom = normHom :=
  (rfl)

/-- A point of the Berkovich spectrum is the norm point exactly when its values are the norms. -/
theorem eq_normPoint_iff {x : Spectrum A} : x = normPoint ↔ ∀ a, x a = ‖a‖ :=
  ⟨fun h a => h ▸ normPoint_apply a, fun h => ext fun a => (h a).trans (normPoint_apply a).symm⟩

end NormPoint

/-! ### Pointwise order -/

section Order

variable {A : Type*} [SeminormedRing A]

/-- The pointwise domination order on `Spectrum A`, given by `x ≤ y ↔ ∀ a, x a ≤ y a`
(distinct from the trivial topological specialization order of the Hausdorff topology on
`Spectrum A`). -/
instance instPartialOrder : PartialOrder (Spectrum A) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

/-- Pointwise characterization of the order on `Spectrum A`. -/
@[simp]
theorem le_def {x y : Spectrum A} : x ≤ y ↔ ∀ a, x a ≤ y a :=
  Iff.rfl

section NormMulClass

variable [NormOneClass A] [NormMulClass A]

/-- When the ambient norm is multiplicative and normalized, `normPoint` is the greatest element
of `Spectrum A`. -/
noncomputable instance instOrderTop : OrderTop (Spectrum A) where
  top := normPoint
  le_top x := le_def.2 fun a ↦ by
    rw [normPoint_apply]
    exact x.apply_le_norm a

/-- The top element of `Spectrum A` is `normPoint`. -/
@[simp]
theorem top_eq_normPoint : (⊤ : Spectrum A) = normPoint :=
  (rfl)

/-- When the ambient norm is multiplicative and normalized, `normPoint` attains the maximum of
`x a` over `Spectrum A` for every `a : A` simultaneously. -/
theorem isGreatest_range_eval_of_normMulClass (a : A) :
    IsGreatest (Set.range fun x : Spectrum A ↦ x a) ‖a‖ :=
  ⟨⟨normPoint, normPoint_apply a⟩, by rintro _ ⟨x, rfl⟩; exact x.apply_le_norm a⟩

/-- When the ambient norm is multiplicative and normalized, the supremum over `Spectrum A` at `a`
equals `‖a‖`. -/
theorem sSup_range_eval_of_normMulClass (a : A) :
    sSup (Set.range fun x : Spectrum A ↦ x a) = ‖a‖ :=
  (isGreatest_range_eval_of_normMulClass a).csSup_eq

end NormMulClass

end Order

section NormedDivisionRing

variable {K : Type*} [NormedDivisionRing K]

/-- On a normed division ring every point of the Berkovich spectrum is the norm point. -/
theorem eq_normPoint (x : Spectrum K) : x = normPoint := by
  -- `x a⁻¹ ≤ ‖a‖⁻¹`, so `1 = x a * x a⁻¹` forces `‖a‖ ≤ x a`.
  refine eq_normPoint_iff.mpr fun a => (x.apply_le_norm a).antisymm ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hinv : x a⁻¹ ≤ ‖a‖⁻¹ := (x.apply_le_norm a⁻¹).trans_eq (norm_inv a)
  have h1 : x a * x a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have : 1 ≤ x a * ‖a‖⁻¹ := h1 ▸ mul_le_mul_of_nonneg_left hinv (apply_nonneg x a)
  rwa [le_mul_inv_iff₀ hpos, one_mul] at this

/-- The Berkovich spectrum of a normed division ring is the single point `normPoint`. -/
noncomputable instance : Unique (Spectrum K) where
  default := normPoint
  uniq := eq_normPoint

end NormedDivisionRing

end Spectrum

end TauCeti
