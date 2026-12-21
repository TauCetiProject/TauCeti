/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.QuadraticForm.NegDefKernel
public import TauCeti.Topology.Algebra.PointwiseTopology.Module
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Central charges with negative definite kernel

A central charge on a lattice `Λ` is an additive map `W : Λ →+ ℂ`; its real-linear extension is
`W_ℝ = W.toIntLinearMap.liftBaseChange ℝ : ℝ ⊗[ℤ] Λ →ₗ[ℝ] ℂ`. In the support property of a
Bridgeland stability condition (Bayer–Macrì–Stellari, Definition A.3; Bayer, Definition 1.1), a
quadratic form `Q` on `ℝ ⊗[ℤ] Λ` is required to be negative definite on the kernel of the central
charge. For a fixed `Q`, the central charges satisfying this condition form the set
`TauCeti.negDefKernelCharges Q`. The effective deformation theorem (Bayer–Macrì–Stellari,
Proposition A.5; Bayer, Theorem 1.2) lifts paths of central charges that stay inside it.

For `Λ` finitely generated, `TauCeti.negDefKernelCharges Q` is open in `Λ →+ ℂ` for the topology
of pointwise convergence (`TauCeti.isOpen_negDefKernelCharges`). It contains every central charge
whose real-linear extension is injective, whatever `Q` is
(`TauCeti.mem_negDefKernelCharges_of_injective`).

The support property asks in addition that `Q` be nonnegative on the classes of the semistable
objects. For a set `S ⊆ ℝ ⊗[ℤ] Λ` of classes, with `ℝ ⊗[ℤ] Λ` finite-dimensional, some `Q` is
negative definite on the kernel of `W_ℝ` and nonnegative on `S` exactly when `W_ℝ` satisfies the
norm bound of Kontsevich–Soibelman on `S`: for a norm `x ↦ ‖L x‖` on `ℝ ⊗[ℤ] Λ`, given by an
injective linear map `L` into a normed space, there is `K > 0` with `‖L x‖ ≤ K |W_ℝ x|` for every
`x ∈ S`. For `Λ` finitely generated, the central charges with this norm bound on `S` therefore form
an open set, a union of the open sets `TauCeti.negDefKernelCharges Q`. Explicitly, the bound with
constant `K` for `W` gives the bound with constant `K (1 - K ε)⁻¹` for every `W'` with
`|W'_ℝ x - W_ℝ x| ≤ ε ‖L x‖` on `S` and `K ε < 1`.

## Main definitions

* `TauCeti.negDefKernelCharges`: the central charges whose kernel is `Q`-negative definite.

## Main results

* `TauCeti.isOpen_negDefKernelCharges`: this set is open.
* `TauCeti.exists_mem_negDefKernelCharges_and_nonneg_iff`: a quadratic form negative definite on
  the kernel of `W_ℝ` and nonnegative on a set `S` exists exactly when `W_ℝ` satisfies the norm
  bound on `S`.
* `TauCeti.isOpen_setOf_exists_norm_le`: for `Λ` finitely generated, the central charges with the
  norm bound on `S` form an open set.
* `TauCeti.norm_le_mul_inv_mul_norm_of_norm_sub_le`: the explicit norm bound for a perturbed
  central charge.

## Implementation notes

`ℝ ⊗[ℤ] Λ` carries no norm, so the norm bound is stated for `x ↦ ‖L x‖` with `L` injective, as in
`TauCeti.PreStabilityCondition.exists_supportProperty_iff_exists_norm_le`, and proved in the range
of `L`. The openness of the norm bound is deduced from the quadratic forms, not from the explicit
bound: the latter would need the operator norm of `W'_ℝ - W_ℝ` to depend continuously on `W'` for
the topology of pointwise convergence.

## References

* A. Bayer, E. Macrì, P. Stellari, *The space of stability conditions on abelian threefolds, and
  on some Calabi–Yau threefolds*, Invent. Math. 206 (2016), Appendix A, Definitions A.2 and A.3
  and Lemma A.4.
* A. Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), §§1–2.
* M. Kontsevich, Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants and
  cluster transformations*, arXiv:0811.2435, §1.2.
* `derived-alg-geo-lean`, https://github.com/chris-dare-dev/derived-alg-geo-lean, at commit
  `0f72cbc2`, file `Basic.lean` of the folder
  `DerivedAlgGeo/CategoryTheory/Triangulated/StabilityCondition/Weak/Support/Predicate/`
  (MIT licence). Its `hasSupportProperty_iff`, `hasSupportProperty_of_norm_sub_le` and
  `isOpen_hasSupportProperty`, stated there for a linear map on a finite-dimensional normed space,
  for continuous functions homogeneous of degree two in place of quadratic forms, and for the
  operator norm, are followed by
  `TauCeti.exists_mem_negDefKernelCharges_and_nonneg_iff`,
  `TauCeti.norm_le_mul_inv_mul_norm_of_norm_sub_le` and `TauCeti.isOpen_setOf_exists_norm_le`.
-/

public section

open scoped TauCeti.PointwiseTopology TensorProduct

namespace TauCeti

variable {Λ : Type*} [AddCommGroup Λ]

/-- The central charges `W : Λ →+ ℂ` whose kernel is negative definite for the quadratic form `Q`
on `ℝ ⊗[ℤ] Λ`: `Q x < 0` for every nonzero `x` in the kernel of the real-linear extension
`W_ℝ = W.toIntLinearMap.liftBaseChange ℝ` of `W`. -/
def negDefKernelCharges (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) : Set (Λ →+ ℂ) :=
  {W | ∀ x : ℝ ⊗[ℤ] Λ, W.toIntLinearMap.liftBaseChange ℝ x = 0 → x ≠ 0 → Q x < 0}

@[simp]
theorem mem_negDefKernelCharges {Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)} {W : Λ →+ ℂ} :
    W ∈ negDefKernelCharges Q ↔
      ∀ x : ℝ ⊗[ℤ] Λ, W.toIntLinearMap.liftBaseChange ℝ x = 0 → x ≠ 0 → Q x < 0 :=
  Iff.rfl

/-- A central charge whose real-linear extension is injective has negative definite kernel for
every quadratic form, since its kernel is zero. -/
theorem mem_negDefKernelCharges_of_injective (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) {W : Λ →+ ℂ}
    (hW : Function.Injective (W.toIntLinearMap.liftBaseChange ℝ)) :
    W ∈ negDefKernelCharges Q := fun x hx hx₀ ↦
  absurd ((injective_iff_map_eq_zero _).1 hW x hx) hx₀

/-- **The central charges with negative definite kernel form an open set.** For a finitely
generated abelian group `Λ` and a quadratic form `Q` on `ℝ ⊗[ℤ] Λ`, the central charges
`W : Λ →+ ℂ` whose kernel is `Q`-negative definite form an open subset of `Λ →+ ℂ` for the
topology of pointwise convergence. -/
theorem isOpen_negDefKernelCharges [Module.Finite ℤ Λ] (Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ)) :
    IsOpen (negDefKernelCharges Q) :=
  QuadraticMap.isOpen_setOf_negDef_on_ker Q
    (continuous_toIntLinearMap_liftBaseChange_apply ℝ)

section NormBound

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A quadratic form nonnegative on a set, and the norm bound** (Bayer–Macrì–Stellari,
Definitions A.2 and A.3 and Lemma A.4). Let `ℝ ⊗[ℤ] Λ` be finite-dimensional and let `L` be an
injective linear map from `ℝ ⊗[ℤ] Λ` into a normed space, so that `x ↦ ‖L x‖` is a norm on
`ℝ ⊗[ℤ] Λ`. For a central charge `W` and a set `S ⊆ ℝ ⊗[ℤ] Λ`, some quadratic form `Q` on
`ℝ ⊗[ℤ] Λ` is negative definite on the kernel of `W_ℝ` and nonnegative on `S` exactly when there is
`K > 0` with `‖L x‖ ≤ K |W_ℝ x|` for every `x ∈ S`. -/
theorem exists_mem_negDefKernelCharges_and_nonneg_iff [FiniteDimensional ℝ (ℝ ⊗[ℤ] Λ)]
    {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V} (hL : Function.Injective L) (W : Λ →+ ℂ) (S : Set (ℝ ⊗[ℤ] Λ)) :
    (∃ Q : QuadraticForm ℝ (ℝ ⊗[ℤ] Λ), W ∈ negDefKernelCharges Q ∧ ∀ x ∈ S, 0 ≤ Q x) ↔
      ∃ K, 0 < K ∧ ∀ x ∈ S, ‖L x‖ ≤ K * ‖W.toIntLinearMap.liftBaseChange ℝ x‖ := by
  -- Transport to the range of `L`, a finite-dimensional normed space.
  let e := LinearEquiv.ofInjective L hL
  let T := W.toIntLinearMap.liftBaseChange ℝ ∘ₗ e.symm.toLinearMap
  have he (x : ℝ ⊗[ℤ] Λ) : ‖e x‖ = ‖L x‖ := by simp [e]
  have hT (x : ℝ ⊗[ℤ] Λ) : T (e x) = W.toIntLinearMap.liftBaseChange ℝ x := by simp [T]
  refine ⟨fun ⟨Q, hQ, hS⟩ ↦ ?_, fun ⟨K, _, hK⟩ ↦ ?_⟩
  · rw [mem_negDefKernelCharges] at hQ
    obtain ⟨K, hK, h⟩ := (Q.comp e.symm.toLinearMap).exists_norm_le_of_negDef_on_ker (T := T)
      fun y hy hy₀ ↦ by
        simpa using hQ (e.symm y) (by simpa [T] using hy) (by simpa using hy₀)
    refine ⟨K, hK, fun x hx ↦ ?_⟩
    have := h (e x) (by simpa using hS x hx)
    rwa [he, hT] at this
  · obtain ⟨Q, hQ, hQ'⟩ := T.exists_negDef_on_ker_nonneg_of_norm_le K
    refine ⟨Q.comp e.toLinearMap, mem_negDefKernelCharges.2 fun x hx hx₀ ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using hQ (e x) (by rwa [hT]) (by simpa using hx₀)
    · simpa using hQ' (e x) (by rw [he, hT]; exact hK x hx)

/-- **The norm bound on a set is an open condition on the central charge.** For `Λ` finitely
generated, an injective linear map `L` from `ℝ ⊗[ℤ] Λ` into a normed space and a set
`S ⊆ ℝ ⊗[ℤ] Λ`, the central charges `W` for which some `K > 0` has `‖L x‖ ≤ K |W_ℝ x|` for every
`x ∈ S` form an open subset of `Λ →+ ℂ`, for the topology of pointwise convergence. -/
theorem isOpen_setOf_exists_norm_le [Module.Finite ℤ Λ] {L : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V}
    (hL : Function.Injective L) (S : Set (ℝ ⊗[ℤ] Λ)) :
    IsOpen {W : Λ →+ ℂ |
      ∃ K, 0 < K ∧ ∀ x ∈ S, ‖L x‖ ≤ K * ‖W.toIntLinearMap.liftBaseChange ℝ x‖} := by
  -- Around `W`, the open set `negDefKernelCharges Q` for a quadratic form `Q ≥ 0` on `S`.
  refine isOpen_iff_forall_mem_open.2 fun W hW ↦ ?_
  obtain ⟨Q, hWQ, hQ⟩ := (exists_mem_negDefKernelCharges_and_nonneg_iff hL W S).2 hW
  exact ⟨negDefKernelCharges Q,
    fun W' hW' ↦ (exists_mem_negDefKernelCharges_and_nonneg_iff hL W' S).1 ⟨Q, hW', hQ⟩,
    isOpen_negDefKernelCharges Q, hWQ⟩

end NormBound

/-- **The norm bound for a perturbed central charge.** Let `L` be a map from `ℝ ⊗[ℤ] Λ` to a
seminormed group, such as an injective linear map into a normed space, and `S ⊆ ℝ ⊗[ℤ] Λ`. If
`‖L x‖ ≤ K |W_ℝ x|` and `|W'_ℝ x - W_ℝ x| ≤ ε ‖L x‖` for every `x ∈ S`, the second as when `ε`
bounds the operator norm of `W'_ℝ - W_ℝ` for `‖L ·‖`, and `K ε < 1`, then
`‖L x‖ ≤ K (1 - K ε)⁻¹ |W'_ℝ x|` for every `x ∈ S`. -/
theorem norm_le_mul_inv_mul_norm_of_norm_sub_le {V : Type*} [SeminormedAddCommGroup V]
    {L : ℝ ⊗[ℤ] Λ → V} {W W' : Λ →+ ℂ} {S : Set (ℝ ⊗[ℤ] Λ)} {K ε : ℝ}
    (hW : ∀ x ∈ S, ‖L x‖ ≤ K * ‖W.toIntLinearMap.liftBaseChange ℝ x‖)
    (hε : ∀ x ∈ S, ‖W'.toIntLinearMap.liftBaseChange ℝ x - W.toIntLinearMap.liftBaseChange ℝ x‖ ≤
      ε * ‖L x‖)
    (hKε : K * ε < 1) :
    ∀ x ∈ S, ‖L x‖ ≤ K * (1 - K * ε)⁻¹ * ‖W'.toIntLinearMap.liftBaseChange ℝ x‖ := by
  intro x hx
  have h₁ := hW x hx
  have h₂ := hε x hx
  set a := W.toIntLinearMap.liftBaseChange ℝ x
  set a' := W'.toIntLinearMap.liftBaseChange ℝ x
  have h₃ : ‖a‖ ≤ ‖a'‖ + ‖a' - a‖ := by
    simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' a a'
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (sub_pos.2 hKε)]
  rcases le_or_gt 0 K with hK | hK
  · nlinarith [mul_le_mul_of_nonneg_left h₃ hK, mul_le_mul_of_nonneg_left h₂ hK]
  · -- For `K < 0` the bound forces `‖L x‖ = 0` and `W_ℝ x = 0`, hence `W'_ℝ x = 0`.
    have hL : ‖L x‖ = 0 :=
      le_antisymm (h₁.trans (mul_nonpos_of_nonpos_of_nonneg hK.le (norm_nonneg a))) (norm_nonneg _)
    have ha : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
    have hd : ‖a' - a‖ = 0 := le_antisymm (by simpa [hL] using h₂) (norm_nonneg _)
    have ha' : ‖a'‖ = 0 :=
      le_antisymm (by linarith [norm_le_norm_add_norm_sub' a' a]) (norm_nonneg _)
    simp [hL, ha']

end TauCeti
