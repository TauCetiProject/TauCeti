/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Poincaré constants of a finite Markov chain for maps into a metric space

Let `Q` be a matrix on a finite set `V`, for instance the transition matrix of a Markov chain, let
`π` be a vector of weights on `V`, and let `K : X → X → ℝ` be a kernel on a set `X`. The Poincaré
constant `Matrix.poincareConstKernel Q π K` is the least `γ ∈ [0, ∞]` such that
`Σ_{x,y} π x π y K (f x) (f y) ≤ γ Σ_{x,y} π x Q x y K (f x) (f y)` for every map `f : V → X`.
For a pseudometric space `X` and the kernel `K a b = dist a b ^ p`, which is `TauCeti.distPow X p`,
it is `Matrix.poincareConst`, the constant `γ_p(Q, π; X)`. Its reciprocal is the nonlinear spectral
gap of the chain: for `p = 2` and `X = ℝ` it is the classical spectral gap, and a bound for a
general space `X` says that maps into `X` that vary little along the steps of the chain vary little
altogether.

The two sides are the energies `TauCeti.pairEnergy π K f g` and `Matrix.kernelEnergy Q π K f g`,
defined for two maps `f` and `g`; the Poincaré constant uses the case `g = f`. They carry no factor
`1 / 2`, so that for `X = ℝ` and `p = 2` they are twice the variance and twice the Dirichlet form.

## Main definitions

* `TauCeti.distPow`: the kernel `d ^ p` of a pseudometric space, for a real exponent `p`.
* `TauCeti.uniformWeights V`: the weights `1 / |V|` on a finite set.
* `TauCeti.pairEnergy`: the pairwise energy `Σ_{x,y} π x π y K (f x) (g y)`.
* `Matrix.kernelEnergy`: the energy `Σ_{x,y} π x Q x y K (f x) (g y)` along the entries of `Q`.
* `Matrix.poincareConstKernel`: the Poincaré constant for a kernel `K` on `X`.
* `Matrix.poincareConst`: the Poincaré constant `γ_p(Q, π; X)` for a pseudometric space `X`.

## Main results

* `Matrix.pairEnergy_le_toReal_poincareConstKernel_mul`: a finite Poincaré constant satisfies its
  own inequality, so the infimum defining it is attained.
* `Matrix.poincareConstKernel_le_coe_iff`: for nonnegative data, the constant is at most `γ` if and
  only if `γ` satisfies the inequality.
* `Matrix.poincareConstKernel_eq_zero_iff`: the constant is `0` if and only if no map has positive
  pairwise energy.
* `Matrix.poincareConst_le_of_isometry`: an isometric embedding of targets does not decrease the
  constant.
* `Matrix.poincareConstKernel_replicateRow`: the chain of independent draws from `π` has constant
  `1`, if some map has positive pairwise energy.
* `Matrix.poincareConstKernel_one`: the chain that never moves has constant `∞` for a kernel that
  vanishes on the diagonal, if some map has positive pairwise energy.

## References

* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publications
  mathématiques de l'IHÉS 119 (2014), 1–95; arXiv:1207.4705, equation (3), for the constant of a
  symmetric stochastic matrix, the uniform weights and a kernel on the target.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

/-- The kernel `d ^ p` of a pseudometric space `X`, for a real exponent `p`. -/
def distPow (X : Type*) [PseudoMetricSpace X] (p : ℝ) : X → X → ℝ := fun a b => dist a b ^ p

/-- The value of the kernel `d ^ p` is the real power `dist a b ^ p`. -/
@[simp]
theorem distPow_apply {X : Type*} [PseudoMetricSpace X] (p : ℝ) (a b : X) :
    distPow X p a b = dist a b ^ p := (rfl)

/-- For the exponent `2`, the kernel `d ^ p` is the square of the distance, as a natural power. -/
theorem distPow_two {X : Type*} [PseudoMetricSpace X] (a b : X) :
    distPow X 2 a b = dist a b ^ 2 := by
  rw [distPow_apply, Real.rpow_two]

/-- The kernel `d ^ p` is nonnegative. -/
theorem distPow_nonneg {X : Type*} [PseudoMetricSpace X] (p : ℝ) (a b : X) :
    0 ≤ distPow X p a b :=
  Real.rpow_nonneg dist_nonneg p

/-- The kernel `d ^ p` is symmetric. -/
theorem distPow_comm {X : Type*} [PseudoMetricSpace X] (p : ℝ) (a b : X) :
    distPow X p a b = distPow X p b a := by
  rw [distPow_apply, distPow_apply, dist_comm]

/-- For a nonzero exponent `p`, the kernel `d ^ p` vanishes on the diagonal. -/
theorem distPow_self {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : p ≠ 0) (a : X) :
    distPow X p a a = 0 := by
  rw [distPow_apply, dist_self, Real.zero_rpow hp]

variable {V X Y : Type*} [Fintype V]

/-- The pairwise energy `Σ_{x,y} π x π y K (f x) (g y)` of two maps `f, g : V → X`, for weights `π`
on `V` and a kernel `K` on `X`. The pairwise energy of one map `f` is the case `g = f`. -/
def pairEnergy (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) : ℝ :=
  ∑ x, ∑ y, π x * π y * K (f x) (g y)

/-- The defining formula of the pairwise energy. -/
theorem pairEnergy_def (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    pairEnergy π K f g = ∑ x, ∑ y, π x * π y * K (f x) (g y) := (rfl)

/-- The pairwise energy for nonnegative weights and a nonnegative kernel is nonnegative. -/
theorem pairEnergy_nonneg {π : V → ℝ} {K : X → X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hK : ∀ a b, 0 ≤ K a b) (f g : V → X) : 0 ≤ pairEnergy π K f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hπ x) (hπ y)) (hK _ _)

/-- The pairwise energy for a symmetric kernel is symmetric in the two maps. -/
theorem pairEnergy_comm (π : V → ℝ) {K : X → X → ℝ} (hK : ∀ a b, K a b = K b a) (f g : V → X) :
    pairEnergy π K f g = pairEnergy π K g f := by
  rw [pairEnergy_def, pairEnergy_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [hK, mul_comm (π y)]

/-- Composing the maps with `φ` amounts to pulling back the kernel along `φ`. -/
theorem pairEnergy_comp (π : V → ℝ) (K : X → X → ℝ) (φ : Y → X) (f g : V → Y) :
    pairEnergy π K (φ ∘ f) (φ ∘ g) = pairEnergy π (fun a b => K (φ a) (φ b)) f g := (rfl)

/-- The pairwise energy for the squared distance, as an iterated weighted sum. -/
theorem pairEnergy_distPow_two [PseudoMetricSpace X] (π : V → ℝ) (f g : V → X) :
    pairEnergy π (distPow X 2) f g = ∑ x, π x * ∑ y, π y * dist (f x) (g y) ^ 2 := by
  simp only [pairEnergy_def, distPow_two, Finset.mul_sum, mul_assoc]

/-- The uniform probability on a finite set `V`, as a vector of weights: `1 / |V|` at each point. -/
def uniformWeights (V : Type*) [Fintype V] : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹

@[simp]
theorem uniformWeights_apply {V : Type*} [Fintype V] (x : V) :
    uniformWeights V x = (Fintype.card V : ℝ)⁻¹ := (rfl)

theorem uniformWeights_nonneg {V : Type*} [Fintype V] (x : V) : 0 ≤ uniformWeights V x := by
  simp

theorem sum_uniformWeights (V : Type*) [Fintype V] [Nonempty V] :
    ∑ x, uniformWeights V x = 1 := by
  simp

end TauCeti

namespace Matrix

open TauCeti

variable {V X Y : Type*} [Fintype V]

/-- The energy `Σ_{x,y} π x Q x y K (f x) (g y)` of two maps `f, g : V → X` along a matrix `Q`, for
weights `π` on `V` and a kernel `K` on `X`. The energy of one map `f` is the case `g = f`. -/
def kernelEnergy (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) : ℝ :=
  ∑ x, ∑ y, π x * Q x y * K (f x) (g y)

/-- The defining formula of the energy along a matrix. -/
theorem kernelEnergy_def (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    Q.kernelEnergy π K f g = ∑ x, ∑ y, π x * Q x y * K (f x) (g y) := (rfl)

/-- The energy along a matrix is nonnegative when the matrix, the weights and the kernel are. -/
theorem kernelEnergy_nonneg {Q : Matrix V V ℝ} {π : V → ℝ} {K : X → X → ℝ}
    (hQ : ∀ x y, 0 ≤ Q x y) (hπ : ∀ x, 0 ≤ π x) (hK : ∀ a b, 0 ≤ K a b) (f g : V → X) :
    0 ≤ Q.kernelEnergy π K f g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hπ x) (hQ x y)) (hK _ _)

/-- Composing the maps with `φ` amounts to pulling back the kernel along `φ`. -/
theorem kernelEnergy_comp (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) (φ : Y → X)
    (f g : V → Y) :
    Q.kernelEnergy π K (φ ∘ f) (φ ∘ g) = Q.kernelEnergy π (fun a b => K (φ a) (φ b)) f g := (rfl)

/-- The energy along the matrix all of whose rows are `π` is the pairwise energy. -/
@[simp]
theorem kernelEnergy_replicateRow (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (replicateRow V π).kernelEnergy π K f g = pairEnergy π K f g := (rfl)

/-- The energy along the identity matrix is the weighted sum of the diagonal terms. -/
@[simp]
theorem kernelEnergy_one [DecidableEq V] (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (1 : Matrix V V ℝ).kernelEnergy π K f g = ∑ x, π x * K (f x) (g x) := by
  rw [kernelEnergy_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => by
    rw [one_apply_ne hy.symm, mul_zero, zero_mul], one_apply_eq, mul_one]

/-- The Poincaré constant of a matrix `Q` with weights `π` for a kernel `K` on `X`: the infimum in
`[0, ∞]` of the reals `γ ≥ 0` such that
`Σ_{x,y} π x π y K (f x) (f y) ≤ γ Σ_{x,y} π x Q x y K (f x) (f y)` for every `f : V → X`. It is
`∞` when there is no such `γ`. -/
def poincareConstKernel (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : ℝ≥0) (_ : ∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f), (γ : ℝ≥0∞)

/-- The defining formula of the Poincaré constant for a kernel. -/
theorem poincareConstKernel_def (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) :
    Q.poincareConstKernel π K =
      ⨅ (γ : ℝ≥0) (_ : ∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f),
        (γ : ℝ≥0∞) := (rfl)

variable {Q : Matrix V V ℝ} {π : V → ℝ} {K : X → X → ℝ}

/-- A real `γ ≥ 0` that satisfies the Poincaré inequality for every map bounds the Poincaré
constant. -/
theorem poincareConstKernel_le {γ : ℝ≥0}
    (h : ∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f) :
    Q.poincareConstKernel π K ≤ γ :=
  iInf₂_le γ h

/-- A lower bound for all the reals `γ ≥ 0` that satisfy the Poincaré inequality is a lower bound
for the Poincaré constant. -/
theorem le_poincareConstKernel {c : ℝ≥0∞}
    (h : ∀ γ : ℝ≥0, (∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f) → c ≤ γ) :
    c ≤ Q.poincareConstKernel π K :=
  le_iInf₂ h

/-- **The Poincaré inequality with the optimal constant.** A finite Poincaré constant satisfies the
inequality that defines it, so the infimum is attained. -/
theorem pairEnergy_le_toReal_poincareConstKernel_mul (h : Q.poincareConstKernel π K ≠ ∞)
    (f : V → X) :
    pairEnergy π K f f ≤ (Q.poincareConstKernel π K).toReal * Q.kernelEnergy π K f f := by
  set S : Set ℝ≥0 := {γ | ∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f}
  have hS : S.Nonempty := by
    by_contra hS
    refine h (iInf₂_eq_top.2 fun γ hγ => (hS ⟨γ, hγ⟩).elim)
  -- The admissible constants form a closed set, which contains its infimum.
  have hclosed : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_le continuous_const (by fun_prop)
  have hinf : Q.poincareConstKernel π K = (sInf S : ℝ≥0) := by
    simp only [poincareConstKernel_def, ENNReal.coe_sInf hS, S, Set.mem_ofPred_eq]
  rw [hinf, ENNReal.coe_toReal]
  exact hclosed.csInf_mem hS (OrderBot.bddBelow S) f

/-- For nonnegative matrix entries, weights and kernel, the Poincaré constant is at most `γ` if and
only if `γ` satisfies the Poincaré inequality for every map. -/
theorem poincareConstKernel_le_coe_iff (hQ : ∀ x y, 0 ≤ Q x y) (hπ : ∀ x, 0 ≤ π x)
    (hK : ∀ a b, 0 ≤ K a b) {γ : ℝ≥0} :
    Q.poincareConstKernel π K ≤ γ ↔
      ∀ f : V → X, pairEnergy π K f f ≤ γ * Q.kernelEnergy π K f f := by
  refine ⟨fun h f => ?_, poincareConstKernel_le⟩
  refine (pairEnergy_le_toReal_poincareConstKernel_mul (h.trans_lt ENNReal.coe_lt_top).ne f).trans
    (mul_le_mul_of_nonneg_right ?_ (kernelEnergy_nonneg hQ hπ hK f f))
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h

/-- The Poincaré constant is `0` if and only if no map has positive pairwise energy. -/
theorem poincareConstKernel_eq_zero_iff :
    Q.poincareConstKernel π K = 0 ↔ ∀ f : V → X, pairEnergy π K f f ≤ 0 := by
  refine ⟨fun h f => ?_, fun h => ?_⟩
  · simpa [h] using pairEnergy_le_toReal_poincareConstKernel_mul (h.trans_ne ENNReal.zero_ne_top) f
  · simpa using poincareConstKernel_le (Q := Q) (γ := 0) fun f => by simpa using h f

/-- If some map has positive pairwise energy, but no positive energy along `Q`, the Poincaré
constant is `∞`. -/
theorem poincareConstKernel_eq_top {f : V → X} (hf : 0 < pairEnergy π K f f)
    (hQf : Q.kernelEnergy π K f f ≤ 0) : Q.poincareConstKernel π K = ∞ :=
  top_le_iff.1 <| le_poincareConstKernel fun γ hγ =>
    (hf.not_ge ((hγ f).trans (mul_nonpos_of_nonneg_of_nonpos γ.coe_nonneg hQf))).elim

/-- Pulling back the kernel along a map `φ : Y → X` does not increase the Poincaré constant. -/
theorem poincareConstKernel_comp_le (Q : Matrix V V ℝ) (π : V → ℝ) (K : X → X → ℝ) (φ : Y → X) :
    Q.poincareConstKernel π (fun a b => K (φ a) (φ b)) ≤ Q.poincareConstKernel π K :=
  le_poincareConstKernel fun _ hγ => poincareConstKernel_le fun f => by
    simpa only [pairEnergy_comp, kernelEnergy_comp] using hγ (φ ∘ f)

/-- The matrix all of whose rows are `π`, the chain of independent draws from `π`, has Poincaré
constant `1` as soon as some map has positive pairwise energy. -/
theorem poincareConstKernel_replicateRow (h : ∃ f : V → X, 0 < pairEnergy π K f f) :
    (replicateRow V π).poincareConstKernel π K = 1 := by
  obtain ⟨f, hf⟩ := h
  refine le_antisymm ?_ (le_poincareConstKernel fun γ hγ => ?_)
  · exact_mod_cast poincareConstKernel_le (γ := 1) fun g => by simp
  · have hγf := hγ f
    rw [kernelEnergy_replicateRow, le_mul_iff_one_le_left hf] at hγf
    exact_mod_cast hγf

/-- The identity matrix, the chain that never moves, has Poincaré constant `∞` for a kernel that
vanishes on the diagonal, as soon as some map has positive pairwise energy. -/
theorem poincareConstKernel_one [DecidableEq V] (hK : ∀ a, K a a = 0)
    (h : ∃ f : V → X, 0 < pairEnergy π K f f) :
    (1 : Matrix V V ℝ).poincareConstKernel π K = ∞ := by
  obtain ⟨f, hf⟩ := h
  exact poincareConstKernel_eq_top hf (by simp [hK])

section PseudoMetricSpace

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The Poincaré constant `γ_p(Q, π; X)` of a matrix `Q` with weights `π` for maps into a
pseudometric space `X`: the infimum in `[0, ∞]` of the reals `γ ≥ 0` such that
`Σ_{x,y} π x π y d(f x, f y) ^ p ≤ γ Σ_{x,y} π x Q x y d(f x, f y) ^ p` for every `f : V → X`. -/
def poincareConst (Q : Matrix V V ℝ) (π : V → ℝ) (X : Type*) [PseudoMetricSpace X] (p : ℝ) :
    ℝ≥0∞ :=
  Q.poincareConstKernel π (distPow X p)

/-- The Poincaré constant for maps into `X` is that of the kernel `d ^ p`. -/
theorem poincareConst_def (Q : Matrix V V ℝ) (π : V → ℝ) (X : Type*) [PseudoMetricSpace X]
    (p : ℝ) : Q.poincareConst π X p = Q.poincareConstKernel π (distPow X p) := (rfl)

/-- If `Y` embeds isometrically into `X`, the Poincaré constant for maps into `Y` is at most the
constant for maps into `X`. -/
theorem poincareConst_le_of_isometry (Q : Matrix V V ℝ) (π : V → ℝ) {φ : Y → X} (hφ : Isometry φ)
    (p : ℝ) : Q.poincareConst π Y p ≤ Q.poincareConst π X p := by
  have hK : (fun a b => distPow X p (φ a) (φ b)) = distPow Y p := by
    ext a b
    simp only [distPow_apply, hφ.dist_eq]
  simpa only [poincareConst_def, hK] using Q.poincareConstKernel_comp_le π (distPow X p) φ

/-- For a nonzero exponent `p`, the Poincaré constant is `0` if every map `f : V → X` has all its
values at distance `0` from each other. -/
theorem poincareConst_eq_zero_of_forall_dist_apply_eq_zero (Q : Matrix V V ℝ) (π : V → ℝ) {p : ℝ}
    (hp : p ≠ 0) (h : ∀ (f : V → X) (x y : V), dist (f x) (f y) = 0) :
    Q.poincareConst π X p = 0 := by
  rw [poincareConst_def, poincareConstKernel_eq_zero_iff]
  intro f
  simp [pairEnergy_def, h, Real.zero_rpow hp]

/-- On a single state the Poincaré constant is `0`, for a nonzero exponent `p`. -/
theorem poincareConst_eq_zero_of_subsingleton [Subsingleton V] (Q : Matrix V V ℝ) (π : V → ℝ)
    {p : ℝ} (hp : p ≠ 0) : Q.poincareConst π X p = 0 :=
  Q.poincareConst_eq_zero_of_forall_dist_apply_eq_zero π hp fun f x y => by
    rw [Subsingleton.elim x y, dist_self]

/-- For maps into a space of diameter `0`, for instance a single point, the Poincaré constant is
`0`, for a nonzero exponent `p`. -/
theorem poincareConst_eq_zero_of_forall_dist_eq_zero (Q : Matrix V V ℝ) (π : V → ℝ) {p : ℝ}
    (hp : p ≠ 0) (hX : ∀ a b : X, dist a b = 0) : Q.poincareConst π X p = 0 :=
  Q.poincareConst_eq_zero_of_forall_dist_apply_eq_zero π hp fun _ _ _ => hX _ _

end PseudoMetricSpace

end Matrix
