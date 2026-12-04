/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Data.List.Sublists
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Iterated coordinate derivatives on `ℝⁿ`

For a function `f : ℝⁿ → A` and a word `α = [j₁, …, jₖ]` of coordinate indices,
`TauCeti.coordinateDeriv α f = ∂_{j₁} ⋯ ∂_{jₖ} f` is the iterated partial derivative, the
innermost derivative being taken in the direction of the last letter. Multi-index estimates
such as the symbol estimates `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` of pseudodifferential
calculus are stated with this operation, the length of the word being the order of the
derivative.

For a smooth function, `coordinateDeriv α f x` is the `k`-th Fréchet derivative evaluated on the
corresponding standard basis vectors (`TauCeti.coordinateDeriv_eq_iteratedFDeriv`), so it is
bounded by the norm of `iteratedFDeriv`; conversely the norm of the `k`-th Fréchet derivative is
at most the sum of the norms of the coordinate derivatives along the words of length `k`
(`TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv`), which gives a Leibniz bound for
products with a scalar function (`TauCeti.norm_coordinateDeriv_smul_le`). It is additive and
homogeneous in `f`. Smoothness is preserved, also jointly in an additional parameter
(`ContDiff.coordinateDeriv_snd`, `ContDiff.coordinateDeriv_fst`). For a smooth function of two
variables, iterated coordinate derivatives in the two variables commute
(`TauCeti.coordinateDeriv_coordinateDeriv_comm`), and so do two coordinate derivatives of a `C²`
function of one variable (`TauCeti.coordinateDeriv_pair_comm`), by the symmetry of second
derivatives.

For a function `a(x, ξ)` of a position and a frequency, `TauCeti.mixedDeriv α β a x ξ` is the
mixed derivative `∂_x^α ∂_ξ^β a(x, ξ)`, taking the frequency derivatives first. It is linear in
smooth `a`, depends only on the germ of `a` at `(x, ξ)` (`Filter.EventuallyEq.mixedDeriv_eq`), and
for smooth `a` the order of the two kinds of derivatives does not matter
(`TauCeti.mixedDeriv_eq_coordinateDeriv_snd`). Conversely, the full Fréchet derivatives of a
function on `ℝⁿ × ℝⁿ` are bounded by its mixed derivatives
(`TauCeti.norm_iteratedFDeriv_le_sum_mixedDeriv`).

Both satisfy the general Leibniz rule for a continuous bilinear map `B`: the derivative of
`x ↦ B (f x) (g x)` along a word `α` is the sum, over the pairs `(s, t)` of complementary subwords
of `α` (`α.sublists'.revzip`), of `B (∂^s f x) (∂^t g x)`
(`ContinuousLinearMap.coordinateDeriv_of_bilinear`,
`ContinuousLinearMap.mixedDeriv_of_bilinear`). This is what gives the product estimates of the
symbol calculus. Its first-order case for a pointwise composition of continuous linear maps is
`TauCeti.coordinateDeriv_singleton_clm_comp`.

## Main declarations

* `TauCeti.CoordinateSpace n`: the Euclidean space `ℝⁿ = EuclideanSpace ℝ (Fin n)`.
* `TauCeti.coordinateDeriv`: the iterated coordinate derivative along a word of indices.
* `TauCeti.coordinateDeriv_eq_iteratedFDeriv`: its comparison with `iteratedFDeriv`.
* `TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv`,
  `TauCeti.norm_iteratedFDeriv_succ_le_sum_coordinateDeriv`: the converse estimates, bounding a
  Fréchet derivative by coordinate derivatives, or by Fréchet derivatives of the first partial
  derivatives; `TauCeti.norm_iteratedFDeriv_coordinateDeriv_le`: conversely, a Fréchet
  derivative of a first partial derivative is bounded by the next Fréchet derivative.
* `ContDiff.coordinateDeriv_snd`: joint smoothness of partial derivatives in the second variable.
* `TauCeti.coordinateDeriv_coordinateDeriv_comm`: partial derivatives in different variables
  commute; `TauCeti.coordinateDeriv_pair_comm`: so do two partial derivatives in one variable.
* `TauCeti.mixedDeriv`: the mixed position-frequency derivative `∂_x^α ∂_ξ^β`.
* `TauCeti.mixedDeriv_eq_iteratedFDerivAlong`, `TauCeti.iteratedFDerivAlong_map_mixedDirection`:
  mixed derivatives are the iterated directional derivatives `TauCeti.iteratedFDerivAlong` along
  words of position and frequency directions (`TauCeti.mixedDirection`), in any interleaving for
  smooth functions.
* `TauCeti.mixedDeriv_eq_iteratedFDeriv`, `TauCeti.mixedDeriv_eq_iteratedFDeriv_append`: its
  comparison with `iteratedFDeriv` on the directions `TauCeti.mixedDirections`.
* `TauCeti.norm_iteratedFDeriv_append_le`: the derivative of order `k₁ + k₂` on `k₁` position and
  `k₂` frequency directions is bounded by the mixed derivatives with `k₁` position and `k₂`
  frequency derivatives.
* `TauCeti.mixedDeriv_comp_prodMap`: the chain rule for mixed derivatives of `a ∘ (P × Q)` with
  linear maps `P` and `Q`, also between spaces of different dimensions, and
  `TauCeti.exists_bound_mixedDeriv_comp_prodMap`: the resulting symbol-type estimates with the
  weight `⟨Q ξ⟩`, with one constant for all `P` and `Q` of bounded norm.
* `TauCeti.mixedDeriv_comp_add_smul`: a frequency dilation `ξ + t v` multiplies a mixed derivative
  by `t` for each frequency direction.
* `TauCeti.exists_bound_mixedDeriv_comp_snd`: symbol-type estimates for a position-independent
  function from estimates of the Fréchet derivatives of its profile.
* `ContinuousLinearMap.coordinateDeriv_of_bilinear`, `ContinuousLinearMap.mixedDeriv_of_bilinear`:
  the Leibniz rules.
* `ContinuousLinearMap.apply_eq_sum_single`, `ContinuousLinearMap.opNorm_le_of_apply_eq_sum`:
  a continuous linear map on `ℝⁿ` (or on `ℝⁿ × ℝⁿ`) in terms of its values on the standard basis.
* `TauCeti.fderiv_apply_eq_sum_coordinateDeriv`: the derivative of a function of a position and a
  frequency in terms of its first-order coordinate derivatives in the two variables.
* `TauCeti.norm_mixedDeriv_comp_snd_smul_le`: the Leibniz bound for the product `ψ(ξ) a(x, ξ)`
  with a frequency cutoff.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

/-- The Euclidean coordinate space `ℝⁿ`, the model space of the charts of an `n`-manifold. -/
abbrev CoordinateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The iterated coordinate derivative `∂_{j₁} ⋯ ∂_{jₖ} f` along the word `[j₁, …, jₖ]`. The
derivative in the direction of the last index is taken first. -/
def coordinateDeriv (indices : List (Fin n)) (f : CoordinateSpace n → A) :
    CoordinateSpace n → A :=
  match indices with
  | [] => f
  | j :: js => fun x => fderiv ℝ (coordinateDeriv js f) x (EuclideanSpace.single j 1)

@[simp]
theorem coordinateDeriv_nil (f : CoordinateSpace n → A) : coordinateDeriv [] f = f := (rfl)

theorem coordinateDeriv_cons (j : Fin n) (js : List (Fin n)) (f : CoordinateSpace n → A)
    (x : CoordinateSpace n) :
    coordinateDeriv (j :: js) f x =
      fderiv ℝ (coordinateDeriv js f) x (EuclideanSpace.single j 1) := (rfl)

/-- The coordinate derivative along a single index is the derivative in that coordinate direction:
`∂ⱼ f x = Df(x) eⱼ`. -/
theorem coordinateDeriv_singleton (j : Fin n) (f : CoordinateSpace n → A) (x : CoordinateSpace n) :
    coordinateDeriv [j] f x = fderiv ℝ f x (EuclideanSpace.single j 1) := (rfl)

/-- Differentiating along a concatenated word differentiates along the second word first. -/
theorem coordinateDeriv_append (α β : List (Fin n)) (f : CoordinateSpace n → A) :
    coordinateDeriv (α ++ β) f = coordinateDeriv α (coordinateDeriv β f) := by
  induction α with
  | nil => rfl
  | cons j js ih =>
    funext x
    rw [List.cons_append, coordinateDeriv_cons, coordinateDeriv_cons, ih]

/-- Differentiating the derivative of `f` in the coordinate direction `j` along a word is
differentiating `f` along the word extended by `j`. -/
theorem coordinateDeriv_eq_append_singleton {f g : CoordinateSpace n → A} (w : List (Fin n))
    (j : Fin n) (h : ∀ y, g y = fderiv ℝ f y (EuclideanSpace.single j 1)) :
    coordinateDeriv w g = coordinateDeriv (w ++ [j]) f := by
  rw [coordinateDeriv_append]
  congr 1
  funext y
  rw [h, coordinateDeriv_cons, coordinateDeriv_nil]

/-- Coordinate derivatives along a word of length `k` of a `C^N` function are `C^m` whenever
`m + k ≤ N`. -/
theorem _root_.ContDiff.coordinateDeriv_of_le {N m : WithTop ℕ∞} {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ N f) (α : List (Fin n)) (hm : m + α.length ≤ N) :
    ContDiff ℝ m (coordinateDeriv α f) := by
  induction α generalizing m with
  | nil => exact hf.of_le (by simpa using hm)
  | cons j js ih =>
    refine ((ih ?_).fderiv_right (m := m) le_rfl).clm_apply contDiff_const
    simpa [add_assoc, add_comm (1 : WithTop ℕ∞)] using hm

/-- Iterated coordinate derivatives of a smooth function are smooth. -/
theorem _root_.ContDiff.coordinateDeriv {f : CoordinateSpace n → A} (hf : ContDiff ℝ ∞ f)
    (α : List (Fin n)) : ContDiff ℝ ∞ (coordinateDeriv α f) :=
  hf.coordinateDeriv_of_le α (by simp)

/-- A coordinate derivative of a `C^k` function along a word of length `k` is its `k`-th Fréchet
derivative, evaluated on the standard basis vectors named by the word, in the same order. -/
theorem coordinateDeriv_eq_iteratedFDeriv (α : List (Fin n)) {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ α.length f) (x : CoordinateSpace n) :
    coordinateDeriv α f x =
      iteratedFDeriv ℝ α.length f x fun i => EuclideanSpace.single (α.get i) 1 := by
  induction α generalizing x with
  | nil => simp
  | cons j js ih =>
    have hf' : ContDiff ℝ (js.length + 1 : ℕ) f := hf
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ js.length f) x :=
      (hf'.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)) x
    rw [coordinateDeriv_cons,
      funext (ih (hf'.of_le (by exact_mod_cast Nat.le_succ _))),
      fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x) (n := js.length)
      fun i => EuclideanSpace.single ((j :: js).get i) 1).symm

/-- A coordinate derivative of a `C^k` function along a word of length `k` is bounded by the norm
of its `k`-th Fréchet derivative. -/
theorem norm_coordinateDeriv_le (α : List (Fin n)) {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ α.length f) (x : CoordinateSpace n) :
    ‖coordinateDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ α.length f x‖ := by
  rw [coordinateDeriv_eq_iteratedFDeriv α hf]
  refine ((iteratedFDeriv ℝ α.length f x).le_opNorm _).trans (le_of_eq ?_)
  simp

/-- The coordinate derivative along the word `[r 0, …, r (k - 1)]` of a `C^k` function is its
`k`-th Fréchet derivative evaluated on the standard basis vectors `e_{r 0}, …, e_{r (k - 1)}`. -/
theorem coordinateDeriv_ofFn_eq_iteratedFDeriv {k : ℕ} (r : Fin k → Fin n)
    {f : CoordinateSpace n → A} (hf : ContDiff ℝ k f) (x : CoordinateSpace n) :
    coordinateDeriv (List.ofFn r) f x =
      iteratedFDeriv ℝ k f x fun i => EuclideanSpace.single (r i) 1 := by
  rw [coordinateDeriv_eq_iteratedFDeriv _ (by simpa using hf)]
  -- Transport `coordinateDeriv_eq_iteratedFDeriv` along `(List.ofFn r).length = k`.
  suffices ∀ (l : List (Fin n)) (hl : l.length = k), (∀ i, l.get i = r (Fin.cast hl i)) →
      iteratedFDeriv ℝ l.length f x (fun i => EuclideanSpace.single (l.get i) 1) =
        iteratedFDeriv ℝ k f x fun i => EuclideanSpace.single (r i) 1 from
    this _ List.length_ofFn fun i => List.get_ofFn r i
  rintro l rfl hl
  congr 1 with i
  rw [hl, Fin.cast_eq_self]

/-- A continuous multilinear map has norm at most the sum of the norms of its values on tuples
from a finite family `e`, if every vector `v` is the combination `∑ d, c d v • e d` with
coefficients of norm `‖c d v‖ ≤ ‖v‖`. -/
private theorem norm_le_sum_of_forall_eq_sum_smul {X ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Fintype ι] {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) A)
    (e : ι → X) (c : ι → X → ℝ) (hc : ∀ d v, ‖c d v‖ ≤ ‖v‖)
    (hsum : ∀ v, v = ∑ d, c d v • e d) :
    ‖M‖ ≤ ∑ w : Fin k → ι, ‖M fun i => e (w i)‖ := by
  classical
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun i => ∑ d, c d (v i) • e d := funext fun i => hsum (v i)
  rw [hv, M.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [M.map_smul_univ, norm_smul, mul_comm, norm_prod]
  gcongr with i
  calc ‖c (w i) (v i)‖ ≤ ‖v i‖ := hc _ _
    _ = ‖∑ d, c d (v i) • e d‖ := by rw [← hsum]

/-- A continuous multilinear map on `ℝⁿ` has norm at most the sum of the norms of its values on
tuples of standard basis vectors. -/
theorem _root_.ContinuousMultilinearMap.norm_le_sum_single {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => CoordinateSpace n) A) :
    ‖M‖ ≤ ∑ r : Fin k → Fin n, ‖M fun i => EuclideanSpace.single (r i) 1‖ :=
  norm_le_sum_of_forall_eq_sum_smul M (fun j => EuclideanSpace.single j 1) (fun j v => v j)
    (fun j v => PiLp.norm_apply_le v j) fun v => by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm

/-- Conversely to `TauCeti.norm_coordinateDeriv_le`, the `k`-th Fréchet derivative of a `C^k`
function is bounded by the sum of the norms of its coordinate derivatives along the words of
length `k`. -/
theorem norm_iteratedFDeriv_le_sum_coordinateDeriv {k : ℕ} {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ k f) (x : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ ∑ r : Fin k → Fin n, ‖coordinateDeriv (List.ofFn r) f x‖ := by
  simp only [coordinateDeriv_ofFn_eq_iteratedFDeriv _ hf]
  exact (iteratedFDeriv ℝ k f x).norm_le_sum_single

/-- Coordinate derivatives commute with a continuous linear map applied to the values. -/
theorem _root_.ContinuousLinearMap.coordinateDeriv_comp_left {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) (α : List (Fin n)) {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ α.length f) (x : CoordinateSpace n) :
    coordinateDeriv α (L ∘ f) x = L (coordinateDeriv α f x) := by
  rw [coordinateDeriv_eq_iteratedFDeriv α (L.contDiff.comp hf),
    coordinateDeriv_eq_iteratedFDeriv α hf, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- The Leibniz bound for a coordinate derivative along a word of length `k` of the product
`ψ • g` of a `C^k` scalar function and a `C^k` function, in terms of the Fréchet derivatives of `ψ`
and the coordinate derivatives of `g`. -/
theorem norm_coordinateDeriv_smul_le (α : List (Fin n)) {ψ : CoordinateSpace n → ℝ}
    {g : CoordinateSpace n → A} (hψ : ContDiff ℝ α.length ψ) (hg : ContDiff ℝ α.length g)
    (x : CoordinateSpace n) :
    ‖coordinateDeriv α (fun y => ψ y • g y) x‖ ≤
      ∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
        ∑ w : Fin (α.length - i) → Fin n, ‖coordinateDeriv (List.ofFn w) g x‖ := by
  refine (norm_coordinateDeriv_le α (hψ.smul hg) x).trans ?_
  refine (norm_iteratedFDeriv_smul_le hψ hg x le_rfl).trans ?_
  gcongr with i
  exact norm_iteratedFDeriv_le_sum_coordinateDeriv
    (hg.of_le (by exact_mod_cast Nat.sub_le _ _)) x

/-- The `(k + 1)`-st Fréchet derivative of a smooth function is bounded by the `k`-th Fréchet
derivatives of its first partial derivatives: `‖D^(k+1) f x‖ ≤ ∑ⱼ ‖D^k (∂ⱼ f) x‖`. -/
theorem norm_iteratedFDeriv_succ_le_sum_coordinateDeriv {k : ℕ} {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ (k + 1) f) (x : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ ∑ j, ‖iteratedFDeriv ℝ k (coordinateDeriv [j] f) x‖ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set T : Fin n → A →L[ℝ] CoordinateSpace n →L[ℝ] A := fun j ↦
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (CoordinateSpace n) A (innerSL ℝ (b j))
  have hfd : fderiv ℝ f = ∑ j, T j ∘ coordinateDeriv [j] f := by
    funext y
    ext h
    conv_lhs => rw [← b.sum_repr' h]
    simp [T, coordinateDeriv_cons, b]
  have hT (j : Fin n) : ‖T j‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      simp [T, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, b.orthonormal.1 j]
  have hdf (j : Fin n) : ContDiff ℝ k (coordinateDeriv [j] f) :=
    hf.coordinateDeriv_of_le [j] (by simp)
  rw [← norm_iteratedFDeriv_fderiv, hfd,
    iteratedFDeriv_sum_apply fun j _ ↦ ((T j).contDiff.comp (hdf j)).contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine ((T j).norm_iteratedFDeriv_comp_left (hdf j).contDiffAt le_rfl).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (hT j)

/-- The `k`-th Fréchet derivative of a first partial derivative of a `C^(k+1)` function is bounded
by the `(k + 1)`-st Fréchet derivative of the function: `‖D^k (∂ⱼ f) x‖ ≤ ‖D^(k+1) f x‖`. -/
theorem norm_iteratedFDeriv_coordinateDeriv_le {k : ℕ} {f : CoordinateSpace n → A}
    (hf : ContDiff ℝ (k + 1) f) (j : Fin n) (x : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (coordinateDeriv [j] f) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  rw [funext (coordinateDeriv_singleton j f)]
  simpa using hf.norm_iteratedFDeriv_fderiv_apply_le (i := k)
    (by simp [minSmoothness_of_isRCLikeNormedField]) (EuclideanSpace.single j 1) x

theorem coordinateDeriv_add (α : List (Fin n)) {f g : CoordinateSpace n → A}
    (hf : ContDiff ℝ α.length f) (hg : ContDiff ℝ α.length g) :
    coordinateDeriv α (f + g) = coordinateDeriv α f + coordinateDeriv α g := by
  funext x
  rw [Pi.add_apply, coordinateDeriv_eq_iteratedFDeriv α (f := f + g) (hf.add hg),
    coordinateDeriv_eq_iteratedFDeriv α hf, coordinateDeriv_eq_iteratedFDeriv α hg,
    iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt, add_apply]

/-- Scalar multiples commute with coordinate derivatives, with no smoothness assumption. -/
@[simp]
theorem coordinateDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (α : List (Fin n)) (f : CoordinateSpace n → A) (c : 𝕜) :
    coordinateDeriv α (c • f) = c • coordinateDeriv α f := by
  induction α generalizing f with
  | nil => rfl
  | cons j js ih =>
    funext x
    rw [coordinateDeriv_cons, ih, Pi.smul_apply, coordinateDeriv_cons]
    simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply]

@[simp]
theorem coordinateDeriv_neg (α : List (Fin n)) (f : CoordinateSpace n → A) :
    coordinateDeriv α (-f) = -coordinateDeriv α f := by
  induction α with
  | nil => rfl
  | cons j js ih =>
    funext x
    rw [coordinateDeriv_cons, ih, fderiv_neg, neg_apply, Pi.neg_apply,
      coordinateDeriv_cons]

@[simp]
theorem coordinateDeriv_zero (α : List (Fin n)) :
    coordinateDeriv α (0 : CoordinateSpace n → A) = 0 := by
  induction α with
  | nil => rfl
  | cons j js ih =>
    funext x
    rw [coordinateDeriv_cons, ih, fderiv_zero, Pi.zero_apply, Pi.zero_apply, zero_apply]

/-- Coordinate derivatives of a finite sum of `C^k` functions, along a word of length `k`, are the
sum of the coordinate derivatives. -/
theorem coordinateDeriv_sum {ι : Type*} {s : Finset ι} (α : List (Fin n))
    {f : ι → CoordinateSpace n → A} (hf : ∀ i ∈ s, ContDiff ℝ α.length (f i)) :
    coordinateDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, coordinateDeriv α (f i) := by
  funext x
  have hsum : ContDiff ℝ α.length (∑ i ∈ s, f i) := by
    convert ContDiff.sum hf using 1
    exact Finset.sum_fn s f
  rw [Finset.sum_apply, coordinateDeriv_eq_iteratedFDeriv α hsum,
    iteratedFDeriv_sum_apply fun i hi => (hf i hi).contDiffAt, sum_apply]
  exact Finset.sum_congr rfl fun i hi => (coordinateDeriv_eq_iteratedFDeriv α (hf i hi) x).symm

/-- Coordinate derivatives of a finite sum, indexed by a list, of `C^k` functions, along a word of
length `k`, are the sum of the coordinate derivatives. -/
theorem coordinateDeriv_list_sum {ι : Type*} {L : List ι} (α : List (Fin n))
    {f : ι → CoordinateSpace n → A} (hf : ∀ i ∈ L, ContDiff ℝ α.length (f i))
    (x : CoordinateSpace n) :
    coordinateDeriv α (fun y => (L.map fun i => f i y).sum) x =
      (L.map fun i => coordinateDeriv α (f i) x).sum := by
  have h : (fun y => (L.map fun i => f i y).sum) = ∑ k : Fin L.length, f L[k.val] := by
    funext y
    rw [Finset.sum_apply]
    exact (Fin.sum_univ_fun_getElem L fun i => f i y).symm
  rw [h, coordinateDeriv_sum α fun k _ => hf _ (List.getElem_mem k.isLt), Finset.sum_apply]
  exact Fin.sum_univ_fun_getElem L fun i => coordinateDeriv α (f i) x

/-- Coordinate derivatives at a point only depend on the germ of the function there. -/
theorem _root_.Filter.EventuallyEq.coordinateDeriv {f g : CoordinateSpace n → A}
    {x : CoordinateSpace n} (h : f =ᶠ[nhds x] g) (α : List (Fin n)) :
    coordinateDeriv α f =ᶠ[nhds x] coordinateDeriv α g := by
  induction α with
  | nil => exact h
  | cons j js ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [coordinateDeriv_cons, coordinateDeriv_cons, hy.fderiv_eq]

/-- Coordinate derivatives do not enlarge the topological support. -/
theorem tsupport_coordinateDeriv_subset (α : List (Fin n)) (f : CoordinateSpace n → A) :
    tsupport (coordinateDeriv α f) ⊆ tsupport f := by
  induction α with
  | nil => exact subset_rfl
  | cons j js ih => exact (tsupport_fderiv_apply_subset ℝ _).trans ih

/-- Every nonempty coordinate derivative of a constant function vanishes. -/
theorem coordinateDeriv_const (c : A) {α : List (Fin n)} (hα : α ≠ []) :
    coordinateDeriv α (fun _ : CoordinateSpace n => c) = 0 := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hα
  funext x
  rw [coordinateDeriv_eq_iteratedFDeriv _ contDiff_const,
    iteratedFDeriv_const_of_ne (n := (j :: js).length) (List.length_pos_of_ne_nil hα).ne',
    Pi.zero_apply, Pi.zero_apply, zero_apply]

/-- The first coordinate derivatives of a continuous linear map are constant: `∂ⱼ L = L eⱼ`. -/
theorem _root_.ContinuousLinearMap.coordinateDeriv_singleton (L : CoordinateSpace n →L[ℝ] A)
    (j : Fin n) : coordinateDeriv [j] L = fun _ => L (EuclideanSpace.single j 1) := by
  funext x
  rw [coordinateDeriv_cons, coordinateDeriv_nil, L.fderiv]

/-- The coordinate derivatives of order at least two of a continuous linear map vanish. -/
theorem _root_.ContinuousLinearMap.coordinateDeriv_eq_zero_of_two_le_length
    (L : CoordinateSpace n →L[ℝ] A) {α : List (Fin n)} (hα : 2 ≤ α.length) :
    coordinateDeriv α L = 0 := by
  rcases List.eq_nil_or_concat α with rfl | ⟨α', j, rfl⟩
  · simp at hα
  have hα' : α' ≠ [] := by
    rintro rfl
    simp at hα
  rw [List.concat_eq_append, coordinateDeriv_append, L.coordinateDeriv_singleton,
    coordinateDeriv_const _ hα']

/-- The function `y ↦ yⱼ • c` is the continuous linear map `(proj j).smulRight c`. -/
private theorem coord_smul_eq_smulRight (c : A) (j : Fin n) :
    (fun y : CoordinateSpace n => y j • c) =
      ⇑((EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight c) := by
  funext y
  rw [ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]

/-- The first coordinate derivatives of `y ↦ yⱼ • c` are constant: `∂ₗ (yⱼ • c) = (eₗ)ⱼ • c`. -/
theorem coordinateDeriv_singleton_coord_smul (c : A) (j l : Fin n) :
    coordinateDeriv [l] (fun y : CoordinateSpace n => y j • c) =
      fun _ => (EuclideanSpace.single l (1 : ℝ) : CoordinateSpace n) j • c := by
  rw [coord_smul_eq_smulRight, ContinuousLinearMap.coordinateDeriv_singleton,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]

/-- The coordinate derivatives of order at least two of `y ↦ yⱼ • c` vanish. -/
theorem coordinateDeriv_coord_smul_eq_zero_of_two_le_length (c : A) (j : Fin n)
    {α : List (Fin n)} (hα : 2 ≤ α.length) :
    coordinateDeriv α (fun y : CoordinateSpace n => y j • c) = 0 := by
  rw [coord_smul_eq_smulRight]
  exact ContinuousLinearMap.coordinateDeriv_eq_zero_of_two_le_length _ hα

/-- Two coordinate derivatives of a `C²` function commute, by the symmetry of its second
derivative. -/
theorem coordinateDeriv_pair_comm {f : CoordinateSpace n → A} (hf : ContDiff ℝ 2 f)
    (j l : Fin n) (x : CoordinateSpace n) :
    coordinateDeriv [j, l] f x = coordinateDeriv [l, j] f x := by
  have h (i : Fin n) : coordinateDeriv [i] f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ coordinateDeriv_cons i [] f y
  simpa [coordinateDeriv_cons, h, iteratedFDerivAlong_cons] using
    congrFun (iteratedFDerivAlong_swap (𝕜 := ℝ) hf (EuclideanSpace.single j 1)
      (EuclideanSpace.single l 1) [] le_rfl) x

/-- Partial coordinate derivatives in the second variable, along a word of length `k`, of a `C^N`
function of two variables are jointly `C^m` whenever `m + k ≤ N`. -/
theorem _root_.ContDiff.coordinateDeriv_snd_of_le {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {N m : WithTop ℕ∞} {g : P × CoordinateSpace n → A} (hg : ContDiff ℝ N g)
    (α : List (Fin n)) (hm : m + α.length ≤ N) :
    ContDiff ℝ m fun p : P × CoordinateSpace n => coordinateDeriv α (fun η => g (p.1, η)) p.2 := by
  induction α generalizing m with
  | nil => exact hg.of_le (by simpa using hm)
  | cons j js ih =>
    simp only [coordinateDeriv_cons]
    refine (ContDiff.fderiv (𝕜 := ℝ) (f := fun p η => coordinateDeriv js (fun η => g (p.1, η)) η)
      ?_ contDiff_snd (m := m + 1) (n := m) le_rfl).clm_apply contDiff_const
    refine (ih ?_).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    simpa [add_assoc, add_comm (1 : WithTop ℕ∞)] using hm

/-- Partial coordinate derivatives in the second variable of a smooth function of two variables
are jointly smooth. -/
theorem _root_.ContDiff.coordinateDeriv_snd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × CoordinateSpace n → A} (hg : ContDiff ℝ ∞ g) (α : List (Fin n)) :
    ContDiff ℝ ∞ fun p : P × CoordinateSpace n => coordinateDeriv α (fun η => g (p.1, η)) p.2 :=
  hg.coordinateDeriv_snd_of_le α (by simp)

/-- Partial coordinate derivatives in the first variable of a smooth function of two variables
are jointly smooth. -/
theorem _root_.ContDiff.coordinateDeriv_fst {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : CoordinateSpace n × P → A} (hg : ContDiff ℝ ∞ g) (α : List (Fin n)) :
    ContDiff ℝ ∞ fun p : CoordinateSpace n × P => coordinateDeriv α (fun y => g (y, p.2)) p.1 :=
  ((hg.comp (contDiff_snd.prodMk contDiff_fst)).coordinateDeriv_snd α).comp
    (contDiff_snd.prodMk contDiff_fst)

/-- A first-order partial derivative in the first variable commutes with every iterated
coordinate derivative in the second variable. -/
private theorem coordinateDeriv_snd_fderiv_fst {G : CoordinateSpace n × CoordinateSpace n → A}
    (hG : ContDiff ℝ ∞ G) (v : CoordinateSpace n) (β : List (Fin n)) (x ξ : CoordinateSpace n) :
    coordinateDeriv β (fun η => fderiv ℝ (fun y => G (y, η)) x v) ξ =
      fderiv ℝ (fun y => coordinateDeriv β (fun η => G (y, η)) ξ) x v := by
  induction β generalizing ξ with
  | nil => rfl
  | cons i is ih =>
    rw [coordinateDeriv_cons, funext ih]
    exact fderiv_fderiv_slice_apply_comm
      (F := fun q => coordinateDeriv is (fun η => G (q.2, η)) q.1)
      (((hG.coordinateDeriv_snd is).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt.of_le
        (by simp)) _ v

/-- The partial coordinate derivatives in the second variable of a smooth function of two
variables, at a fixed value of the second variable, are smooth in the first variable. -/
theorem contDiff_coordinateDeriv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × CoordinateSpace n → A} (hg : ContDiff ℝ ∞ g) (β : List (Fin n))
    (ξ : CoordinateSpace n) : ContDiff ℝ ∞ fun y => coordinateDeriv β (fun η => g (y, η)) ξ :=
  (hg.coordinateDeriv_snd β).comp (contDiff_prodMk_left ξ)

/-- Iterated coordinate derivatives in the two variables of a smooth function commute. -/
theorem coordinateDeriv_coordinateDeriv_comm {G : CoordinateSpace n × CoordinateSpace n → A}
    (hG : ContDiff ℝ ∞ G) (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    coordinateDeriv β (fun η => coordinateDeriv α (fun y => G (y, η)) x) ξ =
      coordinateDeriv α (fun y => coordinateDeriv β (fun η => G (y, η)) ξ) x := by
  induction α generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [coordinateDeriv_cons]
    rw [coordinateDeriv_snd_fderiv_fst (G := fun q => coordinateDeriv js (fun y => G (y, q.2)) q.1)
      (hG.coordinateDeriv_fst js)]
    exact congrArg (fun F => fderiv ℝ F x _) (funext ih)


/-- The mixed derivative `∂_x^α ∂_ξ^β a(x, ξ)` of a function of a position `x` and a frequency
`ξ`: first the frequency derivatives along `β`, then the position derivatives along `α`. -/
def mixedDeriv (α β : List (Fin n)) (a : CoordinateSpace n × CoordinateSpace n → A)
    (x ξ : CoordinateSpace n) : A :=
  coordinateDeriv α (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) x

theorem mixedDeriv_def (α β : List (Fin n)) (a : CoordinateSpace n × CoordinateSpace n → A)
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = coordinateDeriv α (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) x :=
  (rfl)

@[simp]
theorem mixedDeriv_nil_nil (a : CoordinateSpace n × CoordinateSpace n → A)
    (x ξ : CoordinateSpace n) : mixedDeriv [] [] a x ξ = a (x, ξ) := by
  simp [mixedDeriv_def]

/-- For a smooth function the position and frequency derivatives commute: the mixed derivative
may equally be computed by taking the position derivatives first. -/
theorem mixedDeriv_eq_coordinateDeriv_snd {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ ∞ a) (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = coordinateDeriv β (fun η => coordinateDeriv α (fun y => a (y, η)) x) ξ :=
  (coordinateDeriv_coordinateDeriv_comm ha α β x ξ).symm

/-- The mixed derivatives of a smooth function are jointly smooth in the position and the
frequency. -/
theorem _root_.ContDiff.mixedDeriv {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ ∞ a) (α β : List (Fin n)) :
    ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n => mixedDeriv α β a p.1 p.2 :=
  ((ha.coordinateDeriv_snd β).coordinateDeriv_fst α)

/-- The mixed derivative of the frequency derivative `∂_{ξ_j} a` is a mixed derivative of `a`
with one more frequency derivative. -/
theorem mixedDeriv_coordinateDeriv_snd (α β : List (Fin n)) (j : Fin n)
    (a : CoordinateSpace n × CoordinateSpace n → A) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => coordinateDeriv [j] (fun η => a (p.1, η)) p.2) x ξ =
      mixedDeriv α (β ++ [j]) a x ξ := by
  simp only [mixedDeriv_def, coordinateDeriv_append]

/-- The mixed derivative of the position derivative `∂_{x_j} a` of a smooth function is a mixed
derivative of `a` with one more position derivative. -/
theorem mixedDeriv_coordinateDeriv_fst {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ ∞ a) (α β : List (Fin n)) (j : Fin n) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => coordinateDeriv [j] (fun y => a (y, p.2)) p.1) x ξ =
      mixedDeriv (α ++ [j]) β a x ξ := by
  rw [mixedDeriv_def, mixedDeriv_def, coordinateDeriv_append]
  congr 1
  funext y
  exact coordinateDeriv_coordinateDeriv_comm ha [j] β y ξ

/-- A frequency-independent function has no frequency derivatives. -/
theorem mixedDeriv_comp_fst (f : CoordinateSpace n → A) (α : List (Fin n))
    {β : List (Fin n)} (hβ : β ≠ []) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => f p.1) x ξ = 0 := by
  rw [mixedDeriv_def]
  simp only [coordinateDeriv_const _ hβ, Pi.zero_apply]
  rw [← Pi.zero_def, coordinateDeriv_zero, Pi.zero_apply]

/-- The position derivatives of a frequency-independent function are those of its profile. -/
theorem mixedDeriv_nil_comp_fst (f : CoordinateSpace n → A) (α : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α [] (fun p => f p.1) x ξ = coordinateDeriv α f x := by
  simp only [mixedDeriv_def, coordinateDeriv_nil]

/-- The coordinate direction of `ℝⁿ × ℝⁿ` named by a letter: `Sum.inl j` is the `j`-th position
direction `(eⱼ, 0)` and `Sum.inr j` the `j`-th frequency direction `(0, eⱼ)`. -/
def mixedDirection : Fin n ⊕ Fin n → CoordinateSpace n × CoordinateSpace n :=
  Sum.elim (fun j => (EuclideanSpace.single j 1, 0)) fun j => (0, EuclideanSpace.single j 1)

@[simp]
theorem mixedDirection_inl (j : Fin n) :
    mixedDirection (Sum.inl j) = (EuclideanSpace.single j 1, 0) := (rfl)

@[simp]
theorem mixedDirection_inr (j : Fin n) :
    mixedDirection (Sum.inr j) = (0, EuclideanSpace.single j 1) := (rfl)

/-- The directions of the mixed derivative `∂_x^α ∂_ξ^β` in `ℝⁿ × ℝⁿ`: the standard basis vectors
of the position space named by `α`, followed by those of the frequency space named by `β`. -/
def mixedDirections (α β : List (Fin n)) : List (CoordinateSpace n × CoordinateSpace n) :=
  (α.map Sum.inl ++ β.map Sum.inr).map mixedDirection

theorem mixedDirections_def (α β : List (Fin n)) :
    mixedDirections α β = α.map (fun j => (EuclideanSpace.single j 1, 0)) ++
      β.map (fun j => (0, EuclideanSpace.single j 1)) := by
  simp [mixedDirections, Function.comp_def]

@[simp]
theorem mixedDirections_cons (j : Fin n) (α β : List (Fin n)) :
    mixedDirections (j :: α) β = (EuclideanSpace.single j 1, 0) :: mixedDirections α β :=
  (rfl)

@[simp]
theorem mixedDirections_nil_cons (j : Fin n) (β : List (Fin n)) :
    mixedDirections [] (j :: β) = (0, EuclideanSpace.single j 1) :: mixedDirections [] β :=
  (rfl)

@[simp]
theorem length_mixedDirections (α β : List (Fin n)) :
    (mixedDirections α β).length = α.length + β.length := by
  simp [mixedDirections_def]

/-- The directions of `∂_x^α ∂_ξ^β` are unit vectors. -/
theorem prod_norm_mixedDirections (α β : List (Fin n)) :
    ∏ i, ‖(mixedDirections α β).get i‖ = 1 := by
  refine (Fin.prod_univ_fun_getElem (mixedDirections α β) Norm.norm).trans ?_
  simp [mixedDirections_def, Function.comp_def, Prod.norm_def, PiLp.norm_single]

/-- The mixed derivative of a `C^(|α| + |β|)` function is its Fréchet derivative of order
`|α| + |β|`, evaluated on the standard basis vectors of the position space named by `α`, followed
by those of the frequency space named by `β` (`TauCeti.mixedDirections`). -/
theorem mixedDeriv_eq_iteratedFDeriv (α β : List (Fin n))
    {a : CoordinateSpace n × CoordinateSpace n → A} (ha : ContDiff ℝ (α.length + β.length) a)
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = iteratedFDeriv ℝ (mixedDirections α β).length a (x, ξ)
      fun i => (mixedDirections α β).get i := by
  obtain ⟨N, ha, hN⟩ : ∃ N : ℕ, ContDiff ℝ N a ∧ α.length + β.length ≤ N :=
    ⟨_, by exact_mod_cast ha, le_rfl⟩
  clear ‹ContDiff ℝ (α.length + β.length) a›
  -- The derivatives of `a` of an order below `N` along fixed directions are differentiable, and
  -- one more derivative along `v` prepends `v` to the directions.
  have hd : ∀ L : List (CoordinateSpace n × CoordinateSpace n), L.length < N →
      Differentiable ℝ fun q => iteratedFDeriv ℝ L.length a q fun i => L.get i := fun L hL =>
    (ha.differentiable_iteratedFDeriv (mod_cast hL)).continuousMultilinear_apply_const _
  -- Differentiating along a curve `g` with derivative `g'` at `y`, in the direction `u`, prepends
  -- `g' u` to the directions.
  have hstep : ∀ L : List (CoordinateSpace n × CoordinateSpace n), L.length < N →
      ∀ {g : CoordinateSpace n → CoordinateSpace n × CoordinateSpace n}
        {g' : CoordinateSpace n →L[ℝ] CoordinateSpace n × CoordinateSpace n} {y},
        HasFDerivAt g g' y →
      ∀ u, iteratedFDeriv ℝ (g' u :: L).length a (g y) (fun i => (g' u :: L).get i) =
        fderiv ℝ (fun y => iteratedFDeriv ℝ L.length a (g y) fun i => L.get i) y u :=
    fun L hL g g' y hg u => by
      have h := ((hd L hL (g y)).hasFDerivAt.comp y hg).fderiv
      simp only [Function.comp_def] at h
      rw [h, ContinuousLinearMap.comp_apply, fderiv_continuousMultilinear_apply_const_apply
        (ha.differentiable_iteratedFDeriv (mod_cast hL) (g y))]
      exact iteratedFDeriv_succ_apply_left _
  induction α generalizing x with
  | nil =>
    simp only [List.length_nil, zero_add] at hN
    induction β generalizing ξ with
    | nil => exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := a) (x := (x, ξ)) _).symm
    | cons j js ih =>
      have hL : (mixedDirections [] js).length < N := by
        simp only [length_mixedDirections, List.length_nil, zero_add, List.length_cons] at hN ⊢
        omega
      rw [mixedDirections_nil_cons]
      refine Eq.trans ?_
        (hstep _ hL (hasFDerivAt_prodMk_right x ξ) (EuclideanSpace.single j 1)).symm
      rw [← funext fun η => ih η (by simp only [List.length_cons] at hN; omega)]
      -- With no position derivatives, `mixedDeriv [] (j :: js) a x` unfolds to the frequency
      -- derivative of `mixedDeriv [] js a x`.
      rfl
  | cons j js ih =>
    have hL : (mixedDirections js β).length < N := by
      simp only [length_mixedDirections, List.length_cons] at hN ⊢
      omega
    rw [mixedDirections_cons]
    refine Eq.trans ?_
      (hstep _ hL (hasFDerivAt_prodMk_left x ξ) (EuclideanSpace.single j 1)).symm
    rw [← funext fun y => ih y (by simp only [List.length_cons] at hN; omega)]
    simp only [mixedDeriv_def, coordinateDeriv_cons]

/-- The mixed derivative of a `C^(|α| + |β|)` function is its Fréchet derivative of order
`|α| + |β|`, evaluated on the standard basis vectors of the position space named by `α`, followed
by those of the frequency space named by `β`, in the `Fin.append` form of the estimates for
derivatives in position and frequency directions. -/
theorem mixedDeriv_eq_iteratedFDeriv_append (α β : List (Fin n))
    {a : CoordinateSpace n × CoordinateSpace n → A} (ha : ContDiff ℝ (α.length + β.length) a)
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = iteratedFDeriv ℝ (α.length + β.length) a (x, ξ)
      (Fin.append (fun i => (EuclideanSpace.single (α.get i) 1, 0))
        fun i => (0, EuclideanSpace.single (β.get i) 1)) := by
  -- Transport the directions along `(mixedDirections α β).length = |α| + |β|`.
  have hcast : ∀ {k} (h : (mixedDirections α β).length = k),
      iteratedFDeriv ℝ (mixedDirections α β).length a (x, ξ)
          (fun i => (mixedDirections α β).get i) =
        iteratedFDeriv ℝ k a (x, ξ) fun i => (mixedDirections α β).get (Fin.cast h.symm i) := by
    rintro _ rfl
    rfl
  rw [mixedDeriv_eq_iteratedFDeriv α β ha, hcast (length_mixedDirections α β)]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [mixedDirections_def, List.getElem_append_left, List.getElem_append_right]

/-- A mixed derivative of a `C^(|α| + |β|)` function is bounded by the norm of its Fréchet
derivative of order `|α| + |β|`. -/
theorem norm_mixedDeriv_le (α β : List (Fin n)) {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ (α.length + β.length) a) (x ξ : CoordinateSpace n) :
    ‖mixedDeriv α β a x ξ‖ ≤ ‖iteratedFDeriv ℝ (α.length + β.length) a (x, ξ)‖ := by
  rw [mixedDeriv_eq_iteratedFDeriv α β ha, ← length_mixedDirections]
  calc _ ≤ ‖iteratedFDeriv ℝ (mixedDirections α β).length a (x, ξ)‖ *
        ∏ i, ‖(mixedDirections α β).get i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = _ := by rw [prod_norm_mixedDirections, mul_one]

/-- The mixed derivative along the words `[r₁ 0, …]` and `[r₂ 0, …]` of a `C^(k₁ + k₂)` function
is its Fréchet derivative of order `k₁ + k₂`, evaluated on the position directions `(e_{r₁ i}, 0)`
followed by the frequency directions `(0, e_{r₂ i})`. -/
theorem mixedDeriv_ofFn_eq_iteratedFDeriv_append
    {a : CoordinateSpace n × CoordinateSpace n → A} {k₁ k₂ : ℕ} (r₁ : Fin k₁ → Fin n)
    (r₂ : Fin k₂ → Fin n) (ha : ContDiff ℝ (k₁ + k₂) a) (x ξ : CoordinateSpace n) :
    mixedDeriv (List.ofFn r₁) (List.ofFn r₂) a x ξ = iteratedFDeriv ℝ (k₁ + k₂) a (x, ξ)
      (Fin.append (fun i => (EuclideanSpace.single (r₁ i) 1, 0))
        fun i => (0, EuclideanSpace.single (r₂ i) 1)) := by
  rw [mixedDeriv_eq_iteratedFDeriv_append _ _ (by simpa using ha)]
  -- Transport along `(List.ofFn r₁).length = k₁` and `(List.ofFn r₂).length = k₂`.
  suffices ∀ (l₁ l₂ : List (Fin n)) (h₁ : l₁.length = k₁) (h₂ : l₂.length = k₂),
      (∀ i, l₁.get i = r₁ (Fin.cast h₁ i)) → (∀ i, l₂.get i = r₂ (Fin.cast h₂ i)) →
      iteratedFDeriv ℝ (l₁.length + l₂.length) a (x, ξ)
          (Fin.append (fun i => (EuclideanSpace.single (l₁.get i) 1, 0))
            fun i => (0, EuclideanSpace.single (l₂.get i) 1)) =
        iteratedFDeriv ℝ (k₁ + k₂) a (x, ξ)
          (Fin.append (fun i => (EuclideanSpace.single (r₁ i) 1, 0))
            fun i => (0, EuclideanSpace.single (r₂ i) 1)) from
    this _ _ List.length_ofFn List.length_ofFn (fun i => List.get_ofFn r₁ i)
      fun i => List.get_ofFn r₂ i
  rintro l₁ l₂ rfl rfl h₁ h₂
  simp only [h₁, h₂, Fin.cast_eq_self]

/-- **Anisotropic bound on a derivative.** The Fréchet derivative of order `k₁ + k₂` of a function
on `ℝⁿ × ℝⁿ`, evaluated on `k₁` position directions `(u i, 0)` followed by `k₂` frequency directions
`(0, w i)`, is at most `∏ ‖u i‖ ∏ ‖w i‖` times the sum of the norms of its mixed derivatives with
`k₁` position and `k₂` frequency derivatives. -/
theorem norm_iteratedFDeriv_append_le {a : CoordinateSpace n × CoordinateSpace n → A}
    {k₁ k₂ : ℕ} (ha : ContDiff ℝ (k₁ + k₂) a)
    (u : Fin k₁ → CoordinateSpace n) (w : Fin k₂ → CoordinateSpace n) (x ξ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ (k₁ + k₂) a (x, ξ) (Fin.append (fun i => (u i, 0)) fun i => (0, w i))‖ ≤
      (∏ i, ‖u i‖) * (∏ i, ‖w i‖) * ∑ r : Fin (k₁ + k₂) → Fin n,
        ‖mixedDeriv (List.ofFn fun i => r (Fin.castAdd k₂ i))
          (List.ofFn fun i => r (Fin.natAdd k₁ i)) a x ξ‖ := by
  -- Precompose the derivative with the inclusions of the position and frequency factors.
  set ι : Fin (k₁ + k₂) → CoordinateSpace n →L[ℝ] CoordinateSpace n × CoordinateSpace n :=
    Fin.append (fun _ => .inl ℝ _ _) fun _ => .inr ℝ _ _ with hι
  set N := (iteratedFDeriv ℝ (k₁ + k₂) a (x, ξ)).compContinuousLinearMap ι
  have hv : (Fin.append (fun i => (u i, 0)) fun i => (0, w i) :
      Fin (k₁ + k₂) → CoordinateSpace n × CoordinateSpace n) = fun j => ι j (Fin.append u w j) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hι]
  have hterm (r : Fin (k₁ + k₂) → Fin n) : N (fun j => EuclideanSpace.single (r j) 1) =
      mixedDeriv (List.ofFn fun i => r (Fin.castAdd k₂ i))
        (List.ofFn fun i => r (Fin.natAdd k₁ i)) a x ξ := by
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      mixedDeriv_ofFn_eq_iteratedFDeriv_append _ _ ha]
    congr 1
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [hι]
  rw [hv, ← ContinuousMultilinearMap.compContinuousLinearMap_apply, mul_comm]
  refine (N.le_opNorm _).trans ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  gcongr
  exact N.norm_le_sum_single.trans_eq (by simp only [hterm])

/-- **Chain rule for mixed derivatives.** For linear maps `P` and `Q` from `ℝᴺ` to `ℝⁿ` and a
`C^(|α| + |β|)` function `a` on `ℝⁿ × ℝⁿ`, the mixed derivative `∂_x^α ∂_ξ^β` of `a ∘ (P × Q)` is
the Fréchet derivative of `a` at `(P x, Q ξ)`, evaluated on the images `(P e_{α i}, 0)` and
`(0, Q e_{β i})` of the directions. -/
theorem mixedDeriv_comp_prodMap {N : ℕ} {a : CoordinateSpace n × CoordinateSpace n → A}
    (P Q : CoordinateSpace N →L[ℝ] CoordinateSpace n) {α β : List (Fin N)}
    (ha : ContDiff ℝ (α.length + β.length) a) (x ξ : CoordinateSpace N) :
    mixedDeriv α β (a ∘ P.prodMap Q) x ξ =
      iteratedFDeriv ℝ (α.length + β.length) a (P x, Q ξ)
        (Fin.append (fun i => (P (EuclideanSpace.single (α.get i) 1), 0))
          fun i => (0, Q (EuclideanSpace.single (β.get i) 1))) := by
  rw [mixedDeriv_eq_iteratedFDeriv_append α β (ha.comp (P.prodMap Q).contDiff),
    (P.prodMap Q).iteratedFDeriv_comp_right ha _ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

/-- **Symbol-type estimates under linear maps.** Let `0 ≤ c`. For linear maps `P` and `Q` from
`ℝᴺ` to `ℝⁿ` with `‖P‖ ≤ c` and `‖Q‖ ≤ c`, estimates
`‖∂_y^{α'} ∂_η^{β'} a(P x, η)‖ ≤ C α' β' ⟨η⟩ ^ (m - |β'|)` at the position `P x` give
`‖∂_x^α ∂_ξ^β (a ∘ (P × Q))(x, ξ)‖ ≤ B ⟨Q ξ⟩ ^ (m - |β|)`, with `B` depending only on `c`, the
words and the constants `C`. The weight is that of `Q ξ`; when `Q` is invertible it is comparable
to that of `ξ`. -/
theorem exists_bound_mixedDeriv_comp_prodMap {N : ℕ} {a : CoordinateSpace n × CoordinateSpace n → A}
    {α β : List (Fin N)} (ha : ContDiff ℝ (α.length + β.length) a) {c : ℝ} (hc : 0 ≤ c)
    (C : List (Fin n) → List (Fin n) → ℝ) (m : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ P Q : CoordinateSpace N →L[ℝ] CoordinateSpace n, ‖P‖ ≤ c → ‖Q‖ ≤ c →
      ∀ x, (∀ α' β' η, ‖mixedDeriv α' β' a (P x) η‖ ≤
        C α' β' * (1 + ‖η‖ ^ 2) ^ ((m - β'.length) / 2)) → ∀ ξ,
      ‖mixedDeriv α β (a ∘ P.prodMap Q) x ξ‖ ≤ B * (1 + ‖Q ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  set D : ℝ := ∑ r : Fin (α.length + β.length) → Fin n,
    max (C (List.ofFn fun i => r (Fin.castAdd β.length i))
      (List.ofFn fun i => r (Fin.natAdd α.length i))) 0
  have _ : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨c ^ α.length * c ^ β.length * D, by positivity, fun P Q hP hQ x hC ξ => ?_⟩
  -- Each direction `L eⱼ` of the chain rule has norm at most `‖L‖ ≤ c`.
  have hprod (L : CoordinateSpace N →L[ℝ] CoordinateSpace n) (hL : ‖L‖ ≤ c)
      (γ : List (Fin N)) : ∏ i, ‖L (EuclideanSpace.single (γ.get i) 1)‖ ≤ c ^ γ.length := by
    calc ∏ i, ‖L (EuclideanSpace.single (γ.get i) 1)‖ ≤ ∏ _i : Fin γ.length, c :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
            (L.le_opNorm _).trans (by simpa using hL)
      _ = c ^ γ.length := by simp
  have hsum : ∑ r : Fin (α.length + β.length) → Fin n,
      ‖mixedDeriv (List.ofFn fun i => r (Fin.castAdd β.length i))
        (List.ofFn fun i => r (Fin.natAdd α.length i)) a (P x) (Q ξ)‖ ≤
        D * (1 + ‖Q ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => (hC _ _ _).trans ?_
    rw [List.length_ofFn]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [mixedDeriv_comp_prodMap P Q ha]
  refine (norm_iteratedFDeriv_append_le ha _ _ _ _).trans ?_
  rw [mul_assoc _ D]
  gcongr
  exacts [hprod P hP α, hprod Q hQ β]

/-- **Mixed derivatives under a frequency dilation.** Dilating the frequency by `t` about `ξ`
multiplies a mixed derivative by `t` for each frequency direction: the mixed derivative
`∂_y^α ∂_v^β` at `(0, 0)` of `(y, v) ↦ a(x + y, ξ + t v)` is `t ^ |β|` times
`∂_x^α ∂_ξ^β a(x, ξ)`. -/
theorem mixedDeriv_comp_add_smul {a : CoordinateSpace n × CoordinateSpace n → A}
    {α β : List (Fin n)} (ha : ContDiff ℝ (α.length + β.length) a) (x ξ : CoordinateSpace n)
    (t : ℝ) :
    mixedDeriv α β (fun q => a (x + q.1, ξ + t • q.2)) 0 0 =
      t ^ β.length • mixedDeriv α β a x ξ := by
  have h : (fun q : CoordinateSpace n × CoordinateSpace n => a (x + q.1, ξ + t • q.2)) =
      (fun q => a ((x, ξ) + q)) ∘ (ContinuousLinearMap.id ℝ (CoordinateSpace n)).prodMap
        (t • ContinuousLinearMap.id ℝ (CoordinateSpace n)) := by
    funext ⟨y, v⟩
    simp [Prod.mk_add_mk]
  rw [h, mixedDeriv_comp_prodMap (a := fun q => a ((x, ξ) + q)) _ _
      (ha.comp (contDiff_const.add contDiff_id)) 0 0,
    mixedDeriv_eq_iteratedFDeriv_append α β ha x ξ, iteratedFDeriv_comp_add_left]
  have hv : (Fin.append (fun i => ((ContinuousLinearMap.id ℝ (CoordinateSpace n))
        (EuclideanSpace.single (α.get i) 1), (0 : CoordinateSpace n)))
      fun i => ((0 : CoordinateSpace n), (t • ContinuousLinearMap.id ℝ (CoordinateSpace n))
        (EuclideanSpace.single (β.get i) 1))) =
      fun i => (Fin.append (fun _ => (1 : ℝ)) fun _ => t) i •
        Fin.append (fun i => (EuclideanSpace.single (α.get i) 1, (0 : CoordinateSpace n)))
          (fun i => ((0 : CoordinateSpace n), EuclideanSpace.single (β.get i) 1)) i := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hprod : ∏ i, (Fin.append (fun _ : Fin α.length => (1 : ℝ))
      fun _ : Fin β.length => t) i = t ^ β.length := by
    simp [Fin.prod_univ_add]
  simp only [ContinuousLinearMap.coe_id', id_eq, map_zero, Prod.mk_zero_zero, add_zero] at hv ⊢
  rw [hv, ContinuousMultilinearMap.map_smul_univ, hprod]

/-- **Undoing a frequency dilation.** Up to the factor `t ^ |β|`, the mixed derivative
`∂_x^α ∂_ξ^β a` at `(x, ξ)` is the mixed derivative at `(0, 0)` of the dilation
`(y, v) ↦ a(x + y, ξ + t v)`, so for `t ≥ 0` it is bounded by the Fréchet derivative of order
`|α| + |β|` of the dilation there. -/
theorem pow_mul_norm_mixedDeriv_le_norm_iteratedFDeriv_comp_add_smul
    {a : CoordinateSpace n × CoordinateSpace n → A} {α β : List (Fin n)}
    (ha : ContDiff ℝ (α.length + β.length) a) (x ξ : CoordinateSpace n) {t : ℝ} (ht : 0 ≤ t) :
    t ^ β.length * ‖mixedDeriv α β a x ξ‖ ≤
      ‖iteratedFDeriv ℝ (α.length + β.length)
        (fun q : CoordinateSpace n × CoordinateSpace n => a (x + q.1, ξ + t • q.2)) 0‖ := by
  have h := norm_mixedDeriv_le α β (ha.comp (((contDiff_const (c := x)).add contDiff_fst).prodMk
    ((contDiff_const (c := ξ)).add (contDiff_snd.const_smul t)))) 0 0
  simp only [Function.comp_def] at h
  rwa [mixedDeriv_comp_add_smul ha, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg ht,
    Prod.mk_zero_zero] at h

/-- A position-independent function has no position derivatives. -/
theorem mixedDeriv_comp_snd (f : CoordinateSpace n → A) {α : List (Fin n)} (hα : α ≠ [])
    (β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => f p.2) x ξ = 0 := by
  simp only [mixedDeriv_def]
  rw [coordinateDeriv_const _ hα, Pi.zero_apply]

/-- The frequency derivatives of a position-independent function are those of its profile. -/
theorem mixedDeriv_nil_comp_snd (f : CoordinateSpace n → A) (β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv [] β (fun p => f p.2) x ξ = coordinateDeriv β f ξ := by
  simp only [mixedDeriv_def, coordinateDeriv_nil]

/-- Frequency-only symbol estimates: if the `|β|`-th derivative of a `C^|β|` function `f` on `ℝⁿ`
satisfies `‖D^|β| f(ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)`, then the mixed derivative `∂_x^α ∂_ξ^β` of the
position-independent function `(x, ξ) ↦ f ξ` satisfies the same estimate, with a nonnegative
constant independent of the position. -/
theorem exists_bound_mixedDeriv_comp_snd {f : CoordinateSpace n → A} {β : List (Fin n)}
    (hf : ContDiff ℝ β.length f) {m : ℝ}
    (hbound : ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ β.length f ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) (α : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α β (fun p => f p.2) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  rcases eq_or_ne α [] with rfl | hα
  · obtain ⟨C, hC⟩ := hbound
    refine ⟨max C 0, le_max_right _ _, fun x ξ => ?_⟩
    rw [mixedDeriv_nil_comp_snd]
    calc ‖coordinateDeriv β f ξ‖ ≤ ‖iteratedFDeriv ℝ β.length f ξ‖ :=
          norm_coordinateDeriv_le β hf ξ
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := hC ξ
      _ ≤ max C 0 * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact ⟨0, le_rfl, fun x ξ => by simp [mixedDeriv_comp_snd f hα]⟩

section IteratedFDerivAlong

/-! ### Comparison with iterated directional derivatives -/

/-- Coordinate derivatives are the iterated directional derivatives along the standard basis
vectors named by the word. -/
theorem coordinateDeriv_eq_iteratedFDerivAlong (α : List (Fin n)) (f : CoordinateSpace n → A) :
    coordinateDeriv α f = iteratedFDerivAlong ℝ (α.map fun j => EuclideanSpace.single j 1) f := by
  induction α with
  | nil => simp
  | cons j α ih =>
    funext x
    rw [coordinateDeriv_cons, ih, List.map_cons, iteratedFDerivAlong_cons_apply]

variable {a : CoordinateSpace n × CoordinateSpace n → A}

/-- The mixed derivative `∂_x^α ∂_ξ^β` of a `C^(|α| + |β|)` function is the iterated directional
derivative along its directions `TauCeti.mixedDirections α β`. -/
theorem mixedDeriv_eq_iteratedFDerivAlong (α β : List (Fin n))
    (ha : ContDiff ℝ (α.length + β.length) a) (x ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = iteratedFDerivAlong ℝ (mixedDirections α β) a (x, ξ) := by
  rw [mixedDeriv_eq_iteratedFDeriv α β ha, ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
    (by simpa using ha), List.ofFn_get]

/-- The iterated directional derivative of a `C^|w|` function along any word `w` of position and
frequency directions is the mixed derivative along its position letters and its frequency
letters, whatever their interleaving. -/
theorem iteratedFDerivAlong_map_mixedDirection (w : List (Fin n ⊕ Fin n))
    (ha : ContDiff ℝ w.length a) (p : CoordinateSpace n × CoordinateSpace n) :
    iteratedFDerivAlong ℝ (w.map mixedDirection) a p =
      mixedDeriv (w.filterMap Sum.getLeft?) (w.filterMap Sum.getRight?) a p.1 p.2 := by
  have hperm : w.Perm ((w.filterMap Sum.getLeft?).map Sum.inl ++
      (w.filterMap Sum.getRight?).map Sum.inr) := by
    clear ha
    induction w with
    | nil => rfl
    | cons l w ih =>
      cases l with
      | inl j => simpa [List.filterMap_cons] using ih
      | inr j => simpa [List.filterMap_cons] using (ih.cons (Sum.inr j)).trans List.perm_middle.symm
  have hlen : (w.filterMap Sum.getLeft?).length + (w.filterMap Sum.getRight?).length =
      w.length := by
    simpa using hperm.length_eq.symm
  rw [mixedDeriv_eq_iteratedFDerivAlong _ _ (by exact_mod_cast hlen ▸ ha), mixedDirections,
    (hperm.map mixedDirection).iteratedFDerivAlong_eq ha (by simp)]

/-- A continuous multilinear map on `ℝⁿ × ℝⁿ` has norm at most the sum of the norms of its values
on tuples of the position and frequency basis vectors `TauCeti.mixedDirection`. -/
theorem _root_.ContinuousMultilinearMap.norm_le_sum_mixedDirection {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => CoordinateSpace n × CoordinateSpace n) A) :
    ‖M‖ ≤ ∑ w : Fin k → Fin n ⊕ Fin n, ‖M fun i => mixedDirection (w i)‖ := by
  -- The coordinate of `v` along the basis vector named by a letter.
  let c : Fin n ⊕ Fin n → CoordinateSpace n × CoordinateSpace n → ℝ :=
    Sum.elim (fun j v => v.1 j) fun j v => v.2 j
  refine norm_le_sum_of_forall_eq_sum_smul M mixedDirection c (fun d v => ?_) fun v => ?_
  · cases d with
    | inl j => exact (PiLp.norm_apply_le v.1 j).trans (norm_fst_le v)
    | inr j => exact (PiLp.norm_apply_le v.2 j).trans (norm_snd_le v)
  · have h₁ := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.1).symm
    have h₂ := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v.2).symm
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h₁ h₂
    rw [Fintype.sum_sum_type]
    ext <;> simp [c, Prod.fst_sum, Prod.snd_sum, ← h₁, ← h₂]

/-- The `k`-th Fréchet derivative of a `C^k` function on `ℝⁿ × ℝⁿ` is bounded by the sum of the
norms of its mixed derivatives along the words of length `k` in position and frequency letters. -/
theorem norm_iteratedFDeriv_le_sum_mixedDeriv {k : ℕ} (ha : ContDiff ℝ k a)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k a p‖ ≤ ∑ w : Fin k → Fin n ⊕ Fin n,
      ‖mixedDeriv ((List.ofFn w).filterMap Sum.getLeft?) ((List.ofFn w).filterMap Sum.getRight?)
        a p.1 p.2‖ := by
  refine (iteratedFDeriv ℝ k a p).norm_le_sum_mixedDirection.trans_eq
    (Finset.sum_congr rfl fun w _ => ?_)
  rw [← iteratedFDerivAlong_map_mixedDirection _ (by simpa using ha), List.map_ofFn,
    iteratedFDerivAlong_ofFn_eq_iteratedFDeriv ha]
  rfl

end IteratedFDerivAlong

section Linear

variable {a b : CoordinateSpace n × CoordinateSpace n → A}

/-- Mixed derivatives commute with a continuous linear map applied to the values. -/
theorem _root_.ContinuousLinearMap.mixedDeriv_comp_left {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) (ha : ContDiff ℝ ∞ a) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) : mixedDeriv α β (L ∘ a) x ξ = L (mixedDeriv α β a x ξ) := by
  have h : (fun y => coordinateDeriv β (fun η => (L ∘ a) (y, η)) ξ) =
      L ∘ fun y => coordinateDeriv β (fun η => a (y, η)) ξ :=
    funext fun y => L.coordinateDeriv_comp_left β
      ((ha.comp (contDiff_prodMk_right y)).of_le (by exact_mod_cast le_top)) ξ
  rw [mixedDeriv_def, h, L.coordinateDeriv_comp_left α
    ((contDiff_coordinateDeriv_slice ha β ξ).of_le (by exact_mod_cast le_top)), mixedDeriv_def]

theorem mixedDeriv_add (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (a + b) x ξ = mixedDeriv α β a x ξ + mixedDeriv α β b x ξ := by
  have h : (fun y => coordinateDeriv β (fun η => (a + b) (y, η)) ξ) =
      (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) +
        fun y => coordinateDeriv β (fun η => b (y, η)) ξ := by
    funext y
    exact congrFun (coordinateDeriv_add β (contDiff_infty.1 (ha.comp (contDiff_prodMk_right y)) _)
      (contDiff_infty.1 (hb.comp (contDiff_prodMk_right y)) _)) ξ
  simp only [mixedDeriv_def]
  rw [h, coordinateDeriv_add α
    (contDiff_infty.1 (contDiff_coordinateDeriv_slice ha β ξ) _)
    (contDiff_infty.1 (contDiff_coordinateDeriv_slice hb β ξ) _), Pi.add_apply]

/-- Scalar multiples commute with mixed derivatives, with no smoothness assumption. -/
@[simp]
theorem mixedDeriv_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (c : 𝕜) (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (c • a) x ξ = c • mixedDeriv α β a x ξ := by
  have h : (fun y => coordinateDeriv β (fun η => (c • a) (y, η)) ξ) =
      c • fun y => coordinateDeriv β (fun η => a (y, η)) ξ := by
    funext y
    exact congrFun (coordinateDeriv_const_smul β (fun η => a (y, η)) c) ξ
  simp only [mixedDeriv_def]
  rw [h, coordinateDeriv_const_smul α, Pi.smul_apply]

@[simp]
theorem mixedDeriv_neg (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (-a) x ξ = -mixedDeriv α β a x ξ := by
  have h : (fun y => coordinateDeriv β (fun η => (-a) (y, η)) ξ) =
      -fun y => coordinateDeriv β (fun η => a (y, η)) ξ := by
    funext y
    exact congrFun (coordinateDeriv_neg β _) ξ
  simp only [mixedDeriv_def]
  rw [h, coordinateDeriv_neg α, Pi.neg_apply]

/-- Mixed derivatives of a difference of smooth functions are the differences of their mixed
derivatives. -/
theorem mixedDeriv_sub (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (a - b) x ξ = mixedDeriv α β a x ξ - mixedDeriv α β b x ξ := by
  rw [sub_eq_add_neg, mixedDeriv_add (b := -b) ha hb.neg, mixedDeriv_neg, ← sub_eq_add_neg]

@[simp]
theorem mixedDeriv_zero (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (0 : CoordinateSpace n × CoordinateSpace n → A) x ξ = 0 := by
  have h : (fun y => coordinateDeriv β (fun η => (0 : CoordinateSpace n × CoordinateSpace n → A)
      (y, η)) ξ) = 0 := by
    funext _
    exact congrFun (coordinateDeriv_zero β) ξ
  rw [mixedDeriv_def, h, coordinateDeriv_zero, Pi.zero_apply]

/-- Mixed derivatives at `x` only depend on the values at positions near `x`: if `a` and `b` agree
for all frequencies at all positions near `x`, then so do all their mixed derivatives at `x`. -/
theorem mixedDeriv_congr_of_eventually {x : CoordinateSpace n}
    (h : ∀ᶠ y in nhds x, ∀ η, a (y, η) = b (y, η)) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = mixedDeriv α β b x ξ := by
  have h' : (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) =ᶠ[nhds x]
      fun y => coordinateDeriv β (fun η => b (y, η)) ξ := by
    filter_upwards [h] with y hy
    rw [show (fun η => a (y, η)) = fun η => b (y, η) from funext hy]
  rw [mixedDeriv_def, mixedDeriv_def, (h'.coordinateDeriv α).eq_of_nhds]

/-- If `a` vanishes for all frequencies at all positions near `x`, then so do all its mixed
derivatives at `x`. -/
theorem mixedDeriv_eq_zero_of_eventually {x : CoordinateSpace n}
    (h : ∀ᶠ y in nhds x, ∀ η, a (y, η) = 0) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β a x ξ = 0 :=
  (mixedDeriv_congr_of_eventually (b := 0) h α β ξ).trans (mixedDeriv_zero α β x ξ)

/-- Away from the support of a position cutoff `ψ`, every mixed derivative of `ψ(x) a(x, ξ)`
vanishes. -/
theorem mixedDeriv_comp_fst_smul_eq_zero_of_notMem_tsupport {ψ : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hx : x ∉ tsupport ψ) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => ψ p.1 • a p) x ξ = 0 := by
  refine mixedDeriv_eq_zero_of_eventually ?_ α β ξ
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy η
  simp [hy]

/-- Cutting `a` off outside the positions of an open set `U` does not change its mixed derivatives
at positions of `U`. -/
theorem mixedDeriv_indicator_prod_univ_of_mem {U : Set (CoordinateSpace n)} (hU : IsOpen U)
    {x : CoordinateSpace n} (hx : x ∈ U) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β ((U ×ˢ Set.univ).indicator a) x ξ = mixedDeriv α β a x ξ := by
  refine mixedDeriv_congr_of_eventually ?_ α β ξ
  filter_upwards [hU.mem_nhds hx] with y hy η
  exact Set.indicator_of_mem (Set.mk_mem_prod hy (Set.mem_univ η)) _

/-- Mixed derivatives at `(x, ξ)` only depend on the germ of the function at `(x, ξ)`. -/
theorem _root_.Filter.EventuallyEq.mixedDeriv_eq {x ξ : CoordinateSpace n}
    (h : a =ᶠ[nhds (x, ξ)] b) (α β : List (Fin n)) :
    mixedDeriv α β a x ξ = mixedDeriv α β b x ξ := by
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h
  have h' : (fun y => coordinateDeriv β (fun η => a (y, η)) ξ) =ᶠ[nhds x]
      fun y => coordinateDeriv β (fun η => b (y, η)) ξ := by
    filter_upwards [hpa] with y hy
    have hy' : (fun η => a (y, η)) =ᶠ[nhds ξ] fun η => b (y, η) := by
      filter_upwards [hpb] with η hη using hab hy hη
    exact (hy'.coordinateDeriv β).eq_of_nhds
  rw [mixedDeriv_def, mixedDeriv_def, (h'.coordinateDeriv α).eq_of_nhds]

/-- Mixed derivatives of a finite sum of smooth functions are the sums of the mixed
derivatives. -/
theorem mixedDeriv_sum {ι : Type*} {s : Finset ι}
    {f : ι → CoordinateSpace n × CoordinateSpace n → A} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (∑ i ∈ s, f i) x ξ = ∑ i ∈ s, mixedDeriv α β (f i) x ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mixedDeriv_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

variable {α β : List (Fin n)} {x ξ : CoordinateSpace n} {C D w : ℝ}

/-- Bounds `C * w` and `D * w` on mixed derivatives of smooth `a` and `b` add to a bound on the
mixed derivative of `a + b`. -/
theorem norm_mixedDeriv_add_le (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (haC : ‖mixedDeriv α β a x ξ‖ ≤ C * w) (hbD : ‖mixedDeriv α β b x ξ‖ ≤ D * w) :
    ‖mixedDeriv α β (a + b) x ξ‖ ≤ (C + D) * w := by
  rw [mixedDeriv_add ha hb, add_mul]
  exact (norm_add_le _ _).trans (add_le_add haC hbD)

/-- A bound `C * w` on a mixed derivative of `a` gives the bound `(‖c‖ * C) * w` on the
mixed derivative of `c • a`. -/
theorem norm_mixedDeriv_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] (c : 𝕜) (haC : ‖mixedDeriv α β a x ξ‖ ≤ C * w) :
    ‖mixedDeriv α β (c • a) x ξ‖ ≤ (‖c‖ * C) * w := by
  rw [mixedDeriv_const_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left haC (norm_nonneg c)

end Linear

section Leibniz

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The first-order product rule for a coordinate derivative of `x ↦ B (f x) (g x)`. -/
private theorem fderiv_bilinear_single (B : F →L[ℝ] G →L[ℝ] H) {f : CoordinateSpace n → F}
    {g : CoordinateSpace n → G} {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    fderiv ℝ (fun y => B (f y) (g y)) x (EuclideanSpace.single j 1) =
      B (f x) (coordinateDeriv [j] g x) + B (coordinateDeriv [j] f x) (g x) := by
  rw [B.fderiv_of_bilinear hf hg]
  simp [coordinateDeriv_cons]

/-- The **Leibniz rule** for coordinate derivatives: for a continuous bilinear map `B` and `C^k`
functions `f` and `g`, the derivative of `x ↦ B (f x) (g x)` along a word `α` of length `k` is the
sum, over the pairs `(s, t)` of complementary subwords of `α`, of `B (∂^s f x) (∂^t g x)`. -/
theorem _root_.ContinuousLinearMap.coordinateDeriv_of_bilinear (B : F →L[ℝ] G →L[ℝ] H)
    {f : CoordinateSpace n → F} {g : CoordinateSpace n → G} {α : List (Fin n)}
    (hf : ContDiff ℝ α.length f) (hg : ContDiff ℝ α.length g) (x : CoordinateSpace n) :
    coordinateDeriv α (fun y => B (f y) (g y)) x =
      (α.sublists'.revzip.map fun p =>
        B (coordinateDeriv p.1 f x) (coordinateDeriv p.2 g x)).sum := by
  induction α generalizing x with
  | nil => simp [List.revzip]
  | cons j js ih =>
    have hle : ∀ q : List (Fin n), q.length ≤ js.length →
        ((1 : WithTop ℕ∞) + q.length) ≤ ((j :: js).length : ℕ) := fun q hq => by
      rw [List.length_cons, add_comm]
      exact_mod_cast Nat.succ_le_succ hq
    have hlen : ∀ p ∈ js.sublists'.revzip, p.1.length ≤ js.length ∧ p.2.length ≤ js.length :=
      fun p hp => by
        have h := (List.revzip_sublists' _ _ _ hp).length_eq
        rw [List.length_append] at h
        omega
    have hf1 : ∀ p ∈ js.sublists'.revzip, ContDiff ℝ 1 (coordinateDeriv p.1 f) := fun p hp =>
      hf.coordinateDeriv_of_le _ (hle _ (hlen p hp).1)
    have hg1 : ∀ p ∈ js.sublists'.revzip, ContDiff ℝ 1 (coordinateDeriv p.2 g) := fun p hp =>
      hg.coordinateDeriv_of_le _ (hle _ (hlen p hp).2)
    have hterm : ∀ p ∈ js.sublists'.revzip, ContDiff ℝ ([j] : List (Fin n)).length
        fun y => B (coordinateDeriv p.1 f y) (coordinateDeriv p.2 g y) := fun p hp =>
      B.isBoundedBilinearMap.contDiff.comp ((hf1 p hp).prodMk (hg1 p hp))
    rw [← List.singleton_append, coordinateDeriv_append,
      funext (ih (hf.of_le (by simp)) (hg.of_le (by simp))), coordinateDeriv_list_sum _ hterm]
    rw [List.map_congr_left fun p hp => (by
      rw [coordinateDeriv_cons, coordinateDeriv_nil, fderiv_bilinear_single B
        ((hf1 p hp).differentiable one_ne_zero x) ((hg1 p hp).differentiable one_ne_zero x)] :
      coordinateDeriv [j] (fun y => B (coordinateDeriv p.1 f y) (coordinateDeriv p.2 g y)) x = _)]
    simp only [coordinateDeriv_cons, coordinateDeriv_nil, List.sum_map_add, List.singleton_append,
      List.revzip_sublists'_cons, List.map_append, List.map_map, List.sum_append,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

/-- The **Leibniz rule** for mixed derivatives: for a continuous bilinear map `B` and `C^k`
functions `a` and `b`, where `k` is the total length of the words `α` and `β`, the mixed derivative
`∂_x^α ∂_ξ^β` of `p ↦ B (a p) (b p)` is the sum, over the pairs `(s, s')` of complementary subwords
of `α` and `(t, t')` of `β`, of `B (∂_x^s ∂_ξ^t a) (∂_x^s' ∂_ξ^t' b)`. -/
theorem _root_.ContinuousLinearMap.mixedDeriv_of_bilinear (B : F →L[ℝ] G →L[ℝ] H)
    {a : CoordinateSpace n × CoordinateSpace n → F} {b : CoordinateSpace n × CoordinateSpace n → G}
    {α β : List (Fin n)} (ha : ContDiff ℝ (α.length + β.length) a)
    (hb : ContDiff ℝ (α.length + β.length) b) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p => B (a p) (b p)) x ξ =
      (β.sublists'.revzip.map fun t => (α.sublists'.revzip.map fun s =>
        B (mixedDeriv s.1 t.1 a x ξ) (mixedDeriv s.2 t.2 b x ξ)).sum).sum := by
  have hle : ∀ q : List (Fin n), q.length ≤ β.length →
      ((α.length : WithTop ℕ∞) + q.length) ≤ ((α.length + β.length : ℕ) : WithTop ℕ∞) :=
    fun q hq => by exact_mod_cast Nat.add_le_add_left hq _
  have hlen : ∀ t ∈ β.sublists'.revzip, t.1.length ≤ β.length ∧ t.2.length ≤ β.length :=
    fun t ht => by
      have h := (List.revzip_sublists' _ _ _ ht).length_eq
      rw [List.length_append] at h
      omega
  -- The frequency derivatives of `a` and `b`, at `ξ`, as functions of the position.
  have hsa : ∀ t ∈ β.sublists'.revzip,
      ContDiff ℝ α.length fun y => coordinateDeriv t.1 (fun η => a (y, η)) ξ := fun t ht =>
    (ha.coordinateDeriv_snd_of_le t.1 (hle _ (hlen t ht).1)).comp (contDiff_prodMk_left ξ)
  have hsb : ∀ t ∈ β.sublists'.revzip,
      ContDiff ℝ α.length fun y => coordinateDeriv t.2 (fun η => b (y, η)) ξ := fun t ht =>
    (hb.coordinateDeriv_snd_of_le t.2 (hle _ (hlen t ht).2)).comp (contDiff_prodMk_left ξ)
  have hinner : (fun y => coordinateDeriv β (fun η => B (a (y, η)) (b (y, η))) ξ) =
      fun y => (β.sublists'.revzip.map fun t => B (coordinateDeriv t.1 (fun η => a (y, η)) ξ)
        (coordinateDeriv t.2 (fun η => b (y, η)) ξ)).sum :=
    funext fun y => B.coordinateDeriv_of_bilinear
      ((ha.comp (contDiff_prodMk_right y)).of_le (by simp))
      ((hb.comp (contDiff_prodMk_right y)).of_le (by simp)) ξ
  have hterm : ∀ t ∈ β.sublists'.revzip, ContDiff ℝ α.length fun y =>
      B (coordinateDeriv t.1 (fun η => a (y, η)) ξ) (coordinateDeriv t.2 (fun η => b (y, η)) ξ) :=
    fun t ht => B.isBoundedBilinearMap.contDiff.comp ((hsa t ht).prodMk (hsb t ht))
  rw [mixedDeriv_def, hinner, coordinateDeriv_list_sum _ hterm]
  congr 1
  exact List.map_congr_left fun t ht => B.coordinateDeriv_of_bilinear (hsa t ht) (hsb t ht) x

/-- The first-order Leibniz rule for a coordinate derivative of a pointwise composition of
continuous linear maps, the case `α = [j]` of `ContinuousLinearMap.coordinateDeriv_of_bilinear`. -/
theorem coordinateDeriv_singleton_clm_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
    [NormedSpace ℝ E₂] [IsScalarTower ℝ 𝕜 E₂] [NormedSpace ℝ E₃] [IsScalarTower ℝ 𝕜 E₃]
    {f : CoordinateSpace n → E₂ →L[𝕜] E₃} {g : CoordinateSpace n → E₁ →L[𝕜] E₂}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (j : Fin n) (x : CoordinateSpace n) :
    coordinateDeriv [j] (fun y => (f y).comp (g y)) x =
      (coordinateDeriv [j] f x).comp (g x) + (f x).comp (coordinateDeriv [j] g x) := by
  have h := ((ContinuousLinearMap.compL 𝕜 E₁ E₂ E₃).bilinearRestrictScalars ℝ ℝ)
    |>.coordinateDeriv_of_bilinear (α := [j]) hf hg x
  simpa [List.revzip, add_comm] using h

/-- The first-order Leibniz rule for a coordinate derivative of a field of continuous linear maps
applied to a function: `∂ⱼ (y ↦ c y (w y)) = (∂ⱼ c) w + c (∂ⱼ w)`. -/
theorem coordinateDeriv_singleton_clm_apply {c : CoordinateSpace n → F →L[ℝ] G}
    {w : CoordinateSpace n → F} {x : CoordinateSpace n} (hc : DifferentiableAt ℝ c x)
    (hw : DifferentiableAt ℝ w x) (j : Fin n) :
    coordinateDeriv [j] (fun y ↦ c y (w y)) x =
      coordinateDeriv [j] c x (w x) + c x (coordinateDeriv [j] w x) := by
  simp only [coordinateDeriv_singleton, fderiv_clm_apply hc hw, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_comm]

end Leibniz

section Prod

/-! ### Derivatives of functions of a position and a frequency -/

/-- A continuous linear map on `ℝⁿ` is determined by its values on the standard basis. -/
theorem _root_.ContinuousLinearMap.apply_eq_sum_single (L : CoordinateSpace n →L[ℝ] A)
    (h : CoordinateSpace n) : L h = ∑ j, h j • L (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h]
  simp

/-- A continuous linear map on `ℝⁿ × ℝⁿ` given by coordinates has norm at most the sum of the
norms of its values on the standard basis. -/
theorem _root_.ContinuousLinearMap.opNorm_le_of_apply_eq_sum
    (L : CoordinateSpace n × CoordinateSpace n →L[ℝ] A) (X Ξ : Fin n → A)
    (hL : ∀ v, L v = ∑ j, v.1 j • X j + ∑ j, v.2 j • Ξ j) :
    ‖L‖ ≤ ∑ j, ‖X j‖ + ∑ j, ‖Ξ j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hL]
  calc _ ≤ ‖v.1‖ * ∑ j, ‖X j‖ + ‖v.2‖ * ∑ j, ‖Ξ j‖ :=
        (norm_add_le _ _).trans (add_le_add (PiLp.norm_sum_smul_le _ _)
          (PiLp.norm_sum_smul_le _ _))
    _ ≤ ‖v‖ * ∑ j, ‖X j‖ + ‖v‖ * ∑ j, ‖Ξ j‖ := by
        gcongr
        · exact norm_fst_le v
        · exact norm_snd_le v
    _ = _ := by ring

/-- The derivative of a function of a position and a frequency, differentiable at `p`, in the
direction `v` is the sum of its coordinate derivatives in the position and in the frequency,
weighted by the coordinates of `v`. -/
theorem fderiv_apply_eq_sum_coordinateDeriv
    {f : CoordinateSpace n × CoordinateSpace n → A} {p : CoordinateSpace n × CoordinateSpace n}
    (hf : DifferentiableAt ℝ f p) (v : CoordinateSpace n × CoordinateSpace n) :
    fderiv ℝ f p v = ∑ j, v.1 j • coordinateDeriv [j] (fun x ↦ f (x, p.2)) p.1 +
      ∑ j, v.2 j • coordinateDeriv [j] (fun ξ ↦ f (p.1, ξ)) p.2 := by
  have h₁ : fderiv ℝ (fun x ↦ f (x, p.2)) p.1 = (fderiv ℝ f p).comp
      (ContinuousLinearMap.inl ℝ (CoordinateSpace n) (CoordinateSpace n)) :=
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have h₂ : fderiv ℝ (fun ξ ↦ f (p.1, ξ)) p.2 = (fderiv ℝ f p).comp
      (ContinuousLinearMap.inr ℝ (CoordinateSpace n) (CoordinateSpace n)) :=
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  simp only [coordinateDeriv_cons, coordinateDeriv_nil, h₁, h₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  conv_lhs => rw [hv, map_add]
  congr 1
  · simpa using ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ _ _)).apply_eq_sum_single v.1
  · simpa using ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ _ _)).apply_eq_sum_single v.2

/-- A coordinate derivative in the position of a function differentiable at `p` is its derivative
in the direction `(e_j, 0)`. -/
theorem coordinateDeriv_fst_eq_fderiv {f : CoordinateSpace n × CoordinateSpace n → A}
    {p : CoordinateSpace n × CoordinateSpace n} (hf : DifferentiableAt ℝ f p) (j : Fin n) :
    coordinateDeriv [j] (fun x ↦ f (x, p.2)) p.1 = fderiv ℝ f p (EuclideanSpace.single j 1, 0) := by
  rw [fderiv_apply_eq_sum_coordinateDeriv hf]
  simp

/-- A coordinate derivative in the frequency of a function differentiable at `p` is its
derivative in the direction `(0, e_j)`. -/
theorem coordinateDeriv_snd_eq_fderiv {f : CoordinateSpace n × CoordinateSpace n → A}
    {p : CoordinateSpace n × CoordinateSpace n} (hf : DifferentiableAt ℝ f p) (j : Fin n) :
    coordinateDeriv [j] (fun ξ ↦ f (p.1, ξ)) p.2 = fderiv ℝ f p (0, EuclideanSpace.single j 1) := by
  rw [fderiv_apply_eq_sum_coordinateDeriv hf]
  simp

end Prod

/-! ### Products with a frequency cutoff -/

section Cutoff

variable {ψ : CoordinateSpace n → ℝ} {a : CoordinateSpace n × CoordinateSpace n → A}

/-- The Leibniz bound for a mixed derivative of the product `ψ(ξ) a(x, ξ)` of a smooth function of
the frequency alone and a smooth function of the position and the frequency, in terms of the
derivatives of `ψ` at `ξ` and the mixed derivatives of `a` at `(x, ξ)`. -/
theorem norm_mixedDeriv_comp_snd_smul_le (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    ‖mixedDeriv α β (fun p => ψ p.2 • a p) x ξ‖ ≤
      ∑ i ∈ Finset.range (β.length + 1), (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
        ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ := by
  have hf : ContDiff ℝ ∞ fun p : CoordinateSpace n × CoordinateSpace n => ψ p.2 • a p :=
    (hψ.comp contDiff_snd).smul ha
  -- take the position derivatives first; the cutoff does not depend on the position
  have hg : ContDiff ℝ ∞ fun η => coordinateDeriv α (fun y => a (y, η)) x :=
    (ha.coordinateDeriv_fst α).comp (contDiff_const.prodMk contDiff_id)
  have hpos (η : CoordinateSpace n) :
      coordinateDeriv α (fun y => ψ η • a (y, η)) x =
        ψ η • coordinateDeriv α (fun y => a (y, η)) x := by
    exact congrFun (coordinateDeriv_const_smul α (fun y => a (y, η)) (ψ η)) x
  rw [mixedDeriv_eq_coordinateDeriv_snd hf]
  simp only [hpos]
  refine (norm_coordinateDeriv_smul_le β (hψ.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)) ξ).trans_eq ?_
  simp only [mixedDeriv_eq_coordinateDeriv_snd ha]

/-- **Symbol estimates for a product with a frequency cutoff.** Let `B i` bound
`‖D^i ψ ξ‖ ⟨ξ⟩ ^ i`. If the mixed derivatives `∂ₓ^α ∂_ξ^w a` at `(x, ξ)` are bounded by
`D w ⟨ξ⟩ ^ (m - |w|)`, then by the Leibniz rule `∂ₓ^α ∂_ξ^β (ψ(ξ) a(x, ξ))` is bounded by
`C ⟨ξ⟩ ^ (m - |β|)`, where `C = ∑ᵢ (|β| choose i) B i ∑_{|w| = |β| - i} D w`. -/
theorem norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight (hψ : ContDiff ℝ ∞ ψ)
    (ha : ContDiff ℝ ∞ a) {α : List (Fin n)} {x ξ : CoordinateSpace n}
    {m : ℝ} {B : ℕ → ℝ}
    (hB : ∀ i, ‖iteratedFDeriv ℝ i ψ ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) ≤ B i)
    {D : List (Fin n) → ℝ}
    (hD : ∀ w, ‖mixedDeriv α w a x ξ‖ ≤ D w * (1 + ‖ξ‖ ^ 2) ^ ((m - w.length) / 2))
    (β : List (Fin n)) :
    ‖mixedDeriv α β (fun p => ψ p.2 • a p) x ξ‖ ≤
      (∑ i ∈ Finset.range (β.length + 1), (β.length.choose i : ℝ) * B i *
        ∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)) *
        (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  refine (norm_mixedDeriv_comp_snd_smul_le hψ ha α β x ξ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ β.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  -- `⟨ξ⟩ ^ (m - (|β| - i)) = ⟨ξ⟩ ^ i * ⟨ξ⟩ ^ (m - |β|)`
  have hw (w : Fin (β.length - i) → Fin n) :
      (1 + ‖ξ‖ ^ 2) ^ ((m - (List.ofFn w).length) / 2) =
        (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
    rw [← one_add_norm_sq_rpow_add, List.length_ofFn, Nat.cast_sub hi']
    ring_nf
  have hsum : ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖ ≤
      (∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)) *
        ((1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => (hD _).trans_eq (by rw [hw])
  have hS : 0 ≤ ∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w) :=
    Finset.sum_nonneg fun w _ => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD _))
      (Real.rpow_pos_of_pos (by positivity) _)
  calc (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
        ∑ w : Fin (β.length - i) → Fin n, ‖mixedDeriv α (List.ofFn w) a x ξ‖
      ≤ (β.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ ξ‖ *
        ((∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)) *
          ((1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))) := by
        gcongr
    _ = (β.length.choose i : ℝ) * (‖iteratedFDeriv ℝ i ψ ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((i : ℝ) / 2)) *
          (∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)) *
          (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring
    _ ≤ (β.length.choose i : ℝ) * B i * (∑ w : Fin (β.length - i) → Fin n, D (List.ofFn w)) *
          (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
        gcongr
        exact hB i

/-- Away from the support of a smooth frequency cutoff `ψ`, every mixed derivative of
`ψ(ξ) a(x, ξ)` vanishes. -/
theorem mixedDeriv_comp_snd_smul_eq_zero_of_notMem_tsupport (hψ : ContDiff ℝ ∞ ψ)
    (ha : ContDiff ℝ ∞ a) (α β : List (Fin n)) (x : CoordinateSpace n) {ξ : CoordinateSpace n}
    (hξ : ξ ∉ tsupport ψ) :
    mixedDeriv α β (fun p => ψ p.2 • a p) x ξ = 0 := by
  refine norm_le_zero_iff.1 ((norm_mixedDeriv_comp_snd_smul_le hψ ha α β x ξ).trans_eq ?_)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Function.notMem_support.1 (fun h => hξ (support_iteratedFDeriv_subset (𝕜 := ℝ) i h)),
    norm_zero, mul_zero, zero_mul]

end Cutoff

end TauCeti
