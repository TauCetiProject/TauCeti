/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.Perturbation

/-!
# The positive Bott map `K₀(A) → K₁(SA)`

For a C⋆-algebra `A`, possibly without unit, with forced unitization `A⁺` and suspension
`SA = C₀((0, 1), A)` (`TauCeti.CStarSuspension A`), the **positive Bott map**
`b_A : K₀(A) → K₁(SA)` (`TauCeti.UnitizationKZero.bott`) is defined on unitization
representatives through the loops

`f_e(t) = exp(2πit) e + (1 - e)`, `b_A([e] - [p]) = [f_e f_p⁻¹]`,

for a matrix projection `e` over `A⁺` with scalar part `p`. Here `f_e(t)` is unitary, equal to `1`
at `t = 0` and `t = 1`, and `f_e f_p⁻¹ = f_e f_p⋆` has scalar part `1`, so it is an invertible
matrix over `(SA)⁺`.

The loop `f_e f_p⋆` over `(SA)⁺` is the **Bott loop** `Matrix.suspensionBottLoop e`, the matrix
`1 + x` whose components `x` in `SA` are `t ↦ (f_e(t) f_p(t)⋆ - 1)` read in `A`. Its value at
`t ∈ (0, 1)` is `f_e(t) f_p(-t) = f_e(t) f_p(t)⋆` (`IsStarProjection.suspensionBottLoop_map_eval`);
it is unitary (`IsStarProjection.suspensionBottLoop_mem_unitary`), depends continuously on `e`
(`Matrix.continuous_suspensionBottLoop`), is compatible with block sums, relabelling and star
homomorphisms, and is the identity for scalar projections
(`IsStarProjection.suspensionBottLoop_map_algebraMap`). Pointwise, `f_e` is the positive Bott loop
`TauCeti.bottLoop` of a normed algebra; matrices over `A⁺` carry no global norm, so the formula is
used directly.

The class of the Bott loop of `e` in `π₀GL_∞((SA)⁺)` depends only on the Murray–von Neumann class of
`e`: equivalent projections become homotopic after stabilization
(`Matrix.IsMurrayVonNeumannEquivalent.exists_path_fromBlocks`), and a path of projections gives a
path of Bott loops. Block sums go to products, so the class is additive and induces a homomorphism
on `K₀(A⁺)` (`TauCeti.ProjectionKZero.bott`), which vanishes on scalar classes. Restricted to
`K₀(A) ⊆ K₀(A⁺)` and read in `K₁(SA) = π₀GL_∞((SA)⁺)` it is `b_A`. It is natural for star
homomorphisms: `b_B ∘ φ_* = (Sφ)_* ∘ b_A` (`TauCeti.UnitizationKZero.bott_comp_map`).

## Main definitions

* `Matrix.suspensionBottLoop`: the Bott loop `f_e f_p⋆` of a matrix over `A⁺`, as a matrix over
  `(SA)⁺`.
* `TauCeti.ProjectionKZero.bott`: the positive Bott map on `K₀(A⁺)`.
* `TauCeti.UnitizationKZero.bott`: the positive Bott map `b_A : K₀(A) → K₁(SA)`.

## Main statements

* `IsStarProjection.suspensionBottLoop_map_eval`,
  `IsStarProjection.suspensionBottLoop_mem_unitary`: the values of the Bott loop of a projection,
  and its unitarity.
* `TauCeti.ProjectionKZero.bott_of_mk`, `TauCeti.UnitizationKZero.coe_toMul_bott_of_coe_eq_sub`:
  the Bott map on representatives.
* `TauCeti.ProjectionKZero.bott_comp_inl`: the Bott map vanishes on `K₀(ℂ) ⊆ K₀(A⁺)`.
* `TauCeti.ProjectionKZero.bott_comp_map`, `TauCeti.UnitizationKZero.bott_comp_map`: naturality.

## References

* M. Rørdam, F. Larsen and N. Laustsen, *An Introduction to K-Theory for C⋆-Algebras*, London
  Mathematical Society Student Texts 49, Cambridge University Press (2000), Section 11.1 (the
  Bott map).
* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Mathematical Sciences Research
  Institute Publications 5, Cambridge University Press (1998), Definition 9.1.1.
-/

public section

noncomputable section

open Matrix Set Real unitInterval Algebra

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*} [Fintype n] [DecidableEq n]

/-- The scalar part `a ↦ a.fst • 1` of the unitization, as a unital star homomorphism. -/
private def scalarHom (A : Type*) [NonUnitalCStarAlgebra A] :
    Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ A :=
  (StarAlgHom.ofId ℂ (Unitization ℂ A)).comp (Unitization.fstStarAlgHom ℂ A)

private theorem scalarHom_apply (a : Unitization ℂ A) :
    scalarHom A a = Unitization.inl a.fst := by
  simp [scalarHom, Unitization.algebraMap_eq_inl]

/-- The pointwise loop `t ↦ f_x(t) f_{s(x)}(-t)`, where `f_y(t) = exp(2πit) y + (1 - y)` is the
positive Bott loop of `TauCeti.bottLoop` and `s(x)` is the scalar part of `x`. -/
private def loopAt (x : Matrix n n (Unitization ℂ A)) (t : ℝ) : Matrix n n (Unitization ℂ A) :=
  (Complex.exp (2 * π * Complex.I * t) • x + (1 - x)) *
    (Complex.exp (2 * π * Complex.I * ↑(-t)) • x.map (scalarHom A) + (1 - x.map (scalarHom A)))

/-- `exp(2πit)` is a unitary scalar. -/
private theorem exp_two_pi_mul_I_mul_mem_unitary (t : ℝ) :
    Complex.exp (2 * π * Complex.I * t) ∈ unitary ℂ := by
  have h : Complex.exp (2 * π * Complex.I * t) = Circle.exp (2 * π * t) := by
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  rw [h]
  exact Circle.coe_mem_unitary _

/-- `exp(2πit) exp(-2πit) = 1`. -/
private theorem exp_two_pi_mul_I_mul_mul_exp_neg (t : ℝ) :
    Complex.exp (2 * π * Complex.I * t) * Complex.exp (2 * π * Complex.I * ↑(-t)) = 1 := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

private theorem loopAt_eq_one (x : Matrix n n (Unitization ℂ A)) {t : ℝ}
    (ht : Complex.exp (2 * π * Complex.I * t) = 1) : loopAt x t = 1 := by
  have ht' : Complex.exp (2 * π * Complex.I * ↑(-t)) = 1 := by
    simpa [ht] using exp_two_pi_mul_I_mul_mul_exp_neg t
  rw [loopAt, ht, ht']
  simp

private theorem continuous_loopAt :
    Continuous fun p : Matrix n n (Unitization ℂ A) × ℝ ↦ loopAt p.1 p.2 := by
  have hs : Continuous fun x : Matrix n n (Unitization ℂ A) ↦ x.map (scalarHom A) :=
    continuous_id.matrix_map (by
      rw [show ⇑(scalarHom A) = fun a ↦ Unitization.inl a.fst from funext scalarHom_apply]
      fun_prop)
  unfold loopAt
  fun_prop

private theorem continuous_loopAt_apply (i j : n) :
    Continuous fun p : Matrix n n (Unitization ℂ A) × ℝ ↦ (loopAt p.1 p.2 i j).snd :=
  Unitization.continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp
    continuous_loopAt))

private theorem loopAt_snd_eq_zero (x : Matrix n n (Unitization ℂ A)) {t : ℝ}
    (ht : Complex.exp (2 * π * Complex.I * t) = 1) (i j : n) : (loopAt x t i j).snd = 0 := by
  rw [loopAt_eq_one x ht]
  exact congr_fun₂ Matrix.map_snd_one i j

private theorem scalarHom_scalarHom (a : Unitization ℂ A) :
    scalarHom A (scalarHom A a) = scalarHom A a := by
  simp [scalarHom_apply]

/-- A unital star homomorphism commuting with the scalar parts commutes with the loop. -/
private theorem loopAt_map {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B)
    (hψ : ∀ a, ψ (scalarHom A a) = scalarHom B (ψ a)) (x : Matrix n n (Unitization ℂ A))
    (t : ℝ) : (loopAt x t).map ψ = loopAt (x.map ψ) t := by
  simp only [loopAt]
  rw [Matrix.map_mul, Matrix.map_add _ (map_add ψ), Matrix.map_add _ (map_add ψ),
    Matrix.map_smul _ _ (map_smul ψ _), Matrix.map_smul _ _ (map_smul ψ _),
    Matrix.map_sub _ (map_sub ψ), Matrix.map_sub _ (map_sub ψ),
    Matrix.map_one _ (map_zero ψ) (map_one ψ), Matrix.map_map, Matrix.map_map]
  simp only [Function.comp_def, hψ]

private theorem loopAt_eq_one_of_map_scalarHom {x : Matrix n n (Unitization ℂ A)}
    (hx : IsStarProjection x) (hxs : x.map (scalarHom A) = x) (t : ℝ) : loopAt x t = 1 := by
  rw [loopAt, hxs, IsIdempotentElem.smul_add_one_sub_mul_smul_add_one_sub hx.isIdempotentElem,
    exp_two_pi_mul_I_mul_mul_exp_neg, one_smul, add_sub_cancel]

private theorem loopAt_mem_unitary {x : Matrix n n (Unitization ℂ A)} (hx : IsStarProjection x)
    (t : ℝ) : loopAt x t ∈ unitary _ :=
  mul_mem (hx.smul_add_one_sub_mem_unitary (exp_two_pi_mul_I_mul_mem_unitary t))
    ((hx.matrix_map (scalarHom A)).smul_add_one_sub_mem_unitary
      (exp_two_pi_mul_I_mul_mem_unitary (-t)))

private theorem map_scalarHom_loopAt {x : Matrix n n (Unitization ℂ A)}
    (hx : IsStarProjection x) (t : ℝ) : (loopAt x t).map (scalarHom A) = 1 := by
  rw [loopAt_map _ (fun _ ↦ rfl)]
  exact loopAt_eq_one_of_map_scalarHom (hx.matrix_map _)
    (by rw [Matrix.map_map]; exact congrArg _ (funext scalarHom_scalarHom)) t

private theorem map_fst_loopAt {x : Matrix n n (Unitization ℂ A)}
    (hx : IsStarProjection x) (t : ℝ) : (loopAt x t).map (fun a ↦ a.fst) = 1 := by
  ext i j
  have h := congr_fun₂ (map_scalarHom_loopAt hx t) i j
  simp only [Matrix.map_apply, scalarHom_apply, Matrix.one_apply] at h ⊢
  split_ifs at h ⊢ <;> simpa using congrArg (fun a : Unitization ℂ A ↦ a.fst) h

private theorem continuous_loopEntryI (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    Continuous fun t : I ↦ (loopAt x t i j).snd := by
  have h : Continuous fun t : I ↦ (x, (t : ℝ)) := continuous_const.prodMk continuous_subtypeVal
  -- Elaborating the composite against the goal unfolds `loopAt` and times out, so it is
  -- elaborated first and then matched with the goal up to beta reduction.
  have h' := (continuous_loopAt_apply (A := A) i j).comp h
  exact h'

/-- The component in `A` of the entry `(i, j)` of the loop, on `[0, 1]`. -/
private def loopEntryI (x : Matrix n n (Unitization ℂ A)) (i j : n) : C(I, A) :=
  ⟨fun t : I ↦ (loopAt x t i j).snd, continuous_loopEntryI x i j⟩

private theorem loopEntryI_zero (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    loopEntryI x i j 0 = 0 :=
  loopAt_snd_eq_zero x (by simp) i j

private theorem loopEntryI_one (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    loopEntryI x i j 1 = 0 :=
  loopAt_snd_eq_zero x (by simp) i j

/-- The component in `A` of the entry `(i, j)` of the loop, as an element of the suspension. -/
private def loopEntry (x : Matrix n n (Unitization ℂ A)) (i j : n) : CStarSuspension A :=
  CStarSuspension.ofUnitIntervalMap (loopEntryI x i j) (loopEntryI_zero x i j)
    (loopEntryI_one x i j)

private theorem loopEntry_apply (x : Matrix n n (Unitization ℂ A)) (i j : n)
    (t : Ioo (0 : ℝ) 1) : loopEntry x i j t = (loopAt x t i j).snd := by
  simp [loopEntry, loopEntryI]

private theorem continuous_loopEntry (i j : n) :
    Continuous fun x : Matrix n n (Unitization ℂ A) ↦ loopEntry x i j := by
  refine CStarSuspension.continuous_ofUnitIntervalMap
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _ _
  have h : Continuous fun p : Matrix n n (Unitization ℂ A) × I ↦ (p.1, (p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  -- As in `continuous_loopEntryI`, the composite is elaborated before it is matched with the goal.
  have h' := (continuous_loopAt_apply (A := A) i j).comp h
  exact h'

private theorem loopEntry_congr {m : Type*} [Fintype m] [DecidableEq m]
    {x : Matrix m m (Unitization ℂ A)} {y : Matrix n n (Unitization ℂ A)} {i j : m} {k l : n}
    (h : ∀ t : ℝ, loopAt x t i j = loopAt y t k l) : loopEntry x i j = loopEntry y k l :=
  ZeroAtInftyContinuousMap.ext fun t ↦ by simp only [loopEntry_apply, h]

private theorem loopEntry_eq_zero {x : Matrix n n (Unitization ℂ A)} {i j : n}
    (h : ∀ t : ℝ, (loopAt x t i j).snd = 0) : loopEntry x i j = 0 :=
  ZeroAtInftyContinuousMap.ext fun t ↦ by simp [loopEntry_apply, h]

private theorem loopEntry_map_starMap {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    loopEntry (x.map (Unitization.starMap φ)) i j = CStarSuspension.map φ (loopEntry x i j) := by
  refine ZeroAtInftyContinuousMap.ext fun t ↦ ?_
  rw [CStarSuspension.map_apply, loopEntry_apply, loopEntry_apply,
    ← loopAt_map _ (fun a ↦ by simp [scalarHom_apply, Unitization.algebraMap_eq_inl])]
  simp

end TauCeti

namespace Matrix

open TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Bott loop** of a square matrix `x` over `A⁺`: the matrix over `(SA)⁺` whose value at
`t ∈ (0, 1)` is `f_x(t) f_p(t)⋆` when `x` is a projection with scalar part `p`, where
`f_y(t) = exp(2πit) y + (1 - y)` (`IsStarProjection.suspensionBottLoop_map_eval`). It is the
identity matrix plus the matrix over `SA` of the components in `A` of `t ↦ f_x(t) f_p(t)⋆`. -/
def suspensionBottLoop (x : Matrix n n (Unitization ℂ A)) :
    Matrix n n (Unitization ℂ (CStarSuspension A)) :=
  1 + (Matrix.of fun i j ↦ loopEntry x i j).map ((↑) : CStarSuspension A → _)

private theorem suspensionBottLoop_apply (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    x.suspensionBottLoop i j =
      (1 : Matrix n n (Unitization ℂ (CStarSuspension A))) i j + loopEntry x i j :=
  (rfl)

private theorem suspensionBottLoop_map_eval' (x : Matrix n n (Unitization ℂ A))
    (t : Ioo (0 : ℝ) 1) :
    x.suspensionBottLoop.map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
      1 + ((loopAt x t).map fun a ↦ a.snd).map ((↑) : A → Unitization ℂ A) := by
  ext i j : 1
  simp [suspensionBottLoop, Matrix.one_apply, apply_ite, loopEntry_apply]

/-- **Evaluation of the Bott loop.** At `t ∈ (0, 1)`, the Bott loop of a matrix projection `e` over
`A⁺` is `f_e(t) f_p(-t) = f_e(t) f_p(t)⁻¹`, where `p` is the scalar part of `e` and
`f_e(t) = exp(2πit) e + (1 - e)`. -/
theorem _root_.IsStarProjection.suspensionBottLoop_map_eval {e : Matrix n n (Unitization ℂ A)}
    (he : IsStarProjection e) (t : Ioo (0 : ℝ) 1) :
    e.suspensionBottLoop.map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
      (Complex.exp (2 * π * Complex.I * (t : ℝ)) • e + (1 - e)) *
        (Complex.exp (2 * π * Complex.I * ↑(-(t : ℝ))) • e.map (fun a ↦ Unitization.inl a.fst) +
          (1 - e.map (fun a ↦ Unitization.inl a.fst))) := by
  rw [suspensionBottLoop_map_eval', Matrix.one_add_map_inr_map_snd (map_fst_loopAt he t), loopAt]
  simp only [show ⇑(scalarHom A) = fun a ↦ Unitization.inl a.fst from funext scalarHom_apply]

omit [Fintype n] [DecidableEq n] in
/-- Two matrices over the unitization of the suspension agree when their evaluations at every
`t ∈ (0, 1)` agree. -/
private theorem ext_map_eval {X Y : Matrix n n (Unitization ℂ (CStarSuspension A))}
    (h : ∀ t : Ioo (0 : ℝ) 1,
      X.map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
        Y.map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))) :
    X = Y := by
  ext i j : 1
  refine Unitization.ext ?_ (ZeroAtInftyContinuousMap.ext fun t ↦ ?_)
  · simpa using congrArg (fun a ↦ a.fst)
      (congr_fun₂ (h ⟨1 / 2, by norm_num, by norm_num⟩) i j)
  · simpa using congrArg (fun a ↦ a.snd) (congr_fun₂ (h t) i j)

/-- **The Bott loop of a projection is unitary.** -/
theorem _root_.IsStarProjection.suspensionBottLoop_mem_unitary {e : Matrix n n (Unitization ℂ A)}
    (he : IsStarProjection e) :
    e.suspensionBottLoop ∈ unitary (Matrix n n (Unitization ℂ (CStarSuspension A))) := by
  have hev (t : Ioo (0 : ℝ) 1) :
      e.suspensionBottLoop.map
          (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
        loopAt e t := by
    rw [suspensionBottLoop_map_eval', Matrix.one_add_map_inr_map_snd (map_fst_loopAt he t)]
  have hstar (X : Matrix n n (Unitization ℂ (CStarSuspension A))) (t : Ioo (0 : ℝ) 1) :
      (star X).map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))
        = star (X.map
          (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))) := by
    simp only [star_eq_conjTranspose]
    exact conjTranspose_map _ fun a ↦ map_star _ a
  rw [Unitary.mem_iff]
  constructor <;> refine ext_map_eval fun t ↦ ?_ <;>
    rw [Matrix.map_mul, hstar, hev, Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [Unitary.star_mul_self_of_mem (loopAt_mem_unitary he t),
    Unitary.mul_star_self_of_mem (loopAt_mem_unitary he t)]

/-- The Bott loop depends continuously on the matrix. -/
theorem continuous_suspensionBottLoop :
    Continuous (suspensionBottLoop : Matrix n n (Unitization ℂ A) → _) :=
  continuous_const.add (continuous_pi fun i ↦ continuous_pi fun j ↦
    Unitization.continuous_inr.comp (continuous_loopEntry i j))

/-- The Bott loop commutes with relabelling the indices. -/
theorem suspensionBottLoop_reindex {m : Type*} [Fintype m] [DecidableEq m] (f : m ≃ n)
    (x : Matrix m m (Unitization ℂ A)) :
    (reindex f f x).suspensionBottLoop = reindex f f x.suspensionBottLoop := by
  have h (t : ℝ) : loopAt (reindex f f x) t = reindex f f (loopAt x t) := by
    simp only [loopAt, ← coe_reindexAlgEquiv ℂ, map_mul, map_add, map_sub, map_smul, map_one]
    simp [reindex_apply, submatrix_map]
  ext i j : 1
  have hij : loopEntry (reindex f f x) i j = loopEntry x (f.symm i) (f.symm j) :=
    loopEntry_congr fun t ↦ by rw [h, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [suspensionBottLoop_apply, Matrix.reindex_apply f f x.suspensionBottLoop,
    Matrix.submatrix_apply, suspensionBottLoop_apply, hij]
  simp [Matrix.one_apply]

/-- The Bott loop of a block diagonal matrix is block diagonal. -/
@[simp]
theorem suspensionBottLoop_fromBlocks {m : Type*} [Fintype m] [DecidableEq m]
    (x : Matrix m m (Unitization ℂ A)) (y : Matrix n n (Unitization ℂ A)) :
    (fromBlocks x 0 0 y).suspensionBottLoop =
      fromBlocks x.suspensionBottLoop 0 0 y.suspensionBottLoop := by
  have h (t : ℝ) : loopAt (fromBlocks x 0 0 y) t = fromBlocks (loopAt x t) 0 0 (loopAt y t) := by
    simp only [loopAt, sub_eq_add_neg, ← fromBlocks_one, fromBlocks_smul, fromBlocks_neg,
      fromBlocks_add, fromBlocks_map, fromBlocks_multiply]
    simp
  ext (i | i) (j | j) : 1
  · have hij : loopEntry (fromBlocks x 0 0 y) (.inl i) (.inl j) = loopEntry x i j :=
      loopEntry_congr fun t ↦ by rw [h, fromBlocks_apply₁₁]
    simp [suspensionBottLoop_apply, hij, Matrix.one_apply]
  · rw [fromBlocks_apply₁₂, suspensionBottLoop_apply, loopEntry_eq_zero fun t ↦ by
      rw [h, fromBlocks_apply₁₂, Matrix.zero_apply, Unitization.snd_zero]]
    simp
  · rw [fromBlocks_apply₂₁, suspensionBottLoop_apply, loopEntry_eq_zero fun t ↦ by
      rw [h, fromBlocks_apply₂₁, Matrix.zero_apply, Unitization.snd_zero]]
    simp
  · have hij : loopEntry (fromBlocks x 0 0 y) (.inr i) (.inr j) = loopEntry y i j :=
      loopEntry_congr fun t ↦ by rw [h, fromBlocks_apply₂₂]
    simp [suspensionBottLoop_apply, hij, Matrix.one_apply]

/-- **Naturality of the Bott loop.** The Bott loop of the entrywise image of `x` under the
unitization of a star homomorphism `φ` is the entrywise image of the Bott loop of `x` under the
unitization of the suspension of `φ`. -/
@[simp]
theorem suspensionBottLoop_map_starMap {B : Type*} [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B)
    (x : Matrix n n (Unitization ℂ A)) :
    (x.map (Unitization.starMap φ)).suspensionBottLoop =
      x.suspensionBottLoop.map (Unitization.starMap (CStarSuspension.map φ)) := by
  ext i j : 1
  rw [Matrix.map_apply, suspensionBottLoop_apply, suspensionBottLoop_apply, loopEntry_map_starMap,
    map_add, Unitization.starMap_inr, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The Bott loop of a scalar projection is the identity. -/
theorem _root_.IsStarProjection.suspensionBottLoop_map_algebraMap {q : Matrix n n ℂ}
    (hq : IsStarProjection q) :
    (q.map (algebraMap ℂ (Unitization ℂ A))).suspensionBottLoop = 1 := by
  have hq' : IsStarProjection (q.map (algebraMap ℂ (Unitization ℂ A))) :=
    hq.matrix_map (StarAlgHom.ofId ℂ (Unitization ℂ A))
  have hs : (q.map (algebraMap ℂ (Unitization ℂ A))).map (scalarHom A) =
      q.map (algebraMap ℂ (Unitization ℂ A)) := by
    ext i j : 1
    simp [Matrix.map_apply, scalarHom_apply, Unitization.algebraMap_eq_inl]
  ext i j : 1
  rw [suspensionBottLoop_apply, loopEntry_eq_zero fun t ↦ by
    rw [loopAt_eq_one_of_map_scalarHom hq' hs t]; exact congr_fun₂ Matrix.map_snd_one i j]
  simp

/-- The Bott loop of the zero matrix is the identity. -/
@[simp]
theorem suspensionBottLoop_zero : (0 : Matrix n n (Unitization ℂ A)).suspensionBottLoop = 1 := by
  simpa using (IsStarProjection.zero (Matrix n n ℂ)).suspensionBottLoop_map_algebraMap (A := A)

end Matrix

namespace TauCeti

open Matrix

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The class in `π₀GL_∞((SA)⁺)` of the Bott loop of a projection in `Mₖ(A⁺)`. -/
private def bottClass {k : ℕ} (e : Matrix (Fin k) (Fin k) (Unitization ℂ A))
    (he : IsStarProjection e) : StableComponentGroup (Unitization ℂ (CStarSuspension A)) :=
  StableComponentGroup.mk _ k
    (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩)

private theorem bottClass_zero (k : ℕ) :
    bottClass (0 : Matrix (Fin k) (Fin k) (Unitization ℂ A)) (.zero _) = 1 := by
  rw [bottClass, ← map_one (StableComponentGroup.mk (Unitization ℂ (CStarSuspension A)) k)]
  exact congrArg _ (Units.ext (by simp))

/-- The class of the Bott loop of a block sum is the product of the classes. -/
private theorem mk_suspensionBottLoop_reindex_fromBlocks {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {f : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (h : IsStarProjection (reindex finSumFinEquiv finSumFinEquiv (fromBlocks e 0 0 f))) :
    StableComponentGroup.mk _ (k + l) (Unitary.toUnits
        ⟨(reindex finSumFinEquiv finSumFinEquiv (fromBlocks e 0 0 f)).suspensionBottLoop,
          h.suspensionBottLoop_mem_unitary⟩) =
      bottClass e he * bottClass f hf := by
  have hu : Unitary.toUnits
      ⟨(reindex finSumFinEquiv finSumFinEquiv (fromBlocks e 0 0 f)).suspensionBottLoop,
        h.suspensionBottLoop_mem_unitary⟩ =
      blockSumGL _ (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩,
        Unitary.toUnits ⟨f.suspensionBottLoop, hf.suspensionBottLoop_mem_unitary⟩) :=
    Units.ext (by
      simp [suspensionBottLoop_reindex, suspensionBottLoop_fromBlocks, coe_blockSumGL,
        -reindex_apply])
  rw [hu, StableComponentGroup.mk_blockSumGL]
  rfl

/-- Projections joined by a path of projections have Bott loops with the same class. -/
private theorem bottClass_eq_of_path {k : ℕ} {e f : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (γ : Path e f) (hγ : ∀ t, IsStarProjection (γ t)) (he : IsStarProjection e)
    (hf : IsStarProjection f) : bottClass e he = bottClass f hf := by
  let u : unitInterval → GL (Fin k) (Unitization ℂ (CStarSuspension A)) := fun t ↦
    Unitary.toUnits ⟨(γ t).suspensionBottLoop, (hγ t).suspensionBottLoop_mem_unitary⟩
  have hu : Continuous u := by
    refine Units.continuous_iff.2 ⟨continuous_suspensionBottLoop.comp γ.continuous, ?_⟩
    -- The inverse of the unit is the adjoint, so it is `star` of the Bott loop.
    have h := continuous_star.comp (continuous_suspensionBottLoop.comp γ.continuous)
    exact h
  have hpath : Joined (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩)
      (Unitary.toUnits ⟨f.suspensionBottLoop, hf.suspensionBottLoop_mem_unitary⟩) :=
    ⟨⟨⟨u, hu⟩, Units.ext (by simp [u]), Units.ext (by simp [u])⟩⟩
  refine StableComponentGroup.mk_eq_mk_iff.2 ⟨k, le_rfl, ?_⟩
  rw [stabilizeGL_refl, MonoidHom.id_apply]
  exact hpath.inv_mul_mem_connectedComponentOfOne

/-- **Murray–von Neumann equivalent projections have Bott loops with the same class.** -/
private theorem bottClass_eq_of_isMurrayVonNeumannEquivalent {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {f : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (he : IsStarProjection e) (hf : IsStarProjection f) (h : IsMurrayVonNeumannEquivalent e f) :
    bottClass e he = bottClass f hf := by
  obtain ⟨γ, hγ⟩ := h.exists_path_fromBlocks
  have h₀ := he.fromBlocks_zero₁₂_zero₂₁ (IsStarProjection.zero (Matrix (Fin l) (Fin l) _))
  have h₁ := (IsStarProjection.zero (Matrix (Fin k) (Fin k) _)).fromBlocks_zero₁₂_zero₂₁ hf
  let r := fun x : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) (Unitization ℂ A) ↦
    reindex finSumFinEquiv finSumFinEquiv x
  have hr (x : Matrix _ _ (Unitization ℂ A)) (hx : IsStarProjection x) : IsStarProjection (r x) :=
    (hx.isMurrayVonNeumannEquivalent_reindex _).isStarProjection_right
  have hcl := bottClass_eq_of_path (γ.map (continuous_id'.matrix_reindex _ _))
    (fun t ↦ hr _ (hγ t)) (hr _ h₀) (hr _ h₁)
  simp only [bottClass] at hcl
  rw [mk_suspensionBottLoop_reindex_fromBlocks he (.zero _) (hr _ h₀),
    mk_suspensionBottLoop_reindex_fromBlocks (.zero _) hf (hr _ h₁),
    bottClass_zero, bottClass_zero, mul_one, one_mul] at hcl
  exact hcl

variable (A) in
/-- The Bott map on the projection monoid `V(A⁺)`. -/
private noncomputable def bottProjectionMonoid :
    ProjectionMonoid (Unitization ℂ A) →+
      Additive (StableComponentGroup (Unitization ℂ (CStarSuspension A))) where
  toFun := ProjectionMonoid.lift (fun e he ↦ Additive.ofMul (bottClass e he))
    (fun he hf h ↦ congrArg Additive.ofMul (bottClass_eq_of_isMurrayVonNeumannEquivalent he hf h))
  map_zero' := by
    rw [← ProjectionMonoid.mk_zero (m := Fin 0), ProjectionMonoid.lift_mk, bottClass_zero]
    rfl
  map_add' x y := by
    induction x using ProjectionMonoid.ind with | mk k e he => ?_
    induction y using ProjectionMonoid.ind with | mk l f hf => ?_
    rw [← ProjectionMonoid.mk_fromBlocks he hf,
      ProjectionMonoid.lift_mk_of_equiv _ _ _ finSumFinEquiv, ProjectionMonoid.lift_mk,
      ProjectionMonoid.lift_mk, ← ofMul_mul]
    exact congrArg _ (mk_suspensionBottLoop_reindex_fromBlocks he hf
      ((he.fromBlocks_zero₁₂_zero₂₁ hf).isMurrayVonNeumannEquivalent_reindex
        _).isStarProjection_right)

namespace ProjectionKZero

variable (A) in
/-- **The positive Bott map on `K₀(A⁺)`**, with values in `π₀GL_∞((SA)⁺)`: the class of a matrix
projection `e` over `A⁺` goes to the class of its Bott loop `Matrix.suspensionBottLoop e`. -/
noncomputable def bott :
    ProjectionKZero (Unitization ℂ A) →+
      Additive (StableComponentGroup (Unitization ℂ (CStarSuspension A))) :=
  GrothendieckAddGroup.lift (bottProjectionMonoid A)

/-- The positive Bott map sends the class of a projection `e` to the class of its Bott loop. -/
theorem bott_of_mk {k : ℕ} {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (he : IsStarProjection e) :
    bott A (GrothendieckAddGroup.of (ProjectionMonoid.mk e he)) =
      Additive.ofMul (StableComponentGroup.mk _ k
        (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩)) := by
  rw [bott, GrothendieckAddGroup.lift_apply_of]
  exact ProjectionMonoid.lift_mk _ _ he

/-- The positive Bott map vanishes on classes of scalar projections. -/
theorem bott_of_mk_map_algebraMap {k : ℕ} {q : Matrix (Fin k) (Fin k) ℂ}
    (hq : IsStarProjection (q.map (algebraMap ℂ (Unitization ℂ A)))) :
    bott A (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hq)) = 0 := by
  have hq₀ : IsStarProjection q := by
    simpa [Matrix.map_map, Function.comp_def] using hq.matrix_map (Unitization.fstStarAlgHom ℂ A)
  rw [bott_of_mk, ← ofMul_one, ← map_one (StableComponentGroup.mk _ k)]
  exact congrArg _ (congrArg _ (Units.ext hq₀.suspensionBottLoop_map_algebraMap))

/-- The positive Bott map vanishes on the image of `K₀(ℂ)` under the scalar inclusion. -/
@[simp]
theorem bott_comp_inl : (bott A).comp (UnitizationKZero.inl ℂ A) = 0 :=
  GrothendieckAddGroup.addHom_ext fun x ↦ by
    induction x using ProjectionMonoid.ind with | mk k q hq => ?_
    rw [AddMonoidHom.comp_apply, UnitizationKZero.inl_def, ProjectionKZero.map_of_mk,
      AddMonoidHom.zero_apply]
    exact bott_of_mk_map_algebraMap _

/-- **Naturality of the positive Bott map** on `K₀` of unitizations. -/
theorem bott_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    (bott B).comp (ProjectionKZero.map (NonUnitalStarRingHom.ofClass (Unitization.starMap φ))) =
      (MonoidHom.toAdditive (StableComponentGroup.map
        (Unitization.starMap (CStarSuspension.map φ) :
          Unitization ℂ (CStarSuspension A) →+* Unitization ℂ (CStarSuspension B))
        (Unitization.continuous_starMap _))).comp (bott A) :=
  GrothendieckAddGroup.addHom_ext fun x ↦ by
    induction x using ProjectionMonoid.ind with | mk k e he => ?_
    rw [AddMonoidHom.comp_apply, ProjectionKZero.map_of_mk, AddMonoidHom.comp_apply, bott_of_mk,
      bott_of_mk, MonoidHom.toAdditive_apply_apply, toMul_ofMul, StableComponentGroup.map_mk]
    exact congrArg _ (congrArg _ (Units.ext (Matrix.suspensionBottLoop_map_starMap φ e)))

end ProjectionKZero

namespace UnitizationKZero

/-- **The positive Bott map** `b_A : K₀(A) → K₁(SA)`. -/
noncomputable def bott :
    UnitizationKZero ℂ A →+ Additive (UnitizationKOne ℂ (CStarSuspension A)) :=
  (MonoidHom.toAdditive UnitizationKOne.equivStableComponentGroup.symm.toMonoidHom).comp
    ((ProjectionKZero.bott A).comp (UnitizationKZero ℂ A).subtype)

/-- The class underlying `b_A(x)` is the value of the positive Bott map on `K₀(A⁺)`. -/
@[simp]
theorem coe_toMul_bott (x : UnitizationKZero ℂ A) :
    ((bott x).toMul : StableComponentGroup (Unitization ℂ (CStarSuspension A))) =
      (ProjectionKZero.bott A x).toMul :=
  UnitizationKOne.coe_equivStableComponentGroup_symm_apply _

/-- **The positive Bott map on representatives.** If `x = [e] - [q]` for a matrix projection
`e` over `A⁺` and a scalar projection `q`, then `b_A(x)` is the class of the Bott loop of `e`. -/
theorem coe_toMul_bott_of_coe_eq_sub {x : UnitizationKZero ℂ A} {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)} (he : IsStarProjection e)
    {q : Matrix (Fin l) (Fin l) ℂ}
    (hq : IsStarProjection (q.map (algebraMap ℂ (Unitization ℂ A))))
    (hx : (x : ProjectionKZero (Unitization ℂ A)) =
      GrothendieckAddGroup.of (ProjectionMonoid.mk e he) -
        GrothendieckAddGroup.of (ProjectionMonoid.mk _ hq)) :
    ((bott x).toMul : StableComponentGroup (Unitization ℂ (CStarSuspension A))) =
      StableComponentGroup.mk _ k
        (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩) := by
  rw [coe_toMul_bott, hx, map_sub, ProjectionKZero.bott_of_mk,
    ProjectionKZero.bott_of_mk_map_algebraMap, sub_zero, toMul_ofMul]

/-- **Naturality of the positive Bott map**: `b_B ∘ φ_* = (Sφ)_* ∘ b_A`. -/
theorem bott_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    bott.comp (map φ) =
      (MonoidHom.toAdditive (UnitizationKOne.map (CStarSuspension.map φ))).comp bott := by
  ext x
  have h := DFunLike.congr_fun (ProjectionKZero.bott_comp_map φ)
    (x : ProjectionKZero (Unitization ℂ A))
  simp only [AddMonoidHom.comp_apply] at h
  simp only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    UnitizationKOne.coe_map, coe_toMul_bott, coe_map, h]

end UnitizationKZero

end TauCeti
