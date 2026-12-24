/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic
public import TauCeti.Analysis.Normed.Algebra.Exponential.BottLoop
import TauCeti.Analysis.CStarAlgebra.Projection.Rotation
import TauCeti.Topology.Algebra.Star.Unitary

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
`t ∈ (0, 1)` is `f_e(t) f_p(-t) = f_e(t) f_p(t)⋆` (`IsStarProjection.suspensionBottLoop_map_eval`),
where `f_e = TauCeti.bottLoop e` is the positive Bott loop of `e` in the algebra `Mₙ(A⁺)` and
`p` is the image of `e` under the scalar part `Unitization.starMap 0`. It is unitary
(`IsStarProjection.suspensionBottLoop_mem_unitary`), depends continuously on `e`
(`Matrix.continuous_suspensionBottLoop`), is compatible with block sums, relabelling and star
homomorphisms, and is the identity for scalar projections
(`IsStarProjection.suspensionBottLoop_map_algebraMap`).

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
* `Matrix.suspensionBottLoop_map_fst`: the scalar part of a Bott loop is the identity.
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

/-- The pointwise loop `t ↦ f_x(t) f_{s(x)}(-t)`, where `f_y = TauCeti.bottLoop y` is the positive
Bott loop and `s(x)` is the scalar part of `x`. -/
private def loopAt (x : Matrix n n (Unitization ℂ A)) (t : ℝ) : Matrix n n (Unitization ℂ A) :=
  bottLoop x t * bottLoop (x.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))) (-t)

private theorem loopAt_zero (x : Matrix n n (Unitization ℂ A)) : loopAt x 0 = 1 := by
  rw [loopAt, neg_zero, bottLoop_zero, bottLoop_zero, one_mul]

private theorem loopAt_one (x : Matrix n n (Unitization ℂ A)) : loopAt x 1 = 1 := by
  rw [loopAt, ← bottLoop_one_sub, sub_self, bottLoop_one, bottLoop_zero, one_mul]

private theorem continuous_loopAt :
    Continuous fun p : Matrix n n (Unitization ℂ A) × ℝ ↦ loopAt p.1 p.2 := by
  have hs : Continuous fun x : Matrix n n (Unitization ℂ A) ↦
      x.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) :=
    continuous_id.matrix_map (by
      simp only [funext (Unitization.starMap_zero_apply (A := A) (B := A))]
      fun_prop)
  simp only [loopAt, bottLoop_def]
  fun_prop

private theorem continuous_loopAt_apply (i j : n) :
    Continuous fun p : Matrix n n (Unitization ℂ A) × ℝ ↦ (loopAt p.1 p.2 i j).snd :=
  Unitization.continuous_snd.comp ((continuous_apply j).comp ((continuous_apply i).comp
    continuous_loopAt))

private theorem loopAt_snd_eq_zero {x : Matrix n n (Unitization ℂ A)} {t : ℝ}
    (ht : loopAt x t = 1) (i j : n) : (loopAt x t i j).snd = 0 := by
  rw [ht]
  exact congr_fun₂ Matrix.map_snd_one i j

/-- A unital star homomorphism commuting with the scalar parts commutes with the loop. -/
private theorem loopAt_map {B : Type*} [NonUnitalCStarAlgebra B]
    (ψ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B)
    (hψ : ∀ a, ψ (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A) a) =
      Unitization.starMap (0 : B →⋆ₙₐ[ℂ] B) (ψ a))
    (x : Matrix n n (Unitization ℂ A)) (t : ℝ) : (loopAt x t).map ψ = loopAt (x.map ψ) t := by
  have hm (M : Matrix n n (Unitization ℂ A)) :
      M.map ψ = (ψ : Unitization ℂ A →ₐ[ℂ] Unitization ℂ B).mapMatrix M :=
    (AlgHom.mapMatrix_apply _ M).symm
  have hs : (x.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))).map ψ =
      (x.map ψ).map (Unitization.starMap (0 : B →⋆ₙₐ[ℂ] B)) := by
    simp only [Matrix.map_map, Function.comp_def, hψ]
  rw [loopAt, loopAt, bottLoop_def, bottLoop_def, bottLoop_def, bottLoop_def, ← hs, hm, hm, hm]
  simp only [map_mul, map_add, map_sub, map_smul, map_one]

private theorem loopAt_eq_one_of_map_starMap_zero {x : Matrix n n (Unitization ℂ A)}
    (hx : IsIdempotentElem x) (hxs : x.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) = x)
    (t : ℝ) :
    loopAt x t = 1 := by
  rw [loopAt, hxs, bottLoop_mul_bottLoop_neg hx]

private theorem map_starMap_zero_loopAt {x : Matrix n n (Unitization ℂ A)}
    (hx : IsStarProjection x) (t : ℝ) :
    (loopAt x t).map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) = 1 := by
  rw [loopAt_map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) (fun _ ↦ rfl)]
  refine loopAt_eq_one_of_map_starMap_zero
    (hx.matrix_map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))).isIdempotentElem ?_ t
  rw [Matrix.map_map]
  exact congrArg _ (funext fun a ↦ by simp)

private theorem map_fst_loopAt {x : Matrix n n (Unitization ℂ A)}
    (hx : IsStarProjection x) (t : ℝ) : (loopAt x t).map (fun a ↦ a.fst) = 1 := by
  ext i j
  have h := congr_fun₂ (map_starMap_zero_loopAt hx t) i j
  simp only [Matrix.map_apply, Unitization.starMap_zero_apply, Matrix.one_apply] at h ⊢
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
  loopAt_snd_eq_zero (loopAt_zero x) i j

private theorem loopEntryI_one (x : Matrix n n (Unitization ℂ A)) (i j : n) :
    loopEntryI x i j 1 = 0 :=
  loopAt_snd_eq_zero (loopAt_one x) i j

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
    ← loopAt_map _ (fun a ↦ by simp [Unitization.algebraMap_eq_inl])]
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

/-- The scalar part of a Bott loop is the identity. -/
@[simp]
theorem suspensionBottLoop_map_fst (x : Matrix n n (Unitization ℂ A)) :
    x.suspensionBottLoop.map (fun a ↦ a.fst) = 1 :=
  Matrix.map_fst_one_add_map_inr _

private theorem suspensionBottLoop_map_eval' (x : Matrix n n (Unitization ℂ A))
    (t : Ioo (0 : ℝ) 1) :
    x.suspensionBottLoop.map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
      1 + ((loopAt x t).map fun a ↦ a.snd).map ((↑) : A → Unitization ℂ A) := by
  ext i j : 1
  simp [suspensionBottLoop, Matrix.one_apply, apply_ite, loopEntry_apply]

/-- **Evaluation of the Bott loop.** At `t ∈ (0, 1)`, the Bott loop of a matrix projection `e` over
`A⁺` is `f_e(t) f_p(-t) = f_e(t) f_p(t)⁻¹`, where `p` is the scalar part of `e` and
`f_e = TauCeti.bottLoop e` is the positive Bott loop `f_e(t) = exp(2πit) e + (1 - e)`. -/
theorem _root_.IsStarProjection.suspensionBottLoop_map_eval {e : Matrix n n (Unitization ℂ A)}
    (he : IsStarProjection e) (t : Ioo (0 : ℝ) 1) :
    e.suspensionBottLoop.map
        (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
      bottLoop e t * bottLoop (e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))) (-t) := by
  rw [suspensionBottLoop_map_eval', Matrix.one_add_map_inr_map_snd (map_fst_loopAt he t), loopAt]

/-- **The Bott loop of a projection is unitary.** -/
theorem _root_.IsStarProjection.suspensionBottLoop_mem_unitary {e : Matrix n n (Unitization ℂ A)}
    (he : IsStarProjection e) :
    e.suspensionBottLoop ∈ unitary (Matrix n n (Unitization ℂ (CStarSuspension A))) := by
  have hext {X Y : Matrix n n (Unitization ℂ (CStarSuspension A))}
      (h : ∀ t : Ioo (0 : ℝ) 1,
        X.map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t)) =
          Y.map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))) :
      X = Y :=
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    Matrix.ext fun i j ↦ ZeroAtInftyContinuousMap.unitization_ext fun t ↦ congr_fun₂ (h t) i j
  have hstar (X : Matrix n n (Unitization ℂ (CStarSuspension A))) (t : Ioo (0 : ℝ) 1) :
      (star X).map (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))
        = star (X.map
          (Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t))) := by
    simp only [star_eq_conjTranspose]
    exact conjTranspose_map _ fun a ↦ map_star _ a
  have hu (t : ℝ) :
      bottLoop e t * bottLoop (e.map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A))) (-t) ∈
        unitary (Matrix n n (Unitization ℂ A)) :=
    mul_mem (he.bottLoop_mem_unitary t) ((he.matrix_map _).bottLoop_mem_unitary (-t))
  rw [Unitary.mem_iff]
  constructor <;> refine hext fun t ↦ ?_ <;>
    rw [Matrix.map_mul, hstar, he.suspensionBottLoop_map_eval,
      Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [Unitary.star_mul_self_of_mem (hu t), Unitary.mul_star_self_of_mem (hu t)]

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
    simp only [loopAt, bottLoop_def, ← coe_reindexAlgEquiv ℂ, map_mul, map_add, map_sub, map_smul,
      map_one]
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
    simp only [loopAt, bottLoop_def, sub_eq_add_neg, ← fromBlocks_one, fromBlocks_smul,
      fromBlocks_neg, fromBlocks_add, fromBlocks_map, fromBlocks_multiply]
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
  have hs :
      (q.map (algebraMap ℂ (Unitization ℂ A))).map (Unitization.starMap (0 : A →⋆ₙₐ[ℂ] A)) =
        q.map (algebraMap ℂ (Unitization ℂ A)) := by
    ext i j : 1
    simp [Matrix.map_apply, Unitization.algebraMap_eq_inl]
  ext i j : 1
  rw [suspensionBottLoop_apply, loopEntry_eq_zero fun t ↦
    loopAt_snd_eq_zero (loopAt_eq_one_of_map_starMap_zero hq'.isIdempotentElem hs t) i j]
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

/-- A block sum of projections, relabelled by `Fin k ⊕ Fin l ≃ Fin (k + l)`, is a projection. -/
private theorem isStarProjection_reindex_fromBlocks {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {f : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    IsStarProjection (reindex finSumFinEquiv finSumFinEquiv (fromBlocks e 0 0 f)) :=
  ((he.fromBlocks_zero₁₂_zero₂₁ hf).isMurrayVonNeumannEquivalent_reindex _).isStarProjection_right

/-- The class of the Bott loop of a block sum is the product of the classes. -/
private theorem bottClass_reindex_fromBlocks {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) (Unitization ℂ A)} {f : Matrix (Fin l) (Fin l) (Unitization ℂ A)}
    (he : IsStarProjection e) (hf : IsStarProjection f) :
    bottClass _ (isStarProjection_reindex_fromBlocks he hf) = bottClass e he * bottClass f hf := by
  have hu : Unitary.toUnits
      ⟨(reindex finSumFinEquiv finSumFinEquiv (fromBlocks e 0 0 f)).suspensionBottLoop,
        (isStarProjection_reindex_fromBlocks he hf).suspensionBottLoop_mem_unitary⟩ =
      blockSumGL _ (Unitary.toUnits ⟨e.suspensionBottLoop, he.suspensionBottLoop_mem_unitary⟩,
        Unitary.toUnits ⟨f.suspensionBottLoop, hf.suspensionBottLoop_mem_unitary⟩) :=
    Units.ext (by
      simp [suspensionBottLoop_reindex, suspensionBottLoop_fromBlocks, coe_blockSumGL,
        -reindex_apply])
  rw [bottClass, bottClass, bottClass, hu, StableComponentGroup.mk_blockSumGL]

/-- Projections joined by a path of projections have Bott loops with the same class. -/
private theorem bottClass_eq_of_path {k : ℕ} {e f : Matrix (Fin k) (Fin k) (Unitization ℂ A)}
    (γ : Path e f) (hγ : ∀ t, IsStarProjection (γ t)) (he : IsStarProjection e)
    (hf : IsStarProjection f) : bottClass e he = bottClass f hf := by
  let u : unitInterval → GL (Fin k) (Unitization ℂ (CStarSuspension A)) := fun t ↦
    Unitary.toUnits ⟨(γ t).suspensionBottLoop, (hγ t).suspensionBottLoop_mem_unitary⟩
  have hu : Continuous u := Unitary.continuous_toUnits.comp
    ((continuous_suspensionBottLoop.comp γ.continuous).subtype_mk _)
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
  have hcl := bottClass_eq_of_path (γ.map (continuous_id'.matrix_reindex _ _))
    (fun t ↦ ((hγ t).isMurrayVonNeumannEquivalent_reindex _).isStarProjection_right)
    (isStarProjection_reindex_fromBlocks he (.zero _))
    (isStarProjection_reindex_fromBlocks (.zero _) hf)
  rwa [bottClass_reindex_fromBlocks he (.zero _), bottClass_reindex_fromBlocks (.zero _) hf,
    bottClass_zero, bottClass_zero, mul_one, one_mul] at hcl

variable (A) in
/-- The Bott map on the projection monoid `V(A⁺)`. -/
private noncomputable def bottProjectionMonoid :
    ProjectionMonoid (Unitization ℂ A) →+
      Additive (StableComponentGroup (Unitization ℂ (CStarSuspension A))) where
  toFun := ProjectionMonoid.lift (fun e he ↦ Additive.ofMul (bottClass e he))
    (fun he hf h ↦ congrArg Additive.ofMul (bottClass_eq_of_isMurrayVonNeumannEquivalent he hf h))
  map_zero' := by
    rw [← ProjectionMonoid.mk_zero (m := Fin 0), ProjectionMonoid.lift_mk, bottClass_zero,
      ofMul_one]
  map_add' x y := by
    induction x using ProjectionMonoid.ind with | mk k e he => ?_
    induction y using ProjectionMonoid.ind with | mk l f hf => ?_
    rw [← ProjectionMonoid.mk_fromBlocks he hf,
      ProjectionMonoid.lift_mk_of_equiv _ _ _ finSumFinEquiv, ProjectionMonoid.lift_mk,
      ProjectionMonoid.lift_mk, ← ofMul_mul]
    exact congrArg _ (bottClass_reindex_fromBlocks he hf)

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
      zero_apply]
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
