/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Data.Nat.Choose.Multinomial
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Evaluating a multilinear map on the wedge powers of a form

Let `f` be a continuous `k`-linear map `V × ⋯ × V → W` and `φ` a continuous alternating form of
degree `m` with values in `V`. This file studies `f(φ ∧ ⋯ ∧ φ)`, the wedge
`ContinuousMultilinearMap.multilinearWedge` along `f` of `k` copies of `φ`, as a form of degree
`m * k` (`ContinuousMultilinearMap.multilinearWedgePow`). For the curvature two-form `φ` of a
connection and an `Ad`-invariant symmetric `f` this is the form of degree `2 * k` on the total space
whose descent to the base is the Chern–Weil form of `f`
(`TauCeti.PrincipalBundle.IsConnectionForm.chernWeilForm`).

The main result is the recursion `f(φ^{k+1}) = f'(φ^k) ∧ φ`
(`ContinuousMultilinearMap.multilinearWedgePow_succ`), where `f'` is `f` curried in its last
argument, a `k`-linear map with values in `V →L[ℝ] W`, and the wedge is the paired wedge along the
evaluation `(V →L[ℝ] W) × V → W`. It reduces statements about `f(φ ∧ ⋯ ∧ φ)`, such as its
smoothness and its exterior derivative for a form on a manifold, to the wedge of two forms.

## Main definitions

* `ContinuousMultilinearMap.multilinearWedgePow f φ`: the form `f(φ ∧ ⋯ ∧ φ)`.

## Main results

* `ContinuousMultilinearMap.multilinearWedgePow_apply`: the signed permutation sum formula.
* `ContinuousMultilinearMap.multilinearWedgePow_zero_apply`: for `k = 0` it is the constant `f`.
* `ContinuousMultilinearMap.multilinearWedgePow_one_apply`: for `k = 1` it is `f(φ)`.
* `ContinuousMultilinearMap.multilinearWedgePow_two_apply`: the six-term formula for `f(φ ∧ φ)`.
* `ContinuousMultilinearMap.multilinearWedgePow_succ`: the recursion in `k`.
* `ContinuousAlternatingMap.wedgePow_eq_multilinearWedgePow`: the wedge powers
  `ContinuousAlternatingMap.wedgePow` of a real form are the case of the product map.
* `ContinuousMultilinearMap.multilinearWedgePow_apply_eq_zero`: `f(φ ∧ ⋯ ∧ φ)` vanishes when one of
  its arguments is a vector on which `φ` vanishes.
* `ContinuousMultilinearMap.multilinearWedgePow_compContinuousAlternatingMap`,
  `ContinuousMultilinearMap.multilinearWedgePow_compContinuousMultilinearMap`,
  `ContinuousMultilinearMap.compContinuousLinearMap_multilinearWedgePow`: naturality in the
  coefficients and in the vectors.
* `ContinuousMultilinearMap.norm_multilinearWedgePow_le`,
  `ContinuousMultilinearMap.norm_multilinearWedgePow_sub_le`,
  `ContinuousMultilinearMap.continuous_multilinearWedgePow`: the norm bound, the local
  Lipschitz bound and the continuity of `f(φ ∧ ⋯ ∧ φ)` in the form `φ`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms `f(F ∧ ⋯ ∧ F)` of a curvature form).
-/

public section

noncomputable section

open Equiv

namespace ContinuousMultilinearMap

variable {k m : ℕ} {E E' V V' W W' : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

private theorem sum_const_eq_mul (k m : ℕ) : ∑ _i : Fin k, m = m * k := by
  simp [mul_comm]

/-- The value `f(φ ∧ ⋯ ∧ φ)` of a continuous `k`-linear map `f` on the `k`-fold wedge power of a
form `φ` of degree `m`: the wedge `ContinuousMultilinearMap.multilinearWedge` along `f` of `k`
copies of `φ`, as a form of degree `m * k`. -/
def multilinearWedgePow (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    E [⋀^Fin (m * k)]→L[ℝ] W where
  toContinuousMultilinearMap :=
    (f.multilinearWedge fun _ ↦ φ).toContinuousMultilinearMap.domDomCongr
      (finCongr (sum_const_eq_mul k m))
  map_eq_zero_of_eq' v i j hv hij := (f.multilinearWedge fun _ ↦ φ).map_eq_zero_of_eq
    (v ∘ Fin.cast (sum_const_eq_mul k m)) (i := Fin.cast (sum_const_eq_mul k m).symm i)
    (j := Fin.cast (sum_const_eq_mul k m).symm j) hv
    ((Fin.cast_injective _).ne hij)

/-- `f(φ ∧ ⋯ ∧ φ)` is the wedge along `f` of `k` copies of `φ`, up to the identification of the
degrees. -/
theorem multilinearWedgePow_apply_eq_multilinearWedge (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) (h : ∑ _i : Fin k, m = m * k) (v : Fin (m * k) → E) :
    f.multilinearWedgePow φ v = f.multilinearWedge (fun _ ↦ φ) (v ∘ Fin.cast h) :=
  (rfl)

/-- The `j`-th index `m * i + j` in the `i`-th block of `m` consecutive indices below `m * k`. -/
private def block (i : Fin k) (j : Fin m) : Fin (m * k) :=
  finCongr (mul_comm k m) (finProdFinEquiv (i, j))

private theorem exists_block_eq (a : Fin (m * k)) : ∃ (i : Fin k) (j : Fin m), block i j = a :=
  let ⟨ij, h⟩ := (finProdFinEquiv.trans (finCongr (mul_comm k m))).surjective a
  ⟨ij.1, ij.2, h⟩

private theorem multilinearWedgePow_apply_block (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V)
    (v : Fin (m * k) → E) :
    f.multilinearWedgePow φ v = ((m.factorial : ℝ) ^ k)⁻¹ •
      ∑ σ : Perm (Fin (m * k)), Perm.sign σ • f fun i ↦ φ fun j ↦ v (σ (block i j)) := by
  rw [multilinearWedgePow_apply_eq_multilinearWedge f φ (sum_const_eq_mul k m),
    multilinearWedge_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Fintype.sum_equiv (finCongr (sum_const_eq_mul k m)).permCongr _ _ fun σ ↦ ?_
  have hb (i : Fin k) (j : Fin m) :
      Fin.cast (sum_const_eq_mul k m).symm (block i j) = finSigmaFinEquiv ⟨i, j⟩ := by
    ext
    simp [block, finSigmaFinEquiv_apply, mul_comm, add_comm]
  rw [Perm.sign_permCongr]
  simp [permCongr_apply, hb]

/-- `f(φ ∧ ⋯ ∧ φ)` is the signed sum, over the permutations of its `m * k` arguments, of `f`
applied to the values of `φ` on the consecutive blocks of `m` arguments, divided by `(m!)ᵏ`. The
`j`-th argument of the `i`-th block is `m * i + j`, given by `finProdFinEquiv`. -/
theorem multilinearWedgePow_apply (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V)
    (v : Fin (m * k) → E) :
    f.multilinearWedgePow φ v = ((m.factorial : ℝ) ^ k)⁻¹ •
      ∑ σ : Perm (Fin (m * k)), Perm.sign σ • f fun i ↦ φ fun j ↦
        v (σ (finCongr (mul_comm k m) (finProdFinEquiv (i, j)))) :=
  multilinearWedgePow_apply_block f φ v

/-- For `k = 0`, the form `f(φ ∧ ⋯ ∧ φ)` of degree zero is the constant `f`. -/
@[simp]
theorem multilinearWedgePow_zero_apply (f : V [×0]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V)
    (v : Fin 0 → E) :
    DFunLike.coe (F := E [⋀^Fin 0]→L[ℝ] W) (f.multilinearWedgePow φ) v = f 0 := by
  have : IsEmpty (Fin (m * 0)) := by rw [mul_zero]; infer_instance
  rw [multilinearWedgePow_apply_block, Fintype.sum_unique, pow_zero, inv_one, one_smul,
    Unique.eq_default (α := Perm (Fin (m * 0))) default]
  simp only [Perm.default_eq, Perm.sign_one, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

/-- For `k = 1`, the form `f(φ)` of degree `m * 1` is `f` applied to the value of `φ`. -/
@[simp]
theorem multilinearWedgePow_one_apply (f : V [×1]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V)
    (v : Fin (m * 1) → E) :
    f.multilinearWedgePow φ v = f fun _ ↦ φ (v ∘ Fin.cast (mul_one m).symm) := by
  -- `f` is linear in its only argument.
  have hlin (s : ℤˣ) (x : V) : (f fun _ ↦ s • x) = s • f fun _ ↦ x := by
    have h := f.map_update_smul (fun _ ↦ x) 0 ((s : ℤ) : ℝ) x
    simp only [Function.update_eq_const_of_subsingleton, Int.cast_smul_eq_zsmul] at h
    rw [Units.smul_def, Units.smul_def]
    exact h
  have hterm (σ : Perm (Fin (m * 1))) :
      Perm.sign σ • (f fun i ↦ φ fun j ↦ v (σ (block i j))) =
        f fun _ ↦ φ (v ∘ Fin.cast (mul_one m).symm) := by
    have hσ (i : Fin 1) : (fun j ↦ v (σ (block i j))) =
        (v ∘ Fin.cast (mul_one m).symm) ∘ (finCongr (mul_one m)).permCongr σ := by
      funext j
      simp only [Function.comp_apply, permCongr_apply, finCongr_apply, finCongr_symm,
        Fin.cast_cast, Fin.cast_eq_self]
      congr 2
      ext
      simp [block, Subsingleton.elim i 0]
    have hperm : φ ((v ∘ Fin.cast (mul_one m).symm) ∘ (finCongr (mul_one m)).permCongr σ) =
        Perm.sign σ • φ (v ∘ Fin.cast (mul_one m).symm) := by
      simpa only [Perm.sign_permCongr, ContinuousAlternatingMap.coe_toAlternatingMap] using
        φ.toAlternatingMap.map_perm (v ∘ Fin.cast (mul_one m).symm)
          ((finCongr (mul_one m)).permCongr σ)
    simp only [hσ, hperm, hlin, smul_smul, Int.units_mul_self, one_smul]
  rw [multilinearWedgePow_apply_block, Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  -- The sum has `(m * 1)! = m!` equal terms, which cancel the factor `(m!)⁻¹`.
  have hcard : (Finset.univ : Finset (Perm (Fin (m * 1)))).card = m.factorial := by
    simp [Fintype.card_perm]
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, pow_one,
    inv_mul_cancel₀ hm, one_smul]

/-- **The square of a two-form along a bilinear map**: `f(φ ∧ φ)` takes on `(a, b, c, d)` the
sum, over the six ways to choose two of the four vectors for the first factor, of the signed
values of `f`. -/
theorem multilinearWedgePow_two_apply (f : V [×2]→L[ℝ] W) (φ : E [⋀^Fin 2]→L[ℝ] V)
    (a b c d : E) :
    f.multilinearWedgePow φ ![a, b, c, d] =
      f ![φ ![a, b], φ ![c, d]] - f ![φ ![a, c], φ ![b, d]] + f ![φ ![a, d], φ ![b, c]] +
        f ![φ ![b, c], φ ![a, d]] - f ![φ ![b, d], φ ![a, c]] + f ![φ ![c, d], φ ![a, b]] := by
  let μ := TauCeti.continuousMultilinearCurryFin2 ℝ V W f
  have hμ (x : Fin 2 → V) : f x = μ (x 0) (x 1) := by
    simp [μ, show ![x 0, x 1] = x from FinVec.etaExpand_eq x]
  rw [multilinearWedgePow_apply_eq_multilinearWedge f φ (by simp),
    multilinearWedge_apply_eq_pairedWedge f μ hμ]
  exact (ContinuousAlternatingMap.pairedWedge_apply_two_two μ μ.continuous₂ φ φ a b c d).trans
    (by simp [μ])

/-- **Recursion for `f(φ ∧ ⋯ ∧ φ)`.** With `f` curried in its last argument, `f(φ^{k+1})` is the
paired wedge of `f.curryRight (φ^k)`, a form with values in `V →L[ℝ] W`, with `φ` along the
evaluation pairing. -/
theorem multilinearWedgePow_succ (f : V [×(k + 1)]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    f.multilinearWedgePow φ =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
        (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).continuous₂
        (multilinearWedgePow (k := k) (ContinuousMultilinearMap.curryRight f) φ) φ := by
  ext v
  -- The blocks of `m * k + m` are the blocks of `m * k` and one last block.
  have hb (i : Fin k) (j : Fin m) : block i.castSucc j = Fin.castAdd m (block i j) :=
    Fin.ext (by simp [block, finProdFinEquiv_apply_val])
  have hl (j : Fin m) : block (Fin.last k) j = Fin.natAdd (m * k) j :=
    Fin.ext (by simp [block, finProdFinEquiv_apply_val, add_comm])
  -- A permutation of the first `m * k` indices, as a permutation of all of them.
  let e (τ : Perm (Fin (m * k))) : Perm (Fin (m * k + m)) :=
    finSumFinEquiv.permCongr (sumCongr τ (Equiv.refl _))
  have he (τ : Perm (Fin (m * k))) : Perm.sign (e τ) = Perm.sign τ := by
    simp [e, Perm.sign_permCongr, Perm.sign_sumCongr]
  have hel (τ : Perm (Fin (m * k))) (a : Fin (m * k)) :
      e τ (Fin.castAdd m a) = Fin.castAdd m (τ a) := by simp [e, permCongr_apply]
  have her (τ : Perm (Fin (m * k))) (a : Fin m) :
      e τ (Fin.natAdd (m * k) a) = Fin.natAdd (m * k) a := by simp [e, permCongr_apply]
  let G (σ : Perm (Fin (m * k + m))) : W :=
    Perm.sign σ • f fun i : Fin (k + 1) ↦ φ fun j ↦ v (σ (block i j))
  have hG (σ : Perm (Fin (m * k + m))) :
      Perm.sign σ • (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
        (multilinearWedgePow (k := k) (ContinuousMultilinearMap.curryRight f) φ
          fun i ↦ v (σ (Fin.castAdd m i)))
          (φ fun j ↦ v (σ (Fin.natAdd (m * k) j))) =
        ((m.factorial : ℝ) ^ k)⁻¹ • ∑ τ, G (σ * e τ) := by
    rw [ContinuousLinearMap.id_apply, multilinearWedgePow_apply_block, _root_.smul_apply,
      _root_.sum_apply, smul_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ ?_)
    simp only [G, map_mul, he, mul_smul, Perm.mul_apply]
    rw [_root_.smul_apply, curryRight_apply]
    congr 2
    refine congrArg f (funext fun i ↦ ?_)
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, hl, her]
    | cast i => simp only [Fin.snoc_castSucc, hb, hel]
  have hS (τ : Perm (Fin (m * k))) : ∑ σ, G (σ * e τ) = ∑ σ, G σ :=
    Equiv.sum_comp (Equiv.mulRight (e τ)) G
  -- Summing over `τ` first, each of the `(m * k)!` inner sums is the sum of all the terms `G σ`.
  have hsum : ∑ σ, ∑ τ, G (σ * e τ) = ((m * k).factorial : ℝ) • ∑ σ, G σ := calc
    ∑ σ, ∑ τ, G (σ * e τ) = ∑ _τ : Perm (Fin (m * k)), ∑ σ, G σ :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ ↦ hS τ)
    _ = ((m * k).factorial : ℝ) • ∑ σ, G σ := by
      simp [Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [ContinuousAlternatingMap.pairedWedge_apply, Finset.sum_congr rfl fun σ _ ↦ hG σ,
    ← Finset.smul_sum, hsum, multilinearWedgePow_apply_block, smul_smul, smul_smul]
  congr 1
  have h₁ : ((m * k).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

/-- **`f(φ ∧ ⋯ ∧ φ)` vanishes where `φ` does.** If `φ` vanishes as soon as one of its arguments is
`v a`, then so does `f(φ ∧ ⋯ ∧ φ)` at `v`. -/
theorem multilinearWedgePow_apply_eq_zero (f : V [×k]→L[ℝ] W) {φ : E [⋀^Fin m]→L[ℝ] V}
    {v : Fin (m * k) → E} (a : Fin (m * k))
    (h : ∀ (w : Fin m → E) (j : Fin m), w j = v a → φ w = 0) : f.multilinearWedgePow φ v = 0 := by
  rw [multilinearWedgePow_apply_block, Finset.sum_eq_zero fun σ _ ↦ ?_, smul_zero]
  obtain ⟨i, j, hij⟩ := exists_block_eq (σ.symm a)
  rw [f.map_coord_zero i (h _ j (by rw [hij, apply_symm_apply])), smul_zero]

/-- A continuous linear map `L` applied to the values of `φ` moves onto the arguments of `f`:
`f(L φ ∧ ⋯ ∧ L φ) = (f ∘ (L, …, L))(φ ∧ ⋯ ∧ φ)`. -/
theorem multilinearWedgePow_compContinuousAlternatingMap (f : V [×k]→L[ℝ] W) (L : V' →L[ℝ] V)
    (φ : E [⋀^Fin m]→L[ℝ] V') :
    f.multilinearWedgePow (L.compContinuousAlternatingMap φ) =
      (f.compContinuousLinearMap fun _ ↦ L).multilinearWedgePow φ :=
  ContinuousAlternatingMap.ext fun v ↦
    congrArg (· (v ∘ Fin.cast (sum_const_eq_mul k m)))
      (f.multilinearWedge_compContinuousAlternatingMap (fun _ ↦ L) fun _ ↦ φ)

/-- Postcomposing `f` with a continuous linear map `g` postcomposes the form:
`(g ∘ f)(φ ∧ ⋯ ∧ φ) = g ∘ f(φ ∧ ⋯ ∧ φ)`. -/
@[simp]
theorem multilinearWedgePow_compContinuousMultilinearMap (g : W →L[ℝ] W') (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) :
    (g.compContinuousMultilinearMap f).multilinearWedgePow φ =
      g.compContinuousAlternatingMap (f.multilinearWedgePow φ) :=
  ContinuousAlternatingMap.ext fun v ↦
    congrArg (· (v ∘ Fin.cast (sum_const_eq_mul k m)))
      (multilinearWedge_compContinuousMultilinearMap g f fun _ ↦ φ)

/-- `f(φ ∧ ⋯ ∧ φ)` commutes with pullback along a continuous linear map `ℓ`:
`ℓ^*(f(φ ∧ ⋯ ∧ φ)) = f(ℓ^*φ ∧ ⋯ ∧ ℓ^*φ)`. -/
@[simp]
theorem compContinuousLinearMap_multilinearWedgePow (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) (ℓ : E' →L[ℝ] E) :
    (f.multilinearWedgePow φ).compContinuousLinearMap ℓ =
      f.multilinearWedgePow (φ.compContinuousLinearMap ℓ) :=
  ContinuousAlternatingMap.ext fun v ↦
    congrArg (· (v ∘ Fin.cast (sum_const_eq_mul k m)))
      (f.compContinuousLinearMap_multilinearWedge (fun _ ↦ φ) ℓ)

/-- `f(φ ∧ ⋯ ∧ φ)` is additive in the multilinear map `f`. -/
@[simp]
theorem add_multilinearWedgePow (f f' : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    (f + f').multilinearWedgePow φ = f.multilinearWedgePow φ + f'.multilinearWedgePow φ :=
  ContinuousAlternatingMap.ext fun v ↦
    congrArg (· (v ∘ Fin.cast (sum_const_eq_mul k m))) (add_multilinearWedge f f' fun _ ↦ φ)

/-- `f(φ ∧ ⋯ ∧ φ)` is homogeneous in the multilinear map `f`. -/
@[simp]
theorem smul_multilinearWedgePow (c : ℝ) (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    (c • f).multilinearWedgePow φ = c • f.multilinearWedgePow φ :=
  ContinuousAlternatingMap.ext fun v ↦
    congrArg (· (v ∘ Fin.cast (sum_const_eq_mul k m))) (smul_multilinearWedge c f fun _ ↦ φ)

/-- `f(φ ∧ ⋯ ∧ φ)` vanishes for `f = 0`, also in degree `k = 0`. -/
@[simp]
theorem zero_multilinearWedgePow (φ : E [⋀^Fin m]→L[ℝ] V) :
    (0 : V [×k]→L[ℝ] W).multilinearWedgePow φ = 0 := by
  simpa using smul_multilinearWedgePow 0 (0 : V [×k]→L[ℝ] W) φ

/-- `f(φ ∧ ⋯ ∧ φ)` changes sign with the multilinear map `f`. -/
@[simp]
theorem neg_multilinearWedgePow (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    (-f).multilinearWedgePow φ = -f.multilinearWedgePow φ := by
  simpa using smul_multilinearWedgePow (-1) f φ

/-- `f(φ ∧ ⋯ ∧ φ)` is subtractive in the multilinear map `f`. -/
@[simp]
theorem sub_multilinearWedgePow (f f' : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    (f - f').multilinearWedgePow φ = f.multilinearWedgePow φ - f'.multilinearWedgePow φ := by
  rw [sub_eq_add_neg, add_multilinearWedgePow, neg_multilinearWedgePow, sub_eq_add_neg]

/-! ### Size and dependence on the form -/

/-- **Norm bound**: `‖f(φ ∧ ⋯ ∧ φ)‖ ≤ (m k)! / (m!)ᵏ ‖f‖ ‖φ‖ᵏ` for a form `φ` of degree `m`. -/
theorem norm_multilinearWedgePow_le (f : V [×k]→L[ℝ] W) (φ : E [⋀^Fin m]→L[ℝ] V) :
    ‖f.multilinearWedgePow φ‖ ≤
      (m * k).factorial / (m.factorial : ℝ) ^ k * ‖f‖ * ‖φ‖ ^ k := by
  rw [ContinuousAlternatingMap.norm_eq_of_forall_apply_eq_comp (finCongr (sum_const_eq_mul k m))
    (g := f.multilinearWedge fun _ ↦ φ) fun v ↦ by
      simp only [multilinearWedgePow_apply_eq_multilinearWedge _ _ (sum_const_eq_mul k m),
        Function.comp_def, finCongr_apply]]
  simpa [Nat.cast_multinomial_const, mul_comm k m] using f.norm_multilinearWedge_apply_le fun _ ↦ φ

/-- **Local Lipschitz bound**: `‖f(φ ∧ ⋯ ∧ φ) - f(ψ ∧ ⋯ ∧ ψ)‖` is at most
`(m k)! / (m!)ᵏ ‖f‖ k max(‖φ‖, ‖ψ‖)ᵏ⁻¹ ‖φ - ψ‖` for forms `φ` and `ψ` of degree `m`. -/
theorem norm_multilinearWedgePow_sub_le (f : V [×k]→L[ℝ] W) (φ ψ : E [⋀^Fin m]→L[ℝ] V) :
    ‖f.multilinearWedgePow φ - f.multilinearWedgePow ψ‖ ≤
      (m * k).factorial / (m.factorial : ℝ) ^ k * ‖f‖ *
        (k * max ‖φ‖ ‖ψ‖ ^ (k - 1) * ‖φ - ψ‖) := by
  have h : ‖(f.multilinearWedge fun _ ↦ φ) - f.multilinearWedge fun _ ↦ ψ‖ ≤
      (m * k).factorial / (m.factorial : ℝ) ^ k * ‖f‖ *
        (k * max ‖φ‖ ‖ψ‖ ^ (k - 1) * ‖φ - ψ‖) := by
    have hle := f.norm_multilinearWedge_le (E := E) (n := fun _ ↦ m)
    rw [Nat.cast_multinomial_const, Fintype.card_fin, mul_comm k m] at hle
    refine ((multilinearWedge (E := E) (n := fun _ ↦ m) f).norm_image_sub_le
      (fun _ ↦ φ) fun _ ↦ ψ).trans ?_
    rw [Fintype.card_fin, mul_assoc, mul_assoc]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [Pi.sub_def, pi_norm_const, pi_norm_const, pi_norm_const, ← mul_assoc (k : ℝ)]
    gcongr
  refine (ContinuousAlternatingMap.norm_eq_of_forall_apply_eq_comp
    (finCongr (sum_const_eq_mul k m)) fun v ↦ ?_).trans_le h
  simp only [_root_.sub_apply, multilinearWedgePow_apply_eq_multilinearWedge _ _
    (sum_const_eq_mul k m), Function.comp_def, finCongr_apply]

/-- `f(φ ∧ ⋯ ∧ φ)` is continuous in the form `φ`. -/
@[fun_prop]
theorem continuous_multilinearWedgePow (f : V [×k]→L[ℝ] W) :
    Continuous fun φ : E [⋀^Fin m]→L[ℝ] V ↦ f.multilinearWedgePow φ := by
  refine continuous_iff_continuousAt.2 fun φ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ψ ↦ f.norm_multilinearWedgePow_sub_le ψ φ) ?_
  have : Continuous fun ψ : E [⋀^Fin m]→L[ℝ] V ↦
      (m * k).factorial / (m.factorial : ℝ) ^ k * ‖f‖ *
        (k * max ‖ψ‖ ‖φ‖ ^ (k - 1) * ‖ψ - φ‖) := by fun_prop
  simpa using this.tendsto φ

/-- `f(c φ ∧ ⋯ ∧ c φ) = cᵏ f(φ ∧ ⋯ ∧ φ)`. -/
@[simp]
theorem multilinearWedgePow_smul (f : V [×k]→L[ℝ] W) (c : ℝ) (φ : E [⋀^Fin m]→L[ℝ] V) :
    f.multilinearWedgePow (c • φ) = c ^ k • f.multilinearWedgePow φ := by
  ext v
  rw [_root_.smul_apply, multilinearWedgePow_apply_eq_multilinearWedge _ _ (sum_const_eq_mul k m),
    multilinearWedgePow_apply_eq_multilinearWedge _ _ (sum_const_eq_mul k m),
    (multilinearWedge f).map_smul_univ (fun _ ↦ c) fun _ ↦ φ]
  simp

/-- `f(0 ∧ ⋯ ∧ 0) = 0` for `k ≠ 0`. -/
@[simp]
theorem multilinearWedgePow_zero_right (f : V [×k]→L[ℝ] W) (hk : k ≠ 0) :
    f.multilinearWedgePow (0 : E [⋀^Fin m]→L[ℝ] V) = 0 := by
  have h := f.multilinearWedgePow_smul 0 (0 : E [⋀^Fin m]→L[ℝ] V)
  rwa [smul_zero, zero_pow hk, zero_smul] at h

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The wedge power `φ ∧ ⋯ ∧ φ` of a real form is the case of the product map
`(a₁, …, a_k) ↦ a₁ ⋯ a_k` of `ContinuousMultilinearMap.multilinearWedgePow`. -/
theorem wedgePow_eq_multilinearWedgePow (φ : E [⋀^Fin m]→L[ℝ] ℝ) (k : ℕ) :
    wedgePow φ k = (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).multilinearWedgePow φ := by
  induction k with
  | zero =>
    ext v
    rw [ContinuousMultilinearMap.multilinearWedgePow_zero_apply]
    exact (wedgePow_zero_apply φ v).trans (by simp)
  | succ k ih =>
    have h : (ContinuousMultilinearMap.mkPiAlgebraFin ℝ (k + 1) ℝ).curryRight =
        (ContinuousLinearMap.mul ℝ ℝ).compContinuousMultilinearMap
          (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ) := by
      refine ContinuousMultilinearMap.ext fun v ↦ ContinuousLinearMap.ext fun x ↦ ?_
      simp [ContinuousMultilinearMap.curryRight_apply, List.ofFn_succ', List.concat_eq_append,
        -List.ofFn_succ]
    rw [wedgePow_succ, ContinuousMultilinearMap.multilinearWedgePow_succ, h,
      ContinuousMultilinearMap.multilinearWedgePow_compContinuousMultilinearMap, ← ih]
    ext v
    simp only [pairedWedge_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]

end ContinuousAlternatingMap
