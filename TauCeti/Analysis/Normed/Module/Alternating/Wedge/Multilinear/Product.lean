/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize

/-!
# Products and permutations of wedges along multilinear maps

Let `f(φ₁ ∧ ⋯ ∧ φ_k)` be the wedge of vector-valued forms along a continuous multilinear map `f`
(`ContinuousMultilinearMap.multilinearWedge`). This file proves the two rules for computing with
these wedges.

* **Multiplicativity.** If `h(x, y) = μ(f(x), g(y))` for a continuous bilinear map `μ`, then
  `f(φ₁ ∧ ⋯ ∧ φ_k) ∧_μ g(φ_{k+1} ∧ ⋯ ∧ φ_{k+l}) = h(φ₁ ∧ ⋯ ∧ φ_{k+l})`
  (`ContinuousMultilinearMap.pairedWedge_multilinearWedge`).
* **Graded symmetry.** Permuting `k` forms of the same degree `m` by `σ`, and the arguments of `f`
  accordingly, multiplies the wedge by `(sign σ)ᵐ`
  (`ContinuousMultilinearMap.multilinearWedge_comp_perm`).

For forms of even degree the order of the forms therefore does not matter, and the wedge of `k`
copies of one form `φ` does not change when `f` is replaced by its symmetrization
(`ContinuousMultilinearMap.symmetrize_multilinearWedge_const`): it depends only on the polynomial
`x ↦ f(x, …, x)`. For `φ` the curvature of a connection, a form of degree two, and `f`, `g` the
polarizations of invariant polynomials `P` and `Q`, the two rules together say that the
characteristic form of the product `P Q`, whose polarization is the symmetrization of
`(x, y) ↦ f(x) g(y)`, is the wedge of those of `P` and `Q`. In odd degree the wedge of at least two
copies of one form along a symmetric map is zero
(`ContinuousMultilinearMap.multilinearWedge_const_eq_zero_of_odd`).

## Main results

* `ContinuousMultilinearMap.pairedWedge_multilinearWedge`: the paired wedge of two wedges along
  multilinear maps is a wedge along a multilinear map.
* `ContinuousMultilinearMap.multilinearWedge_comp_perm`,
  `ContinuousMultilinearMap.multilinearWedge_comp_perm_of_even`: permuting the forms.
* `ContinuousMultilinearMap.symmetrize_multilinearWedge`: in even degree, the wedge along the
  symmetrization of `f` is the average of the wedges along `f` of the permuted forms.
* `ContinuousMultilinearMap.symmetrize_multilinearWedge_const`: in even degree, `f(φ ∧ ⋯ ∧ φ)`
  depends only on the symmetrization of `f`.
* `ContinuousMultilinearMap.multilinearWedge_const_eq_zero_of_odd`: in odd degree, `f(φ ∧ ⋯ ∧ φ)`
  vanishes for `f` symmetric in at least two arguments.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms `f(F ∧ ⋯ ∧ F)` of a curvature form).
-/

public section

open Equiv Finset

namespace ContinuousMultilinearMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Multiplicativity -/

section Product

variable {k l : ℕ} {V : Fin (k + l) → Type*} {W₁ W₂ W₃ : Type*}
  [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [SeminormedAddCommGroup W₁] [NormedSpace ℝ W₁] [SeminormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [SeminormedAddCommGroup W₃] [NormedSpace ℝ W₃] {n : Fin (k + l) → ℕ}

/-- The blocks of the first `k` forms are the first blocks for all `k + l` forms. -/
private theorem cast_finSigmaFinEquiv_castAdd (i : Fin k) (j : Fin (n (Fin.castAdd l i))) :
    Fin.cast (Fin.sum_univ_add n) (finSigmaFinEquiv ⟨Fin.castAdd l i, j⟩) =
      Fin.castAdd (∑ i, n (Fin.natAdd k i))
        (finSigmaFinEquiv (n := fun i ↦ n (Fin.castAdd l i)) ⟨i, j⟩) := by
  ext
  simp only [Fin.val_cast, finSigmaFinEquiv_apply, Fin.val_castAdd]
  rfl

/-- The blocks of the last `l` forms are the last blocks for all `k + l` forms. -/
private theorem cast_finSigmaFinEquiv_natAdd (i : Fin l) (j : Fin (n (Fin.natAdd k i))) :
    Fin.cast (Fin.sum_univ_add n) (finSigmaFinEquiv ⟨Fin.natAdd k i, j⟩) =
      Fin.natAdd (∑ i, n (Fin.castAdd l i))
        (finSigmaFinEquiv (n := fun i ↦ n (Fin.natAdd k i)) ⟨i, j⟩) := by
  ext
  simp only [Fin.val_cast, finSigmaFinEquiv_apply, Fin.val_natAdd, ← add_assoc]
  exact congrArg (· + (j : ℕ)) (Fin.sum_univ_add _)

/-- A bilinear map on two signed sums is the signed sum over the pairs of indices. -/
private theorem map_sum_smul_sum_smul (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {ι κ : Type*} [Fintype ι]
    [Fintype κ] (s : ι → ℤˣ) (t : κ → ℤˣ) (x : ι → W₁) (y : κ → W₂) :
    μ (∑ i, s i • x i) (∑ j, t j • y j) = ∑ p : ι × κ, (s p.1 * t p.2) • μ (x p.1) (y p.2) := by
  rw [Fintype.sum_prod_type, _root_.map_sum μ, _root_.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Units.smul_def, map_zsmul, _root_.smul_apply, mul_smul, smul_comm (t j : ℤ)]

/-- **Multiplicativity of wedges along multilinear maps**: if `h(x, y) = μ(f(x), g(y))`, then the
wedge of `f(φ₁ ∧ ⋯ ∧ φ_k)` and `g(φ_{k+1} ∧ ⋯ ∧ φ_{k+l})` paired by `μ` is
`h(φ₁ ∧ ⋯ ∧ φ_{k+l})`, after identifying the degrees. -/
theorem pairedWedge_multilinearWedge (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃)
    (f : ContinuousMultilinearMap ℝ (fun i : Fin k ↦ V (Fin.castAdd l i)) W₁)
    (g : ContinuousMultilinearMap ℝ (fun j : Fin l ↦ V (Fin.natAdd k j)) W₂)
    (h : ContinuousMultilinearMap ℝ V W₃)
    (hh : ∀ x, h x = μ (f fun i ↦ x (Fin.castAdd l i)) (g fun j ↦ x (Fin.natAdd k j)))
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i)
    (v : Fin (∑ i, n (Fin.castAdd l i) + ∑ j, n (Fin.natAdd k j)) → E) :
    ContinuousAlternatingMap.pairedWedge μ μ.continuous₂
        (f.multilinearWedge fun i ↦ φ (Fin.castAdd l i))
        (g.multilinearWedge fun j ↦ φ (Fin.natAdd k j)) v =
      h.multilinearWedge φ (v ∘ Fin.cast (Fin.sum_univ_add n)) := by
  -- The terms of the sum defining the right hand side.
  let G (σ : Perm (Fin (∑ i, n (Fin.castAdd l i) + ∑ j, n (Fin.natAdd k j)))) : W₃ :=
    Perm.sign σ • h fun i ↦ φ i fun j ↦
      v (σ (Fin.cast (Fin.sum_univ_add n) (finSigmaFinEquiv ⟨i, j⟩)))
  -- Permutations of the first and of the last arguments, as permutations of all of them.
  let e (τ : Perm (Fin (∑ i, n (Fin.castAdd l i))) × Perm (Fin (∑ j, n (Fin.natAdd k j)))) :
      Perm (Fin (∑ i, n (Fin.castAdd l i) + ∑ j, n (Fin.natAdd k j))) :=
    finSumFinEquiv.permCongr (sumCongr τ.1 τ.2)
  have he τ : Perm.sign (e τ) = Perm.sign τ.1 * Perm.sign τ.2 := by
    rw [Perm.sign_permCongr, Perm.sign_sumCongr]
  have hel τ a : e τ (Fin.castAdd _ a) = Fin.castAdd _ (τ.1 a) := by simp [e, permCongr_apply]
  have her τ a : e τ (Fin.natAdd _ a) = Fin.natAdd _ (τ.2 a) := by simp [e, permCongr_apply]
  have hG σ : Perm.sign σ • μ (f.multilinearWedge (fun i ↦ φ (Fin.castAdd l i))
          fun i ↦ v (σ (Fin.castAdd _ i)))
        (g.multilinearWedge (fun j ↦ φ (Fin.natAdd k j)) fun j ↦ v (σ (Fin.natAdd _ j))) =
        (∏ i, ((n i).factorial : ℝ))⁻¹ • ∑ τ, G (σ * e τ) := by
    rw [multilinearWedge_apply, multilinearWedge_apply, map_smul, map_smul, _root_.smul_apply,
      map_sum_smul_sum_smul, smul_smul, ← mul_inv, mul_comm (∏ i, _), ← Fin.prod_univ_add
      (fun i ↦ ((n i).factorial : ℝ)), smul_comm, smul_sum]
    refine congrArg _ (sum_congr rfl fun τ _ ↦ ?_)
    simp only [G, map_mul, he, mul_smul, hh, Perm.mul_apply, cast_finSigmaFinEquiv_castAdd,
      cast_finSigmaFinEquiv_natAdd, hel, her]
  have hS τ : ∑ σ, G (σ * e τ) = ∑ σ, G σ := Equiv.sum_comp (Equiv.mulRight (e τ)) G
  rw [ContinuousAlternatingMap.pairedWedge_apply, sum_congr rfl fun σ _ ↦ hG σ, ← smul_sum,
    sum_comm, sum_congr rfl fun τ _ ↦ hS τ, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_comm, Nat.cast_mul, inv_smul_smul₀ (by positivity),
    multilinearWedge_apply]
  refine congrArg _ <| Eq.symm <|
    Fintype.sum_equiv (finCongr (Fin.sum_univ_add n)).permCongr _ _ fun σ ↦ ?_
  simp only [G, Perm.sign_permCongr, permCongr_apply, finCongr_apply, finCongr_symm,
    Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

end Product

/-! ### Graded symmetry -/

section Permutation

variable {k m : ℕ} {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

section Dependent

variable {V : Fin k → Type*} [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]

/-- **Graded symmetry of wedges along multilinear maps**: permuting forms `φ₁, …, φ_k` of the same
degree `m` by `σ`, together with the arguments of `f`, multiplies `f(φ₁ ∧ ⋯ ∧ φ_k)` by
`(sign σ)ᵐ`. -/
theorem multilinearWedge_comp_perm (σ : Perm (Fin k)) (f : ContinuousMultilinearMap ℝ V W)
    (f' : ContinuousMultilinearMap ℝ (fun i ↦ V (σ i)) W)
    (hf : ∀ x : ∀ i, V i, f' (fun i ↦ x (σ i)) = f x) (φ : ∀ i, E [⋀^Fin m]→L[ℝ] V i) :
    f'.multilinearWedge (fun i ↦ φ (σ i)) = Perm.sign σ ^ m • f.multilinearWedge φ := by
  -- The permutation of the arguments which permutes the blocks of length `m` by `σ`.
  let β : Perm (Fin (∑ _i : Fin k, m)) := finSigmaFinEquiv.permCongr
    ((sigmaEquivProd (Fin k) (Fin m)).symm.permCongr (prodCongrLeft fun _ ↦ σ))
  have hβ : Perm.sign β = Perm.sign σ ^ m := by
    simp only [β, Perm.sign_permCongr, Perm.sign_prodCongrLeft, prod_const, card_univ,
      Fintype.card_fin]
  have hβ' (i : Fin k) (j : Fin m) :
      β (finSigmaFinEquiv ⟨i, j⟩) = finSigmaFinEquiv ⟨σ i, j⟩ := by
    simp [β, permCongr_apply]
  ext v
  rw [_root_.smul_apply, multilinearWedge_apply, multilinearWedge_apply,
    smul_comm, smul_sum (r := Perm.sign σ ^ m), ← Equiv.sum_comp (Equiv.mulRight β)]
  refine congrArg _ (sum_congr rfl fun π _ ↦ ?_)
  simp only [Equiv.coe_mulRight, map_mul, hβ, mul_comm (Perm.sign π), mul_smul, Perm.mul_apply, hβ']
  rw [← hf fun i ↦ φ i fun j ↦ v (π (finSigmaFinEquiv ⟨i, j⟩))]

/-- In even degree, permuting the forms `φ₁, …, φ_k` together with the arguments of `f` does not
change `f(φ₁ ∧ ⋯ ∧ φ_k)`. -/
theorem multilinearWedge_comp_perm_of_even (hm : Even m) (σ : Perm (Fin k))
    (f : ContinuousMultilinearMap ℝ V W) (f' : ContinuousMultilinearMap ℝ (fun i ↦ V (σ i)) W)
    (hf : ∀ x : ∀ i, V i, f' (fun i ↦ x (σ i)) = f x) (φ : ∀ i, E [⋀^Fin m]→L[ℝ] V i) :
    f'.multilinearWedge (fun i ↦ φ (σ i)) = f.multilinearWedge φ := by
  rw [multilinearWedge_comp_perm σ f f' hf, Int.units_pow_eq_pow_mod_two, Nat.even_iff.1 hm,
    pow_zero, one_smul]

end Dependent

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Permuting the arguments of `f` by `σ` permutes the forms of degree `m`, with the sign
`(sign σ)ᵐ`. -/
theorem domDomCongr_multilinearWedge (σ : Perm (Fin k)) (f : V [×k]→L[ℝ] W)
    (φ : Fin k → E [⋀^Fin m]→L[ℝ] V) :
    (f.domDomCongr σ).multilinearWedge φ =
      Perm.sign σ ^ m • f.multilinearWedge fun i ↦ φ (σ i) := by
  rw [multilinearWedge_comp_perm σ (f.domDomCongr σ) f (fun _ ↦ rfl) φ, smul_smul,
    Int.units_mul_self, one_smul]

/-- In even degree, the wedge along the symmetrization of `f` is the average of the wedges along `f`
of the permuted forms. -/
theorem symmetrize_multilinearWedge (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : Fin k → E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedge φ =
      (k.factorial : ℝ)⁻¹ • ∑ σ : Perm (Fin k), f.multilinearWedge fun i ↦ φ (σ i) := by
  have hsum (F : Perm (Fin k) → V [×k]→L[ℝ] W) :
      (∑ σ, F σ).multilinearWedge φ = ∑ σ, (F σ).multilinearWedge φ :=
    _root_.map_sum (AddMonoidHom.mk' (fun f : V [×k]→L[ℝ] W ↦ f.multilinearWedge φ) fun f f' ↦
      add_multilinearWedge f f' φ) F univ
  rw [symmetrize_eq_smul_sum_domDomCongr, smul_multilinearWedge, hsum, Fintype.card_perm,
    Fintype.card_fin]
  refine congrArg _ (sum_congr rfl fun σ _ ↦ ?_)
  rw [domDomCongr_multilinearWedge, Int.units_pow_eq_pow_mod_two, Nat.even_iff.1 hm, pow_zero,
    one_smul]

/-- **In even degree `f(φ ∧ ⋯ ∧ φ)` depends only on the symmetrization of `f`**, that is, on the
polynomial `x ↦ f(x, …, x)`. -/
theorem symmetrize_multilinearWedge_const (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedge (fun _ ↦ φ) = f.multilinearWedge fun _ ↦ φ := by
  rw [symmetrize_multilinearWedge hm, sum_const (s := (univ : Finset (Perm (Fin k)))), card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

/-- In odd degree, `f(φ ∧ ⋯ ∧ φ)` vanishes if `f` does not change when two of its arguments are
exchanged. -/
theorem multilinearWedge_const_eq_zero_of_odd (hm : Odd m) {f : V [×k]→L[ℝ] W} {i j : Fin k}
    (hij : i ≠ j) (hf : f.domDomCongr (swap i j) = f) (φ : E [⋀^Fin m]→L[ℝ] V) :
    f.multilinearWedge (fun _ ↦ φ) = 0 := by
  have h := domDomCongr_multilinearWedge (swap i j) f fun _ ↦ φ
  rw [hf, Perm.sign_swap hij, hm.neg_one_pow, Units.neg_smul, one_smul] at h
  have h₂ : (2 : ℝ) • f.multilinearWedge (fun _ ↦ φ) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

end Permutation

end ContinuousMultilinearMap
