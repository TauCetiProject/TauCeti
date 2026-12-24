/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Multilinear.Pow
public import TauCeti.Analysis.Normed.Module.Multilinear.Pairing
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Int.Order.Units
import TauCeti.GroupTheory.Perm.SumCongr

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

For forms of even degree, permuting the forms together with the arguments of `f` therefore does
not change the wedge (`ContinuousMultilinearMap.multilinearWedge_comp_perm_of_even`), and the wedge
of `k` copies of one form `φ` does not change when `f` is replaced by its symmetrization
(`ContinuousMultilinearMap.symmetrize_multilinearWedge_const_of_even`). For `φ` the curvature of a
connection, a form of degree two, and `f`, `g` the polarizations of invariant polynomials `P` and
`Q`, the two rules together say that the characteristic form of the product `P Q`, whose
polarization is the symmetrization of `(x, y) ↦ f(x) g(y)`, is the wedge of those of `P` and `Q`. In
odd degree the wedge along a map symmetric in two of its arguments is zero when the forms in these
two places agree (`ContinuousMultilinearMap.multilinearWedge_eq_zero_of_odd`).

## Main results

* `ContinuousMultilinearMap.pairedWedge_multilinearWedge`: the paired wedge of two wedges along
  multilinear maps is a wedge along a multilinear map.
* `ContinuousMultilinearMap.multilinearWedge_comp_perm`,
  `ContinuousMultilinearMap.multilinearWedge_comp_perm_of_even`: permuting the forms.
* `ContinuousMultilinearMap.symmetrize_multilinearWedge`: the wedge along the symmetrization of `f`
  is the average of the wedges along `f` of the permuted forms, with the signs `(sign σ)ᵐ`; in even
  degree the signs disappear (`ContinuousMultilinearMap.symmetrize_multilinearWedge_of_even`).
* `ContinuousMultilinearMap.symmetrize_multilinearWedge_const_of_even`: in even degree,
  `f(φ ∧ ⋯ ∧ φ)` depends only on the symmetrization of `f`.
* `ContinuousMultilinearMap.pairedWedge_multilinearWedgePow_apply`,
  `ContinuousMultilinearMap.symmetrize_multilinearWedgePow_of_even`: the two rules for the powers
  `f(φ ∧ ⋯ ∧ φ)`, as forms of degree `m * k`.
* `ContinuousMultilinearMap.multilinearWedge_eq_zero_of_odd`: in odd degree, `f(φ₁ ∧ ⋯ ∧ φ_k)`
  vanishes if `f` is symmetric in two arguments at which the forms agree.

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
  -- Each term on the left is a sum of terms on the right, over the block permutations.
  have hG σ : Perm.sign σ • μ (f.multilinearWedge (fun i ↦ φ (Fin.castAdd l i))
          fun i ↦ v (σ (Fin.castAdd _ i)))
        (g.multilinearWedge (fun j ↦ φ (Fin.natAdd k j)) fun j ↦ v (σ (Fin.natAdd _ j))) =
        (∏ i, ((n i).factorial : ℝ))⁻¹ • ∑ τ : Perm _ × Perm _,
          G (σ * Perm.finSumPerm τ.1 τ.2) := by
    simp only [G, multilinearWedge_apply, Fintype.sum_prod_type, Fin.prod_univ_add, mul_inv,
      _root_.map_sum, _root_.map_smul, _root_.smul_apply, _root_.sum_apply, Units.smul_def,
      map_zsmul, smul_sum, hh, map_mul, Units.val_mul, Perm.sign_finSumPerm, Perm.mul_apply,
      finSigmaFinEquiv_castAdd, finSigmaFinEquiv_natAdd, Fin.cast_cast, Fin.cast_eq_self,
      Perm.finSumPerm_apply_castAdd, Perm.finSumPerm_apply_natAdd]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun τ' _ ↦ ?_
    module
  -- The two sides index their arguments by the same block positions, up to a cast.
  have hcast : ∑ σ, G σ = ∑ σ : Perm (Fin (∑ i, n i)), Perm.sign σ • h fun i ↦ φ i fun j ↦
      (v ∘ Fin.cast (Fin.sum_univ_add n)) (σ (finSigmaFinEquiv ⟨i, j⟩)) :=
    Eq.symm <| Fintype.sum_equiv (finCongr (Fin.sum_univ_add n)).permCongr _ _ fun σ ↦ by
      simp [G, permCongr_apply]
  rw [ContinuousAlternatingMap.pairedWedge_apply, multilinearWedge_apply, ← hcast,
    sum_congr rfl fun σ _ ↦ hG σ, ← smul_sum, Perm.sum_sum_mul_finSumPerm,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, smul_comm (∏ i, ((n i).factorial : ℝ))⁻¹,
    inv_smul_smul₀ (by positivity)]

end Product

/-- The paired wedge does not change when both forms are read in equal degrees: if `φ'` and `ψ'`
are `φ` and `ψ` up to the identifications of the degrees `a = a'` and `b = b'`, then their paired
wedge is that of `φ` and `ψ` up to the identification of `a + b` with `a' + b'`. -/
theorem _root_.ContinuousAlternatingMap.pairedWedge_apply_of_eq_cast {W₁ W₂ W₃ : Type*}
    [SeminormedAddCommGroup W₁] [NormedSpace ℝ W₁] [SeminormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [SeminormedAddCommGroup W₃] [NormedSpace ℝ W₃] {a a' b b' : ℕ} (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃)
    (hμ : Continuous (Function.uncurry fun x y ↦ μ x y)) (ha : a = a') (hb : b = b')
    {φ : E [⋀^Fin a]→L[ℝ] W₁} {φ' : E [⋀^Fin a']→L[ℝ] W₁} {ψ : E [⋀^Fin b]→L[ℝ] W₂}
    {ψ' : E [⋀^Fin b']→L[ℝ] W₂} (hφ : ∀ w, φ' w = φ (w ∘ Fin.cast ha))
    (hψ : ∀ w, ψ' w = ψ (w ∘ Fin.cast hb)) (v : Fin (a' + b') → E) :
    ContinuousAlternatingMap.pairedWedge μ hμ φ' ψ' v =
      ContinuousAlternatingMap.pairedWedge μ hμ φ ψ
        (v ∘ Fin.cast (congrArg₂ (· + ·) ha hb)) := by
  subst ha hb
  obtain rfl : φ' = φ := ContinuousAlternatingMap.ext hφ
  obtain rfl : ψ' = ψ := ContinuousAlternatingMap.ext hψ
  rfl

/-- **Multiplicativity of the powers `f(φ ∧ ⋯ ∧ φ)`**: the wedge of `f(φ ∧ ⋯ ∧ φ)` and
`g(φ ∧ ⋯ ∧ φ)` paired by `μ` is `h(φ ∧ ⋯ ∧ φ)` for `h(x, y) = μ(f(x), g(y))`, after identifying
the degrees `m * k + m * l` and `m * (k + l)`. -/
theorem pairedWedge_multilinearWedgePow_apply {k l m : ℕ} {V W₁ W₂ W₃ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]
    (μ : W₁ →L[ℝ] W₂ →L[ℝ] W₃) (f : V [×k]→L[ℝ] W₁) (g : V [×l]→L[ℝ] W₂)
    (φ : E [⋀^Fin m]→L[ℝ] V) (v : Fin (m * k + m * l) → E) :
    ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (f.multilinearWedgePow φ)
        (g.multilinearWedgePow φ) v =
      (f.pairFinAdd μ g).multilinearWedgePow φ (v ∘ Fin.cast (Nat.mul_add m k l)) := by
  have hdeg (j : ℕ) : ∑ _i : Fin j, m = m * j := by simp [mul_comm]
  rw [ContinuousAlternatingMap.pairedWedge_apply_of_eq_cast μ μ.continuous₂ (hdeg k) (hdeg l)
      (multilinearWedgePow_apply_eq_multilinearWedge f φ (hdeg k))
      (multilinearWedgePow_apply_eq_multilinearWedge g φ (hdeg l)),
    multilinearWedgePow_apply_eq_multilinearWedge _ φ (hdeg (k + l))]
  -- The two sides index the vectors through composites of casts of `Fin`, which agree on values.
  exact pairedWedge_multilinearWedge (V := fun _ ↦ V) (n := fun _ ↦ m) μ f g (f.pairFinAdd μ g)
    (pairFinAdd_apply μ f g) (fun _ ↦ φ) _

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
    smul_comm (Perm.sign σ ^ m), smul_sum (r := Perm.sign σ ^ m),
    ← Equiv.sum_comp (Equiv.mulRight β)]
  refine congrArg _ (sum_congr rfl fun π _ ↦ ?_)
  simp only [Equiv.coe_mulRight, map_mul, hβ, mul_comm (Perm.sign π), mul_smul, Perm.mul_apply, hβ']
  rw [← hf fun i ↦ φ i fun j ↦ v (π (finSigmaFinEquiv ⟨i, j⟩))]

/-- In even degree, permuting the forms `φ₁, …, φ_k` together with the arguments of `f` does not
change `f(φ₁ ∧ ⋯ ∧ φ_k)`. -/
theorem multilinearWedge_comp_perm_of_even (hm : Even m) (σ : Perm (Fin k))
    (f : ContinuousMultilinearMap ℝ V W) (f' : ContinuousMultilinearMap ℝ (fun i ↦ V (σ i)) W)
    (hf : ∀ x : ∀ i, V i, f' (fun i ↦ x (σ i)) = f x) (φ : ∀ i, E [⋀^Fin m]→L[ℝ] V i) :
    f'.multilinearWedge (fun i ↦ φ (σ i)) = f.multilinearWedge φ := by
  rw [multilinearWedge_comp_perm σ f f' hf, Int.units_pow_of_even _ hm, one_smul]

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

/-- **The wedge along a symmetrization**: for forms `φ₁, …, φ_k` of the same degree `m`, the wedge
along the symmetrization of `f` is the average, over all permutations `σ`, of `(sign σ)ᵐ` times the
wedge along `f` of the forms permuted by `σ`. -/
theorem symmetrize_multilinearWedge (f : V [×k]→L[ℝ] W) (φ : Fin k → E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedge φ =
      (k.factorial : ℝ)⁻¹ •
        ∑ σ : Perm (Fin k), Perm.sign σ ^ m • f.multilinearWedge fun i ↦ φ (σ i) := by
  rw [symmetrize_eq_smul_sum_domDomCongr, smul_multilinearWedge, sum_multilinearWedge,
    Fintype.card_perm, Fintype.card_fin]
  exact congrArg _ (sum_congr rfl fun σ _ ↦ domDomCongr_multilinearWedge σ f φ)

/-- In even degree, the wedge along the symmetrization of `f` is the average of the wedges along `f`
of the permuted forms. -/
theorem symmetrize_multilinearWedge_of_even (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : Fin k → E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedge φ =
      (k.factorial : ℝ)⁻¹ • ∑ σ : Perm (Fin k), f.multilinearWedge fun i ↦ φ (σ i) := by
  simp only [symmetrize_multilinearWedge, Int.units_pow_of_even _ hm, one_smul]

/-- **In even degree `f(φ ∧ ⋯ ∧ φ)` depends only on the symmetrization of `f`**: replacing
`f` by its symmetrization does not change it. -/
theorem symmetrize_multilinearWedge_const_of_even (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedge (fun _ ↦ φ) = f.multilinearWedge fun _ ↦ φ := by
  rw [symmetrize_multilinearWedge_of_even hm, sum_const (s := (univ : Finset (Perm (Fin k)))),
    card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]

/-- **In even degree the power `f(φ ∧ ⋯ ∧ φ)`, of degree `m * k`, depends only on the
symmetrization of `f`**. -/
theorem symmetrize_multilinearWedgePow_of_even {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (hm : Even m) (f : V [×k]→L[ℝ] W)
    (φ : E [⋀^Fin m]→L[ℝ] V) :
    (symmetrize ℝ (Fin k) V W f).multilinearWedgePow φ = f.multilinearWedgePow φ := by
  have hdeg : ∑ _i : Fin k, m = m * k := by simp [mul_comm]
  ext v
  rw [multilinearWedgePow_apply_eq_multilinearWedge _ φ hdeg,
    multilinearWedgePow_apply_eq_multilinearWedge _ φ hdeg,
    symmetrize_multilinearWedge_const_of_even hm]

/-- In odd degree, `f(φ₁ ∧ ⋯ ∧ φ_k)` vanishes if `f` does not change when two of its arguments are
exchanged and the forms in these two places are equal. In particular `f(φ ∧ ⋯ ∧ φ) = 0` for `f`
symmetric in two of its arguments. -/
theorem multilinearWedge_eq_zero_of_odd (hm : Odd m) {f : V [×k]→L[ℝ] W} {i j : Fin k}
    (hij : i ≠ j) (hf : f.domDomCongr (swap i j) = f) {φ : Fin k → E [⋀^Fin m]→L[ℝ] V}
    (hφ : φ i = φ j) : f.multilinearWedge φ = 0 := by
  have hφ' : (fun l ↦ φ (swap i j l)) = φ := by
    ext1 l
    rw [swap_apply_def]
    split_ifs with hi hj
    · rw [hi, hφ]
    · rw [hj, hφ]
    · rfl
  have h := domDomCongr_multilinearWedge (swap i j) f φ
  rw [hf, hφ', Perm.sign_swap hij, hm.neg_one_pow, Units.neg_smul, one_smul] at h
  have h₂ : (2 : ℝ) • f.multilinearWedge φ = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

end Permutation

end ContinuousMultilinearMap
