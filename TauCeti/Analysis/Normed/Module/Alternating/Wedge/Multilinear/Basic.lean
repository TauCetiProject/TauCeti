/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Analysis.Normed.Module.Alternating.Alternatization
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Wedges of several forms paired by a multilinear map

Let `f` be a continuous multilinear map `V₁ × ⋯ × V_k → W`, and let `φᵢ` be a continuous
alternating form of degree `nᵢ` with values in `Vᵢ`. Their wedge along `f` is the form
`f(φ₁ ∧ ⋯ ∧ φ_k)` of degree `n₁ + ⋯ + n_k` with values in `W`, given by

`f(φ₁ ∧ ⋯ ∧ φ_k)(v) = (n₁! ⋯ n_k!)⁻¹ ∑_σ sign σ • f(φ₁(v_σ|block₁), …, φ_k(v_σ|block_k))`,

the sum running over all permutations `σ` of the `n₁ + ⋯ + n_k` arguments, where block `i`
consists of the `nᵢ` consecutive arguments after the first `n₁ + ⋯ + nᵢ₋₁`. This extends the
determinant normalization of `ContinuousAlternatingMap.pairedWedge`, the wedge of two forms paired
by a bilinear map, to `k` forms: for `k = 2` and `f(x₀, x₁) = μ x₀ x₁` it is that paired wedge
(`ContinuousMultilinearMap.multilinearWedge_apply_eq_pairedWedge`).

For `f` an `Ad`-invariant symmetric multilinear form on a Lie algebra `𝔤` and `𝔤`-valued
curvature two-forms `Fᵢ`, this is the characteristic form `f(F₁ ∧ ⋯ ∧ F_k)` of Chern–Weil theory;
the forms of mixed degree, such as `f(A ∧ F ∧ ⋯ ∧ F)` with a one-form `A`, appear in its
transgression (Chern–Simons) forms. The construction here is pointwise linear algebra.

The wedge is bundled as a continuous multilinear map in the family of forms
(`ContinuousMultilinearMap.multilinearWedge`), of operator norm at most the multinomial
coefficient `(n₁ + ⋯ + n_k)! / (n₁! ⋯ n_k!)` times `‖f‖`. It is natural in each variable: it
commutes with pullback of the forms along a continuous linear map, with postcomposition of `f` by
a continuous linear map, and moving continuous linear maps `Lᵢ` applied to the values of the forms
onto the arguments of `f`. So if `f` is invariant under linear maps `Lᵢ` of its arguments, as an
`Ad`-invariant form is under the adjoint action, the wedge along `f` does not change when each `φᵢ`
is replaced by `Lᵢ ∘ φᵢ`.

## Main definitions

* `ContinuousMultilinearMap.multilinearWedge f`: the wedge `f(φ₁ ∧ ⋯ ∧ φ_k)` along `f` of forms
  of degrees `n : Fin k → ℕ`, as a continuous multilinear map in `(φ₁, …, φ_k)`.

## Main results

* `ContinuousMultilinearMap.multilinearWedge_apply`: the signed permutation sum formula.
* `ContinuousMultilinearMap.multilinearWedge_apply_eq_pairedWedge`: for two forms, the wedge
  along `f` is the paired wedge along the bilinear map `μ` with `f(x₀, x₁) = μ x₀ x₁`.
* `ContinuousMultilinearMap.norm_multilinearWedge_le`,
  `ContinuousMultilinearMap.norm_multilinearWedge_apply_le`: the multinomial norm bound.
* `ContinuousMultilinearMap.multilinearWedge_compContinuousAlternatingMap`: values of the forms
  transformed by continuous linear maps `Lᵢ` are the forms paired by `f ∘ (L₁, …, L_k)`.
* `ContinuousMultilinearMap.multilinearWedge_compContinuousMultilinearMap`: postcomposing `f` by a
  continuous linear map postcomposes the wedge.
* `ContinuousMultilinearMap.compContinuousLinearMap_multilinearWedge`: the wedge commutes with
  pullback along a continuous linear map.
* `ContinuousMultilinearMap.add_multilinearWedge`,
  `ContinuousMultilinearMap.sum_multilinearWedge`,
  `ContinuousMultilinearMap.smul_multilinearWedge`,
  `ContinuousMultilinearMap.zero_multilinearWedge`,
  `ContinuousMultilinearMap.neg_multilinearWedge`,
  `ContinuousMultilinearMap.sub_multilinearWedge`: linearity in the multilinear map.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product in the determinant normalization).
* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9 (characteristic forms `f(F ∧ ⋯ ∧ F)` of a curvature form).
-/

public section

noncomputable section

open Finset

namespace ContinuousMultilinearMap

variable {k : ℕ} {E E' W W' : Type*} {V V' : Fin k → Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
  [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  [∀ i, SeminormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup W'] [NormedSpace ℝ W']
  {n : Fin k → ℕ}

/-- The unalternated product `v ↦ f (φ₁ (v|block₁), …, φ_k (v|block_k))`, multilinear both in the
family of forms and in the vectors. -/
private def wedgeTerm (f : ContinuousMultilinearMap ℝ V W) (n : Fin k → ℕ) :
    (Π i, E [⋀^Fin (n i)]→L[ℝ] V i) →ₘₗ[ℝ] (Fin (∑ i, n i) → E) →ₘₗ[ℝ] W where
  toFun φ := (f.toMultilinearMap.compMultilinearMap fun i ↦
    (φ i).toMultilinearMap).domDomCongr finSigmaFinEquiv
  map_update_add' φ i a b := by
    ext v
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
      add_apply, coe_coe, ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    generalize Sigma.curry (γ := fun _ _ ↦ E) (fun j ↦ v (finSigmaFinEquiv j)) = w
    simp only [Function.apply_update (fun i' (ψ : E [⋀^Fin (n i')]→L[ℝ] V i') ↦ ψ (w i')),
      _root_.add_apply, f.map_update_add]
  map_update_smul' φ i c a := by
    ext v
    simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compMultilinearMap_apply,
      smul_apply, coe_coe, ContinuousAlternatingMap.coe_toContinuousMultilinearMap]
    generalize Sigma.curry (γ := fun _ _ ↦ E) (fun j ↦ v (finSigmaFinEquiv j)) = w
    simp only [Function.apply_update (fun i' (ψ : E [⋀^Fin (n i')]→L[ℝ] V i') ↦ ψ (w i')),
      _root_.smul_apply, f.map_update_smul, RingHom.id_apply]

private theorem wedgeTerm_apply_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    wedgeTerm f n φ v = f fun i ↦ φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩) := (rfl)

/-- The unalternated product is bounded by `‖f‖ ∏ ‖φᵢ‖ ∏ ‖vₘ‖`. -/
private theorem norm_wedgeTerm_apply_apply_le (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    ‖wedgeTerm f n φ v‖ ≤ (‖f‖ * ∏ i, ‖φ i‖) * ∏ m, ‖v m‖ := by
  rw [wedgeTerm_apply_apply]
  calc
    _ ≤ ‖f‖ * ∏ i, ‖φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩)‖ := f.le_opNorm _
    _ ≤ ‖f‖ * ∏ i, (‖φ i‖ * ∏ j, ‖v (finSigmaFinEquiv ⟨i, j⟩)‖) := by
      gcongr with i
      exact (φ i).le_opNorm _
    _ = _ := by
      rw [prod_mul_distrib, mul_assoc, ← Fintype.prod_sigma
        (fun x ↦ ‖v (finSigmaFinEquiv x)‖), Equiv.prod_comp finSigmaFinEquiv (fun m ↦ ‖v m‖)]

/-- The unalternated product as a continuous multilinear map of continuous multilinear maps. -/
private def wedgeTermL (f : ContinuousMultilinearMap ℝ V W) (n : Fin k → ℕ) :
    ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i)
      (ContinuousMultilinearMap ℝ (fun _ : Fin (∑ i, n i) ↦ E) W) :=
  MultilinearMap.mkContinuousMultilinear (wedgeTerm f n) ‖f‖ (norm_wedgeTerm_apply_apply_le f)

private theorem wedgeTermL_apply_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    wedgeTermL f n φ v = f fun i ↦ φ i fun j ↦ v (finSigmaFinEquiv ⟨i, j⟩) := (rfl)

private theorem norm_wedgeTermL_le (f : ContinuousMultilinearMap ℝ V W) :
    ‖(wedgeTermL f n : ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i) _)‖ ≤
      ‖f‖ :=
  (MultilinearMap.mkContinuousMultilinear_norm_le' _ _ _).trans_eq (max_eq_left (norm_nonneg f))

/-- **The wedge along a multilinear map.** For a continuous multilinear map
`f : V₁ × ⋯ × V_k → W` and degrees `n : Fin k → ℕ`, this is the continuous multilinear map sending
a family of continuous alternating forms `φᵢ` of degree `nᵢ` with values in `Vᵢ` to the form
`f(φ₁ ∧ ⋯ ∧ φ_k)` of degree `n₁ + ⋯ + n_k` with values in `W`: the signed sum over permutations
of the arguments of `f (φ₁ (block₁), …, φ_k (block_k))`, divided by `n₁! ⋯ n_k!`
(`ContinuousMultilinearMap.multilinearWedge_apply`). -/
def multilinearWedge (f : ContinuousMultilinearMap ℝ V W) :
    ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i)
      (E [⋀^Fin (∑ i, n i)]→L[ℝ] W) :=
  ((∏ i, ((n i).factorial : ℝ))⁻¹ • alternatizationL).compContinuousMultilinearMap
    (wedgeTermL f n)

/-- The wedge along `f` is the signed sum over permutations of the arguments of `f` applied to the
forms on consecutive blocks of arguments, divided by the product of the factorials of the
degrees. -/
theorem multilinearWedge_apply (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (v : Fin (∑ i, n i) → E) :
    f.multilinearWedge φ v = (∏ i, ((n i).factorial : ℝ))⁻¹ •
      ∑ σ : Equiv.Perm (Fin (∑ i, n i)), Equiv.Perm.sign σ •
        f fun i ↦ φ i fun j ↦ v (σ (finSigmaFinEquiv ⟨i, j⟩)) := by
  simp only [multilinearWedge, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, _root_.smul_apply, alternatizationL_apply,
    wedgeTermL_apply_apply]

/-- For two forms, the wedge along `f` is `ContinuousAlternatingMap.pairedWedge` along a bilinear
map `μ` with `f(x₀, x₁) = μ x₀ x₁`, after identifying the degree `n₀ + n₁` with `∑ i, n i`. -/
theorem multilinearWedge_apply_eq_pairedWedge {V : Fin 2 → Type*}
    [∀ i, SeminormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] {n : Fin 2 → ℕ}
    (f : ContinuousMultilinearMap ℝ V W) (μ : V 0 →L[ℝ] V 1 →L[ℝ] W)
    (hf : ∀ x, f x = μ (x 0) (x 1)) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i)
    (v : Fin (∑ i, n i) → E) :
    f.multilinearWedge φ v = ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (φ 0) (φ 1)
      (v ∘ Fin.cast (Fin.sum_univ_two n).symm) := by
  rw [multilinearWedge_apply, ContinuousAlternatingMap.pairedWedge_apply, Fin.prod_univ_two]
  congr 1
  refine Fintype.sum_equiv (Equiv.permCongr (finCongr (Fin.sum_univ_two n))) _ _ fun σ ↦ ?_
  have h₀ (j : Fin (n 0)) : finSigmaFinEquiv ⟨0, j⟩ =
      Fin.cast (Fin.sum_univ_two n).symm (Fin.castAdd (n 1) j) := by
    ext; simp [finSigmaFinEquiv_apply]
  have h₁ (j : Fin (n 1)) : finSigmaFinEquiv ⟨1, j⟩ =
      Fin.cast (Fin.sum_univ_two n).symm (Fin.natAdd (n 0) j) := by
    ext; simp [finSigmaFinEquiv_apply]
  rw [Equiv.Perm.sign_permCongr, hf]
  simp [Equiv.permCongr_apply, h₀, h₁]

/-- **Norm bound for the wedge along a multilinear map**: its operator norm is at most the
multinomial coefficient `(n₁ + ⋯ + n_k)! / (n₁! ⋯ n_k!)` times `‖f‖`. -/
theorem norm_multilinearWedge_le (f : ContinuousMultilinearMap ℝ V W) :
    ‖multilinearWedge (E := E) (n := n) f‖ ≤ Nat.multinomial univ n * ‖f‖ := by
  have hfac : (0 : ℝ) < ∏ i, ((n i).factorial : ℝ) := by positivity
  have hmul : (∏ i, ((n i).factorial : ℝ)) * Nat.multinomial univ n =
      (Fintype.card (Fin (∑ i, n i))).factorial := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.multinomial_spec univ n
  calc
    _ ≤ ‖(∏ i, ((n i).factorial : ℝ))⁻¹ • (alternatizationL :
          ContinuousMultilinearMap ℝ (fun _ : Fin (∑ i, n i) ↦ E) W →L[ℝ]
            E [⋀^Fin (∑ i, n i)]→L[ℝ] W)‖ *
        ‖(wedgeTermL f n : ContinuousMultilinearMap ℝ (fun i ↦ E [⋀^Fin (n i)]→L[ℝ] V i) _)‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ((∏ i, ((n i).factorial : ℝ))⁻¹ * (Fintype.card (Fin (∑ i, n i))).factorial) * ‖f‖ := by
      gcongr
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        rw [_root_.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hfac.le,
          mul_assoc, alternatizationL_eq_alternatization]
        exact mul_le_mul_of_nonneg_left (norm_alternatization_le x) (by positivity)
      · exact norm_wedgeTermL_le f
    _ = _ := by
      rw [← hmul, inv_mul_cancel_left₀ hfac.ne']

/-- **Norm bound for the wedge along a multilinear map**:
`‖f(φ₁ ∧ ⋯ ∧ φ_k)‖ ≤ (n₁ + ⋯ + n_k)! / (n₁! ⋯ n_k!) ‖f‖ ‖φ₁‖ ⋯ ‖φ_k‖`. -/
theorem norm_multilinearWedge_apply_le (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    ‖f.multilinearWedge φ‖ ≤ Nat.multinomial univ n * ‖f‖ * ∏ i, ‖φ i‖ :=
  ((multilinearWedge (E := E) (n := n) f).le_opNorm φ).trans <|
    mul_le_mul_of_nonneg_right (norm_multilinearWedge_le f) (by positivity)

/-- Continuous linear maps `Lᵢ` applied to the values of the forms move onto the arguments of `f`:
`f(L₁ φ₁ ∧ ⋯ ∧ L_k φ_k) = (f ∘ (L₁, …, L_k))(φ₁ ∧ ⋯ ∧ φ_k)`. -/
theorem multilinearWedge_compContinuousAlternatingMap (f : ContinuousMultilinearMap ℝ V W)
    (L : ∀ i, V' i →L[ℝ] V i) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V' i) :
    f.multilinearWedge (fun i ↦ (L i).compContinuousAlternatingMap (φ i)) =
      (f.compContinuousLinearMap L).multilinearWedge φ := by
  ext v
  simp [multilinearWedge_apply]

/-- Postcomposing `f` with a continuous linear map `g` postcomposes the wedge:
`(g ∘ f)(φ₁ ∧ ⋯ ∧ φ_k) = g ∘ f(φ₁ ∧ ⋯ ∧ φ_k)`. -/
@[simp]
theorem multilinearWedge_compContinuousMultilinearMap (g : W →L[ℝ] W')
    (f : ContinuousMultilinearMap ℝ V W) (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (g.compContinuousMultilinearMap f).multilinearWedge φ =
      g.compContinuousAlternatingMap (f.multilinearWedge φ) := by
  ext v
  simp [multilinearWedge_apply]

/-- The wedge along `f` commutes with pullback along a continuous linear map `ℓ`:
`ℓ^*(f(φ₁ ∧ ⋯ ∧ φ_k)) = f(ℓ^*φ₁ ∧ ⋯ ∧ ℓ^*φ_k)`. -/
@[simp]
theorem compContinuousLinearMap_multilinearWedge (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) (ℓ : E' →L[ℝ] E) :
    (f.multilinearWedge φ).compContinuousLinearMap ℓ =
      f.multilinearWedge fun i ↦ (φ i).compContinuousLinearMap ℓ := by
  ext v
  simp [multilinearWedge_apply, Function.comp_def]

/-- The wedge is additive in the multilinear map: `(f + f')(φ₁ ∧ ⋯ ∧ φ_k)` is
`f(φ₁ ∧ ⋯ ∧ φ_k) + f'(φ₁ ∧ ⋯ ∧ φ_k)`. -/
@[simp]
theorem add_multilinearWedge (f f' : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (f + f').multilinearWedge φ = f.multilinearWedge φ + f'.multilinearWedge φ := by
  ext v
  simp only [multilinearWedge_apply, add_apply, _root_.add_apply, smul_add, sum_add_distrib]

/-- The wedge is homogeneous in the multilinear map: `(c • f)(φ₁ ∧ ⋯ ∧ φ_k)` is
`c • f(φ₁ ∧ ⋯ ∧ φ_k)`. -/
@[simp]
theorem smul_multilinearWedge (c : ℝ) (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (c • f).multilinearWedge φ = c • f.multilinearWedge φ := by
  ext v
  simp only [multilinearWedge_apply, smul_apply, _root_.smul_apply, smul_sum, smul_comm c]

/-- The wedge along the zero multilinear map vanishes. -/
@[simp]
theorem zero_multilinearWedge (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (0 : ContinuousMultilinearMap ℝ V W).multilinearWedge φ = 0 := by
  simpa using smul_multilinearWedge 0 (0 : ContinuousMultilinearMap ℝ V W) φ

/-- The wedge along a finite sum of multilinear maps is the sum of the wedges along them. -/
@[simp]
theorem sum_multilinearWedge {ι : Type*} (s : Finset ι) (f : ι → ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (∑ i ∈ s, f i).multilinearWedge φ = ∑ i ∈ s, (f i).multilinearWedge φ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sum_cons, sum_cons, add_multilinearWedge, ih]

/-- The wedge along `-f` is the negative of the wedge along `f`. -/
@[simp]
theorem neg_multilinearWedge (f : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (-f).multilinearWedge φ = -f.multilinearWedge φ := by
  simpa using smul_multilinearWedge (-1) f φ

/-- The wedge is subtractive in the multilinear map: `(f - f')(φ₁ ∧ ⋯ ∧ φ_k)` is
`f(φ₁ ∧ ⋯ ∧ φ_k) - f'(φ₁ ∧ ⋯ ∧ φ_k)`. -/
@[simp]
theorem sub_multilinearWedge (f f' : ContinuousMultilinearMap ℝ V W)
    (φ : ∀ i, E [⋀^Fin (n i)]→L[ℝ] V i) :
    (f - f').multilinearWedge φ = f.multilinearWedge φ - f'.multilinearWedge φ := by
  rw [sub_eq_add_neg, add_multilinearWedge, neg_multilinearWedge, sub_eq_add_neg]

end ContinuousMultilinearMap
