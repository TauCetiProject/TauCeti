/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Branching.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.HookNumber
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# The branching pairing of two interlacing weights

Let `ν` be a family of Young diagrams for `GL_{N+1}` whose rows are the sums `ν_i = γ_i + κ_i` of
the rows of `γ` and `κ`, and let `κ₀` be the diagram for `GL_N` with rows `γ_{i+1} + κ_i`, so
that `ν` and `κ₀` interlace. Write `κ₀` as a diagram `κ₁` with `d` full columns of height `N`
prepended, and let `μ'` be the diagram dual to `κ₁`, whose column heights are complementary to
those of `κ₁` in `N`. Deleting the full columns identifies the Weyl module of `κ₀` with that of
`κ₁` twisted by the `d`-th power of the determinant, so `μ'` is also dual to `κ₀`; this gives an
invariant pairing `A` of the Weyl modules of `μ'` and `κ₀`. Composing it with the integral
branching matrix `br` from `ν` to `κ₀` gives an integer matrix `B = A * br` that pairs the Weyl
modules of `(μ', e')` and of `(ν, e)`. The pairing `(v', v) ↦ v' ⬝ᵥ B *ᵥ v` is invariant under `g`
acting on `v'` and `diag(g, z)` acting on `v`, up to a power of `z`, and it is bounded by
`(L ^ L) ^ 3` times the product of the Gram norms. The matrix `br` is unique up to a scalar among
the matrices intertwining the unitary groups; `A` and `br` are both recorded, so that later
statements about the periods of this pairing can be made about the same `B`.

## Main results

* `TauCeti.DualWeylModule.exists_int_dualPairing_of_fullColumns`: the invariant pairing of a
  weight with full columns and the dual of the weight without them.
* `TauCeti.DualWeylModule.exists_int_branchingPairing`: the branching pairing, with its
  equivariance and its bound.

## Attribution

Adapted from `New.Exchange.exists_isBranchingPairing` and
`New.Exchange.norm_dotProduct_mulVec_le_of_isDualPairing` in
`src/New/Determinant/AuxiliaryForms/LastPath.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6`
(Apache 2.0), which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the weights are given by doubled Harish-Chandra parameters;
here they are given by Young diagrams.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {γ κ ν κ₀ μ' : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ + 1) (ν τ))] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ' τ))]
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))]

/-- **The invariant pairing of dual weights, with full columns.** Suppose that at every place `τ`
the diagram `κ₀ τ` has at most `N τ` rows and is `κ₁ τ` with `d τ` full columns prepended, that the
column heights of `κ₁ τ` and `μ' τ` are complementary in `N τ`, and that
`e τ + d τ + e' τ = -(κ₁ τ).rowLen 0`. There is an integer matrix `A` such that

* the pairing `v' ⬝ᵥ A *ᵥ v` of the Weyl modules of `(μ', e')` and `(κ₀, e)` is invariant over every
  commutative ring;
* `A` has an integral left inverse up to a nonzero integer;
* over `ℂ`, pairing with `v` is the Hermitian product, for the Gram matrix of `μ'`, with a vector of
  the same norm as `v`.

This is `exists_int_dualPairing` for `κ₁`, reindexed by deleting the full columns. -/
theorem exists_int_dualPairing_of_fullColumns.{u} {κ₁ : Φ → YoungDiagram} {d : Φ → ℕ}
    {e e' : Φ → ℤ} (hκ₀N : ∀ τ, (κ₀ τ).colLen 0 ≤ N τ)
    (hd : ∀ τ, ∀ i < N τ, (κ₀ τ).rowLen i = (κ₁ τ).rowLen i + d τ)
    (hrow : ∀ τ, (μ' τ).rowLen 0 = (κ₁ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((κ₁ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (κ₁ τ).colLen j = N τ)
    (he : ∀ τ, e τ + d τ + e' τ = -((κ₁ τ).rowLen 0 : ℤ)) :
    ∃ A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) ℤ,
      (∀ (R : Type u) [CommRing R] (g : ∀ τ, GL (Fin (N τ)) R)
        (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) (v : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → R),
        ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
            A.map (Int.castRingHom R) *ᵥ (prodSchurRep κ₀ e g).val *ᵥ v =
          v' ⬝ᵥ A.map (Int.castRingHom R) *ᵥ v) ∧
      (∃ (c : ℤ) (C : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ) (μ' τ)) ℤ),
        c ≠ 0 ∧ C * A = c • 1) ∧
      ∀ v : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → ℂ, ∃ v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
        star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v' = star v ⬝ᵥ prodGramMatrix ℂ N κ₀ *ᵥ v ∧
        ∀ u, u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ v = star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ u := by
  classical
  have hκ₁N (τ : Φ) : (κ₁ τ).colLen 0 ≤ N τ := colLen_zero_le_of_compl (hrow τ) (hcol τ)
  -- `fc` deletes the full columns of a family of tableaux of the shapes `κ₀ τ`.
  set fc := Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hκ₁N τ) (hκ₀N τ) (hd τ)
  obtain ⟨A, hA, ⟨C, hCA⟩, hA_gram⟩ := exists_int_dualPairing (n := N) (e := fun τ ↦ e τ + d τ)
    hrow hcol
    (fun τ ↦ colLen_zero_le_of_compl (hrow τ).symm (compl_colLen_symm (hrow τ) (hcol τ))) he
  obtain ⟨c, hc, hCA⟩ : ∃ c : ℤ, c ≠ 0 ∧ C * A = c • 1 :=
    ⟨_, by exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ hookNumber_ne_zero _ _, hCA⟩
  refine ⟨A.submatrix id fc, fun R _ g v' v ↦ ?_, ⟨c, C.submatrix fc id, hc, ?_⟩, fun v ↦ ?_⟩
  · have h1 : (prodSchurRep κ₀ e g).val *ᵥ v =
        ((prodSchurRep κ₁ (fun τ ↦ e τ + d τ) g).val *ᵥ (v ∘ fc.symm)) ∘ fc := by
      rw [coe_prodSchurRep_eq_submatrix hκ₁N hκ₀N hd, submatrix_mulVec_equiv]
    have h2 (w : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → R) :
        (A.map (Int.castRingHom R)).submatrix id fc *ᵥ w = A.map (Int.castRingHom R) *ᵥ
          (w ∘ fc.symm) := by
      rw [submatrix_mulVec_equiv, Function.comp_id]
    rw [← submatrix_map, h2, h2, h1, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact hA R g v' _
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hCA, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  · obtain ⟨v', hv'_norm, hv'⟩ := hA_gram (v ∘ fc.symm)
    refine ⟨v', ?_, fun u ↦ ?_⟩
    · rw [hv'_norm, prodGramMatrix_eq_submatrix hκ₁N hκ₀N hd, submatrix_mulVec_equiv,
        ← comp_equiv_symm_dotProduct]
      rfl
    · rw [← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, hv']

/-- **The branching pairing of two interlacing weights.** At each place `τ` let `ν τ` be a Young
diagram for `GL_{N+1}` with rows `(γ τ)_i + (κ τ)_i` and `κ₀ τ` the diagram for `GL_N` with rows
`(γ τ)_{i+1} + (κ τ)_i`, where `γ τ` and `κ₀ τ` have at most `N τ` rows. Let `κ₀ τ` be `κ₁ τ`
with `d τ` full columns prepended, let `μ' τ` be the diagram whose column heights are
complementary to those of `κ₁ τ` in `N τ`, and let `e τ + d τ + e' τ = -(κ₁ τ).rowLen 0`. There
is an integer matrix `B` such that

* `B` is nonzero;
* over every commutative ring, the pairing `v' ⬝ᵥ B *ᵥ v` is invariant under `g` acting on `v'`
  by the representation of weight `(μ', e')` and `diag(g, z)` acting on `v` by that of weight
  `(ν, e)`, up to the factor `∏ τ, z τ ^ (e τ + (γ τ).rowLen 0)`;
* over `ℂ`, `|v' ⬝ᵥ B *ᵥ v| ≤ (L ^ L) ^ 3 ‖v'‖ ‖v‖` in the Gram norms whenever `L` bounds the
  total number of cells of the `κ₀ τ` in columns of height less than `N τ`;
* `B = A * br`, where the pairing `v' ⬝ᵥ A *ᵥ w` of the Weyl modules of `(μ', e')` and `(κ₀, e)` is
  invariant under `GL_N` over every commutative ring, and every complex matrix `T` with
  `T ρ_ν(glBlockSucc u) = ρ_{κ₀}(u) T` for all families `u` of unitary matrices is a multiple of
  `br`. -/
theorem exists_int_branchingPairing.{u} {κ₁ : Φ → YoungDiagram} {d : Φ → ℕ} (e e' : Φ → ℤ)
    (hν : ∀ τ i, (ν τ).rowLen i = (γ τ).rowLen i + (κ τ).rowLen i)
    (hκ₀ : ∀ τ i, (κ₀ τ).rowLen i = ((γ τ).dropRows 1).rowLen i + (κ τ).rowLen i)
    (hγ : ∀ τ, (γ τ).colLen 0 ≤ N τ) (hκ₀N : ∀ τ, (κ₀ τ).colLen 0 ≤ N τ)
    (hd : ∀ τ, ∀ i < N τ, (κ₀ τ).rowLen i = (κ₁ τ).rowLen i + d τ)
    (hrow : ∀ τ, (μ' τ).rowLen 0 = (κ₁ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((κ₁ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (κ₁ τ).colLen j = N τ)
    (he : ∀ τ, e τ + d τ + e' τ = -((κ₁ τ).rowLen 0 : ℤ)) :
    ∃ B : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℤ,
      B.map (Int.castRingHom ℂ) ≠ 0 ∧
      (∀ (T : Type u) [CommRing T] (g : ∀ τ, GL (Fin (N τ)) T) (z : Φ → Tˣ)
          (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → T)
          (v : (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) → T),
        ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ B.map (Int.castRingHom T) *ᵥ
            (prodSchurRep (N := fun τ ↦ N τ + 1) ν e fun τ ↦
              GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc T (N τ) (g τ)).val *ᵥ
              v =
          (∏ τ, ((z τ ^ (e τ + ((γ τ).rowLen 0 : ℤ)) : Tˣ) : T)) *
            (v' ⬝ᵥ B.map (Int.castRingHom T) *ᵥ v)) ∧
      (∀ L : ℕ,
        (∑ τ, ((κ₀ τ).cells.filter fun x ↦ (κ₀ τ).colLen x.2 < N τ).card) ≤ L →
        ∀ (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ) (v : (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) → ℂ),
          ‖v' ⬝ᵥ B.map (Int.castRingHom ℂ) *ᵥ v‖ ≤
            ((L : ℝ) ^ L) ^ 3 * √(star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v').re *
              √(star v ⬝ᵥ prodGramMatrix ℂ (fun τ ↦ N τ + 1) ν *ᵥ v).re) ∧
      ∃ (A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) ℤ)
        (br : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℤ),
        B = A * br ∧
        (∀ (R : Type u) [CommRing R] (g : ∀ τ, GL (Fin (N τ)) R)
            (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) (w : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → R),
          ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
              A.map (Int.castRingHom R) *ᵥ (prodSchurRep κ₀ e g).val *ᵥ w =
            v' ⬝ᵥ A.map (Int.castRingHom R) *ᵥ w) ∧
        ∀ T : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) ℂ,
          (∀ u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ,
            T * (prodSchurRep (R := ℂ) (N := fun τ ↦ N τ + 1) ν e
                (fun τ ↦ glBlockSucc ℂ (N τ) (Unitary.toUnits (u τ))) : Matrix _ _ ℂ) =
              (prodSchurRep (R := ℂ) (N := N) κ₀ e
                (fun τ ↦ Unitary.toUnits (u τ)) : Matrix _ _ ℂ) * T) →
          ∃ c : ℂ, T = c • br.map (Int.castRingHom ℂ) := by
  obtain ⟨br, hbr_ne, hbr, hbr_le, hbr_uniq⟩ :=
    exists_int_prodBranchingMatrix (q := 0) e hν hκ₀ hγ
      (fun τ ↦ (YoungDiagram.colLen_le_of_rowLen_eq_add_right (hκ₀ τ) 0).trans (hκ₀N τ))
      fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  obtain ⟨A, hA, ⟨c, C, hc, hCA⟩, hA_gram⟩ :=
    exists_int_dualPairing_of_fullColumns hκ₀N hd hrow hcol he
  refine ⟨A * br, fun h ↦ ?_, fun T _ g z v' v ↦ ?_, fun L hL v' v ↦ ?_,
    A, br, rfl, fun R _ g v' w ↦ hA R g v' w, hbr_uniq⟩
  · -- `A` has a left inverse up to a nonzero hook number, and `br` is nonzero.
    have h0 : A * br = 0 := by
      ext i j
      simpa using congrFun (congrFun h i) j
    have h1 := congrArg (C * ·) h0
    simp only [← Matrix.mul_assoc, hCA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_zero] at h1
    obtain h2 | h2 := smul_eq_zero.1 h1
    · exact hc h2
    · exact hbr_ne (by simp [h2])
  · -- `br` turns `diag(g, z)` into `g` and a power of `z`; then `A` is invariant under `g`.
    have hbrv (w : (∀ τ, BoundedSSYT (N τ + 1) (ν τ)) → T) :
        br.map (Int.castRingHom T) *ᵥ (prodSchurRep (N := fun τ ↦ N τ + 1) ν e fun τ ↦
            GeneralLinearGroup.diagonal (Fin.snoc 1 (z τ)) * glBlockSucc T (N τ) (g τ)).val *ᵥ w =
          (∏ τ, ((z τ ^ (e τ + ((γ τ).rowLen 0 : ℤ)) : Tˣ) : T)) •
            (prodSchurRep κ₀ e g).val *ᵥ br.map (Int.castRingHom T) *ᵥ w := by
      rw [mulVec_mulVec, hbr T g z, smul_mulVec, mulVec_mulVec]
    rw [Matrix.map_mul, ← mulVec_mulVec, hbrv, mulVec_smul, dotProduct_smul, hA T g v',
      smul_eq_mul, mulVec_mulVec]
  · -- Pairing with `br v` is the Gram product with a vector `w'` of the same norm as `br v`.
    obtain ⟨w', hw'_norm, hw'⟩ := hA_gram (br.map (Int.castRingHom ℂ) *ᵥ v)
    have hG := (posDef_prodGramMatrix_complex (N := N) μ').posSemidef
    have hcs := hG.normSq_star_dotProduct_mulVec_le w' v'
    rw [hw'_norm] at hcs
    have hv' := hG.re_dotProduct_nonneg v'
    have hv :=
      (posDef_prodGramMatrix_complex (N := fun τ ↦ N τ + 1) ν).posSemidef.re_dotProduct_nonneg v
    rw [Matrix.map_mul, ← mulVec_mulVec, hw']
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    simp only [RCLike.re_to_complex, RCLike.normSq_eq_def'] at hcs hv hv'
    rw [mul_pow, mul_pow, Real.sq_sqrt hv', Real.sq_sqrt hv]
    calc _ ≤ _ := hcs
      _ ≤ (((L : ℝ) ^ L) ^ 3) ^ 2 * (star v ⬝ᵥ prodGramMatrix ℂ (fun τ ↦ N τ + 1) ν *ᵥ v).re *
          (star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v').re := by
        gcongr
        exact hbr_le L (by simpa only [Pi.zero_apply, zero_le, true_and] using hL) v
      _ = _ := by ring

end TauCeti.DualWeylModule
