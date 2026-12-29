/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor
import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LinearAlgebra.TensorAlgebra.MatrixPower

/-!
# Associativity of the box tensor product of type `DA` bimodules

Gluing three bordered pieces, each with two boundary components, in a row along two surfaces can be
done in either order, and the bordered invariants reflect this as the associativity
`(P ⊠ Q) ⊠ U = P ⊠ (Q ⊠ U)` of the box tensor product of type `DA` bimodules `P = ^B P_A`,
`Q = ^A Q_C` and `U = ^C U_D` (`TauCeti.TypeDAStructure.boxTypeDA`). This file proves it, together
with the associativity `(M ⊠ Q) ⊠ U = M ⊠ (Q ⊠ U)` for an `A∞` module `M` over `A` from which it
follows, over a ring of characteristic two, and the associativity
`(P ⊠_I Q) ⊠_I U = P ⊠_I (Q ⊠_I U)` over the idempotents. The hypotheses are that each of the three
products of two of the factors is a finite sum: the second of the two is left bounded
(`TauCeti.TypeDAStructure.IsLeftBounded`), or the operations of the first vanish from some arity on.
So the operations of `P`, or of `M`, need no bound when `Q` and `U` are left bounded, and those of
`U` need none when the operations of the two other factors vanish from some arity on.

**Associativity with `A∞` modules.** The operation `m_{n+1}(φ, d₁, …, dₙ)` of `(M ⊠ Q) ⊠ U` is the
component at `n` of the differential of the matrix module of `M ⊠ Q` over `W × {0, …, n}`, twisted
by the block matrix of `U` on `d₁, …, dₙ`
(`TauCeti.TypeDAStructure.typeABoxAct_apply_eq_twistedDifferential` and
`TauCeti.UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply`). The associativity
of `TauCeti.LowDimTopology.Bordered.TypeA.Associativity` holds for twisting matrices that need not
satisfy a structure equation, not only for the coefficient matrix of a type `D` structure
(`TauCeti.TypeDAStructure.twistedDifferential_matrix_typeABoxModule_apply`); unless the operations
of `M` vanish from some arity on, the path sums along the twisting matrix must vanish from some
length on. This is where left boundedness of `U` enters: those along the block matrix of a left
bounded `U` do
(`TauCeti.TypeDAStructure.IsLeftBounded.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero`). So this
twisted differential is that of the matrix module of `M` over `Z × W × {0, …, n}`, twisted by the
evaluations of the operations of `Q` along the paths of the block matrix of `U`. Those evaluations
are the block matrix of `Q ⊠ U`: a path from `(w, x)` to `(w', x')` along the block matrix of `U` is
a path `w → ⋯ → w'` of generators of `U` together with a cut of the inputs `d_{x+1}, …, d_{x'}`,
which is exactly what the coefficient of `Q ⊠ U` on `d_{x+1}, …, d_{x'}` sums over
(`TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum`); a path with a decreasing step
meets a vanishing entry of the block matrix. The twisted differential of the matrix module of `M`
over `Z × W × {0, …, n}` along the block matrix of `Q ⊠ U` is the operation of `M ⊠ (Q ⊠ U)`.

**Associativity of three bimodules.** The coefficients of a box tensor product of two type `DA`
bimodules are read off the operations of the type `A` module `B ⊠ P ⊠ Q` on the unit rows
(`TauCeti.TypeDAStructure.boxTypeDACoeff_apply`). The type `A` modules `B ⊠ (P ⊠ Q)` and
`(B ⊠ P) ⊠ Q` have the same operations
(`TauCeti.TypeDAStructure.typeABoxModule_boxModule_act_apply`), so their box tensor products with
`U` do too (`TauCeti.TypeDAStructure.typeABoxAct_comp_apply`), and the associativity with the `A∞`
module `B ⊠ P` identifies `((B ⊠ P) ⊠ Q) ⊠ U` with `(B ⊠ P) ⊠ (Q ⊠ U)`. Over the idempotents, both
products are restrictions of those over `R` to the generators with matching idempotents, which are
closed under the operations, so restricting a factor does not change the coefficients between them
(`TauCeti.TypeDAStructure.boxTypeDACoeff_restrict_left`,
`TauCeti.TypeDAStructure.boxTypeDACoeff_restrict_right`).

## Main results

* `TauCeti.TypeDAStructure.typeABoxAct_typeABoxModule_apply` and
  `TauCeti.TypeDAStructure.typeABoxModule_typeABoxModule_act_apply`: associativity
  `(M ⊠ Q) ⊠ U = M ⊠ (Q ⊠ U)`, for every `A∞` module `M` when `Q` and `U` are left bounded.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_boxTypeDA`: associativity `(P ⊠ Q) ⊠ U = P ⊠ (Q ⊠ U)` of
  type `DA` bimodules, on the coefficients, for every `P` when `Q` and `U` are left bounded.
* `TauCeti.TypeDAStructure.boxTensorTypeDA_boxTensorTypeDA_coeff`: associativity
  `(P ⊠_I Q) ⊠_I U = P ⊠_I (Q ⊠_I U)` over the idempotents.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules, their boundedness hypotheses, and the associativity
  of box tensor products).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A C D : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C] [Ring D]
  [Algebra R D] {dA : A →ₗ[R] A} {dC : C →ₗ[R] C} {dD : D →ₗ[R] D} {T V : Type*} {ιA : T → A}
  {ιC : V → C} {Z W : Type*} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  (Q : TypeDAStructure dC dA ιA Z) (U : TypeDAStructure dD dC ιC W)

/-! ### Paths along the block matrix of `U` -/

section Paths

omit [DecidableEq Z] [DecidableEq W] in
/-- A path with a decreasing step meets a vanishing entry of the block matrix of `U`, so the
operation of `Q` along it vanishes. -/
private theorem coeff_blockMatrix_eq_zero_of_lt {n k : ℕ} (d : Fin n → D)
    (u : Fin (k + 1) → Fin (n + 1)) (v : Fin (k + 1) → W) {t : Fin k}
    (ht : u t.succ < u t.castSucc) (z z' : Z) :
    Q.coeff k (fun t => U.blockMatrix d (u t.castSucc) (u t.succ) (v t.castSucc) (v t.succ)) z z' =
      0 := by
  rw [(Q.coeff k).map_coord_zero t (by rw [U.blockMatrix_apply_of_lt d ht, Matrix.zero_apply]),
    Matrix.zero_apply]

omit [DecidableEq Z] [DecidableEq W] in
/-- **Paths between two cut points are cuts of the window between them.** Along a path
`w → ⋯ → w'` of generators of `U`, summing the operation of `Q` over the paths `x → ⋯ → x'` of the
block matrix of `d₁, …, dₙ` sums it over the cuts of the window `d_{x+1}, …, d_{x'}` when
`x ≤ x'`, and gives `0` when `x' < x`: the paths with a decreasing step contribute nothing, and
the others stay between `x` and `x'`. -/
private theorem sum_coeff_blockMatrix {n k : ℕ} (d : Fin n → D) (v : Fin (k + 1) → W)
    (x x' : Fin (n + 1)) (z z' : Z) :
    (∑ u : Fin (k + 1) → Fin (n + 1), if u 0 = x ∧ u (Fin.last k) = x' then
      Q.coeff k (fun t => U.blockMatrix d (u t.castSucc) (u t.succ) (v t.castSucc) (v t.succ))
        z z' else 0) =
    if (x : ℕ) ≤ x' then
      ∑ u : Fin (k + 1) → Fin ((x' : ℕ) - x + 1), if u 0 = 0 ∧ u (Fin.last k) = Fin.last _ then
        Q.coeff k (fun t => U.blockMatrix
          (fun l : Fin ((x' : ℕ) - x) => d ⟨x + l, by have := x'.isLt; omega⟩)
          (u t.castSucc) (u t.succ) (v t.castSucc) (v t.succ)) z z' else 0
    else 0 := by
  -- A path from `x` to `x'` without a decreasing step stays between `x` and `x'`.
  have hmono {u : Fin (k + 1) → Fin (n + 1)} (hu : u 0 = x ∧ u (Fin.last k) = x')
      (hdec : ∀ t : Fin k, u t.castSucc ≤ u t.succ) (t : Fin (k + 1)) :
      (x : ℕ) ≤ u t ∧ (u t : ℕ) ≤ x' := by
    have hm : Monotone u := Fin.monotone_iff_le_succ.mpr hdec
    exact ⟨hu.1 ▸ hm (Fin.zero_le t), hu.2 ▸ hm (Fin.le_last t)⟩
  -- The other paths contribute nothing.
  have hzero {u : Fin (k + 1) → Fin (n + 1)} (hdec : ¬ ∀ t : Fin k, u t.castSucc ≤ u t.succ) :
      Q.coeff k (fun t => U.blockMatrix d (u t.castSucc) (u t.succ) (v t.castSucc) (v t.succ))
        z z' = 0 := by
    push Not at hdec
    obtain ⟨t, ht⟩ := hdec
    exact Q.coeff_blockMatrix_eq_zero_of_lt U d u v ht z z'
  split_ifs with h
  · -- Shifting a cut of the window by `x` gives a path from `x` to `x'`.
    set m := (x' : ℕ) - x
    have hs : (x : ℕ) + m ≤ n := by have := x'.isLt; omega
    let ι : (Fin (k + 1) → Fin (m + 1)) → Fin (k + 1) → Fin (n + 1) :=
      fun u t => ⟨x + u t, by have := (u t).isLt; omega⟩
    have hι : Function.Injective ι := fun u u' huu => funext fun t => Fin.ext (by
      have := congrArg Fin.val (congrFun huu t)
      simp only [ι] at this
      omega)
    refine (Fintype.sum_of_injective ι hι _ _ (fun u hu => ?_) (fun u => ?_)).symm
    · split_ifs with hu'
      · by_cases hdec : ∀ t : Fin k, u t.castSucc ≤ u t.succ
        · refine absurd ⟨fun t => ⟨u t - x, by have := hmono hu' hdec t; omega⟩, funext fun t =>
            Fin.ext ?_⟩ hu
          have := hmono hu' hdec t
          simp only [ι]
          omega
        · exact hzero hdec
      · rfl
    · have hcond : (ι u 0 = x ∧ ι u (Fin.last k) = x') ↔
          u 0 = 0 ∧ u (Fin.last k) = Fin.last m := by
        simp only [ι, Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      by_cases hc : u 0 = 0 ∧ u (Fin.last k) = Fin.last m
      · rw [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        exact congrArg (fun F : Fin k → C => Q.coeff k F z z') (funext fun t =>
          (congrFun (congrFun (U.blockMatrix_apply_add d hs _ _) _) _).symm)
      · rw [ite_eq_right hc, ite_eq_right fun h' => hc (hcond.mp h')]
  · -- A path from `x` down to `x' < x` has a decreasing step.
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · refine hzero fun hdec => h ?_
      have := hmono hu hdec 0
      omega
    · rfl

omit [DecidableEq Z] in
/-- The evaluations of the operations of `Q` along the paths of the block matrix of `U` on
`d₁, …, dₙ`, read as a matrix on `W × {0, …, n}`, vanish from some length on, when `U` is left
bounded or the operations of `Q` vanish from some arity on. -/
theorem exists_pathCoeff_blockMatrix_eq_zero
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) {n : ℕ} (d : Fin n → D) :
    ∃ L, ∀ len, L ≤ len → Q.pathCoeff
      (Matrix.of fun (p q : W × Fin (n + 1)) => U.blockMatrix d p.2 q.2 p.1 q.1) len = 0 := by
  rcases hQU with hU | ⟨L, hL⟩
  · obtain ⟨L, hL⟩ := hU.isNilpotent_map_ι_blockMatrix d
    refine ⟨L, fun len hlen => Matrix.ext fun p q => ?_⟩
    rw [pathCoeff_apply, Matrix.zero_apply]
    exact Matrix.sum_path_multilinearMap_eq_zero_of_map_ι_pow_eq_zero
      (pow_eq_zero_of_le hlen hL) _ p q
  · exact ⟨L, fun len hlen => Q.pathCoeff_eq_zero _ (hL len hlen)⟩

variable [CharP R 2]

/-- **The operations of `Q` along the paths of the block matrix of `U` are the block matrix of
`Q ⊠ U`.** Let `U` be left bounded or the operations of `Q` vanish from some arity on, and read the
block matrix of `U` on `d₁, …, dₙ` as a matrix on `W × {0, …, n}`. If the evaluations of the
operations of `Q` along its paths vanish from length `L` on, as they do for some `L`
(`TauCeti.TypeDAStructure.exists_pathCoeff_blockMatrix_eq_zero`), the sum over `len < L` of those
along its paths from `(w, x)` to `(w', x')` is the entry from `(z, w)` to `(z', w')` of the block
matrix of `Q ⊠ U` from `x` to `x'`. -/
theorem sum_pathCoeff_blockMatrix (hdA : IsUngradedDGAlgebra dA)
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) {n : ℕ} (d : Fin n → D) {L : ℕ}
    (hL : ∀ len, L ≤ len → Q.pathCoeff
      (Matrix.of fun (p q : W × Fin (n + 1)) => U.blockMatrix d p.2 q.2 p.1 q.1) len = 0)
    (x x' : Fin (n + 1)) (w w' : W) (z z' : Z) :
    ∑ len ∈ range L, Q.pathCoeff
        (Matrix.of fun (p q : W × Fin (n + 1)) => U.blockMatrix d p.2 q.2 p.1 q.1) len
        (w, x) (w', x') z z' =
      (Q.boxTypeDA U hdA hQU).blockMatrix d x x' (z, w) (z', w') := by
  -- Split each path in `W × {0, …, n}` into a path of generators of `U` and a path of cut points,
  -- and read the latter as a cut of the window between `x` and `x'`.
  have hsplit (len : ℕ) : Q.pathCoeff
      (Matrix.of fun (p q : W × Fin (n + 1)) => U.blockMatrix d p.2 q.2 p.1 q.1) len
      (w, x) (w', x') z z' =
      ∑ v : Fin (len + 1) → W, if v 0 = w ∧ v (Fin.last len) = w' then
        (if (x : ℕ) ≤ x' then
          ∑ u : Fin (len + 1) → Fin ((x' : ℕ) - x + 1),
            if u 0 = 0 ∧ u (Fin.last len) = Fin.last _ then
              Q.coeff len (fun t => U.blockMatrix
                (fun l : Fin ((x' : ℕ) - x) => d ⟨x + l, by have := x'.isLt; omega⟩)
                (u t.castSucc) (u t.succ) (v t.castSucc) (v t.succ)) z z' else 0
        else 0) else 0 := by
    rw [pathCoeff_apply, Matrix.sum_apply, Finset.sum_filter,
      ← (Equiv.arrowProdEquivProdArrow _ (fun _ => W) (fun _ => Fin (n + 1))).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Q.sum_coeff_blockMatrix U d v x x' z z']
    split_ifs with hv
    · refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
      simp [Equiv.arrowProdEquivProdArrow, Prod.ext_iff, hv.1, hv.2]
    · refine Finset.sum_eq_zero fun u _ => ite_eq_right fun hr => absurd ?_ hv
      simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff] at hr
      exact ⟨hr.1.1, hr.2.1⟩
  -- The sum formula for `Q ⊠ U` holds for every large number of blocks, and the range of the sum
  -- over the lengths can be extended to such a number.
  obtain ⟨K₀, hK₀⟩ := Q.exists_forall_ge_boxTypeDACoeff_eq_sum U hdA hQU ((x' : ℕ) - x)
  rw [← Finset.eventually_constant_sum (N := L) (n := L + K₀)
    (fun len hlen => by rw [hL len hlen]; rfl) (Nat.le_add_right _ _)]
  simp only [hsplit]
  by_cases h : (x : ℕ) ≤ x'
  · rw [blockMatrix_apply_of_le _ d h, boxTypeDA_coeff, hK₀ (L + K₀) (Nat.le_add_left _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ite_eq_left h]
    split_ifs with hv
    · refine Finset.sum_congr rfl fun u _ => if_congr ?_ rfl rfl
      simp [hv.1, hv.2]
    · exact (Finset.sum_eq_zero fun u _ =>
        ite_eq_right fun hu => absurd ⟨hu.2.2.1, hu.2.2.2⟩ hv).symm
  · rw [blockMatrix_apply_of_lt _ d (Fin.lt_def.mpr (not_le.mp h)), Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun v _ => by
      rw [ite_eq_right h, ite_self]

end Paths

/-! ### Associativity with `A∞` modules -/

section Module

variable [CharP R 2] {M : Type*} [AddCommGroup M] [Module R M]
  (Mm : UngradedAInfinityRightModule dA M)

/-- **Associativity `(M ⊠ Q) ⊠ U = M ⊠ (Q ⊠ U)`.** Let `M` be an `A∞` right module over `A`, and
`^A Q_C` and `^C U_D` type `DA` bimodules. Suppose that each of the three products of two of them is
finite: `Q` is left bounded or the operations of `M` vanish from some arity on; `U` is left bounded
or those of `M` do; and `U` is left bounded or those of `Q` do. This covers every `M` when `Q` and
`U` are left bounded. Then the operation `m_{n+1}(·, d₁, …, dₙ)` of the type `A` module
`(M ⊠ Q) ⊠ U` is that of `M ⊠ (Q ⊠ U)`, under the identification of the row vectors `W → Z → M` with
the row vectors `Z × W → M`. -/
theorem typeABoxAct_typeABoxModule_apply (hdA : IsUngradedDGAlgebra dA)
    (hMQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMU : U.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (n : ℕ)
    (d : Fin n → D) (φ : W → Z → M) (w' : W) (z' : Z) :
    U.typeABoxAct (Q.typeABoxModule Mm hMQ) n d φ w' z' =
      (Q.boxTypeDA U hdA hQU).typeABoxAct Mm n d (fun p => φ p.2 p.1) (z', w') := by
  -- Both operations are twisted differentials of matrix modules over products with `0, …, n`.
  rw [U.typeABoxAct_apply_eq_twistedDifferential _
      ((or_and_left.mpr ⟨hMU, hQU⟩).imp_right fun h =>
        Q.exists_forall_ge_typeABoxModule_act_eq_zero Mm h.1 h.2),
    (Q.boxTypeDA U hdA hQU).typeABoxAct_apply_eq_twistedDifferential Mm
      (Q.isLeftBounded_boxTypeDA_or U hMQ hMU hdA hQU)]
  obtain ⟨L, hL⟩ := Q.exists_pathCoeff_blockMatrix_eq_zero U hQU d
  -- Uncurry the iterated matrix modules into matrix modules over products of the indices.
  rw [UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply,
    UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply,
    Q.twistedDifferential_matrix_typeABoxModule_apply _ Mm hMQ
      (hMU.imp_left fun hU =>
        let ⟨K, hK⟩ := hU.exists_ungradedMatrixAct_prod_blockMatrix_eq_zero n
        ⟨K, fun _ hk f => hK f hk d⟩) hL,
    ← UngradedAInfinityRightModule.twistedDifferential_reindex_apply _
      (Equiv.prodAssoc Z W (Fin (n + 1)))]
  -- Regrouping the indices, the two twisting matrices and the two row vectors agree.
  have hΔ : (Matrix.of fun (a b : Z × W × Fin (n + 1)) => ∑ len ∈ range L, Q.pathCoeff
      (Matrix.of fun (p q : W × Fin (n + 1)) => U.blockMatrix d p.2 q.2 p.1 q.1) len
      a.2 b.2 a.1 b.1) = Matrix.reindex (Equiv.prodAssoc Z W (Fin (n + 1)))
      (Equiv.prodAssoc Z W (Fin (n + 1))) (Matrix.of fun (p q : (Z × W) × Fin (n + 1)) =>
        (Q.boxTypeDA U hdA hQU).blockMatrix d p.2 q.2 p.1 q.1) := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    exact Q.sum_pathCoeff_blockMatrix U hdA hQU d hL _ _ _ _ _ _
  have hψ : (fun (a : Z × W × Fin (n + 1)) => Pi.single (M := fun _ => W → Z → M) 0 φ a.2.2 a.2.1
      a.1) = (fun p => Pi.single (M := fun _ => Z × W → M) 0 (fun p => φ p.2 p.1) p.2 p.1) ∘
        (Equiv.prodAssoc Z W (Fin (n + 1))).symm := by
    funext a
    simp only [Function.comp_apply, Equiv.prodAssoc_symm_apply, Pi.single_apply]
    -- Both sides test `a.2.2 = 0` and then evaluate `φ` or `0` at the same point.
    split_ifs <;> rfl
  rw [hΔ, hψ, Equiv.prodAssoc_apply]

/-- **Associativity `(M ⊠ Q) ⊠ U = M ⊠ (Q ⊠ U)` of type `A` modules.** For an `A∞` right module `M`
over `A` and type `DA` bimodules `^A Q_C` and `^C U_D`, with each of the three products of two of
them finite, that is, `Q` left bounded or the operations of `M` vanishing from some arity on, `U`
left bounded or those of `M` vanishing from some arity on, and `U` left bounded or those of `Q`
vanishing from some arity on, the operations of the type `A` module `(M ⊠ Q) ⊠ U` are those of
`M ⊠ (Q ⊠ U)`, under the identification of the row vectors `W → Z → M` with the row vectors
`Z × W → M`. -/
theorem typeABoxModule_typeABoxModule_act_apply (hdA : IsUngradedDGAlgebra dA)
    (hMQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hMU : U.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (n : ℕ)
    (d : Fin n → D) (φ : W → Z → M) (w' : W) (z' : Z) :
    (U.typeABoxModule (Q.typeABoxModule Mm hMQ) ((or_and_left.mpr ⟨hMU, hQU⟩).imp_right fun h =>
        Q.exists_forall_ge_typeABoxModule_act_eq_zero Mm h.1 h.2)).act n d φ w' z' =
      ((Q.boxTypeDA U hdA hQU).typeABoxModule Mm
        (Q.isLeftBounded_boxTypeDA_or U hMQ hMU hdA hQU)).act n d
          (fun p => φ p.2 p.1) (z', w') := by
  rw [typeABoxModule_act, typeABoxModule_act,
    Q.typeABoxAct_typeABoxModule_apply U Mm hdA hMQ hMU hQU]

end Module

/-! ### Associativity of three bimodules -/

section Bimodule

variable {B : Type*} [Ring B] [Algebra R B] {dB : B →ₗ[R] B} {S : Type*} {ιB : S → B} {Y : Type*}
  [Fintype Y] [DecidableEq Y] (P : TypeDAStructure dA dB ιB Y) [CharP R 2]

/-- **Associativity `(P ⊠ Q) ⊠ U = P ⊠ (Q ⊠ U)` of type `DA` bimodules.** For type `DA` bimodules
`^B P_A`, `^A Q_C` and `^C U_D`, suppose that each of the three products of two of them is finite:
`Q` is left bounded or the operations of `P` vanish from some arity on; `U` is left bounded or those
of `P` do; and `U` is left bounded or those of `Q` do. This covers every `P` when `Q` and `U` are
left bounded. Then the coefficient of `δ_n(d₁, …, dₙ)` of `(P ⊠ Q) ⊠ U` from `(y ⊗ z) ⊗ w` to
`(y' ⊗ z') ⊗ w'` is that of `P ⊠ (Q ⊠ U)` from `y ⊗ (z ⊗ w)` to `y' ⊗ (z' ⊗ w')`. Both are read on
the unit rows of the type `A` modules `B ⊠ ((P ⊠ Q) ⊠ U)` and `B ⊠ (P ⊠ (Q ⊠ U))`, which are
`((B ⊠ P) ⊠ Q) ⊠ U` and `(B ⊠ P) ⊠ (Q ⊠ U)`. -/
theorem boxTypeDACoeff_boxTypeDA (hdA : IsUngradedDGAlgebra dA) (hdB : IsUngradedDGAlgebra dB)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPU : U.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (n : ℕ)
    (d : Fin n → D) (y y' : Y) (z z' : Z) (w w' : W) :
    (P.boxTypeDA Q hdB hPQ).boxTypeDACoeff U hdB n d ((y, z), w) ((y', z'), w') =
      P.boxTypeDACoeff (Q.boxTypeDA U hdA hQU) hdB n d (y, (z, w)) (y', (z', w')) := by
  have hB := hdB.isUngradedDGRightModule
  have hPM := P.exists_forall_ge_boxModule_act_eq_zero hB
  have hPQU := or_and_left.mpr ⟨hPU, hQU⟩
  -- The identification `ψ ↦ fun (y, z) => ψ z y` of the row vectors of `(B ⊠ P) ⊠ Q` with those
  -- of `B ⊠ (P ⊠ Q)` intertwines their operations.
  let e : (Z → Y → B) →ₗ[R] Y × Z → B := (LinearEquiv.curryProdComm R B Z Y).symm.toLinearMap
  have he (ψ : Z → Y → B) : e ψ = fun p => ψ p.2 p.1 := LinearEquiv.curryProdComm_symm_apply ψ
  have hact (k : ℕ) (c : Fin k → C) (ψ : Z → Y → B) :
      ((P.boxTypeDA Q hdB hPQ).boxModule hB).act k c (e ψ) =
        e ((Q.typeABoxModule (P.boxModule hB) (hPQ.imp_right hPM)).act k c ψ) := by
    funext p
    rw [he, he]
    exact (P.typeABoxModule_boxModule_act_apply Q hdB hB hPQ k c ψ p.2 p.1).symm
  -- The unit row at `(y ⊗ z) ⊗ w` is the image of the unit row at `y ⊗ (z ⊗ w)`.
  set φ : W → Z → Y → B := fun w₀ z₀ u => Pi.single (M := fun _ : Y × (Z × W) => B) (y, (z, w)) 1
    (u, (z₀, w₀)) with hφ
  have hrow : (fun (w₀ : W) (q : Y × Z) =>
      Pi.single (M := fun _ : (Y × Z) × W => B) ((y, z), w) 1 (q, w₀)) = fun w₀ => e (φ w₀) := by
    funext w₀ q
    simp only [he, hφ, Pi.single_apply, Prod.ext_iff, and_assoc]
  rw [boxTypeDACoeff_apply, boxTypeDACoeff_apply, hrow,
    U.typeABoxAct_comp_apply _ _ e (fun k c ψ => hact k c ψ)
      (hPQU.imp_right fun h => Q.exists_forall_ge_typeABoxModule_act_eq_zero _ (hPM h.1) h.2)
      (hPQU.imp_right fun h => (P.boxTypeDA Q hdB hPQ).exists_forall_ge_boxModule_act_eq_zero hB
        (P.exists_forall_ge_boxTypeDA_coeff_eq_zero Q hdB h.1 h.2)), he]
  exact congrFun (Q.typeABoxAct_typeABoxModule_apply U (P.boxModule hB) hdA (hPQ.imp_right hPM)
    (hPU.imp_right hPM) hQU n d φ w' z') y'

/-- **Associativity over the idempotents, `(P ⊠_I Q) ⊠_I U = P ⊠_I (Q ⊠_I U)`.** For type `DA`
bimodules `^B P_A`, `^A Q_C` and `^C U_D`, with `P` and `Q` compatible with right idempotents
`idemA` and `idemC`, over orthogonal idempotents of `A` and of `C`, and with each of the three
products of two of them finite, as in `TauCeti.TypeDAStructure.boxTypeDACoeff_boxTypeDA`, the
coefficients of `(P ⊠_I Q) ⊠_I U` and `P ⊠_I (Q ⊠_I U)` agree. Both have the generators `y ⊗ z ⊗ w`
whose idempotents match over `A` and over `C`, and over the idempotents of `B` that of `y`
(`TauCeti.TypeDAStructure.boxTensorTypeDA_idem`), so they are the same type `DA` bimodule up to the
reassociation `((y, z), w) ↦ (y, (z, w))`. -/
theorem boxTensorTypeDA_boxTensorTypeDA_coeff [DecidableEq T] [DecidableEq V]
    {idemA : Y → T} {idemC : Z → V} (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hQ : Q.IsRightIdemCompatible ιC idemC)
    (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0) (hdA : IsUngradedDGAlgebra dA)
    (hdB : IsUngradedDGAlgebra dB) (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPU : U.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQU : U.IsLeftBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) (n : ℕ) (d : Fin n → D)
    {y y' : Y} {z z' : Z} {w w' : W} (hyz : idemA y = Q.idem z) (hzw : idemC z = U.idem w)
    (hyz' : idemA y' = Q.idem z') (hzw' : idemC z' = U.idem w') :
    ((P.boxTensorTypeDA Q hP hιA hdB hPQ).boxTensorTypeDA U
        (IsRightIdemCompatible.boxTensorTypeDA P hQ) hιC hdB
        ((or_and_left.mpr ⟨hPU, hQU⟩).imp_right fun h =>
          P.exists_forall_ge_boxTensorTypeDA_coeff_eq_zero Q h.1 h.2)).coeff n d
        ⟨(⟨(y, z), hyz⟩, w), hzw⟩ ⟨(⟨(y', z'), hyz'⟩, w'), hzw'⟩ =
      (P.boxTensorTypeDA (Q.boxTensorTypeDA U hQ hιC hdA hQU) hP hιA hdB
        (Q.isLeftBounded_boxTensorTypeDA_or U hPQ hPU hQ hιC hdA hQU)).coeff n d
        ⟨(y, ⟨(z, w), hzw⟩), by rwa [boxTensorTypeDA_idem]⟩
        ⟨(y', ⟨(z', w'), hzw'⟩), by rwa [boxTensorTypeDA_idem]⟩ := by
  -- Restricting `P ⊠ Q` to matching idempotents over `A` does not change the coefficients.
  have h₁ : (P.boxTensorTypeDA Q hP hιA hdB hPQ).boxTypeDACoeff U hdB n d (⟨(y, z), hyz⟩, w)
      (⟨(y', z'), hyz'⟩, w') =
      (P.boxTypeDA Q hdB hPQ).boxTypeDACoeff U hdB n d ((y, z), w) ((y', z'), w') := by
    rw [boxTensorTypeDA_eq_restrict]
    exact boxTypeDACoeff_restrict_left _ U _ hdB ((or_and_left.mpr ⟨hPU, hQU⟩).imp_right fun h =>
      P.exists_forall_ge_boxTypeDA_coeff_eq_zero Q hdB h.1 h.2) n d ⟨(y, z), hyz⟩ ⟨(y', z'), hyz'⟩
      w w'
  -- Nor does restricting `Q ⊠ U` to matching idempotents over `C`.
  have h₂ : P.boxTypeDACoeff (Q.boxTensorTypeDA U hQ hιC hdA hQU) hdB n d (y, ⟨(z, w), hzw⟩)
      (y', ⟨(z', w'), hzw'⟩) =
      P.boxTypeDACoeff (Q.boxTypeDA U hdA hQU) hdB n d (y, (z, w)) (y', (z', w')) := by
    rw [boxTensorTypeDA_eq_restrict]
    exact P.boxTypeDACoeff_restrict_right _ _ hdB (Q.isLeftBounded_boxTypeDA_or U hPQ hPU hdA hQU)
      n d y y' ⟨(z, w), hzw⟩ ⟨(z', w'), hzw'⟩
  rw [boxTensorTypeDA_coeff, boxTensorTypeDA_coeff, h₁, h₂]
  exact Q.boxTypeDACoeff_boxTypeDA U P hdA hdB hPQ hPU hQU n d y y' z z' w w'

end Bimodule

end TypeDAStructure

end TauCeti
