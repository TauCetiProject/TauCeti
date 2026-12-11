/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Opposite
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Restriction.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD

/-!
# Associativity of the box tensor products of a type `AA` bimodule

Let `Y₁` be a bordered three-manifold with two boundary components, parametrized by `Z₁` and `Z₂`,
and let `Y₂` and `Y₃` be bordered three-manifolds with boundaries `-Z₂` and `-Z₁`. Gluing all three
gives a closed three-manifold, and gluing `Y₂` first or `Y₃` first gives the same one. The
bordered invariants reflect this as the associativity

`(M ⊠ N) ⊠ Q = (Q ⊠ M) ⊠ N`

of box tensor products, for the type `AA` bimodule `M` of `Y₁` and the type `D` structures `N` of
`Y₂` and `Q` of `Y₃`. Here `M` is an ungraded `A∞` bimodule `_B M_A`
(`TauCeti.UngradedAInfinityBimodule`), with `A` the algebra of `Z₂` and `B` the opposite of the
algebra of `Z₁`, `N` is a type `D` structure over `A` and `Q` a type `D` structure over `Bᵐᵒᵖ`.

* `M ⊠ N` is the type `A` module over `Bᵐᵒᵖ` of
  `TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD` (`TauCeti.TypeDStructure.typeAABoxModule`),
  its operations twisting the right action of `M` by the coefficient matrix of `N`.
* `Q ⊠ M` is the type `A` module over `A` (`TauCeti.TypeDStructure.boxTypeAAModule`), with
  `m_{n+1}(φ, a₁, …, aₙ) = ∑_k (m_{k,1,n} ⊗ 1)(δ^k_Q, φ, a₁, …, aₙ)`: its operations twist the left
  action of `M` by the coefficient matrix of `Q`. It is built from the same construction applied to
  the opposite bimodule `_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}` (`TauCeti.UngradedAInfinityBimodule.opposite`), whose
  box tensor product with `Q` is a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A` through `AlgEquiv.opOp`
  (`TauCeti.UngradedAInfinityRightModule.restrictScalars`).

In a basis of generators `Y` of `Q` and `X` of `N`, both chain complexes are spanned by the arrays
`φ : Y → X → M`, and both differentials are the doubly twisted operation

`∂ φ (y', x') = ∑ m_{k,1,n}(δ_Q-path, φ y₀ x₀, δ_N-path)`,

summed over the paths `y₀ → ⋯ → y_k = y'` of generators of `Q` and `x₀ → ⋯ → xₙ = x'` of
generators of `N`, the coefficients of `Q` read in reverse and unopposed. On the left the sum over
the paths of `N` is taken first, inside the operations of `M ⊠ N`; on the right the sum over the
paths of `Q`. Associativity
(`TauCeti.TypeDStructure.typeABoxDifferential_typeAABoxModule`) is the exchange of the two finite
sums. They are finite under the one-sided boundedness conditions of Lipshitz–Ozsváth–Thurston: on
each side, either the type `D` structure is bounded or the operations of `M` vanish from some number
of inputs on that side, uniformly in the number of inputs on the other side. Nothing in the
argument uses the structure equations of `M`, `N` or `Q` beyond the existence of the two modules.

## Main definitions

* `TauCeti.TypeDStructure.boxTypeAAModule`: the box tensor product `Q ⊠ M` of a type `D` structure
  with a type `AA` bimodule, a type `A` module over `A`.

## Main results

* `TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`: the operations of `Q ⊠ M` as sums
  over the paths of `Q`.
* `TauCeti.TypeDStructure.typeABoxDifferential_typeAABoxModule`: associativity,
  `(M ⊠ N) ⊠ Q = (Q ⊠ M) ⊠ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `AA` bimodules with type `D` structures, their boundedness
  hypotheses, and the associativity of box tensor products).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {X : Type*} [Fintype X] [DecidableEq X] {S' : Type*} {ιB : S' → Bᵐᵒᵖ} {Y : Type*} [Fintype Y]
  [DecidableEq Y]

/-- The box tensor product `M ⊠ N` has no operation with `k` left inputs when `M` has none with
`k` left inputs. -/
private theorem typeAABoxModule_act_eq_zero (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) {k : ℕ}
    (hk : ∀ n, Mm.act k n = 0) : (N.typeAABoxModule Mm h).act k = 0 := by
  refine MultilinearMap.ext fun c => LinearMap.ext fun φ => funext fun z => ?_
  rw [typeAABoxModule_act, N.typeAABoxAct_apply_eq_sum_of_act_eq_zero Mm (K := 0)
    fun n _ => hk n]
  simp

/-- Under either boundedness condition on the side of `N`, the path sums along `N` of the
operations of `M` vanish from some length on, whatever the left inputs. -/
private theorem exists_matrixAct_eq_zero_of_uniform (N : TypeDStructure dA ι X)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (hN : N.IsBounded ∨ ∃ K, ∀ i n, K ≤ n → Mm.act i n = 0) :
    ∃ K, ∀ n, K ≤ n → ∀ i (b : Fin i → B), (Mm.matrixAct X i n b fun _ => N.coeff) = 0 := by
  rcases hN with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
    exact ⟨K, fun n hn i b => by
      rw [Mm.matrixAct_apply_eq]
      exact N.ungradedMatrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl⟩
  · exact ⟨K, fun n hn i b => by
      rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK i n hn), zero_apply, zero_apply]⟩

/-- Under either boundedness condition on the side of `Q`, the operations of `M ⊠ N` vanish along
the coefficient matrix of `Q` from some arity on. -/
private theorem exists_typeAABoxModule_matrixAct_eq_zero (N : TypeDStructure dA ι X)
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hQ : Q.IsBounded ∨ ∃ K, ∀ k n, K ≤ k → Mm.act k n = 0) :
    ∃ K, ∀ k, K ≤ k → ((N.typeAABoxModule Mm h).matrixAct Y k fun _ => Q.coeff) = 0 := by
  rcases hQ with hQ | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := hQ.exists_matrixAct_eq_zero
    exact ⟨K, fun k hk => hK _ k hk⟩
  · exact ⟨K, fun k hk => by
      rw [(N.typeAABoxModule Mm h).matrixAct_eq_zero_of_act_eq_zero Y
        (N.typeAABoxModule_act_eq_zero Mm h fun n => hK k n hk), zero_apply]⟩

/-- The differential `op ∘ (op ∘ dA ∘ unop) ∘ unop` of `Aᵐᵒᵖᵐᵒᵖ` is `dA` read through
`AlgEquiv.opOp`. -/
private theorem conj_conj_opOp (dA : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj dA) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (dA a) :=
  (rfl)

/-- **The box tensor product of a type `D` structure with a type `AA` bimodule.** Let `M` be a
type `AA` bimodule `_B M_A` and `Q` a type `D` structure over `Bᵐᵒᵖ`, and suppose that `Q` is
bounded or that, for each number of right inputs, the operations of `M` vanish from some number of
left inputs on. Then the row vectors `Y → M` form an `A∞` right module `Q ⊠ M` over `A`, with
`m_{n+1}(φ, a₁, …, aₙ) = ∑_k (m_{k,1,n} ⊗ 1)(δ^k_Q, φ, a₁, …, aₙ)`, the coefficients of `Q` read in
reverse and unopposed (`TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`). It is the box
tensor product `TauCeti.TypeDStructure.typeAABoxModule` of `Q` with the opposite bimodule
`_{Aᵐᵒᵖ} M_{Bᵐᵒᵖ}`, a module over `Aᵐᵒᵖᵐᵒᵖ`, read over `A`. -/
noncomputable def boxTypeAAModule (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) :
    UngradedAInfinityRightModule dA (Y → M) :=
  (Q.typeAABoxModule Mm.opposite (h.imp_right fun h j => (h j).imp fun _ hK n hn =>
    Mm.opposite_act_eq_zero (hK n hn))).restrictScalars (AlgEquiv.opOp R A).toAlgHom
      (conj_conj_opOp dA)

/-- The operation `m_{n+1}(·, a₁, …, aₙ)` of `Q ⊠ M` is the operation of the box tensor product of
`Q` with the opposite bimodule on the left inputs `op aₙ, …, op a₁`. -/
@[simp]
theorem boxTypeAAModule_act (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) (n : ℕ) (a : Fin n → A) :
    (Q.boxTypeAAModule Mm h).act n a =
      Q.typeAABoxAct Mm.opposite n fun l => op (a (Fin.rev l)) := by
  simp only [boxTypeAAModule, UngradedAInfinityRightModule.restrictScalars_act,
    typeAABoxModule_act, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply, unop_op]

/-- **The operations of `Q ⊠ M` as sums over paths.** When the operations of the matrix bimodule of
the opposite bimodule vanish along the coefficient matrix of `Q` for `k ≥ K`, the `z`-component of
`m_{n+1}(φ, a₁, …, aₙ)` is the sum, over the paths `y₀ → ⋯ → y_k = z` of length `k < K`, of
`m_{k,1,n}(unop δ_{k-1}, …, unop δ₀, φ y₀, a₁, …, aₙ)`, where `δₗ = δ yₗ yₗ₊₁` are the coefficients
of `Q` along the path. -/
theorem boxTypeAAModule_act_apply_eq_sum (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n K : ℕ}
    (hK : ∀ k, K ≤ k → ∀ c : Fin n → Aᵐᵒᵖ, (Mm.opposite.matrixAct Y n k c fun _ => Q.coeff) = 0)
    (a : Fin n → A) (φ : Y → M) (z : Y) :
    (Q.boxTypeAAModule Mm h).act n a φ z = ∑ k ∈ range K, ∑ y : Fin (k + 1) → Y,
      if y (Fin.last k) = z then
        Mm.act k n (fun l => unop (Q.coeff (y (Fin.rev l).castSucc) (y (Fin.rev l).succ))) a
          (φ (y 0))
      else 0 := by
  rw [boxTypeAAModule_act, Q.typeAABoxAct_apply_eq_sum Mm.opposite hK]
  simp only [UngradedAInfinityBimodule.opposite_act, Fin.rev_rev, unop_op]

/-- Under either boundedness condition on the side of `N`, the operations of `Q ⊠ M` vanish along
the coefficient matrix of `N` from some arity on. -/
private theorem exists_boxTypeAAModule_matrixAct_eq_zero (N : TypeDStructure dA ι X)
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hN : N.IsBounded ∨ ∃ K, ∀ i n, K ≤ n → Mm.act i n = 0) :
    ∃ K, ∀ n, K ≤ n → ((Q.boxTypeAAModule Mm h).matrixAct X n fun _ => N.coeff) = 0 := by
  rcases hN with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
    exact ⟨K, fun n hn => hK _ n hn⟩
  · refine ⟨K, fun n hn => ?_⟩
    have hact : (Q.boxTypeAAModule Mm h).act n = 0 := by
      refine MultilinearMap.ext fun a => LinearMap.ext fun φ => funext fun z => ?_
      rw [boxTypeAAModule_act, Q.typeAABoxAct_apply_eq_sum_of_act_eq_zero Mm.opposite (K := 0)
        fun k _ => Mm.opposite_act_eq_zero (hK k n hn)]
      simp
    rw [(Q.boxTypeAAModule Mm h).matrixAct_eq_zero_of_act_eq_zero X hact,
      zero_apply]

/-- **Associativity of the box tensor products of a type `AA` bimodule**,
`(M ⊠ N) ⊠ Q = (Q ⊠ M) ⊠ N`. Let `M` be a type `AA` bimodule `_B M_A`, `N` a type `D` structure
over `A` and `Q` a type `D` structure over `Bᵐᵒᵖ`. Suppose that `N` is bounded or that the
operations of `M` vanish from some number of right inputs on, uniformly in the number of left
inputs, and that `Q` is bounded or that the operations of `M` vanish from some number of left inputs
on, uniformly in the number of right inputs. Then the box tensor differential of `M ⊠ N` with `Q`,
on the arrays `φ : Y → X → M`, is the box tensor differential of `Q ⊠ M` with `N` on the
transposed arrays `X → Y → M`. -/
theorem typeABoxDifferential_typeAABoxModule (N : TypeDStructure dA ι X)
    (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y) (Mm : UngradedAInfinityBimodule dB dA M)
    (hN : N.IsBounded ∨ ∃ K, ∀ i n, K ≤ n → Mm.act i n = 0)
    (hQ : Q.IsBounded ∨ ∃ K, ∀ n j, K ≤ n → Mm.act n j = 0) (φ : Y → X → M) :
    Q.typeABoxDifferential (N.typeAABoxModule Mm (hN.imp_right fun ⟨K, hK⟩ i => ⟨K, hK i⟩)) φ =
      Function.swap (N.typeABoxDifferential (Q.boxTypeAAModule Mm
        (hQ.imp_right fun ⟨K, hK⟩ j => ⟨K, fun n hn => hK n j hn⟩)) (Function.swap φ)) := by
  set hN' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0 :=
    hN.imp_right fun ⟨K, hK⟩ i => ⟨K, hK i⟩
  set hQ' : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0 :=
    hQ.imp_right fun ⟨K, hK⟩ j => ⟨K, fun n hn => hK n j hn⟩
  -- The bounds on the lengths of the paths of `N` and of `Q` that contribute to the four sums.
  obtain ⟨K₁, hK₁⟩ := exists_matrixAct_eq_zero_of_uniform N Mm hN
  obtain ⟨K₂, hK₂⟩ := exists_matrixAct_eq_zero_of_uniform Q Mm.opposite
    (hQ.imp_right fun ⟨K, hK⟩ => ⟨K, fun j n hn => Mm.opposite_act_eq_zero (hK n j hn)⟩)
  obtain ⟨K₃, hK₃⟩ := exists_typeAABoxModule_matrixAct_eq_zero N Q Mm hN' hQ
  obtain ⟨K₄, hK₄⟩ := exists_boxTypeAAModule_matrixAct_eq_zero N Q Mm hQ' hN
  set K := max (max K₁ K₂) (max K₃ K₄)
  have hKN (i : ℕ) : ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0 :=
    fun n hn b => hK₁ n (by omega) i b
  have hKQ (j : ℕ) : ∀ k, K ≤ k → ∀ c : Fin j → Aᵐᵒᵖ,
      (Mm.opposite.matrixAct Y j k c fun _ => Q.coeff) = 0 :=
    fun k hk c => hK₂ k (by omega) j c
  funext y' x'
  -- Both sides are the sum, over the paths of `Q` ending at `y'` and the paths of `N` ending at
  -- `x'`, of the operations of `M` along the two paths.
  rw [Function.swap, Q.typeABoxDifferential_apply_eq_sum _ (K := K) fun k hk => hK₃ k (by omega),
    N.typeABoxDifferential_apply_eq_sum _ (K := K) fun n hn => hK₄ n (by omega)]
  simp only [Finset.sum_apply, apply_ite (fun f : X → M => f x'),
    apply_ite (fun f : Y → M => f y'), Pi.zero_apply,
    typeAABoxModule_act, N.typeAABoxAct_apply_eq_sum Mm (hKN _),
    Q.boxTypeAAModule_act_apply_eq_sum Mm _ (hKQ _), ite_sum_zero]
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_lhs => enter [2, k]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> rfl

end TypeDStructure

end TauCeti
