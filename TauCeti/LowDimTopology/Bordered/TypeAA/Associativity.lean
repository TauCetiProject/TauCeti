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
sums. They are finite under the one-sided boundedness conditions of Lipshitz–Ozsváth–Thurston.
On each side, either the type `D` structure is bounded or, for each number of inputs on the other
side, the operations of `M` vanish from some number of inputs on that side; this is what `M ⊠ N`
and `Q ⊠ M` need. When `N` is bounded only paths of `N` of bounded length contribute, so only
finitely many numbers of right inputs occur and the bounds on the left inputs can be taken
uniform over them, and symmetrically when `Q` is bounded. When neither is bounded, the vanishing
is assumed uniform in the number of inputs on the other side. Nothing in the argument uses the
structure equations of `M`, `N` or `Q` beyond the existence of the two modules.

## Main definitions

* `TauCeti.TypeDStructure.boxTypeAAModule`: the box tensor product `Q ⊠ M` of a type `D` structure
  with a type `AA` bimodule, a type `A` module over `A`.

## Main results

* `TauCeti.TypeDStructure.boxTypeAAModule_act_apply_eq_sum`: the operations of `Q ⊠ M` as sums
  over the paths of `Q`.
* `TauCeti.TypeDStructure.boxTypeAAModule_act_eq_zero`: `Q ⊠ M` has no operation with `n` left
  inputs when `M` has none with `n` right inputs.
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

/-- Under either uniform boundedness condition on the side of `N`, the path sums along `N` of the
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

/-- The differential `op ∘ (op ∘ dA ∘ unop) ∘ unop` of `Aᵐᵒᵖᵐᵒᵖ` is `dA` read through
`AlgEquiv.opOp`. -/
private theorem conj_conj_opOp (dA : A →ₗ[R] A) (a : A) :
    (opLinearEquiv R).conj ((opLinearEquiv R).conj dA) ((AlgEquiv.opOp R A).toAlgHom a) =
      (AlgEquiv.opOp R A).toAlgHom (dA a) := by
  simp only [LinearEquiv.conj_apply_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.opOp_apply,
    coe_opLinearEquiv_symm, coe_opLinearEquiv, unop_op]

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

/-- The box tensor product `Q ⊠ M` has no operation with `n` left inputs when `M` has none with
`n` right inputs. -/
theorem boxTypeAAModule_act_eq_zero (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
    (Mm : UngradedAInfinityBimodule dB dA M)
    (h : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0) {n : ℕ}
    (hn : ∀ k, Mm.act k n = 0) : (Q.boxTypeAAModule Mm h).act n = 0 := by
  refine MultilinearMap.ext fun a => ?_
  rw [boxTypeAAModule_act, Q.typeAABoxAct_eq_zero Mm.opposite (K := 0) (fun k _ c => by
    rw [Mm.opposite.matrixAct_eq_zero_of_act_eq_zero Y (Mm.opposite_act_eq_zero (hn k)),
      zero_apply, zero_apply]) fun k hk => absurd hk k.not_lt_zero, zero_apply, zero_apply]

section Associativity

variable (N : TypeDStructure dA ι X) (Q : TypeDStructure ((opLinearEquiv R).conj dB) ιB Y)
  (Mm : UngradedAInfinityBimodule dB dA M)

/-- Under either uniform boundedness condition on the side of `N`, the paths of `N` of length at
least some `K` contribute neither to `(Q ⊠ M) ⊠ N` nor to the operations of `M ⊠ N`. -/
private theorem exists_bound_of_uniform_right
    (hQ : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hN : N.IsBounded ∨ ∃ K, ∀ i n, K ≤ n → Mm.act i n = 0) :
    ∃ K, (∀ n, K ≤ n → ((Q.boxTypeAAModule Mm hQ).matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ n, K ≤ n → ∀ i (b : Fin i → B), (Mm.matrixAct X i n b fun _ => N.coeff) = 0 := by
  obtain ⟨K₁, hK₁⟩ := exists_matrixAct_eq_zero_of_uniform N Mm hN
  rcases hN with hN | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := hN.exists_matrixAct_eq_zero
    exact ⟨max K K₁, fun n hn => hK _ n (by omega), fun n hn => hK₁ n (by omega)⟩
  · refine ⟨max K K₁, fun n hn => ?_, fun n hn => hK₁ n (by omega)⟩
    rw [(Q.boxTypeAAModule Mm hQ).matrixAct_eq_zero_of_act_eq_zero X
      (Q.boxTypeAAModule_act_eq_zero Mm hQ fun k => hK k n (by omega)), zero_apply]

/-- Under either uniform boundedness condition on the side of `Q`, the paths of `Q` of length at
least some `K` contribute neither to `(M ⊠ N) ⊠ Q` nor to the operations of `Q ⊠ M`. -/
private theorem exists_bound_of_uniform_left
    (hN : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hQ : Q.IsBounded ∨ ∃ K, ∀ k n, K ≤ k → Mm.act k n = 0) :
    ∃ K, (∀ k, K ≤ k → ((N.typeAABoxModule Mm hN).matrixAct Y k fun _ => Q.coeff) = 0) ∧
      ∀ k, K ≤ k → ∀ j (c : Fin j → Aᵐᵒᵖ),
        (Mm.opposite.matrixAct Y j k c fun _ => Q.coeff) = 0 := by
  obtain ⟨K₂, hK₂⟩ := exists_matrixAct_eq_zero_of_uniform Q Mm.opposite
    (hQ.imp_right fun ⟨K, hK⟩ => ⟨K, fun j k hk => Mm.opposite_act_eq_zero (hK k j hk)⟩)
  rcases hQ with hQ | ⟨K, hK⟩
  · obtain ⟨K, hK⟩ := hQ.exists_matrixAct_eq_zero
    exact ⟨max K K₂, fun k hk => hK _ k (by omega), fun k hk => hK₂ k (by omega)⟩
  · refine ⟨max K K₂, fun k hk => ?_, fun k hk => hK₂ k (by omega)⟩
    rw [(N.typeAABoxModule Mm hN).matrixAct_eq_zero_of_act_eq_zero Y
      (N.typeAABoxModule_act_eq_zero Mm hN fun n => hK k n (by omega)), zero_apply]

/-- If the paths of `N` of length at least `Kb` contribute to no operation of `M`, and for each
number of right inputs the operations of `M` vanish from some number of left inputs on, then the
paths of `Q` of length at least some `K` contribute neither to `(M ⊠ N) ⊠ Q` nor, for fewer than
`Kb` right inputs, to the operations of `Q ⊠ M`. -/
private theorem exists_bound_left_of_bound_right
    (hN : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hQ : ∀ j, ∃ K, ∀ k, K ≤ k → Mm.act k j = 0) {Kb : ℕ}
    (hKb : ∀ n, Kb ≤ n → ∀ i (b : Fin i → B), (Mm.matrixAct X i n b fun _ => N.coeff) = 0) :
    ∃ K, (∀ k, K ≤ k → ((N.typeAABoxModule Mm hN).matrixAct Y k fun _ => Q.coeff) = 0) ∧
      ∀ j < Kb, ∀ k, K ≤ k → ∀ c : Fin j → Aᵐᵒᵖ,
        (Mm.opposite.matrixAct Y j k c fun _ => Q.coeff) = 0 := by
  -- One bound for the finitely many numbers `j < Kb` of right inputs.
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset (range Kb)).mpr fun j _ => Filter.eventually_atTop.mpr (hQ j))
  refine ⟨K, fun k hk => ?_, fun j hj k hk c => ?_⟩
  · rw [(N.typeAABoxModule Mm hN).matrixAct_eq_zero_of_act_eq_zero Y
      (MultilinearMap.ext fun c => ?_), zero_apply]
    rw [typeAABoxModule_act, N.typeAABoxAct_eq_zero Mm (fun n hn b => hKb n hn k b)
      fun n hn => hK k hk n (mem_range.mpr hn), zero_apply, zero_apply]
  · rw [Mm.opposite.matrixAct_eq_zero_of_act_eq_zero Y
      (Mm.opposite_act_eq_zero (hK k hk j (mem_range.mpr hj))), zero_apply, zero_apply]

/-- If the paths of `Q` of length at least `Ka` contribute to no operation of the opposite
bimodule, and for each number of left inputs the operations of `M` vanish from some number of right
inputs on, then the paths of `N` of length at least some `K` contribute neither to `(Q ⊠ M) ⊠ N`
nor, for fewer than `Ka` left inputs, to the operations of `M ⊠ N`. -/
private theorem exists_bound_right_of_bound_left
    (hQ : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hN : ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) {Ka : ℕ}
    (hKa : ∀ k, Ka ≤ k → ∀ j (c : Fin j → Aᵐᵒᵖ),
      (Mm.opposite.matrixAct Y j k c fun _ => Q.coeff) = 0) :
    ∃ K, (∀ n, K ≤ n → ((Q.boxTypeAAModule Mm hQ).matrixAct X n fun _ => N.coeff) = 0) ∧
      ∀ i < Ka, ∀ n, K ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0 := by
  -- One bound for the finitely many numbers `i < Ka` of left inputs.
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset (range Ka)).mpr fun i _ => Filter.eventually_atTop.mpr (hN i))
  refine ⟨K, fun n hn => ?_, fun i hi n hn b => ?_⟩
  · rw [(Q.boxTypeAAModule Mm hQ).matrixAct_eq_zero_of_act_eq_zero X
      (MultilinearMap.ext fun a => ?_), zero_apply]
    rw [boxTypeAAModule_act, Q.typeAABoxAct_eq_zero Mm.opposite (fun k hk c => hKa k hk n c)
      fun k hk => Mm.opposite_act_eq_zero (hK n hn k (mem_range.mpr hk)), zero_apply, zero_apply]
  · rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn i (mem_range.mpr hi)), zero_apply,
      zero_apply]

/-- Under the boundedness conditions of the associativity theorem, there are bounds `Ka` on the
lengths of the paths of `Q` and `Kb` on those of `N` beyond which no path contributes to
`(M ⊠ N) ⊠ Q` or `(Q ⊠ M) ⊠ N`, nor, on the paths of the other one within its bound, to the
operations of `M ⊠ N` or `Q ⊠ M`. -/
private theorem exists_bounds
    (hN : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hQ : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hNQ : N.IsBounded ∨ Q.IsBounded ∨
      (∃ K, ∀ i n, K ≤ n → Mm.act i n = 0) ∧ ∃ K, ∀ n j, K ≤ n → Mm.act n j = 0) :
    ∃ Ka Kb, (∀ k, Ka ≤ k → ((N.typeAABoxModule Mm hN).matrixAct Y k fun _ => Q.coeff) = 0) ∧
      (∀ n, Kb ≤ n → ((Q.boxTypeAAModule Mm hQ).matrixAct X n fun _ => N.coeff) = 0) ∧
      (∀ i < Ka, ∀ n, Kb ≤ n → ∀ b : Fin i → B, (Mm.matrixAct X i n b fun _ => N.coeff) = 0) ∧
      ∀ j < Kb, ∀ k, Ka ≤ k → ∀ c : Fin j → Aᵐᵒᵖ,
        (Mm.opposite.matrixAct Y j k c fun _ => Q.coeff) = 0 := by
  rcases hNQ with hNb | hQb | ⟨hNu, hQu⟩
  · obtain ⟨Kb, h₂, h₃⟩ := exists_bound_of_uniform_right N Q Mm hQ (Or.inl hNb)
    rcases id hQ with hQb | hQa
    · obtain ⟨Ka, h₁, h₄⟩ := exists_bound_of_uniform_left N Q Mm hN (Or.inl hQb)
      exact ⟨Ka, Kb, h₁, h₂, fun i _ n hn => h₃ n hn i, fun j _ k hk => h₄ k hk j⟩
    · obtain ⟨Ka, h₁, h₄⟩ := exists_bound_left_of_bound_right N Q Mm hN hQa h₃
      exact ⟨Ka, Kb, h₁, h₂, fun i _ n hn => h₃ n hn i, h₄⟩
  · obtain ⟨Ka, h₁, h₄⟩ := exists_bound_of_uniform_left N Q Mm hN (Or.inl hQb)
    rcases id hN with hNb | hNa
    · obtain ⟨Kb, h₂, h₃⟩ := exists_bound_of_uniform_right N Q Mm hQ (Or.inl hNb)
      exact ⟨Ka, Kb, h₁, h₂, fun i _ n hn => h₃ n hn i, fun j _ k hk => h₄ k hk j⟩
    · obtain ⟨Kb, h₂, h₃⟩ := exists_bound_right_of_bound_left N Q Mm hQ hNa h₄
      exact ⟨Ka, Kb, h₁, h₂, h₃, fun j _ k hk => h₄ k hk j⟩
  · obtain ⟨Kb, h₂, h₃⟩ := exists_bound_of_uniform_right N Q Mm hQ (Or.inr hNu)
    obtain ⟨Ka, h₁, h₄⟩ := exists_bound_of_uniform_left N Q Mm hN
      (Or.inr (hQu.imp fun _ hK k n => hK k n))
    exact ⟨Ka, Kb, h₁, h₂, fun i _ n hn => h₃ n hn i, fun j _ k hk => h₄ k hk j⟩

/-- **Associativity of the box tensor products of a type `AA` bimodule**,
`(M ⊠ N) ⊠ Q = (Q ⊠ M) ⊠ N`. Let `M` be a type `AA` bimodule `_B M_A`, `N` a type `D` structure
over `A` and `Q` a type `D` structure over `Bᵐᵒᵖ`. Suppose that `M ⊠ N` is defined (`N` is bounded
or, for each number of left inputs, the operations of `M` vanish from some number of right inputs
on) and so is `Q ⊠ M` (`Q` is bounded or, for each number of right inputs, the operations of `M`
vanish from some number of left inputs on), and that `N` or `Q` is bounded, or else that both
vanishings are uniform in the number of inputs on the other side. Then the box tensor differential
of `M ⊠ N` with `Q`, on the arrays `φ : Y → X → M`, is the box tensor differential of `Q ⊠ M` with
`N` on the transposed arrays `X → Y → M`. -/
theorem typeABoxDifferential_typeAABoxModule
    (hN : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hQ : Q.IsBounded ∨ ∀ j, ∃ K, ∀ n, K ≤ n → Mm.act n j = 0)
    (hNQ : N.IsBounded ∨ Q.IsBounded ∨
      (∃ K, ∀ i n, K ≤ n → Mm.act i n = 0) ∧ ∃ K, ∀ n j, K ≤ n → Mm.act n j = 0)
    (φ : Y → X → M) :
    Q.typeABoxDifferential (N.typeAABoxModule Mm hN) φ =
      Function.swap (N.typeABoxDifferential (Q.boxTypeAAModule Mm hQ) (Function.swap φ)) := by
  -- The paths of `Q` of length at least `Ka`, and those of `N` of length at least `Kb`, do not
  -- contribute to either side.
  obtain ⟨Ka, Kb, h₁, h₂, h₃, h₄⟩ := exists_bounds N Q Mm hN hQ hNQ
  funext y' x'
  -- The operation of `M` along a path `y` of `Q` ending at `y'` and a path `x` of `N` ending at
  -- `x'`; both sides are its sum over all such pairs of paths, in the two orders.
  let F (k : ℕ) (y : Fin (k + 1) → Y) (n : ℕ) (x : Fin (n + 1) → X) : M :=
    if y (Fin.last k) = y' ∧ x (Fin.last n) = x' then
      Mm.act k n (fun l => unop (Q.coeff (y (Fin.rev l).castSucc) (y (Fin.rev l).succ)))
        (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (y 0) (x 0))
    else 0
  have hl : Q.typeABoxDifferential (N.typeAABoxModule Mm hN) φ y' x' =
      ∑ k ∈ range Ka, ∑ y, ∑ n ∈ range Kb, ∑ x, F k y n x := by
    rw [Q.typeABoxDifferential_apply_eq_sum _ h₁, Finset.sum_apply]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [apply_ite (fun f : X → M => f x'), typeAABoxModule_act,
      N.typeAABoxAct_apply_eq_sum Mm (h₃ k (mem_range.mp hk))]
    by_cases hy : y (Fin.last k) = y' <;> simp [F, hy]
  have hr : Function.swap (N.typeABoxDifferential (Q.boxTypeAAModule Mm hQ) (Function.swap φ))
      y' x' = ∑ n ∈ range Kb, ∑ x, ∑ k ∈ range Ka, ∑ y, F k y n x := by
    rw [Function.swap, N.typeABoxDifferential_apply_eq_sum _ h₂, Finset.sum_apply]
    refine sum_congr rfl fun n hn => ?_
    rw [Finset.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [apply_ite (fun f : Y → M => f y'),
      Q.boxTypeAAModule_act_apply_eq_sum Mm hQ (h₄ n (mem_range.mp hn))]
    by_cases hx : x (Fin.last n) = x' <;> simp [F, hx, Function.swap]
  -- Gather the paths of `Q`, and those of `N`, into single sums over pairs (length, path), and
  -- exchange these two sums.
  have hQ' (G : (k : ℕ) → (Fin (k + 1) → Y) → M) :
      ∑ k ∈ range Ka, ∑ y, G k y =
        ∑ p ∈ (range Ka).sigma fun k => (univ : Finset (Fin (k + 1) → Y)), G p.1 p.2 :=
    sum_sigma' _ _ _
  have hN' (G : (n : ℕ) → (Fin (n + 1) → X) → M) :
      ∑ n ∈ range Kb, ∑ x, G n x =
        ∑ q ∈ (range Kb).sigma fun n => (univ : Finset (Fin (n + 1) → X)), G q.1 q.2 :=
    sum_sigma' _ _ _
  simp only [hl, hr, hQ', hN']
  exact sum_comm

end Associativity

end TypeDStructure

end TauCeti
