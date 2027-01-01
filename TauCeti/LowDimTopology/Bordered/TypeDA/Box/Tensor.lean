/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Bounded
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Identity
import TauCeti.Data.Fin.Cast
import TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Identity.Basic

/-!
# The box tensor product of type `DA` bimodules over the idempotents

Gluing two bordered three-manifolds with two boundary components along one boundary component
gives a bordered three-manifold whose type `DA` bimodule is the box tensor product `P ⊠_I Q` of
theirs over the idempotents of the algebra of the glued boundary. The box tensor product `P ⊠ Q`
of `TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA` is taken over `R` on all the generator pairs
`y ⊗ z`; this file passes to the tensor product over the idempotents, proves that the identity
bimodule is a left unit for it, and a right unit for the bimodules balanced over the idempotents,
and proves the associativity `(P ⊠_I Q) ⊠_I N = P ⊠_I (Q ⊠_I N)` for a type `D` structure `N`.

Let `^B P_A` and `^A Q_C` be type `DA` bimodules (`TauCeti.TypeDAStructure`) over ungraded
differential algebras and a ring of characteristic two, with `Q` left bounded
(`TauCeti.TypeDAStructure.IsLeftBounded`) or the operations of `P` vanishing from some arity on.
Suppose that each generator `y` of `P` lies on the right in the summand of an idempotent
`ιA (idemA y)` of `A`, the operations of `P` being right linear over these idempotents
(`TauCeti.TypeDAStructure.IsRightIdemCompatible`), and that the idempotents of `A` are orthogonal.
Each generator `z` of `Q` lies on the left in the summand of its idempotent `ιA (Q.idem z)`.

* **Closure.** The operations of `P ⊠ Q` never lead from a generator `(y, z)` with matching
  idempotents `idemA y = Q.idem z` to one without
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_isRightIdemCompatible`): the last input of
  an operation of `P` comes from an operation of `Q` ending at `z'`, which lies in
  `A * ιA (Q.idem z')`, and `ιA (idemA y')` annihilates it on the right.
* **The box tensor product over the idempotents.** Hence the matching generators span a type `DA`
  bimodule `^B (P ⊠_I Q)_C`, the restriction (`TauCeti.TypeDAStructure.restrict`) of `P ⊠ Q`
  (`TauCeti.TypeDAStructure.boxTensorTypeDA`). The other elementary tensors vanish in the tensor
  product over the idempotents. Its operations vanish from some arity on when those of `P` and
  `Q` do (`TauCeti.TypeDAStructure.exists_forall_ge_boxTensorTypeDA_coeff_eq_zero`), so that it
  can be paired again over `R`. If `Q` is compatible with right idempotents `idemC` of `C`, so is
  `P ⊠_I Q` (`TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTensorTypeDA`, from
  `TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTypeDA` and
  `TauCeti.TypeDAStructure.IsRightIdemCompatible.restrict`), so that it can also be paired again
  over the idempotents of `C`.
* **The left identity law.** For the identity bimodule `[I]` of `A`
  (`TauCeti.TypeDAStructure.identity`), whose idempotents are orthogonal cycles summing to `1`,
  the coefficient of `[I] ⊠ Q` from `(s, z)` to `(s', z')` is the coefficient of `Q` from `z` to
  `z'` when `s` and `s'` are the idempotents of `z` and `z'`, and zero otherwise
  (`TauCeti.TypeDAStructure.boxTypeDACoeff_identity`). So `[I] ⊠_I Q` is `Q`: its generators are
  the pairs `(idem z, z)`, and `p ↦ p.1.2` carries its idempotents and operations to those of `Q`
  (`TauCeti.TypeDAStructure.boxTensorTypeDA_identity_idem`,
  `TauCeti.TypeDAStructure.boxTensorTypeDA_identity_coeff`).
* **The right identity law.** On the other side, only the operation `δ¹₂` of `[I]` feeds `P`, one
  input at a time, so the coefficient of `P ⊠ [I]` from `(y, s)` to `(y', s')` is the sum, over the
  paths `s = w₀, w₁, …, wₙ = s'` of idempotents, of the coefficient of `P` on the inputs
  `ιA wᵢ₋₁ * cᵢ * ιA wᵢ` (`TauCeti.TypeDAStructure.boxTypeDACoeff_identity_right`). As `[I]` is left
  bounded, this holds for every `P`, with operations in any number of arities. When the operations
  of `P` are moreover balanced over the idempotents (`TauCeti.TypeDAStructure.IsIdemBalanced`), as
  maps out of `P ⊗_I A ⊗_I ⋯ ⊗_I A` are, this sum collapses to the coefficient of `P` on `c₁, …, cₙ`
  on the generators `(y, idemA y)`. So `P ⊠_I [I]` is `P`: `p ↦ p.1.1` carries its idempotents
  (`TauCeti.TypeDAStructure.boxTensorTypeDA_idem`) and its operations
  (`TauCeti.TypeDAStructure.boxTensorTypeDA_identity_right_coeff`) to those of `P`. Compatibility
  with the right idempotents constrains only the last input, while the paths of idempotents pass
  between every two consecutive inputs; balancing handles those.
* **Coefficients of `(P ⊠_I Q) ⊠ N` and `P ⊠ (Q ⊠_I N)` on matching generators.** For a type `D`
  structure `N` over `C` and `Q` compatible with right idempotents `idemC` of `C`, the coefficient
  of `(P ⊠_I Q) ⊠ N` from `((y, z), x)` to `((y', z'), x')` is the coefficient of `P ⊠ (Q ⊠_I N)`
  from `(y, (z, x))` to `(y', (z', x'))`, when `idemC z = N.idem x` and `idemC z' = N.idem x'`
  (`TauCeti.TypeDAStructure.boxCoeff_boxTensorTypeDA`). The pairing `(P ⊠_I Q) ⊠ N` is taken over
  `R`, so it also has generators `((y, z), x)` whose idempotents do not match over `C`; these are
  not compared. This is the associativity `(P ⊠ Q) ⊠ N = P ⊠ (Q ⊠ N)` of
  `TauCeti.TypeDAStructure.boxCoeff_boxTypeDA`, read on the generators with matching idempotents:
  the iterates of a restricted type `D` structure between such generators are those of the whole
  structure (`TauCeti.TypeDStructure.iteratedCoeff_restrict`).
* **Associativity over the idempotents.** Both `(P ⊠_I Q) ⊠_I N` and `P ⊠_I (Q ⊠_I N)` have the
  generators `y ⊗ z ⊗ x` whose idempotents match over `A` and over `C`, identified by the
  reassociation `((y, z), x) ↦ (y, (z, x))` (`TauCeti.TypeDAStructure.boxTensorGeneratorsAssoc`).
  Under it the two type `D` structures over `B` coincide
  (`TauCeti.TypeDAStructure.reindex_boxTensorTypeD_boxTensorTypeDA`): they have the idempotents of
  `P`, and their coefficients are those compared above. Each pair of factors is asked for a
  one-sided boundedness condition only: `Q` is left bounded or the operations of `P` vanish from
  some arity on; `N` is bounded or the operations of `P` vanish from some arity on; and `N` is
  bounded or the operations of `Q` vanish from some arity on.

## Main definitions

* `TauCeti.TypeDAStructure.boxTensorTypeDA`: the box tensor product `P ⊠_I Q` over the
  idempotents.
* `TauCeti.TypeDAStructure.boxTensorGeneratorsAssoc`: the reassociation of the generators of
  `(P ⊠_I Q) ⊠_I N` and `P ⊠_I (Q ⊠_I N)`.

## Main results

* `TauCeti.TypeDAStructure.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily`: sums over cuts
  and paths of a family compatible with right idempotents do not leave the generators with
  matching idempotents.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_isRightIdemCompatible`: the generators with
  matching idempotents are closed under the operations of `P ⊠ Q`.
* `TauCeti.TypeDAStructure.exists_forall_ge_boxTensorTypeDA_coeff_eq_zero`: the operations of
  `P ⊠_I Q` vanish from some arity on when those of `P` and `Q` do.
* `TauCeti.TypeDAStructure.IsLeftBounded.boxTensorTypeDA` and
  `TauCeti.TypeDAStructure.isLeftBounded_boxTensorTypeDA_or`: `P ⊠_I Q` is left bounded when `P` and
  `Q` are, and the form for one-sided boundedness conditions.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_identity`: the coefficients of `[I] ⊠ Q`.
* `TauCeti.TypeDAStructure.boxTensorTypeDA_identity_idem`,
  `TauCeti.TypeDAStructure.boxTensorTypeDA_identity_coeff`: `[I] ⊠_I Q` is `Q`.
* `TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTensorTypeDA`: `P ⊠_I Q` is compatible with
  the right idempotents of `Q`.
* `TauCeti.TypeDAStructure.boxTypeDACoeff_identity_right`: the coefficients of `P ⊠ [I]`.
* `TauCeti.TypeDAStructure.boxTensorTypeDA_identity_right_coeff`: `P ⊠_I [I]` is `P` for a
  bimodule balanced over the idempotents.
* `TauCeti.TypeDAStructure.boxCoeff_boxTensorTypeDA`: the coefficients of `(P ⊠_I Q) ⊠ N` and
  `P ⊠ (Q ⊠_I N)` agree on the generators whose idempotents match over `A` and over `C`.
* `TauCeti.TypeDAStructure.reindex_boxTensorTypeD_boxTensorTypeDA`: associativity
  `(P ⊠_I Q) ⊠_I N = P ⊠_I (Q ⊠_I N)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (the identity type `DA` bimodule) and §2.3 (box tensor products of type `DA` bimodules over the
  idempotents, their associativity, and the identity bimodule as their unit).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  (P : TypeDAStructure dA dB ιB Y) (Q : TypeDAStructure dC dA ιA Z) [CharP R 2]

/-! ### The box tensor product over the idempotents -/

section BoxTensor

variable {idemA : Y → T}

omit [DecidableEq Y] [Fintype Y] [CharP R 2] in
/-- **Sums over cuts and paths do not leave the generators with matching idempotents.** Let `φ` be a
family of coefficient matrices from `Y` to `Y'` compatible with right idempotents `idemA` and
`idemA'` (`TauCeti.IsRightIdemCompatibleFamily`), such as the operations of a type `DA` bimodule
compatible with right idempotents, or the coefficients of a homomorphism or a homotopy, and let the
idempotents of `A` be orthogonal. Then the sum, over the cuts of `c₁, …, cₙ` and the paths of
generators of `Q` from `z` to `z'`, of the coefficients of `φ` on the entries of the block matrix of
`Q`, vanishes from `(y, z)` with `idemA y = Q.idem z` to `(y', z')` with `idemA' y' ≠ Q.idem z'`.
With no block the path is constant, and `φ` preserves the right idempotents in length zero;
otherwise the last input is an entry of `Q` to `z'`, which `ιA (idemA' y')` annihilates. These sums
are the coefficients of `P ⊠ Q` (`TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum`)
and of the maps induced on it (`TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum`). -/
theorem sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily {Y' : Type*} {idemA' : Y' → T}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix Y Y' B))
    (hφ : IsRightIdemCompatibleFamily φ ιA idemA idemA')
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (K n : ℕ) (c : Fin n → C) {p : Y × Z} {q : Y' × Z}
    (hp : idemA p.1 = Q.idem p.2) (hq : idemA' q.1 ≠ Q.idem q.2) :
    (∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
      if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
        φ k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ)) p.1 q.1
      else 0) = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
    fun w _ => ite_eq_right_iff.mpr fun hx => ?_
  cases k with
  | zero =>
    -- With no block, the path of generators of `Q` is constant, and the length-zero coefficient
    -- of `φ` preserves the right idempotents.
    have hz : p.2 = q.2 := hx.2.2.1.symm.trans hx.2.2.2
    exact hφ.coeff_zero_eq_zero _ fun h => hq (h.symm.trans (hp.trans (congrArg Q.idem hz)))
  | succ k =>
    -- The last input is an entry of `Q` to `q.2`, which `ιA (idemA' q.1)` annihilates.
    rw [← hφ.coeff_update_last_mul, MultilinearMap.map_coord_zero _ (Fin.last k),
      Matrix.zero_apply]
    simp only [Function.update_self, Fin.succ_last, hx.2.2.2]
    rw [← Q.blockMatrix_apply_mul_idem, mul_assoc, hιA _ _ (Ne.symm hq), mul_zero]

/-- **The generators of `P ⊠ Q` over the idempotents are closed under the operations.** If `P` is
compatible with right idempotents `idemA` and the idempotents of `A` are orthogonal, the
coefficients of `P ⊠ Q` from a generator `(y, z)` with `idemA y = Q.idem z` to a generator
`(y', z')` with `idemA y' ≠ Q.idem z'` vanish: these elementary tensors `y' ⊗ z'` are zero over
the idempotents, and the operations on `y ⊗ z` do not reach them. -/
theorem boxTypeDACoeff_eq_zero_of_isRightIdemCompatible (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hK : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (n : ℕ) (c : Fin n → C) {p q : Y × Z}
    (hp : idemA p.1 = Q.idem p.2) (hq : idemA q.1 ≠ Q.idem q.2) :
    P.boxTypeDACoeff Q hdB n c p q = 0 := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hK n
  rw [hK K le_rfl]
  exact Q.sum_blockMatrix_eq_zero_of_isRightIdemCompatibleFamily P.coeff hP hιA K n c hp hq

variable [DecidableEq T]

/-- **The box tensor product over the idempotents** `P ⊠_I Q` of type `DA` bimodules `^B P_A` and
`^A Q_C`, when `P` is compatible with right idempotents `idemA` and the idempotents of `A` are
orthogonal: the type `DA` bimodule `^B (P ⊠_I Q)_C` on the generators `y ⊗ z` with matching
idempotents `idemA y = Q.idem z`, with the idempotents and the operations of `P ⊠ Q`
(`TauCeti.TypeDAStructure.boxTypeDA`). The other elementary tensors vanish in the tensor product
over the idempotents, and the operations of `P ⊠ Q` do not reach them from the matching ones
(`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_zero_of_isRightIdemCompatible`). It is defined when `dB`
is a differential and `Q` is left bounded or the operations of `P` vanish from some arity on, over a
ring of characteristic two. -/
noncomputable def boxTensorTypeDA (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hK : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    TypeDAStructure dC dB ιB {p : Y × Z // idemA p.1 = Q.idem p.2} :=
  (P.boxTypeDA Q hdB hK).restrict (fun p => idemA p.1 = Q.idem p.2) fun n c _ _ hp hq => by
    rw [boxTypeDA_coeff]
    exact P.boxTypeDACoeff_eq_zero_of_isRightIdemCompatible Q hP hιA hdB hK n c hp hq

variable {hP : P.IsRightIdemCompatible ιA idemA} {hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0}
  {hdB : IsUngradedDGAlgebra dB} {hK : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0}

@[simp]
theorem boxTensorTypeDA_idem (p : {p : Y × Z // idemA p.1 = Q.idem p.2}) :
    (P.boxTensorTypeDA Q hP hιA hdB hK).idem p = P.idem p.val.1 := by
  rw [boxTensorTypeDA, restrict_idem, boxTypeDA_idem]

@[simp]
theorem boxTensorTypeDA_coeff (n : ℕ) (c : Fin n → C)
    (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}) :
    (P.boxTensorTypeDA Q hP hιA hdB hK).coeff n c p q = P.boxTypeDACoeff Q hdB n c p q := by
  rw [boxTensorTypeDA, restrict_coeff, boxTypeDA_coeff]

/-- `P ⊠_I Q` is the restriction of `P ⊠ Q` to the generators `(y, z)` with matching idempotents
`idemA y = Q.idem z`. -/
theorem boxTensorTypeDA_eq_restrict :
    P.boxTensorTypeDA Q hP hιA hdB hK =
      (P.boxTypeDA Q hdB hK).restrict (fun p => idemA p.1 = Q.idem p.2) fun n c _ _ hp hq => by
        rw [boxTypeDA_coeff]
        exact P.boxTypeDACoeff_eq_zero_of_isRightIdemCompatible Q hP hιA hdB hK n c hp hq :=
  (rfl)

/-- The operations of `P ⊠_I Q` vanish from some arity on when those of `P` and `Q` do, so that
`P ⊠_I Q` can in turn be paired with type `D` structures (`TauCeti.TypeDAStructure.boxTypeD`) and
type `DA` bimodules (`TauCeti.TypeDAStructure.boxTypeDA`). -/
theorem exists_forall_ge_boxTensorTypeDA_coeff_eq_zero
    (hPb : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    ∃ K, ∀ k, K ≤ k → (P.boxTensorTypeDA Q hP hιA hdB hK).coeff k = 0 := by
  obtain ⟨K, hK'⟩ := P.exists_forall_ge_boxTypeDA_coeff_eq_zero Q hdB hK hPb hQ
  refine ⟨K, fun k hk => MultilinearMap.ext fun c => Matrix.ext fun p q => ?_⟩
  rw [boxTensorTypeDA_coeff, ← boxTypeDA_coeff (hP := hK), hK' k hk, zero_apply, Matrix.zero_apply,
    zero_apply, Matrix.zero_apply]

/-- If the conditions that the operations of `P` and of `Q` vanish from some arity on both have the
alternative `p`, so does that for `P ⊠_I Q`. When `P ⊠_I Q` is the first factor of a box tensor
product, `p` says that the second factor is bounded. -/
theorem or_exists_forall_ge_boxTensorTypeDA_coeff_eq_zero {p : Prop}
    (hPb : p ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : p ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    p ∨ ∃ K, ∀ k, K ≤ k → (P.boxTensorTypeDA Q hP hιA hdB hK).coeff k = 0 :=
  (or_and_left.mpr ⟨hPb, hQ⟩).imp_right fun h =>
    P.exists_forall_ge_boxTensorTypeDA_coeff_eq_zero Q h.1 h.2

variable {P Q} in
/-- **`P ⊠_I Q` is left bounded** when `P` and `Q` are. -/
theorem IsLeftBounded.boxTensorTypeDA (hPl : P.IsLeftBounded) (hQ : Q.IsLeftBounded)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) :
    (P.boxTensorTypeDA Q hP hιA hdB (.inl hQ)).IsLeftBounded := by
  rw [boxTensorTypeDA_eq_restrict]
  exact (hPl.boxTypeDA hQ hdB).restrict _

variable {P Q} in
/-- **One-sided boundedness passes to `P ⊠_I Q`.** If each of `P` and `Q` is left bounded unless a
condition `p` holds, then so is `P ⊠_I Q`. When `P ⊠_I Q` is the second factor of a box tensor
product, `p` says that the operations of the first factor vanish from some arity on. -/
theorem isLeftBounded_boxTensorTypeDA_or {p : Prop} (hPl : P.IsLeftBounded ∨ p)
    (hQ : Q.IsLeftBounded ∨ p) :
    (P.boxTensorTypeDA Q hP hιA hdB hK).IsLeftBounded ∨ p :=
  (and_or_right.mpr ⟨hPl, hQ⟩).imp_left fun hb => hb.1.boxTensorTypeDA hb.2 hP hιA hdB

variable {Q} in
/-- **`P ⊠_I Q` is compatible with the right idempotents of `Q`.** If `Q` is compatible with right
idempotents `idemC`, so is `P ⊠_I Q`, with the right idempotent `idemC z` at the generator
`(y, z)`, so that `P ⊠_I Q` can in turn be paired over the idempotents of `C`
(`TauCeti.TypeDAStructure.boxTensorTypeD`, `TauCeti.TypeDAStructure.boxTensorTypeDA`). -/
theorem IsRightIdemCompatible.boxTensorTypeDA {U : Type*} {ιC : U → C} {idemC : Z → U}
    (hQ : Q.IsRightIdemCompatible ιC idemC) :
    (P.boxTensorTypeDA Q hP hιA hdB hK).IsRightIdemCompatible ιC fun p => idemC p.val.2 := by
  rw [boxTensorTypeDA_eq_restrict]
  exact (hQ.boxTypeDA P hdB hK).restrict _ _

end BoxTensor

/-! ### The left identity law -/

section Identity

variable [Fintype T] [DecidableEq T]

/-- **The coefficients of `[I] ⊠ Q`.** For the identity bimodule `[I]` of `A`, whose idempotents
are orthogonal cycles summing to `1`, the coefficient of the operation `δ_n(c₁, …, cₙ)` of
`[I] ⊠ Q` from `(s, z)` to `(s', z')` is the coefficient of `Q` from `z` to `z'` when `s` and `s'`
are the idempotents of `z` and `z'`, and zero otherwise. Only the operation `δ¹₂` of `[I]` is
nonzero, so the only cut of `c₁, …, cₙ` is into a single block, and
`ιA s * δ_Q(c) * ιA s'` is `δ_Q(c)` on matching idempotents and zero otherwise. -/
theorem boxTypeDACoeff_identity (hdA : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ιA s) = 0)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (n : ℕ) (c : Fin n → C) (p q : T × Z) :
    (identity ιA hdA hι hιι hsum).boxTypeDACoeff Q hdA n c p q =
      if p.1 = Q.idem p.2 ∧ q.1 = Q.idem q.2 then Q.coeff n c p.2 q.2 else 0 := by
  rw [boxTypeDACoeff_eq_sum _ Q hdA (K := 2)
    fun k hk => identity_coeff_eq_zero hdA hι hιι hsum (by omega)]
  -- Only the operation `δ¹₂` of `[I]`, with a single block from `0` to `n`, contributes.
  rw [Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun w _ => by
      rw [identity_coeff_eq_zero hdA hι hιι hsum zero_ne_one, zero_apply, Matrix.zero_apply,
        ite_self], zero_add,
    Fintype.sum_eq_single ![0, Fin.last n] fun x hx => Finset.sum_eq_zero fun w _ =>
      ite_eq_right fun h => hx (funext fun t => by fin_cases t; exacts [h.1, h.2.1]),
    Fintype.sum_eq_single ![p.2, q.2] fun w hw =>
      ite_eq_right fun h => hw (funext fun t => by fin_cases t; exacts [h.2.2.1, h.2.2.2]),
    ite_eq_left ⟨rfl, rfl, rfl, rfl⟩, identity_coeff_one_apply]
  have hblock : Q.blockMatrix c (![0, Fin.last n] (0 : Fin 1).castSucc)
      (![0, Fin.last n] (0 : Fin 1).succ) (![p.2, q.2] (0 : Fin 1).castSucc)
      (![p.2, q.2] (0 : Fin 1).succ) = Q.coeff n c p.2 q.2 := by
    rw [Q.blockMatrix_apply_of_le c (Nat.zero_le _)]
    refine congrFun (congrFun (Q.coeff_congr (by simp) fun l => ?_) p.2) q.2
    exact congrArg c (Fin.ext (by rw [Fin.val_cast]; simp))
  rw [hblock]
  -- `ιA s * δ * ιA s'` with `δ = ιA (idem z) * δ * ιA (idem z')`.
  by_cases h₁ : p.1 = Q.idem p.2
  · by_cases h₂ : q.1 = Q.idem q.2
    · rw [ite_eq_left ⟨h₁, h₂⟩, h₁, h₂, Q.idem_mul_coeff, Q.coeff_mul_idem]
    · rw [ite_eq_right fun h => h₂ h.2, ← Q.coeff_mul_idem n c]
      simp only [mul_assoc, hιo _ _ (Ne.symm h₂), mul_zero]
  · rw [ite_eq_right fun h => h₁ h.1, ← Q.idem_mul_coeff n c]
    simp only [← mul_assoc, hιo _ _ h₁, zero_mul]

/-- **`[I] ⊠_I Q` is `Q`.** For the identity bimodule `[I]` of `A`, whose idempotents are
orthogonal cycles summing to `1`, the generators of the box tensor product over the idempotents
`[I] ⊠_I Q` are the pairs `(idem z, z)`, identified with the generators `z` of `Q` by `p ↦ p.1.2`,
and this identification carries the operations of `[I] ⊠_I Q` to those of `Q`. It also carries the
idempotents (`TauCeti.TypeDAStructure.boxTensorTypeDA_identity_idem`), so it is an isomorphism of
type `DA` bimodules. -/
theorem boxTensorTypeDA_identity_coeff (hdA : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ιA s) = 0)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (n : ℕ) (c : Fin n → C)
    (p q : {p : T × Z // p.1 = Q.idem p.2}) :
    ((identity ιA hdA hι hιι hsum).boxTensorTypeDA Q
        (isRightIdemCompatible_identity hdA hι hιι hsum) hιo hdA
        (.inr (exists_forall_ge_identity_coeff_eq_zero hdA hι hιι hsum))).coeff n c p q =
      Q.coeff n c p.val.2 q.val.2 := by
  rw [boxTensorTypeDA_coeff, Q.boxTypeDACoeff_identity hdA hι hιι hsum hιo,
    ite_eq_left ⟨p.property, q.property⟩]

/-- The idempotent of a generator `(idem z, z)` of `[I] ⊠_I Q` is the idempotent of `z`. -/
theorem boxTensorTypeDA_identity_idem (hdA : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ιA s) = 0)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1)
    (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0) (p : {p : T × Z // p.1 = Q.idem p.2}) :
    ((identity ιA hdA hι hιι hsum).boxTensorTypeDA Q
        (isRightIdemCompatible_identity hdA hι hιι hsum) hιo hdA
        (.inr (exists_forall_ge_identity_coeff_eq_zero hdA hι hιι hsum))).idem p =
      Q.idem p.val.2 := by
  rw [boxTensorTypeDA_idem, identity_idem, p.property]

/-- **The coefficients of `P ⊠ [I]`.** For the identity bimodule `[I]` of `A`, whose idempotents are
cycles summing to `1`, the coefficient of the operation `δ_n(c₁, …, cₙ)` of `P ⊠ [I]` from `(y, s)`
to `(y', s')` is the sum, over the paths `s = w₀, w₁, …, wₙ = s'` of idempotents, of the coefficient
of `P` from `y` to `y'` on the inputs `ιA wᵢ₋₁ * cᵢ * ιA wᵢ`. Only the operation `δ¹₂` of `[I]` is
nonzero, so the only cut of `c₁, …, cₙ` that contributes is the cut into single inputs. As `[I]` is
left bounded, nothing is asked of the arities of the operations of `P`. -/
theorem boxTypeDACoeff_identity_right (hdA : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ιA s) = 0)
    (hιι : ∀ s, ιA s * ιA s = ιA s) (hsum : ∑ s, ιA s = 1) (hdB : IsUngradedDGAlgebra dB)
    (n : ℕ) (c : Fin n → A) (p q : Y × T) :
    P.boxTypeDACoeff (identity ιA hdA hι hιι hsum) hdB n c p q =
      ∑ w : Fin (n + 1) → T, if w 0 = p.2 ∧ w (Fin.last n) = q.2 then
        P.coeff n (fun t => ιA (w t.castSucc) * c t * ιA (w t.succ)) p.1 q.1 else 0 := by
  obtain ⟨K, hK⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum (identity ιA hdA hι hιι hsum) hdB
    (.inl (isLeftBounded_identity hdA hι hιι hsum)) n
  rw [hK (max K (n + 1)) (le_max_left _ _)]
  -- A cut with a block other than a single input meets a zero entry of `[I]`.
  have hzero {k : ℕ} (x : Fin (k + 1) → Fin (n + 1)) (w : Fin (k + 1) → T)
      (hx : ¬∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1) :
      P.coeff k (fun t => (identity ιA hdA hι hιι hsum).blockMatrix c (x t.castSucc) (x t.succ)
        (w t.castSucc) (w t.succ)) p.1 q.1 = 0 := by
    obtain ⟨t, ht⟩ := not_forall.mp hx
    rw [MultilinearMap.map_coord_zero _ t (by
        rw [identity_blockMatrix_apply_eq_zero hdA hι hιι hsum c ht, Matrix.zero_apply]),
      Matrix.zero_apply]
  -- A cut into single inputs starting at `0` is the identity of its indices.
  have hval {k : ℕ} {x : Fin (k + 1) → Fin (n + 1)} (h₀ : x 0 = 0)
      (h : ∀ t : Fin k, (x t.succ : ℕ) = x t.castSucc + 1) (t : Fin (k + 1)) : (x t : ℕ) = t :=
    (Fin.apply_eq_apply_zero_add_of_succ_eq (x := fun t => (x t : ℕ)) h t).trans
      (by simp only [h₀, Fin.val_zero, Nat.zero_add])
  -- So only the cut of length `n` into single inputs contributes.
  rw [Finset.sum_eq_single n (fun k _ hk => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun w _ => ite_eq_right_iff.mpr fun hxw => hzero x w fun h => hk (by
        have := hval hxw.1 h (Fin.last k)
        rw [hxw.2.1, Fin.val_last, Fin.val_last] at this
        exact this.symm))
      fun h => (h (Finset.mem_range.mpr (by omega))).elim,
    Fintype.sum_eq_single (fun t => t) fun x hx => Finset.sum_eq_zero fun w _ =>
      ite_eq_right_iff.mpr fun hxw => hzero x w fun h =>
        hx (funext fun t => Fin.ext (hval hxw.1 h t))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hblock : (fun t : Fin n => (identity ιA hdA hι hιι hsum).blockMatrix c t.castSucc t.succ
      (w t.castSucc) (w t.succ)) = fun t => ιA (w t.castSucc) * c t * ιA (w t.succ) :=
    funext fun t => by simp [identity_blockMatrix_apply]
  simp only [hblock, true_and]

/-- **`P ⊠_I [I]` is `P`.** For a type `DA` bimodule `^B P_A` balanced over and compatible with the
right idempotents `idemA` of `A` (`TauCeti.TypeDAStructure.IsIdemBalanced`,
`TauCeti.TypeDAStructure.IsRightIdemCompatible`), whose idempotents are orthogonal cycles summing to
`1`, the generators of the box tensor product over the idempotents `P ⊠_I [I]` with the identity
bimodule of `A` are the pairs `(y, idemA y)`, identified with the generators `y` of `P` by
`p ↦ p.1.1`, and this identification carries the operations of `P ⊠_I [I]` to those of `P`. As `[I]`
is left bounded, nothing is asked of the arities of the operations of `P`. The identification also
carries the idempotents (`TauCeti.TypeDAStructure.boxTensorTypeDA_idem`), so it is an isomorphism of
type `DA` bimodules. -/
theorem boxTensorTypeDA_identity_right_coeff {idemA : Y → T}
    (hP : P.IsRightIdemCompatible ιA idemA) (hb : P.IsIdemBalanced ιA idemA)
    (hdA : IsUngradedDGAlgebra dA) (hι : ∀ s, dA (ιA s) = 0) (hιι : ∀ s, ιA s * ιA s = ιA s)
    (hsum : ∑ s, ιA s = 1) (hιo : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (n : ℕ)
    (c : Fin n → A) (p q : {p : Y × T // idemA p.1 = (identity ιA hdA hι hιι hsum).idem p.2}) :
    (P.boxTensorTypeDA (identity ιA hdA hι hιι hsum) hP hιo hdB
        (.inl (isLeftBounded_identity hdA hι hιι hsum))).coeff n c p q =
      P.coeff n c p.val.1 q.val.1 := by
  have hp : idemA p.val.1 = p.val.2 := p.property.trans (identity_idem hdA hι hιι hsum _)
  have hq : idemA q.val.1 = q.val.2 := q.property.trans (identity_idem hdA hι hιι hsum _)
  rw [boxTensorTypeDA_coeff, P.boxTypeDACoeff_identity_right hdA hι hιι hsum hdB, ← hp, ← hq]
  exact hb.sum_coeff_idem_mul_mul_idem hP hιι hsum n c p.val.1 q.val.1

end Identity

/-! ### Associativity with type `D` structures -/

section Associativity

variable [DecidableEq T] {U : Type*} [DecidableEq U] {ιC : U → C} {X : Type*} [Fintype X]
  [DecidableEq X] (N : TypeDStructure dC ιC X) {idemA : Y → T} {idemC : Z → U}

/-- **Coefficients of `(P ⊠_I Q) ⊠ N` and `P ⊠ (Q ⊠_I N)` on matching generators.** For type `DA`
bimodules `^B P_A` and `^A Q_C` compatible with right idempotents `idemA` and `idemC`, over
orthogonal idempotents of `A` and of `C`, and a type `D` structure `N` over `C`, under the one-sided
boundedness conditions on the three pairs of factors of
`TauCeti.TypeDAStructure.boxCoeff_boxTypeDA`, the coefficient of `(P ⊠_I Q) ⊠ N` from
`((y, z), x)` to `((y', z'), x')` is the coefficient of `P ⊠ (Q ⊠_I N)` from `(y, (z, x))` to
`(y', (z', x'))`, on the generators whose idempotents match over `A` and over `C`. The generators
`((y, z), x)` of `(P ⊠_I Q) ⊠ N`, paired over `R`, whose idempotents do not match over `C` are not
compared. -/
theorem boxCoeff_boxTensorTypeDA (hdA : IsUngradedDGAlgebra dA) (hdB : IsUngradedDGAlgebra dB)
    (hP : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hQ : Q.IsRightIdemCompatible ιC idemC)
    (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0)
    (p q : {p : Y × Z // idemA p.1 = Q.idem p.2}) {x x' : X} (hx : idemC p.val.2 = N.idem x)
    (hx' : idemC q.val.2 = N.idem x') :
    (P.boxTensorTypeDA Q hP hιA hdB hPQ).boxCoeff N (p, x) (q, x') =
      P.boxCoeff (Q.boxTensorTypeD N hQ hιC hdA hQN) (p.val.1, ⟨(p.val.2, x), hx⟩)
        (q.val.1, ⟨(q.val.2, x'), hx'⟩) := by
  -- On the left, the restriction to matching idempotents over `A` does not change the entries.
  have h₁ : (P.boxTensorTypeDA Q hP hιA hdB hPQ).boxCoeff N (p, x) (q, x') =
      (P.boxTypeDA Q hdB hPQ).boxCoeff N (p.val, x) (q.val, x') := by
    rw [boxCoeff_eq_boxMatrix, boxCoeff_eq_boxMatrix]
    exact (boxMatrix_apply_congr _ N _ Subtype.val Subtype.val
      (fun _ _ _ _ => by rw [boxTensorTypeDA_coeff, boxTypeDA_coeff]) p q x x').symm
  -- On the right, nor does the restriction to matching idempotents over `C`.
  have h₂ : P.boxCoeff (Q.boxTensorTypeD N hQ hιC hdA hQN) (p.val.1, ⟨(p.val.2, x), hx⟩)
      (q.val.1, ⟨(q.val.2, x'), hx'⟩) =
      P.boxCoeff (Q.boxTypeD N hdA hQN) (p.val.1, (p.val.2, x)) (q.val.1, (q.val.2, x')) := by
    simp only [boxCoeff_apply]
    refine finsum_congr fun k => ?_
    rw [boxTensorTypeD_eq_restrict, TypeDStructure.iteratedCoeff_restrict]
  rw [h₁, h₂]
  exact P.boxCoeff_boxTypeDA Q N hdA hdB hPQ hPN hQN _ _ _ _ _ _

variable {N} in
/-- The **reassociation of generators** `((y, z), x) ↦ (y, (z, x))`, from those of
`(P ⊠_I Q) ⊠_I N` to those of `P ⊠_I (Q ⊠_I N)`: both are the triples whose idempotents match over
`A` and over `C`. -/
def boxTensorGeneratorsAssoc (hQ : Q.IsRightIdemCompatible ιC idemC)
    (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0) (hdA : IsUngradedDGAlgebra dA)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    {r : {p : Y × Z // idemA p.1 = Q.idem p.2} × X // idemC r.1.val.2 = N.idem r.2} ≃
      {r : Y × {q : Z × X // idemC q.1 = N.idem q.2} //
        idemA r.1 = (Q.boxTensorTypeD N hQ hιC hdA hQN).idem r.2} where
  toFun r := ⟨(r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2), r.property⟩), by
    rw [boxTensorTypeD_idem]
    exact r.val.1.property⟩
  invFun r := ⟨(⟨(r.val.1, r.val.2.val.1), by
    rw [← boxTensorTypeD_idem (hP := hQ) (hιA := hιC) (hdB := hdA) (h := hQN)]
    exact r.property⟩, r.val.2.val.2), r.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {N} {hQ : Q.IsRightIdemCompatible ιC idemC} {hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0}
  {hdA : IsUngradedDGAlgebra dA} {hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0}

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem coe_boxTensorGeneratorsAssoc_apply
    (r : {r : {p : Y × Z // idemA p.1 = Q.idem p.2} × X // idemC r.1.val.2 = N.idem r.2}) :
    (Q.boxTensorGeneratorsAssoc hQ hιC hdA hQN r : Y × {q : Z × X // idemC q.1 = N.idem q.2}) =
      (r.val.1.val.1, ⟨(r.val.1.val.2, r.val.2), r.property⟩) :=
  (rfl)

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem coe_fst_boxTensorGeneratorsAssoc_symm_apply
    (r : {r : Y × {q : Z × X // idemC q.1 = N.idem q.2} //
      idemA r.1 = (Q.boxTensorTypeD N hQ hιC hdA hQN).idem r.2}) :
    (((Q.boxTensorGeneratorsAssoc hQ hιC hdA hQN).symm r).val.1 : Y × Z) =
      (r.val.1, r.val.2.val.1) :=
  (rfl)

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq T] in
@[simp]
theorem snd_boxTensorGeneratorsAssoc_symm_apply
    (r : {r : Y × {q : Z × X // idemC q.1 = N.idem q.2} //
      idemA r.1 = (Q.boxTensorTypeD N hQ hιC hdA hQN).idem r.2}) :
    ((Q.boxTensorGeneratorsAssoc hQ hιC hdA hQN).symm r).val.2 = r.val.2.val.2 :=
  (rfl)

/-- **Associativity of the box tensor product over the idempotents,
`(P ⊠_I Q) ⊠_I N = P ⊠_I (Q ⊠_I N)`.** For type `DA` bimodules `^B P_A` and `^A Q_C` compatible with
right idempotents `idemA` and `idemC`, over orthogonal idempotents of `A` and of `C`, and a type `D`
structure `N` over `C`, suppose that each pair of factors satisfies a one-sided boundedness
condition: `Q` is left bounded or the operations of `P` vanish from some arity on; `N` is bounded or
the operations of `P` vanish from some arity on; and `N` is bounded or the operations of `Q` vanish
from some arity on. Then the type `D` structures `(P ⊠_I Q) ⊠_I N` and `P ⊠_I (Q ⊠_I N)` over `B`
agree once their generators are identified by the reassociation `((y, z), x) ↦ (y, (z, x))`
(`TauCeti.TypeDAStructure.boxTensorGeneratorsAssoc`). The pairing `(P ⊠_I Q) ⊠_I N` is defined
because `P ⊠_I Q` is compatible with the right idempotents of `Q`
(`TauCeti.TypeDAStructure.IsRightIdemCompatible.boxTensorTypeDA`). -/
theorem reindex_boxTensorTypeD_boxTensorTypeDA (hdA : IsUngradedDGAlgebra dA)
    (hdB : IsUngradedDGAlgebra dB) (hP : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hPQ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hPN : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hQ : Q.IsRightIdemCompatible ιC idemC) (hιC : ∀ s t, s ≠ t → ιC s * ιC t = 0)
    (hQN : N.IsBounded ∨ ∃ L, ∀ l, L ≤ l → Q.coeff l = 0) :
    ((P.boxTensorTypeDA Q hP hιA hdB hPQ).boxTensorTypeD N
        (IsRightIdemCompatible.boxTensorTypeDA P hQ) hιC hdB
        (P.or_exists_forall_ge_boxTensorTypeDA_coeff_eq_zero Q hPN hQN)).reindex
        (Q.boxTensorGeneratorsAssoc hQ hιC hdA hQN) =
      P.boxTensorTypeD (Q.boxTensorTypeD N hQ hιC hdA hQN) hP hιA hdB
        (isBounded_boxTensorTypeD_or hPQ hPN hQ hιC hdA hQN) := by
  refine TypeDStructure.ext (funext fun r => ?_) (Matrix.ext fun r r' => ?_)
  · simp only [TypeDStructure.reindex_idem, boxTensorTypeD_idem, boxTensorTypeDA_idem,
      coe_fst_boxTensorGeneratorsAssoc_symm_apply]
  · rw [TypeDStructure.reindex_coeff, boxTensorTypeD_coeff, boxTensorTypeD_coeff]
    exact P.boxCoeff_boxTensorTypeDA Q N hdA hdB hP hιA hPQ hPN hQ hιC hQN _ _ _ _

end Associativity

end TypeDAStructure

end TauCeti
