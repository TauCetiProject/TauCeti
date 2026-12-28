/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Equivalence

/-!
# Homotopy invariance of `P ⊠ Q` in its first factor

For type `DA` bimodules `^B P_A`, `^B P'_A` and `^A Q_C` over a ring of characteristic two, a
homomorphism `f : P → P'` (`TauCeti.TypeDAHom`) induces a homomorphism `f ⊠ Q` from the box tensor
product `P ⊠ Q` to `P' ⊠ Q` (`TauCeti.TypeDAStructure.boxTypeDA`), and a homotopy between `f` and
`g` induces a homotopy between `f ⊠ Q` and `g ⊠ Q`. Boxing with `Q` respects sums, identities and
composites, so a homotopy equivalence from `P` to `P'` induces one from `P ⊠ Q` to `P' ⊠ Q`: the box
tensor product of type `DA` bimodules is invariant under homotopy equivalences of its first factor.

* **The homomorphism `f ⊠ Q`** (`TauCeti.TypeDAHom.boxTypeDA`). The mapping cone of `f`
  (`TauCeti.TypeDAHom.cone`) is the type `DA` bimodule on `Y ⊕ Y'` with the coefficient matrices
  `fromBlocks δₙ fₙ 0 δ'ₙ`. Its box tensor product with `Q`, on the generators `(Y ⊕ Y') × Z`, has
  in its diagonal blocks the coefficients of `P ⊠ Q` and `P' ⊠ Q`, since along a path of generators
  of `Q` the operations of the cone only see the blocks of their own generators. Its corner is
  `f ⊠ Q`, and the structure relations of `cone f ⊠ Q` say in the corner that `f ⊠ Q` is a
  homomorphism (`TauCeti.TypeDAHom.ofCorner`). Read through
  `TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum`, the coefficient of `f ⊠ Q` from
  `(y, z)` to `(y', z')` is the sum, over the cuts of `c₁, …, cₙ` into consecutive, possibly empty,
  blocks and the paths of generators of `Q` from `z` to `z'` along them, of the coefficients of `f`
  from `y` to `y'` on the coefficients of `Q` on the blocks
  (`TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum`): the formula for `P ⊠ Q` with `f` in
  place of the operations of `P`.
* **Sums and the identity.** By this formula, `(f + g) ⊠ Q = f ⊠ Q + g ⊠ Q`
  (`TauCeti.TypeDAHom.boxTypeDA_add`), and `id ⊠ Q` is the identity of `P ⊠ Q`
  (`TauCeti.TypeDAHom.boxTypeDA_id`): the identity has only a coefficient of length zero, the
  diagonal matrix of the idempotents, which sees only the empty cut and the constant path.
* **Homotopies.** A homotopy `H` between `f` and `g` is the homomorphism `(id, h)` from `P` to the
  mapping cone of `f + g` (`TauCeti.TypeDAHom.Homotopy.toConeHom`). Boxing it with `Q` gives a
  homomorphism from `P ⊠ Q` to `cone (f + g) ⊠ Q`, whose columns are `id ⊠ Q`, the identity, and a
  family `H ⊠ Q`. The relation of this homomorphism in its second block of columns
  (`TauCeti.TypeDAStructure.morphismDifferential_apply_inr`) reads `∂(H ⊠ Q) + (f + g) ⊠ Q = 0`, so
  `H ⊠ Q` is a homotopy between `f ⊠ Q` and `g ⊠ Q` (`TauCeti.TypeDAHom.Homotopy.boxTypeDA`). Its
  coefficients are given by the same formula with the coefficients of the homotopy
  (`TauCeti.TypeDAHom.Homotopy.exists_forall_ge_boxTypeDA_coeff_eq_sum`).
* **Composites.** For `f : P → P'` and `g : P' → P''`, the family `fromBlocks (g ∘ f) 0 0 g` is a
  homomorphism from the mapping cone of `f` to that of the identity of `P''`
  (`TauCeti.TypeDAHom.compConeHom`): in its corner, the composite of `f` with `g` cancels that of
  `g ∘ f` with the identity. Its box tensor product with `Q` is a homomorphism whose blocks are
  `(g ∘ f) ⊠ Q`, `g ⊠ Q` and zero, between box tensor products of mapping cones whose corners are
  `f ⊠ Q` and `id ⊠ Q`. Its relation in the corner
  (`TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr_of_corner_eq_zero`) is
  `(g ⊠ Q) ∘ (f ⊠ Q) + ((g ∘ f) ⊠ Q) ∘ id = 0`, so `(g ∘ f) ⊠ Q = (g ⊠ Q) ∘ (f ⊠ Q)`
  (`TauCeti.TypeDAHom.boxTypeDA_comp`).
* **Homotopy invariance.** For a homotopy `H` between `g ∘ f` and the identity of `P`, the homotopy
  `H ⊠ Q` is then one between `(g ⊠ Q) ∘ (f ⊠ Q)` and the identity of `P ⊠ Q`
  (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTypeDA_eq_comp_add_id`).

**Boundedness.** All the statements hold under either one-sided boundedness condition, which makes
the sums over cuts finite: `Q` is left bounded (`TauCeti.TypeDAStructure.IsLeftBounded`), and
nothing is asked of the arities of the operations of `P` and `P'` and of the coefficients of the
homomorphisms and homotopies; or these vanish from some arity on, and nothing is asked of `Q`. Each
hypothesis is stated as the disjunction of the two conditions, which passes to mapping cones, sums
and composites (`TauCeti.TypeDAHom.or_exists_forall_ge_cone_coeff_eq_zero`,
`TauCeti.TypeDAHom.or_exists_forall_ge_add_coeff_eq_zero`,
`TauCeti.TypeDAHom.or_exists_forall_ge_comp_coeff_eq_zero`).

## Main definitions

* `TauCeti.TypeDAHom.boxTypeDA`: the homomorphism `f ⊠ Q` from `P ⊠ Q` to `P' ⊠ Q`.
* `TauCeti.TypeDAHom.Homotopy.boxTypeDA`: the homotopy `H ⊠ Q` between `f ⊠ Q` and `g ⊠ Q`.

## Main results

* `TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum` and
  `TauCeti.TypeDAHom.Homotopy.exists_forall_ge_boxTypeDA_coeff_eq_sum`: the coefficients of `f ⊠ Q`
  and `H ⊠ Q` as sums over cuts and paths; `TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum` and
  `TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_sum` for coefficients vanishing from some arity on.
* `TauCeti.TypeDAHom.boxTypeDA_add`: `(f + g) ⊠ Q = f ⊠ Q + g ⊠ Q`.
* `TauCeti.TypeDAHom.boxTypeDA_id`: `id ⊠ Q = id`.
* `TauCeti.TypeDAHom.boxTypeDA_comp`: `(g ∘ f) ⊠ Q = (g ⊠ Q) ∘ (f ⊠ Q)`.
* `TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTypeDA_eq_comp_add_id`: homotopy invariance
  of `P ⊠ Q` in `P`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `DA` bimodules and the morphisms and homotopies they induce).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAHom

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S T : Type*} {ιB : S → B}
  {ιA : T → A} {Y Y' Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Z] [DecidableEq Z] {P : TypeDAStructure dA dB ιB Y} {P' : TypeDAStructure dA dB ιB Y'}
  (Q : TypeDAStructure dC dA ιA Z) [CharP R 2] (hdB : IsUngradedDGAlgebra dB)
  (hP : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
  (hP' : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)

/-! ### The box tensor product of a mapping cone -/

section ConeBlocks

variable (f : TypeDAHom P P') (hC : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
include hC

include hP in
/-- The block of `cone f ⊠ Q` on the generators of `P` is `P ⊠ Q`. -/
private theorem boxTypeDACoeff_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y' : Y) (z z' : Z) :
    f.cone.boxTypeDACoeff Q hdB n c (.inl y, z) (.inl y', z') =
      P.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  obtain ⟨K₁, h₁⟩ := f.cone.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hC n
  obtain ⟨K₂, h₂⟩ := P.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP n
  rw [h₁ (K₁ + K₂) (Nat.le_add_right _ _), h₂ (K₁ + K₂) (Nat.le_add_left _ _)]
  simp

include hP' in
/-- The block of `cone f ⊠ Q` on the generators of `P'` is `P' ⊠ Q`. -/
private theorem boxTypeDACoeff_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y' : Y') (z z' : Z) :
    f.cone.boxTypeDACoeff Q hdB n c (.inr y, z) (.inr y', z') =
      P'.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  obtain ⟨K₁, h₁⟩ := f.cone.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hC n
  obtain ⟨K₂, h₂⟩ := P'.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hP' n
  rw [h₁ (K₁ + K₂) (Nat.le_add_right _ _), h₂ (K₁ + K₂) (Nat.le_add_left _ _)]
  simp

/-- The corner of `cone f ⊠ Q`: the sum over cuts and paths of the coefficients of `f`. -/
private theorem exists_forall_ge_boxTypeDACoeff_cone_inl_inr (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (c : Fin n → C) (y : Y) (y' : Y') (z z' : Z),
      f.cone.boxTypeDACoeff Q hdB n c (.inl y, z) (.inr y', z') =
        ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = z ∧ w (Fin.last k) = z' then
            f.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc)
              (w t.succ)) y y'
          else 0 := by
  obtain ⟨K₀, hK₀⟩ := f.cone.exists_forall_ge_boxTypeDACoeff_eq_sum Q hdB hC n
  refine ⟨K₀, fun K hK c y y' z z' => ?_⟩
  rw [hK₀ K hK]
  simp

end ConeBlocks

/-! ### The homomorphism `f ⊠ Q` -/

section Hom

/-- **The homomorphism `f ⊠ Q` induced on box tensor products of type `DA` bimodules** by a
homomorphism `f : P → P'`, from `P ⊠ Q` to `P' ⊠ Q` (`TauCeti.TypeDAStructure.boxTypeDA`), when `Q`
is left bounded or the operations of `P` and `P'` and the coefficients of `f` vanish from some arity
on. It is the corner of the box tensor product of the mapping cone of `f` with `Q`, whose diagonal
blocks are `P ⊠ Q` and `P' ⊠ Q`; its coefficients are the sums over cuts and paths of
`TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum`. -/
noncomputable def boxTypeDA (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDAHom (P.boxTypeDA Q hdB hP) (P'.boxTypeDA Q hdB hP') :=
  ofCorner (f.cone.boxTypeDA Q hdB (f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf))
    (Equiv.sumProdDistrib Y Y' Z).symm (fun _ => by simp) (fun _ => by simp)
    (fun n c p p₁ => by
      simpa using boxTypeDACoeff_cone_inl_inl Q hdB hP f
        (f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf) n c p.1 p₁.1 p.2 p₁.2)
    (fun n c p p₁ => by
      simpa using boxTypeDACoeff_cone_inr_inr Q hdB hP' f
        (f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf) n c p.1 p₁.1 p.2 p₁.2)

/-- **The coefficients of `f ⊠ Q` as finite sums over cuts and paths.** If `Q` is left bounded or
the operations of `P` and `P'` and the coefficients of `f` vanish from some arity on, then for each
`n` there is a `K₀` such that, for every `K ≥ K₀`, the coefficient of `f ⊠ Q` on `c₁, …, cₙ` from
`(y, z)` to `(y', z')` is the sum, over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n`
and the paths `z = w₀ → w₁ → ⋯ → w_k = z'` of generators of `Q`, of the coefficient from `y` to `y'`
of `f` on the entries from `wₜ` to `wₜ₊₁` of the block matrix of `Q` from `xₜ` to `xₜ₊₁`: the
formula `TauCeti.TypeDAStructure.exists_forall_ge_boxTypeDACoeff_eq_sum` for `P ⊠ Q`, with the
coefficients of `f` in place of the operations of `P`. When the coefficients of `f` vanish from
arity `K` on, this holds for that `K` and all `n` (`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum`). -/
theorem exists_forall_ge_boxTypeDA_coeff_eq_sum (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (c : Fin n → C) (p : Y × Z) (q : Y' × Z),
      (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q =
        ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
            f.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              p.1 q.1
          else 0 := by
  obtain ⟨K₀, hK₀⟩ := exists_forall_ge_boxTypeDACoeff_cone_inl_inr Q hdB f
    (f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf) n
  refine ⟨K₀, fun K hK c p q => ?_⟩
  rw [boxTypeDA, ofCorner_coeff_apply, TypeDAStructure.boxTypeDA_coeff]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right]
  exact hK₀ K hK c p.1 q.1 p.2 q.2

/-- **The coefficients of `f ⊠ Q` as sums over cuts and paths, for a bounded `f`.** If the
coefficients of `f` vanish from arity `K` on, the formula of
`TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum` holds for that `K` in every arity. -/
theorem boxTypeDA_coeff_eq_sum (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0) {K : ℕ}
    (hK : ∀ k, K ≤ k → f.coeff k = 0) (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y' × Z) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          f.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  obtain ⟨L, hL⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' f hf n
  rw [hL (K + L) (Nat.le_add_left _ _)]
  refine (sum_subset (range_subset_range.2 (Nat.le_add_right K L)) fun k _ hk => ?_).symm
  simp [hK k (by simpa using hk)]

/-- The coefficients of `f ⊠ Q` are the corner of `cone f ⊠ Q`. -/
private theorem boxTypeDA_coeff_apply (f : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y' × Z) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q =
      f.cone.boxTypeDACoeff Q hdB n c (.inl p.1, p.2) (.inr q.1, q.2) := by
  simp [boxTypeDA]

/-- **`– ⊠ Q` is additive**: `(f + g) ⊠ Q = f ⊠ Q + g ⊠ Q`. -/
theorem boxTypeDA_add (f g : TypeDAHom P P')
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (f + g).boxTypeDA Q hdB hP hP' (or_exists_forall_ge_add_coeff_eq_zero hf hg) =
      f.boxTypeDA Q hdB hP hP' hf + g.boxTypeDA Q hdB hP hP' hg := by
  ext n c p q
  obtain ⟨K₁, h₁⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' (f + g)
    (or_exists_forall_ge_add_coeff_eq_zero hf hg) n
  obtain ⟨K₂, h₂⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' f hf n
  obtain ⟨K₃, h₃⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' g hg n
  rw [add_coeff, add_apply, Matrix.add_apply, h₁ (K₁ + K₂ + K₃) (by omega),
    h₂ (K₁ + K₂ + K₃) (by omega), h₃ (K₁ + K₂ + K₃) (by omega)]
  simp only [add_coeff, add_apply, Matrix.add_apply, ← sum_add_distrib, ite_add_ite,
    add_zero]

/-- **The identity induces the identity**: for idempotents `ιB s` that are idempotent cycles,
`id ⊠ Q` is the identity homomorphism of `P ⊠ Q`. -/
@[simp]
theorem boxTypeDA_id (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0) :
    (id P hι hdι).boxTypeDA Q hdB hP hP (.inr (exists_forall_ge_id_coeff_eq_zero P hι hdι)) =
      id (P.boxTypeDA Q hdB hP) hι hdι := by
  -- Only the length-zero coefficient of the identity, the diagonal matrix of the idempotents,
  -- contributes, on the empty cut of `c₁, …, cₙ` (so `n = 0`) and the constant path of generators
  -- of `Q`.
  ext n c p q
  rw [boxTypeDA_coeff_eq_sum Q hdB hP hP _ _ (K := 1)
      (fun k hk => id_coeff_eq_zero P hι hdι (by omega)), id_coeff_apply, range_one,
    sum_singleton, ← (Equiv.funUnique (Fin 1) (Fin (n + 1))).symm.sum_comp]
  simp_rw [← (Equiv.funUnique (Fin 1) Z).symm.sum_comp]
  obtain ⟨y, z⟩ := p
  obtain ⟨y', z'⟩ := q
  rcases n with _ | n
  · suffices (∑ x : Z, if x = z ∧ x = z' then (if y = y' then ιB (P.idem y) else 0) else 0) =
        if y = y' ∧ z = z' then ιB (P.idem y) else 0 by
      simpa [id_coeff_apply, Matrix.diagonal_apply, Prod.ext_iff] using this
    by_cases hz : z = z'
    · subst hz
      simp
    · simp only [hz, and_false]
      exact sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h => absurd (h.1 ▸ h.2) hz
  · refine (sum_eq_zero fun i _ => sum_eq_zero fun x _ => ite_eq_right_iff.2 fun h => ?_).trans
      (by simp)
    exact absurd (congrArg Fin.val (h.1.symm.trans h.2.1)) (by simp)

end Hom

/-! ### Composites -/

section Comp

variable {Y'' : Type*} [Fintype Y''] [DecidableEq Y''] {P'' : TypeDAStructure dA dB ιB Y''}
  (hP'' : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → P''.coeff k = 0) (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0) (g : TypeDAHom P' P'') (f : TypeDAHom P P')

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` from the generators of `P ⊠ Q` to the first copy
of those of `P'' ⊠ Q` is `(g ∘ f) ⊠ Q`. -/
private theorem boxTypeDA_compConeHom_coeff_inl_inl
    (hc : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0)
    (hgf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p : Y × Z)
    (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inl q)) =
      ((g.comp f hdB).boxTypeDA Q hdB hP hP'' hgf).coeff n c p q := by
  obtain ⟨K₁, h₁⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ n
  obtain ⟨K₂, h₂⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP'' _ hgf n
  rw [h₁ (K₁ + K₂) (Nat.le_add_right _ _), h₂ (K₁ + K₂) (Nat.le_add_left _ _)]
  simp

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` between the generators of `P' ⊠ Q` and the second
copy of those of `P'' ⊠ Q` is `g ⊠ Q`. -/
private theorem boxTypeDA_compConeHom_coeff_inr_inr
    (hc : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) (n : ℕ) (c : Fin n → C) (p : Y' × Z)
    (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q)) =
      (g.boxTypeDA Q hdB hP' hP'' hg).coeff n c p q := by
  obtain ⟨K₁, h₁⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ n
  obtain ⟨K₂, h₂⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP' hP'' _ hg n
  rw [h₁ (K₁ + K₂) (Nat.le_add_right _ _), h₂ (K₁ + K₂) (Nat.le_add_left _ _)]
  simp

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` from the generators of `P ⊠ Q` to the second copy of
those of `P'' ⊠ Q` vanishes. -/
private theorem boxTypeDA_compConeHom_coeff_inl_inr
    (hc : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0) (n : ℕ)
    (c : Fin n → C)
    (p : Y × Z) (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q)) =
      0 := by
  obtain ⟨K, hK⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ n
  rw [hK K le_rfl]
  simp

include hι hdι in
/-- **Composites go to composites**: `(g ∘ f) ⊠ Q = (g ⊠ Q) ∘ (f ⊠ Q)` for homomorphisms
`f : P → P'` and `g : P' → P''`, when `Q` is left bounded or the operations of the bimodules and the
coefficients of the homomorphisms vanish from some arity on, the idempotents `ιB s` being idempotent
cycles. -/
theorem boxTypeDA_comp (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    (g.comp f hdB).boxTypeDA Q hdB hP hP'' (or_exists_forall_ge_comp_coeff_eq_zero hdB hf hg) =
      (g.boxTypeDA Q hdB hP' hP'' hg).comp (f.boxTypeDA Q hdB hP hP' hf) hdB := by
  -- Box with `Q` the homomorphism `fromBlocks (g ∘ f) 0 0 g` from the mapping cone of `f` to that
  -- of the identity of `P''`, and read its relation in the corner, where `f ⊠ Q` composed with
  -- `g ⊠ Q` meets `(g ∘ f) ⊠ Q` composed with the identity.
  have hgf := or_exists_forall_ge_comp_coeff_eq_zero hdB hf hg
  have hid : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).coeff k = 0 :=
    .inr (exists_forall_ge_id_coeff_eq_zero P'' hι hdι)
  have hc := f.or_exists_forall_ge_cone_coeff_eq_zero hP hP' hf
  have hci := (id P'' hι hdι).or_exists_forall_ge_cone_coeff_eq_zero hP'' hP'' hid
  have hΨ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0 :=
    hf.elim .inl fun hf =>
      hg.imp_right (exists_forall_ge_compConeHom_coeff_eq_zero hdB hι hdι g f hf)
  ext n c p q
  -- The relation of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` in the corner.
  have h := congrFun (congrFun (((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci
    hΨ).morphismDifferential_eq_zero n c) ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p)))
      ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q))
  rw [TypeDAStructure.morphismDifferential_apply_inl_inr_of_corner_eq_zero _ _ _ _ _
      (boxTypeDA_compConeHom_coeff_inl_inr (Q := Q) (hι := hι) (hdι := hdι) (hc := hc)
        (hci := hci) (hΨ := hΨ)),
    Matrix.zero_apply] at h
  simp only [boxTypeDA_compConeHom_coeff_inr_inr (Q := Q) (hP' := hP') (hP'' := hP'') (hι := hι)
      (hdι := hdι) (hc := hc) (hci := hci) (hΨ := hΨ) (hg := hg),
    boxTypeDA_compConeHom_coeff_inl_inl (Q := Q) (hP := hP) (hP'' := hP'') (hι := hι)
      (hdι := hdι) (hc := hc) (hci := hci) (hΨ := hΨ) (hgf := hgf)] at h
  simp only [TypeDAStructure.boxTypeDA_coeff, Equiv.sumProdDistrib_symm_apply_left,
    Equiv.sumProdDistrib_symm_apply_right, ← boxTypeDA_coeff_apply Q hdB hP hP' f hf,
    ← boxTypeDA_coeff_apply Q hdB hP'' hP'' (id P'' hι hdι) hid, boxTypeDA_id] at h
  rw [eq_comm, ← add_eq_zero_iff_eq_of_charTwo R, comp_coeff_apply,
    ← id_comp hι hdι hdB ((g.comp f hdB).boxTypeDA Q hdB hP hP'' hgf), comp_coeff_apply]
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply] using h

end Comp

/-! ### The homotopy `H ⊠ Q` -/

namespace Homotopy

variable {f g : TypeDAHom P P'} (H : f.Homotopy g) (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0)

variable (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
  (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
  (hH : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0)

/-- The columns of `(id, h) ⊠ Q` on the generators of `P ⊠ Q` are those of `id ⊠ Q`, the
identity. -/
private theorem boxTypeDA_toConeHom_coeff_inl
    (hU : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (f + g).cone.coeff k = 0)
    (hΦ : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0) (n : ℕ)
    (c : Fin n → C)
    (p p' : Y × Z) :
    ((H.toConeHom hι hdι).boxTypeDA Q hdB hP hU hΦ).coeff n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p')) =
      (id (P.boxTypeDA Q hdB hP) hι hdι).coeff n c p p' := by
  obtain ⟨K, hK⟩ := exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hU _ hΦ n
  have hid (k : ℕ) (hk : K + 1 ≤ k) : (id P hι hdι).coeff k = 0 :=
    id_coeff_eq_zero P hι hdι (by omega)
  rw [← boxTypeDA_id Q hdB hP hι hdι, boxTypeDA_coeff_eq_sum Q hdB hP hP _ _ hid,
    hK (K + 1) K.le_succ]
  simp [toConeHom_coeff_apply]

/-- **The homotopy `H ⊠ Q` between `f ⊠ Q` and `g ⊠ Q`** induced by a homotopy `H` between
homomorphisms `f` and `g` of type `DA` bimodules, for idempotents `ιB s` that are idempotent cycles,
when `Q` is left bounded or the operations of `P` and `P'` and the coefficients of `f`, `g` and `H`
vanish from some arity on. Its coefficients are the columns on the generators of `P' ⊠ Q` of the
homomorphism `(id, h) ⊠ Q` from `P ⊠ Q` to `cone (f + g) ⊠ Q`
(`TauCeti.TypeDAHom.Homotopy.toConeHom`), the sums over cuts and paths of the coefficients of `H`
(`TauCeti.TypeDAHom.Homotopy.exists_forall_ge_boxTypeDA_coeff_eq_sum`). -/
noncomputable def boxTypeDA :
    (f.boxTypeDA Q hdB hP hP' hf).Homotopy (g.boxTypeDA Q hdB hP hP' hg) where
  coeff n := (Matrix.submatrixLinearMap R _root_.id
    ((Equiv.sumProdDistrib Y Y' Z).symm ∘ .inr)).compMultilinearMap
      (((H.toConeHom hι hdι).boxTypeDA Q hdB hP
        ((f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP'
          (or_exists_forall_ge_add_coeff_eq_zero hf hg))
        (hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι))).coeff n)
  idem_mul_coeff n c p q := by
    simpa using ((H.toConeHom hι hdι).boxTypeDA Q hdB hP
      ((f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP'
        (or_exists_forall_ge_add_coeff_eq_zero hf hg))
      (hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι))).idem_mul_coeff n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
  coeff_mul_idem n c p q := by
    simpa using ((H.toConeHom hι hdι).boxTypeDA Q hdB hP
      ((f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP'
        (or_exists_forall_ge_add_coeff_eq_zero hf hg))
      (hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι))).coeff_mul_idem n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
  morphismDifferential_eq n c := by
    -- The relation `∂(H ⊠ Q) = f ⊠ Q + g ⊠ Q` is the relation of `(id, h) ⊠ Q` in these columns.
    have hU := (f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP'
      (or_exists_forall_ge_add_coeff_eq_zero hf hg)
    have hΦ := hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι)
    -- The block of `cone (f + g) ⊠ Q` on the generators of `P' ⊠ Q`.
    have h₂₂ (m : ℕ) (b : Fin m → C) (q₁ q₂ : Y' × Z) :
        ((f + g).cone.boxTypeDA Q hdB hU).coeff m b ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q₁))
          ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q₂)) =
        (P'.boxTypeDA Q hdB hP').coeff m b q₁ q₂ := by
      simpa using boxTypeDACoeff_cone_inr_inr Q hdB hP' (f + g) hU m b q₁.1 q₂.1 q₁.2 q₂.2
    ext p q
    have h := congrFun (congrFun (((H.toConeHom hι hdι).boxTypeDA Q hdB hP hU
      hΦ).morphismDifferential_eq_zero n c) p) ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
    rw [(P.boxTypeDA Q hdB hP).morphismDifferential_apply_inr _ (P'.boxTypeDA Q hdB hP') _ h₂₂,
      Matrix.zero_apply] at h
    rw [add_eq_zero_iff_eq_of_charTwo R] at h
    rw [h]
    -- Only the length-zero coefficient of `id ⊠ Q` contributes to the composite terms, by the
    -- idempotent of `p`.
    simp only [boxTypeDA_toConeHom_coeff_inl, id_coeff_apply, Fin.val_eq_zero_iff]
    rw [sum_eq_single (0 : Fin (n + 1)) (fun k _ hk => sum_eq_zero fun p' _ => by simp [hk])
      (by simp)]
    simp only [↓reduceIte, Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ]
    have hi := ((f + g).cone.boxTypeDA Q hdB hU).idem_mul_coeff n c
      ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p)) ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
    rw [TypeDAStructure.coeff_congr _ (show n - ((0 : Fin (n + 1)) : ℕ) = n by simp) (a := c)
      fun l => congrArg c (Fin.ext (by rw [Fin.val_cast]; simp))]
    simp only [TypeDAStructure.boxTypeDA_idem, TypeDAStructure.boxTypeDA_coeff,
      Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right, cone_idem,
      Sum.elim_inl] at hi ⊢
    rw [hi, ← boxTypeDA_coeff_apply Q hdB hP hP' (f + g)
        (or_exists_forall_ge_add_coeff_eq_zero hf hg),
      boxTypeDA_add Q hdB hP hP' f g hf hg, add_coeff, add_apply]

/-- **The coefficients of `H ⊠ Q` as finite sums over cuts and paths.** If `Q` is left bounded or
the operations of `P` and `P'` and the coefficients of `f`, `g` and `H` vanish from some arity on,
then for each `n` there is a `K₀` such that, for every `K ≥ K₀`, the coefficient of `H ⊠ Q` on
`c₁, …, cₙ` from `(y, z)` to `(y', z')` is the sum, over the lengths `k < K`, the cuts and the paths
of generators of `Q` from `z` to `z'`, of the coefficient from `y` to `y'` of `H` on the
coefficients of `Q` on the blocks, as for `f ⊠ Q`
(`TauCeti.TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum`). When the coefficients of `H` vanish
from arity `K` on, this holds for that `K` and all `n`
(`TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_sum`). -/
theorem exists_forall_ge_boxTypeDA_coeff_eq_sum (n : ℕ) :
    ∃ K₀, ∀ K, K₀ ≤ K → ∀ (c : Fin n → C) (p : Y × Z) (q : Y' × Z),
      (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q =
        ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
          if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
            H.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
              p.1 q.1
          else 0 := by
  obtain ⟨K₀, hK₀⟩ := TypeDAHom.exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP
    ((f + g).or_exists_forall_ge_cone_coeff_eq_zero hP hP'
      (or_exists_forall_ge_add_coeff_eq_zero hf hg)) (H.toConeHom hι hdι)
    (hH.imp_right (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι)) n
  refine ⟨K₀, fun K hK c p q => ?_⟩
  simp only [boxTypeDA, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply, Function.comp_apply, id_eq]
  rw [hK₀ K hK]
  simp [toConeHom_coeff_apply]

/-- **The coefficients of `H ⊠ Q` as sums over cuts and paths, for a bounded `H`.** If the
coefficients of `H` vanish from arity `K` on, the formula of
`TauCeti.TypeDAHom.Homotopy.exists_forall_ge_boxTypeDA_coeff_eq_sum` holds for that `K` in every
arity. -/
theorem boxTypeDA_coeff_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → H.coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p : Y × Z) (q : Y' × Z) :
    (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          H.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  obtain ⟨L, hL⟩ := H.exists_forall_ge_boxTypeDA_coeff_eq_sum Q hdB hP hP' hι hdι hf hg hH n
  rw [hL (K + L) (Nat.le_add_left _ _)]
  refine (sum_subset (range_subset_range.2 (Nat.le_add_right K L)) fun k _ hk => ?_).symm
  simp [hK k (by simpa using hk)]

end Homotopy

/-! ### Homotopy invariance in the first factor -/

namespace Homotopy

/-- **Homotopy invariance of `P ⊠ Q` in `P`.** Let `f : P → P'` and `g : P' → P` be homomorphisms of
type `DA` bimodules and `H` a homotopy between `g ∘ f` and the identity of `P`, the idempotents
`ιB s` being idempotent cycles. Suppose that `Q` is left bounded, or that the operations of `P` and
`P'` and the coefficients of `f`, `g` and `H` vanish from some arity on. Then `H ⊠ Q` is a homotopy
between `(g ⊠ Q) ∘ (f ⊠ Q)` and the identity of `P ⊠ Q`: `∂(H ⊠ Q) = (g ⊠ Q) ∘ (f ⊠ Q) + id`.
Applied with `P` and `P'` in both orders, a homotopy equivalence from `P` to `P'` induces one from
`P ⊠ Q` to `P' ⊠ Q`. -/
theorem morphismDifferential_boxTypeDA_eq_comp_add_id (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι))
    (hf : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hH : Q.IsLeftBounded ∨ ∃ K, ∀ k, K ≤ k → H.coeff k = 0) (n : ℕ)
    (c : Fin n → C) :
    (P.boxTypeDA Q hdB hP).morphismDifferential (P.boxTypeDA Q hdB hP)
        (H.boxTypeDA Q hdB hP hP hι hdι (or_exists_forall_ge_comp_coeff_eq_zero hdB hf hg)
          (.inr (exists_forall_ge_id_coeff_eq_zero P hι hdι)) hH).coeff n c =
      ((g.boxTypeDA Q hdB hP' hP hg).comp (f.boxTypeDA Q hdB hP hP' hf) hdB).coeff n c +
        (id (P.boxTypeDA Q hdB hP) hι hdι).coeff n c := by
  rw [Homotopy.morphismDifferential_eq, boxTypeDA_comp Q hdB hP hP' hP hι hdι g f hf hg,
    boxTypeDA_id]

end Homotopy

end TypeDAHom

end TauCeti
