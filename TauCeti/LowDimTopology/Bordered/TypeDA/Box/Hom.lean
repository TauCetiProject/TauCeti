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

For type `DA` bimodules `^B P_A`, `^B P'_A` and `^A Q_C` over a ring of characteristic two, the
operations of `P` and `P'` vanishing from some arity on, a homomorphism `f : P → P'`
(`TauCeti.TypeDAHom`) induces a homomorphism `f ⊠ Q` from the box tensor product `P ⊠ Q` to
`P' ⊠ Q` (`TauCeti.TypeDAStructure.boxTypeDA`), and a homotopy between `f` and `g` induces a
homotopy between `f ⊠ Q` and `g ⊠ Q`. Boxing with `Q` respects sums, identities and composites, so
a homotopy equivalence from `P` to `P'` induces one from `P ⊠ Q` to `P' ⊠ Q`: the box tensor
product of type `DA` bimodules is invariant under homotopy equivalences of its first factor.

* **The homomorphism `f ⊠ Q`** (`TauCeti.TypeDAHom.boxTypeDA`). The mapping cone of `f`
  (`TauCeti.TypeDAHom.cone`) is the type `DA` bimodule on `Y ⊕ Y'` with the coefficient matrices
  `fromBlocks δₙ fₙ 0 δ'ₙ`. Its box tensor product with `Q`, on the generators `(Y ⊕ Y') × Z`, has
  in its diagonal blocks the coefficients of `P ⊠ Q` and `P' ⊠ Q`, since along a path of generators
  of `Q` the operations of the cone only see the blocks of their own generators. Its corner is
  `f ⊠ Q`, and the structure relations of `cone f ⊠ Q` say in the corner that `f ⊠ Q` is a
  homomorphism (`TauCeti.TypeDAHom.ofCorner`). Read through
  `TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum`, the coefficient of `f ⊠ Q` from `(y, z)` to
  `(y', z')` is the sum, over the cuts of `c₁, …, cₙ` into consecutive, possibly empty, blocks
  and the paths of generators of `Q` from `z` to `z'` along them, of the coefficients of `f` from
  `y` to `y'` on the coefficients of `Q` on the blocks
  (`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum`): the formula for `P ⊠ Q` with `f` in place of the
  operations of `P`.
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
  (`TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_sum`).
* **Composites.** For `f : P → P'` and `g : P' → P''`, the family `fromBlocks (g ∘ f) 0 0 g` is a
  homomorphism from the mapping cone of `f` to that of the identity of `P''`: in its corner, the
  composite of `f` with `g` cancels that of `g ∘ f` with the identity. Its box tensor product with
  `Q` is a homomorphism whose blocks are `(g ∘ f) ⊠ Q`, `g ⊠ Q` and zero, between box tensor
  products of mapping cones whose corners are `f ⊠ Q` and `id ⊠ Q`. Its relation in the corner
  (`TauCeti.TypeDAStructure.morphismDifferential_apply_inl_inr`) is
  `(g ⊠ Q) ∘ (f ⊠ Q) + ((g ∘ f) ⊠ Q) ∘ id = 0`, so `(g ∘ f) ⊠ Q = (g ⊠ Q) ∘ (f ⊠ Q)`
  (`TauCeti.TypeDAHom.boxTypeDA_comp`).
* **Homotopy invariance.** For a homotopy `H` between `g ∘ f` and the identity of `P`, the homotopy
  `H ⊠ Q` is then one between `(g ⊠ Q) ∘ (f ⊠ Q)` and the identity of `P ⊠ Q`
  (`TauCeti.TypeDAHom.Homotopy.morphismDifferential_boxTypeDA_eq_comp_add_id`).

All the statements require the coefficients of the homomorphisms and homotopies to vanish from some
arity on, as the operations of `P` and `P'` do, so that the sums over cuts are finite.

## Main definitions

* `TauCeti.TypeDAHom.boxTypeDA`: the homomorphism `f ⊠ Q` from `P ⊠ Q` to `P' ⊠ Q`.
* `TauCeti.TypeDAHom.Homotopy.boxTypeDA`: the homotopy `H ⊠ Q` between `f ⊠ Q` and `g ⊠ Q`.

## Main results

* `TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum` and
  `TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_sum`: the coefficients of `f ⊠ Q` and `H ⊠ Q`
  as sums over cuts and paths.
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
  (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hP' : ∃ K, ∀ k, K ≤ k → P'.coeff k = 0)

/-! ### The box tensor product of a mapping cone -/

section ConeBlocks

variable (f : TypeDAHom P P') {K : ℕ} (hK : ∀ k, K ≤ k → f.cone.coeff k = 0)
include hK

omit [DecidableEq Y] [DecidableEq Y'] [CharP R 2] in
/-- The operations of `P` vanish beyond any arity beyond which those of the mapping cone do. -/
private theorem coeff_eq_zero_of_cone (k : ℕ) (hk : K ≤ k) : P.coeff k = 0 :=
  MultilinearMap.ext fun a => by
    ext y y'
    simpa using congrFun (congrFun (congrArg (· a) (hK k hk)) (.inl y)) (.inl y')

omit [DecidableEq Y] [DecidableEq Y'] [CharP R 2] in
/-- The operations of `P'` vanish beyond any arity beyond which those of the mapping cone do. -/
private theorem coeff_eq_zero_of_cone' (k : ℕ) (hk : K ≤ k) : P'.coeff k = 0 :=
  MultilinearMap.ext fun a => by
    ext y y'
    simpa using congrFun (congrFun (congrArg (· a) (hK k hk)) (.inr y)) (.inr y')

/-- The block of `cone f ⊠ Q` on the generators of `P` is `P ⊠ Q`. -/
private theorem boxTypeDACoeff_cone_inl_inl (n : ℕ) (c : Fin n → C) (y y' : Y) (z z' : Z) :
    f.cone.boxTypeDACoeff Q hdB n c (.inl y, z) (.inl y', z') =
      P.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  rw [TypeDAStructure.boxTypeDACoeff_eq_sum _ Q hdB hK,
    TypeDAStructure.boxTypeDACoeff_eq_sum _ Q hdB (coeff_eq_zero_of_cone f hK)]
  simp

/-- The block of `cone f ⊠ Q` on the generators of `P'` is `P' ⊠ Q`. -/
private theorem boxTypeDACoeff_cone_inr_inr (n : ℕ) (c : Fin n → C) (y y' : Y') (z z' : Z) :
    f.cone.boxTypeDACoeff Q hdB n c (.inr y, z) (.inr y', z') =
      P'.boxTypeDACoeff Q hdB n c (y, z) (y', z') := by
  rw [TypeDAStructure.boxTypeDACoeff_eq_sum _ Q hdB hK,
    TypeDAStructure.boxTypeDACoeff_eq_sum _ Q hdB (coeff_eq_zero_of_cone' f hK)]
  simp

/-- The corner of `cone f ⊠ Q`: the sum over cuts and paths of the coefficients of `f`. -/
private theorem boxTypeDACoeff_cone_inl_inr (n : ℕ) (c : Fin n → C) (y : Y) (y' : Y') (z z' : Z) :
    f.cone.boxTypeDACoeff Q hdB n c (.inl y, z) (.inr y', z') =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = z ∧ w (Fin.last k) = z' then
          f.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            y y'
        else 0 := by
  rw [TypeDAStructure.boxTypeDACoeff_eq_sum _ Q hdB hK]
  simp

end ConeBlocks

/-! ### The homomorphism `f ⊠ Q` -/

section Hom

/-- **The homomorphism `f ⊠ Q` induced on box tensor products of type `DA` bimodules** by a
homomorphism `f : P → P'` whose coefficients vanish from some arity on, from `P ⊠ Q` to `P' ⊠ Q`
(`TauCeti.TypeDAStructure.boxTypeDA`). It is the corner of the box tensor product of the mapping
cone of `f` with `Q`, whose diagonal blocks are `P ⊠ Q` and `P' ⊠ Q`; its coefficients are the sums
over cuts and paths of `TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum`. -/
noncomputable def boxTypeDA (f : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) :
    TypeDAHom (P.boxTypeDA Q hdB hP) (P'.boxTypeDA Q hdB hP') :=
  ofCorner (f.cone.boxTypeDA Q hdB (f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf))
    (Equiv.sumProdDistrib Y Y' Z).symm (fun _ => by simp) (fun _ => by simp)
    (fun n c p p₁ => by
      obtain ⟨K, hK⟩ := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
      simpa using boxTypeDACoeff_cone_inl_inl Q hdB f hK n c p.1 p₁.1 p.2 p₁.2)
    (fun n c p p₁ => by
      obtain ⟨K, hK⟩ := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
      simpa using boxTypeDACoeff_cone_inr_inr Q hdB f hK n c p.1 p₁.1 p.2 p₁.2)

/-- **The coefficients of `f ⊠ Q` as sums over cuts and paths.** If the coefficients of `f` vanish
from arity `K` on, the coefficient of `f ⊠ Q` on `c₁, …, cₙ` from `(y, z)` to `(y', z')` is the
sum, over the lengths `k < K`, the paths `0 = x₀ → x₁ → ⋯ → x_k = n` and the paths
`z = w₀ → w₁ → ⋯ → w_k = z'` of generators of `Q`, of the coefficient from `y` to `y'` of `f` on the
entries from `wₜ` to `wₜ₊₁` of the block matrix of `Q` from `xₜ` to `xₜ₊₁`: the formula
`TauCeti.TypeDAStructure.boxTypeDACoeff_eq_sum` for `P ⊠ Q`, with the coefficients of `f` in place
of the operations of `P`. -/
theorem boxTypeDA_coeff_eq_sum (f : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) {K : ℕ}
    (hK : ∀ k, K ≤ k → f.coeff k = 0) (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y' × Z) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          f.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  obtain ⟨L, hL⟩ := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
  have hKL (k : ℕ) (hk : K + L ≤ k) : f.cone.coeff k = 0 := hL k (by omega)
  rw [boxTypeDA, ofCorner_coeff_apply, TypeDAStructure.boxTypeDA_coeff]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right]
  rw [boxTypeDACoeff_cone_inl_inr Q hdB f hKL]
  refine (sum_subset (range_subset_range.2 (Nat.le_add_right K L)) fun k _ hk => ?_).symm
  simp [hK k (by simpa using hk)]

/-- The coefficients of `f ⊠ Q` are the corner of `cone f ⊠ Q`. -/
private theorem boxTypeDA_coeff_apply (f : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (n : ℕ) (c : Fin n → C) (p : Y × Z) (q : Y' × Z) :
    (f.boxTypeDA Q hdB hP hP' hf).coeff n c p q =
      f.cone.boxTypeDACoeff Q hdB n c (.inl p.1, p.2) (.inr q.1, q.2) := by
  simp [boxTypeDA]

/-- **`– ⊠ Q` is additive**: `(f + g) ⊠ Q = f ⊠ Q + g ⊠ Q`. -/
theorem boxTypeDA_add (f g : TypeDAHom P P') (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) (hfg : ∃ K, ∀ k, K ≤ k → (f + g).coeff k = 0) :
    (f + g).boxTypeDA Q hdB hP hP' hfg =
      f.boxTypeDA Q hdB hP hP' hf + g.boxTypeDA Q hdB hP hP' hg := by
  have ⟨Kf, hKf⟩ := hf
  have ⟨Kg, hKg⟩ := hg
  have hf' (k : ℕ) (hk : Kf + Kg ≤ k) : f.coeff k = 0 := hKf k (by omega)
  have hg' (k : ℕ) (hk : Kf + Kg ≤ k) : g.coeff k = 0 := hKg k (by omega)
  have hfg' (k : ℕ) (hk : Kf + Kg ≤ k) : (f + g).coeff k = 0 := by
    rw [add_coeff, hf' k hk, hg' k hk, add_zero]
  ext n c p q
  rw [add_coeff, add_apply, Matrix.add_apply,
    boxTypeDA_coeff_eq_sum Q hdB hP hP' _ hfg hfg',
    boxTypeDA_coeff_eq_sum Q hdB hP hP' _ hf hf', boxTypeDA_coeff_eq_sum Q hdB hP hP' _ hg hg']
  simp only [add_coeff, add_apply, Matrix.add_apply, ← sum_add_distrib, ite_add_ite,
    add_zero]

/-- **The identity induces the identity**: for idempotents `ιB s` that are idempotent cycles,
`id ⊠ Q` is the identity homomorphism of `P ⊠ Q`. Only the length-zero coefficient of the identity,
the diagonal matrix of the idempotents, contributes, on the empty cut of `c₁, …, cₙ` (so `n = 0`)
and the constant path of generators of `Q`. -/
@[simp]
theorem boxTypeDA_id (hι : ∀ s, IsIdempotentElem (ιB s)) (hdι : ∀ s, dB (ιB s) = 0)
    (hid : ∃ K, ∀ k, K ≤ k → (id P hι hdι).coeff k = 0) :
    (id P hι hdι).boxTypeDA Q hdB hP hP hid = id (P.boxTypeDA Q hdB hP) hι hdι := by
  ext n c p q
  rw [boxTypeDA_coeff_eq_sum Q hdB hP hP _ hid (K := 1)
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
  (hP'' : ∃ K, ∀ k, K ≤ k → P''.coeff k = 0) (hι : ∀ s, IsIdempotentElem (ιB s))
  (hdι : ∀ s, dB (ιB s) = 0) (g : TypeDAHom P' P'') (f : TypeDAHom P P')

/-- The coefficient matrices `fromBlocks (g ∘ f)ₙ 0 0 gₙ` from `cone f` to `cone id`. -/
private noncomputable def compConeCoeff (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (Matrix (Y ⊕ Y') (Y'' ⊕ Y'') B) where
  toFun a := Matrix.fromBlocks ((g.comp f hdB).coeff n a) 0 0 (g.coeff n a)
  map_update_add' a i x y := by
    simp only [MultilinearMap.map_update_add, Matrix.fromBlocks_add, add_zero]
  map_update_smul' a i c x := by
    simp only [MultilinearMap.map_update_smul, Matrix.fromBlocks_smul, smul_zero]

omit [DecidableEq Y] [DecidableEq Y'] [DecidableEq Y''] in
private theorem compConeCoeff_apply (n : ℕ) (a : Fin n → A) :
    compConeCoeff hdB g f n a = Matrix.fromBlocks ((g.comp f hdB).coeff n a) 0 0 (g.coeff n a) :=
  (rfl)

/-- **The homomorphism `fromBlocks (g ∘ f) 0 0 g` from `cone f` to `cone id`.** In the corner from
`Y` to the second copy of `Y''`, its differential of morphisms is the composite of the corner `f` of
`cone f` with `g`, plus the composite of `g ∘ f` with the corner `id` of `cone id`: twice `g ∘ f`,
which vanishes in characteristic two. -/
private noncomputable def compConeHom : TypeDAHom f.cone (id P'' hι hdι).cone where
  coeff := compConeCoeff hdB g f
  idem_mul_coeff n a i j := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [compConeCoeff_apply, (g.comp f hdB).idem_mul_coeff, g.idem_mul_coeff]
  coeff_mul_idem n a i j := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [compConeCoeff_apply, (g.comp f hdB).coeff_mul_idem, g.coeff_mul_idem]
  morphismDifferential_eq_zero n a := by
    have hmul : ungradedStasheffMul (compConeCoeff hdB g f) n a = Matrix.fromBlocks
        (ungradedStasheffMul (g.comp f hdB).coeff n a) 0 0 (ungradedStasheffMul g.coeff n a) := by
      cases n with
      | zero => simp
      | succ n =>
        ext (i | i) (j | j) <;>
          simp [ungradedStasheffMul_succ, compConeCoeff_apply, Matrix.sum_apply]
    -- `∑ (g ∘ f)ₖ idₙ₋ₖ = (g ∘ f)ₙ = ∑ fₖ gₙ₋ₖ`.
    have hid := congrArg (fun φ => φ.coeff n a) (id_comp hι hdι hdB (g.comp f hdB))
    simp only [comp_coeff_apply hdB (id P'' hι hdι)] at hid
    have hgf := comp_coeff_apply hdB g f n a
    have h₁ := (g.comp f hdB).morphismDifferential_eq_zero n a
    have h₂ := g.morphismDifferential_eq_zero n a
    rw [TypeDAStructure.morphismDifferential_def, hmul]
    ext (i | i) (j | j)
    · simpa [TypeDAStructure.morphismDifferential_def, ungradedStasheffDiff_def,
        compConeCoeff_apply, Matrix.sum_apply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_map] using congrFun (congrFun h₁ i) j
    · simp only [Matrix.add_apply, Matrix.sum_apply, cone_coeff_apply, compConeCoeff_apply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₁₂, Matrix.map_apply,
        ungradedStasheffDiff_def, Matrix.zero_apply, Matrix.mul_zero, Matrix.zero_mul, zero_add,
        add_zero, map_zero, sum_const_zero, sum_add_distrib]
      rw [← Matrix.sum_apply, ← Matrix.sum_apply, ← hgf, hid]
      exact add_self_eq_zero_of_charTwo R _
    · simp [ungradedStasheffDiff_def, compConeCoeff_apply, Matrix.sum_apply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_map]
    · simpa [TypeDAStructure.morphismDifferential_def, ungradedStasheffDiff_def,
        compConeCoeff_apply, Matrix.sum_apply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_map] using congrFun (congrFun h₂ i) j

omit [DecidableEq Y] [DecidableEq Y'] in
private theorem compConeHom_coeff_apply (n : ℕ) (a : Fin n → A) :
    (compConeHom hdB hι hdι g f).coeff n a =
      Matrix.fromBlocks ((g.comp f hdB).coeff n a) 0 0 (g.coeff n a) :=
  (rfl)

omit [DecidableEq Y] [DecidableEq Y'] in
private theorem exists_forall_ge_compConeHom_coeff_eq_zero
    (hgf : ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0 :=
  let ⟨K₁, h₁⟩ := hgf
  let ⟨K₂, h₂⟩ := hg
  ⟨K₁ + K₂, fun k hk => MultilinearMap.ext fun a => by
    simp [compConeHom_coeff_apply, h₁ k (by omega), h₂ k (by omega)]⟩

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` from the generators of `P ⊠ Q` to the first copy
of those of `P'' ⊠ Q` is `(g ∘ f) ⊠ Q`. -/
private theorem boxTypeDA_compConeHom_coeff_inl_inl
    (hc : ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0)
    (hgf : ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0) (n : ℕ) (c : Fin n → C) (p : Y × Z)
    (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inl q)) =
      ((g.comp f hdB).boxTypeDA Q hdB hP hP'' hgf).coeff n c p q := by
  have ⟨K₁, h₁⟩ := hΨ
  have ⟨K₂, h₂⟩ := hgf
  rw [boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ (K := K₁ + K₂) fun k hk => h₁ k (by omega),
    boxTypeDA_coeff_eq_sum Q hdB hP hP'' _ _ (K := K₁ + K₂) fun k hk => h₂ k (by omega)]
  simp [compConeHom_coeff_apply]

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` between the generators of `P' ⊠ Q` and the second
copy of those of `P'' ⊠ Q` is `g ⊠ Q`. -/
private theorem boxTypeDA_compConeHom_coeff_inr_inr
    (hc : ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0) (n : ℕ) (c : Fin n → C) (p : Y' × Z) (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q)) =
      (g.boxTypeDA Q hdB hP' hP'' hg).coeff n c p q := by
  have ⟨K₁, h₁⟩ := hΨ
  have ⟨K₂, h₂⟩ := hg
  rw [boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ (K := K₁ + K₂) fun k hk => h₁ k (by omega),
    boxTypeDA_coeff_eq_sum Q hdB hP' hP'' _ _ (K := K₁ + K₂) fun k hk => h₂ k (by omega)]
  simp [compConeHom_coeff_apply]

/-- The block of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` from the generators of `P ⊠ Q` to the second copy of
those of `P'' ⊠ Q` vanishes. -/
private theorem boxTypeDA_compConeHom_coeff_inl_inr
    (hc : ∃ K, ∀ k, K ≤ k → f.cone.coeff k = 0)
    (hci : ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).cone.coeff k = 0)
    (hΨ : ∃ K, ∀ k, K ≤ k → (compConeHom hdB hι hdι g f).coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p : Y × Z) (q : Y'' × Z) :
    ((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci hΨ).coeff n c
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p))
        ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q)) =
      0 := by
  have ⟨K, hK⟩ := hΨ
  rw [boxTypeDA_coeff_eq_sum Q hdB hc hci _ hΨ hK]
  simp [compConeHom_coeff_apply]

include hι hdι in
/-- **Composites go to composites**: `(g ∘ f) ⊠ Q = (g ⊠ Q) ∘ (f ⊠ Q)` for homomorphisms
`f : P → P'` and `g : P' → P''` whose coefficients vanish from some arity on, as do those of
`g ∘ f` (`TauCeti.TypeDAHom.comp_coeff_eq_zero`). The proof boxes with `Q` the homomorphism
`fromBlocks (g ∘ f) 0 0 g` from the mapping cone of `f` to that of the identity of `P''`, and reads
its relation in the corner, where `f ⊠ Q` composed with `g ⊠ Q` meets `(g ∘ f) ⊠ Q` composed with
the identity. It uses the identity of `P''`, which needs the idempotents `ιB s` to be idempotent
cycles. -/
theorem boxTypeDA_comp (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hgf : ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0) :
    (g.comp f hdB).boxTypeDA Q hdB hP hP'' hgf =
      (g.boxTypeDA Q hdB hP' hP'' hg).comp (f.boxTypeDA Q hdB hP hP' hf) hdB := by
  have hc := f.exists_forall_ge_cone_coeff_eq_zero hP hP' hf
  have hid : ∃ K, ∀ k, K ≤ k → (id P'' hι hdι).coeff k = 0 :=
    ⟨1, fun k hk => id_coeff_eq_zero P'' hι hdι (by omega)⟩
  have hci := (id P'' hι hdι).exists_forall_ge_cone_coeff_eq_zero hP'' hP'' hid
  have hΨ := exists_forall_ge_compConeHom_coeff_eq_zero hdB hι hdι g f hgf hg
  ext n c p q
  -- The relation of `fromBlocks (g ∘ f) 0 0 g ⊠ Q` in the corner.
  have h := congrFun (congrFun (((compConeHom hdB hι hdι g f).boxTypeDA Q hdB hc hci
    hΨ).morphismDifferential_eq_zero n c) ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p)))
      ((Equiv.sumProdDistrib Y'' Y'' Z).symm (.inr q))
  rw [TypeDAStructure.morphismDifferential_apply_inl_inr _ _ _ _ _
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

omit [DecidableEq Y'] [Fintype Z] [DecidableEq Z] in
private theorem exists_forall_ge_toConeHom_coeff_eq_zero
    (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0) :
    ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0 :=
  let ⟨K, hK⟩ := hH
  ⟨K + 1, toConeHom_coeff_eq_zero H hι hdι hK⟩

variable (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
  (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0)

omit [DecidableEq Y] [DecidableEq Y'] [Fintype Z] [DecidableEq Z] [CharP R 2] in
include hf hg in
private theorem exists_forall_ge_cone_add_coeff_eq_zero (hP : ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hP' : ∃ K, ∀ k, K ≤ k → P'.coeff k = 0) : ∃ K, ∀ k, K ≤ k → (f + g).cone.coeff k = 0 :=
  (f + g).exists_forall_ge_cone_coeff_eq_zero hP hP' (exists_forall_ge_add_coeff_eq_zero hf hg)

/-- The columns of `(id, h) ⊠ Q` on the generators of `P ⊠ Q` are those of `id ⊠ Q`, the
identity. -/
private theorem boxTypeDA_toConeHom_coeff_inl
    (hU : ∃ K, ∀ k, K ≤ k → (f + g).cone.coeff k = 0)
    (hΦ : ∃ K, ∀ k, K ≤ k → (H.toConeHom hι hdι).coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p p' : Y × Z) :
    ((H.toConeHom hι hdι).boxTypeDA Q hdB hP hU hΦ).coeff n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inl p')) =
      (id (P.boxTypeDA Q hdB hP) hι hdι).coeff n c p p' := by
  have ⟨K, hK⟩ := hΦ
  have hK' (k : ℕ) (hk : K + 1 ≤ k) : (H.toConeHom hι hdι).coeff k = 0 := hK k (by omega)
  have hid (k : ℕ) (hk : K + 1 ≤ k) : (id P hι hdι).coeff k = 0 :=
    id_coeff_eq_zero P hι hdι (by omega)
  rw [← boxTypeDA_id Q hdB hP hι hdι ⟨K + 1, hid⟩, boxTypeDA_coeff_eq_sum Q hdB hP hP _ _ hid,
    boxTypeDA_coeff_eq_sum Q hdB hP _ _ _ hK']
  simp [toConeHom_coeff_apply]

/-- **The homotopy `H ⊠ Q` between `f ⊠ Q` and `g ⊠ Q`** induced by a homotopy `H` between
homomorphisms `f` and `g` of type `DA` bimodules, for idempotents `ιB s` that are idempotent cycles
and coefficients of `f`, `g` and `H` vanishing from some arity on. Its coefficients are the columns
on the generators of `P' ⊠ Q` of the homomorphism `(id, h) ⊠ Q` from `P ⊠ Q` to
`cone (f + g) ⊠ Q` (`TauCeti.TypeDAHom.Homotopy.toConeHom`), the sums over cuts and paths of the
coefficients of `H` (`TauCeti.TypeDAHom.Homotopy.boxTypeDA_coeff_eq_sum`), and its relation
`∂(H ⊠ Q) = f ⊠ Q + g ⊠ Q` is the relation of `(id, h) ⊠ Q` in these columns. -/
noncomputable def boxTypeDA :
    (f.boxTypeDA Q hdB hP hP' hf).Homotopy (g.boxTypeDA Q hdB hP hP' hg) where
  coeff n := (Matrix.submatrixLinearMap R _root_.id
    ((Equiv.sumProdDistrib Y Y' Z).symm ∘ .inr)).compMultilinearMap
      (((H.toConeHom hι hdι).boxTypeDA Q hdB hP
        (exists_forall_ge_cone_add_coeff_eq_zero hf hg hP hP')
        (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι hH)).coeff n)
  idem_mul_coeff n c p q := by
    simpa using ((H.toConeHom hι hdι).boxTypeDA Q hdB hP
      (exists_forall_ge_cone_add_coeff_eq_zero hf hg hP hP')
      (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι hH)).idem_mul_coeff n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
  coeff_mul_idem n c p q := by
    simpa using ((H.toConeHom hι hdι).boxTypeDA Q hdB hP
      (exists_forall_ge_cone_add_coeff_eq_zero hf hg hP hP')
      (exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι hH)).coeff_mul_idem n c p
        ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q))
  morphismDifferential_eq n c := by
    have hU := exists_forall_ge_cone_add_coeff_eq_zero hf hg hP hP'
    have hΦ := exists_forall_ge_toConeHom_coeff_eq_zero H hι hdι hH
    -- The block of `cone (f + g) ⊠ Q` on the generators of `P' ⊠ Q`.
    have h₂₂ (m : ℕ) (b : Fin m → C) (q₁ q₂ : Y' × Z) :
        ((f + g).cone.boxTypeDA Q hdB hU).coeff m b ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q₁))
          ((Equiv.sumProdDistrib Y Y' Z).symm (.inr q₂)) =
        (P'.boxTypeDA Q hdB hP').coeff m b q₁ q₂ := by
      obtain ⟨K, hK⟩ := hU
      simpa using boxTypeDACoeff_cone_inr_inr Q hdB (f + g) hK m b q₁.1 q₂.1 q₁.2 q₂.2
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
    rw [hi, ← boxTypeDA_coeff_apply Q hdB hP hP' (f + g) (exists_forall_ge_add_coeff_eq_zero hf hg),
      boxTypeDA_add Q hdB hP hP' f g hf hg, add_coeff, add_apply]

/-- **The coefficients of `H ⊠ Q` as sums over cuts and paths.** If the coefficients of `H` vanish
from arity `K` on, the coefficient of `H ⊠ Q` on `c₁, …, cₙ` from `(y, z)` to `(y', z')` is the sum,
over the lengths `k < K`, the cuts and the paths of generators of `Q` from `z` to `z'`, of the
coefficient from `y` to `y'` of `H` on the coefficients of `Q` on the blocks, as for `f ⊠ Q`
(`TauCeti.TypeDAHom.boxTypeDA_coeff_eq_sum`). -/
theorem boxTypeDA_coeff_eq_sum {K : ℕ} (hK : ∀ k, K ≤ k → H.coeff k = 0) (n : ℕ) (c : Fin n → C)
    (p : Y × Z) (q : Y' × Z) :
    (H.boxTypeDA Q hdB hP hP' hι hdι hf hg hH).coeff n c p q =
      ∑ k ∈ range K, ∑ x : Fin (k + 1) → Fin (n + 1), ∑ w : Fin (k + 1) → Z,
        if x 0 = 0 ∧ x (Fin.last k) = Fin.last n ∧ w 0 = p.2 ∧ w (Fin.last k) = q.2 then
          H.coeff k (fun t => Q.blockMatrix c (x t.castSucc) (x t.succ) (w t.castSucc) (w t.succ))
            p.1 q.1
        else 0 := by
  simp only [boxTypeDA, LinearMap.compMultilinearMap_apply, Matrix.submatrixLinearMap_apply,
    Matrix.submatrix_apply, Function.comp_apply, id_eq]
  rw [TypeDAHom.boxTypeDA_coeff_eq_sum Q hdB hP _ _ _ (toConeHom_coeff_eq_zero H hι hdι hK),
    sum_range_succ]
  simp [toConeHom_coeff_apply, hK K le_rfl]

end Homotopy

/-! ### Homotopy invariance in the first factor -/

namespace Homotopy

/-- **Homotopy invariance of `P ⊠ Q` in `P`.** Let `f : P → P'` and `g : P' → P` be homomorphisms
of type `DA` bimodules and `H` a homotopy between `g ∘ f` and the identity of `P`, all with
coefficients vanishing from some arity on, the idempotents `ιB s` being idempotent cycles. Then
`H ⊠ Q` is a homotopy between `(g ⊠ Q) ∘ (f ⊠ Q)` and the identity of `P ⊠ Q`:
`∂(H ⊠ Q) = (g ⊠ Q) ∘ (f ⊠ Q) + id`. Applied with `P` and `P'` in both orders, a homotopy
equivalence from `P` to `P'` induces one from `P ⊠ Q` to `P' ⊠ Q`. -/
theorem morphismDifferential_boxTypeDA_eq_comp_add_id (hι : ∀ s, IsIdempotentElem (ιB s))
    (hdι : ∀ s, dB (ιB s) = 0) {f : TypeDAHom P P'} {g : TypeDAHom P' P}
    (H : (g.comp f hdB).Homotopy (id P hι hdι)) (hf : ∃ K, ∀ k, K ≤ k → f.coeff k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.coeff k = 0)
    (hgf : ∃ K, ∀ k, K ≤ k → (g.comp f hdB).coeff k = 0)
    (hid : ∃ K, ∀ k, K ≤ k → (id P hι hdι).coeff k = 0) (hH : ∃ K, ∀ k, K ≤ k → H.coeff k = 0)
    (n : ℕ) (c : Fin n → C) :
    (P.boxTypeDA Q hdB hP).morphismDifferential (P.boxTypeDA Q hdB hP)
        (H.boxTypeDA Q hdB hP hP hι hdι hgf hid hH).coeff n c =
      ((g.boxTypeDA Q hdB hP' hP hg).comp (f.boxTypeDA Q hdB hP hP' hf) hdB).coeff n c +
        (id (P.boxTypeDA Q hdB hP) hι hdι).coeff n c := by
  rw [(H.boxTypeDA Q hdB hP hP hι hdι hgf hid hH).morphismDifferential_eq,
    boxTypeDA_comp Q hdB hP hP' hP hι hdι g f hf hg hgf, boxTypeDA_id]

end Homotopy

end TypeDAHom

end TauCeti
