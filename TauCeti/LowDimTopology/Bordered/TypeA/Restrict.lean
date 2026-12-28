/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Basic

/-!
# Box tensor differentials of module maps, restrictions and relabellings

The box tensor differential `∂` of an `A∞` module `M` with a type `D` structure `N`
(`TauCeti.TypeDStructure.typeABoxDifferential`) is compatible with the basic operations on its two
arguments:

* a linear map `M → M'` intertwining the operations of two `A∞` modules intertwines their box
  tensor differentials;
* if no coefficient of `N` leads from the generators satisfying `p` to the others, the box tensor
  differential of the restriction of `N` to them (`TauCeti.TypeDStructure.restrict`) is that of `N`
  on row vectors vanishing off them, and such row vectors have differentials vanishing off them;
* relabelling the generators of `N` along an equivalence (`TauCeti.TypeDStructure.reindex`)
  relabels its box tensor differential.

## Main results

* `TauCeti.TypeDStructure.typeABoxDifferential_comp_apply`: maps of modules intertwining the
  operations intertwine the box tensor differentials.
* `TauCeti.TypeDStructure.typeABoxDifferential_restrict_apply` and
  `TauCeti.TypeDStructure.typeABoxDifferential_restrict_apply_of_act_eq_zero`: the box tensor
  differential of a restriction.
* `TauCeti.TypeDStructure.typeABoxDifferential_apply_eq_zero_of_not_of_act_eq_zero`: the box tensor
  differential does not leave a closed set of generators.
* `TauCeti.TypeDStructure.typeABoxDifferential_reindex_apply`: the box tensor differential of a
  relabelling.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `D` structures).
-/

public section

open Finset

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X]
  (N : TypeDStructure d ι X) (Mm : UngradedAInfinityRightModule d M)

/-- **Box tensor differentials commute with maps of modules.** A linear map `e : M → M'`
intertwining the operations of two `A∞` modules intertwines their box tensor differentials with
`N`, applied to the row vectors entrywise, when the operations of both matrix modules along the
coefficient matrix of `N` vanish from some arity on. -/
theorem typeABoxDifferential_comp_apply {M' : Type*} [AddCommGroup M'] [Module R M']
    (Mm' : UngradedAInfinityRightModule d M') (e : M →ₗ[R] M')
    (he : ∀ n a m, Mm'.act n a (e m) = e (Mm.act n a m)) {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0)
    (hK' : ∀ n, K ≤ n → (Mm'.matrixAct X n fun _ => N.coeff) = 0) (φ : X → M) (z : X) :
    N.typeABoxDifferential Mm' (fun x => e (φ x)) z = e (N.typeABoxDifferential Mm φ z) := by
  rw [N.typeABoxDifferential_apply_eq_sum Mm' hK', N.typeABoxDifferential_apply_eq_sum Mm hK]
  simp only [map_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun x _ => ?_
  split_ifs
  · exact he _ _ _
  · exact (map_zero e).symm

variable {p : X → Prop} [DecidablePred p] (hp : ∀ x y, p x → ¬p y → N.coeff x y = 0)

include hp in
/-- **The box tensor differential of a restriction.** If no coefficient of `N` leads from the
generators satisfying `p` to the others, the box tensor differential of the restriction of `N` to
them is that of `N` on row vectors vanishing off them, when the operations of the matrix module of
`M` along the coefficient matrix of `N` vanish from some arity on, for instance because `N` is
bounded (`TauCeti.TypeDStructure.IsBounded.exists_matrixAct_eq_zero`). -/
theorem typeABoxDifferential_restrict_apply {K : ℕ}
    (hK : ∀ n, K ≤ n → (Mm.matrixAct X n fun _ => N.coeff) = 0) {φ : X → M}
    (hφ : ∀ x, ¬p x → φ x = 0) (z : {x // p x}) :
    (N.restrict p hp).typeABoxDifferential Mm (fun x => φ x) z = N.typeABoxDifferential Mm φ z := by
  -- The operations along `N` on row vectors vanishing off `p` are those along the restriction.
  have hact (n : ℕ) {ψ : X → M} (hψ : ∀ x, ¬p x → ψ x = 0) (z : {x // p x}) :
      Mm.matrixAct {x // p x} n (fun _ => (N.restrict p hp).coeff) (fun x => ψ x) z =
        Mm.matrixAct X n (fun _ => N.coeff) ψ z :=
    (Mm.matrixAct_apply_of_injective_of_forall_notMem_range Subtype.val_injective _ _
      (fun _ _ _ => by rw [restrict_coeff]) (fun _ a b hb => hp _ _ a.property fun hpb =>
        hb ⟨⟨b, hpb⟩, rfl⟩) (fun a ha => hψ a fun hpa => ha ⟨⟨a, hpa⟩, rfl⟩) z).symm
  -- Extending a row vector by zero, the operations along the restriction vanish with those of `N`.
  have hK' (n : ℕ) (hn : K ≤ n) :
      (Mm.matrixAct {x // p x} n fun _ => (N.restrict p hp).coeff) = 0 := by
    refine LinearMap.ext fun ψ => funext fun z => ?_
    have h := hact n (ψ := fun x => if hx : p x then ψ ⟨x, hx⟩ else 0)
      (fun x hx => dite_eq_right hx) z
    simp only [Subtype.prop, dite_true, Subtype.coe_eta, hK n hn] at h
    exact h
  rw [typeABoxDifferential_def, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K) fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act, hK' n hn],
    UngradedAInfinityRightModule.twistedDifferential_eq_sum _ (K := K) fun n hn => by
      rw [UngradedAInfinityRightModule.matrix_act, hK n hn]]
  simp only [LinearMap.sum_apply, Finset.sum_apply, UngradedAInfinityRightModule.matrix_act]
  exact sum_congr rfl fun n _ => hact n hφ z

include hp in
/-- **The box tensor differential of a restriction**, when the operations of `M` vanish from some
arity on: it is that of `N` on row vectors vanishing off the generators satisfying `p`. -/
theorem typeABoxDifferential_restrict_apply_of_act_eq_zero {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : ∀ x, ¬p x → φ x = 0) (z : {x // p x}) :
    (N.restrict p hp).typeABoxDifferential Mm (fun x => φ x) z = N.typeABoxDifferential Mm φ z :=
  N.typeABoxDifferential_restrict_apply Mm hp (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero X (hK n hn), _root_.zero_apply]) hφ z

omit [DecidablePred p] in
include hp in
/-- **The box tensor differential does not leave a closed set of generators.** If no coefficient
of `N` leads from the generators satisfying `p` to the others, the box tensor differential of a
row vector vanishing off them vanishes off them, when the operations of `M` vanish from some arity
on. -/
theorem typeABoxDifferential_apply_eq_zero_of_not_of_act_eq_zero {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) {φ : X → M} (hφ : ∀ x, ¬p x → φ x = 0) {z : X}
    (hz : ¬p z) : N.typeABoxDifferential Mm φ z = 0 := by
  rw [N.typeABoxDifferential_apply_eq_sum_of_act_eq_zero Mm hK]
  refine sum_eq_zero fun n _ => sum_eq_zero fun x _ => ?_
  split_ifs with hxz
  · by_cases hx0 : p (x 0)
    · -- A path from a generator satisfying `p` to one that does not steps out of `p`.
      obtain ⟨l, hl⟩ : ∃ l : Fin n, p (x l.castSucc) ∧ ¬p (x l.succ) := by
        by_contra! hne
        have hmem (k : Fin (n + 1)) : p (x k) := by
          induction k using Fin.induction with
          | zero => exact hx0
          | succ k ih => exact hne k ih
        exact hz (hxz ▸ hmem (Fin.last n))
      rw [(Mm.act n).map_coord_zero l (hp _ _ hl.1 hl.2), LinearMap.zero_apply]
    · rw [hφ _ hx0, map_zero]
  · rfl

/-- **The box tensor differential of a relabelling.** Relabelling the generators of `N` along an
equivalence `e : X ≃ X'` relabels its box tensor differential. -/
theorem typeABoxDifferential_reindex_apply {X' : Type*} [Fintype X'] [DecidableEq X'] (e : X ≃ X')
    (φ : X → M) (z : X) :
    (N.reindex e).typeABoxDifferential Mm (φ ∘ e.symm) (e z) = N.typeABoxDifferential Mm φ z := by
  rw [typeABoxDifferential_def, typeABoxDifferential_def, coeff_reindex,
    UngradedAInfinityRightModule.twistedDifferential_reindex_apply]

end TypeDStructure

end TauCeti
