/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Twisted

/-!
# Strictly unital morphisms and homotopies of ungraded `A∞` bimodules

A morphism `f` of ungraded `A∞` bimodules `_B M_A → _B M'_A`
(`TauCeti.UngradedAInfinityBimoduleHom`) is **strictly unital** for families `ιB` of elements of
`B` and `ιA` of elements of `A`, typically their idempotents, when every component `f_{i,1,j}` with
`i + j ≥ 1` vanishes as soon as one of its algebra inputs is a unit
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`); likewise for a homotopy
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital`). These are the morphisms and
homotopies of type `AA` bimodules of bordered Heegaard Floer homology. The identity is strictly
unital, and so is a composite of strictly unital morphisms.

**Right units and components.** Let `M` and `M'` be strictly unital bimodules
(`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`) over a ring of characteristic two, and let
the unit `ιA t` be a cycle. For a strictly unital morphism `f`, the relation of `f` with the right
inputs `a₁, …, aₙ, ιA t` has only two terms in which `ιA t` is not among the inputs of a component
or an operation with at least two algebra inputs, so

* `m'_{0,1,1}(f_{i,1,0}(b, m), ιA t) = f_{i,1,0}(b, m_{0,1,1}(m, ιA t))`
  (`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map_zero`);
* `m'_{0,1,1}(f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`
  (`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map`).

The same holds for a strictly unital homotopy between strictly unital morphisms, whose relation has
the components of the two morphisms, which vanish on `ιA t`, on its right-hand side. Twisting by a
matrix `β` of coefficients whose column `z` has the right unit `ιA t`, the `z`-component of a
twisted component of the morphism of matrix bimodules is then fixed by `m'_{0,1,1}(·, ιA t)`
whenever that of its argument is fixed by `m_{0,1,1}(·, ιA t)`
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`
and its homotopy analogue). This is what makes the maps of type `AA` box tensor products induced
by `f` and by a homotopy preserve the box tensor products over the idempotents, as the analogous
statement
`TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital.act_zero_one_matrix_twistedLeftAct_apply`
does for the operations.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`: strictly unital morphisms.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital`: strictly unital homotopies.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.isStrictlyUnital_id`,
  `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.comp`: the identity and composites.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.matrix`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.matrix`: the morphisms and
  homotopies of matrix bimodules, for the diagonal matrices of units.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map_zero`,
  `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map`: a right unit commutes
  with the components of a strictly unital morphism, and their homotopy analogues
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.act_zero_one_map_zero` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.act_zero_one_map`.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`
  and its analogue `Homotopy.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply` for
  homotopies, in the same namespace: twisting preserves the summands of the right units.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.twistedLeftMap_eq_zero`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.twistedLeftMap_eq_zero`:
  twisted components vanish on a left unit.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (strictly unital type `AA` bimodules, their morphisms and homotopies).
-/

public section

open Finset

namespace TauCeti

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {S T : Type*} {ιB : S → B} {ιA : T → A}

/-! ### Families of components vanishing on right units -/

section Family

/-- Components of a family with equal numbers of inputs, equal inputs and equal module inputs
agree. -/
private theorem family_apply_congr {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P]
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] P)))
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {b : Fin i → B} {b' : Fin i' → B}
    {a : Fin j → A} {a' : Fin j' → A} (hb : ∀ l, b l = b' (Fin.cast hi l))
    (ha : ∀ l, a l = a' (Fin.cast hj l)) {m m' : N} (hm : m = m') :
    F i j b a m = F i' j' b' a' m' := by
  subst hi hj hm
  simp only [Fin.cast_eq_self] at hb ha
  rw [funext hb, funext ha]

variable {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))}

/-- The left-hand side of the relation of a family of components with `i` left and `j` right
inputs, as in `TauCeti.UngradedAInfinityBimoduleHom.stasheff`. -/
private noncomputable def relation (Mm : UngradedAInfinityBimodule dB dA M)
    (Mm' : UngradedAInfinityBimodule dB dA M')
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) : M' :=
  ungradedBimoduleComp F Mm.act i j b a m + ungradedBimoduleComp Mm'.act F i j b a m +
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j a) dB i b m +
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j a) i b m +
    ungradedStasheffDiff (fun n => F i n b) dA j a m +
    ungradedStasheffMul (fun n => F i n b) j a m

/-- The differential terms in the left inputs of a relation vanish when one of the right inputs is
a unit on which the family vanishes. -/
private theorem left_diff_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} {t : T} (hk : c k = ιA t) (m : M) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j c) dB i b m = 0 := by
  rw [ungradedStasheffDiff_apply]
  exact sum_eq_zero fun l _ => by
    rw [ungradedBimoduleLeftFamily_apply, hF _ _ _ _ k t hk, LinearMap.zero_apply]

/-- The product terms in the left inputs of a relation vanish when one of the right inputs is a
unit on which the family vanishes. -/
private theorem left_mul_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} {t : T} (hk : c k = ιA t) (m : M) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j c) i b m = 0 := by
  cases i with
  | zero => exact ungradedStasheffMul_zero_apply _ _ _
  | succ i =>
    rw [ungradedStasheffMul_succ_apply]
    exact sum_eq_zero fun l _ => by
      rw [ungradedBimoduleLeftFamily_apply, hF _ _ _ _ k t hk, LinearMap.zero_apply]

/-- **A right unit commutes with the components without right inputs of a family** whose relation
with the single right input `ιA t` vanishes and which vanishes on right units, for strictly unital
bimodules over a ring of characteristic two. -/
private theorem act_zero_one_family_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M)
    (hrel : relation Mm Mm' F i 1 b (fun _ => ιA t) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  -- Among the composite terms of `F` after the operations of `M`, only
  -- `F_{i,1,0}(b, m_{0,1,1}(m, ιA t))` survives.
  have hA : ungradedBimoduleComp F Mm.act i 1 b (fun _ => ιA t) m =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
    rw [ungradedBimoduleComp_def, Fintype.sum_eq_single (Fin.last i) fun p hp => by
      have hp' : (p : ℕ) < i := Fin.val_lt_last hp
      rw [Fin.sum_univ_two, hF _ (1 - ↑(0 : Fin 2)) _ _ ⟨0, by simp⟩ t rfl, LinearMap.zero_apply,
        zero_add, hMm.act_eq_zero_of_right (j := ↑(1 : Fin 2)) (l := ⟨0, by simp⟩) (t := t)
          (by simp; omega) _ rfl, LinearMap.zero_apply, map_zero]]
    rw [Fin.sum_univ_two, hF _ (1 - ↑(0 : Fin 2)) _ _ ⟨0, by simp⟩ t rfl, LinearMap.zero_apply,
      zero_add]
    exact family_apply_congr F (by simp) (by simp) (fun _ => rfl)
      (fun l => absurd l.isLt (by simp))
      (family_apply_congr Mm.act (by simp) (by simp) (fun l => absurd l.isLt (by simp))
        (fun _ => rfl) rfl)
  -- Among the composite terms of the operations of `M'` after `F`, only
  -- `m'_{0,1,1}(F_{i,1,0}(b, m), ιA t)` survives.
  have hB : ungradedBimoduleComp Mm'.act F i 1 b (fun _ => ιA t) m =
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) := by
    rw [ungradedBimoduleComp_def, Fintype.sum_eq_single 0 fun p hp => by
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      rw [Fin.sum_univ_two, hF _ (↑(1 : Fin 2)) _ _ ⟨0, by simp⟩ t rfl, LinearMap.zero_apply,
        map_zero, add_zero, hMm'.act_eq_zero_of_right (j := 1 - ↑(0 : Fin 2)) (l := ⟨0, by simp⟩)
          (t := t) (by simp; omega) _ rfl, LinearMap.zero_apply]]
    rw [Fin.sum_univ_two, hF _ (↑(1 : Fin 2)) _ _ ⟨0, by simp⟩ t rfl, LinearMap.zero_apply,
      map_zero, add_zero]
    exact family_apply_congr Mm'.act (by simp) (by simp) (fun l => absurd l.isLt (by simp))
      (fun _ => rfl)
      (family_apply_congr F (by simp) (by simp)
        (fun l => congrArg b (Fin.ext (by
          simp only [Fin.val_zero, zero_add]; exact (Fin.val_cast _ _).symm)))
        (fun l => absurd l.isLt (by simp)) rfl)
  -- The differential term in the right input vanishes since `dA (ιA t) = 0`, and there is no
  -- product term in the right inputs.
  have hD : ungradedStasheffDiff (fun n => F i n b) dA 1 (fun _ => ιA t) m = 0 := by
    rw [ungradedStasheffDiff_apply, Fin.sum_univ_one, (F i 1 b).map_coord_zero 0 (by simp [ht]),
      LinearMap.zero_apply]
  have hM : ungradedStasheffMul (fun n => F i n b) 1 (fun _ => ιA t) m = 0 := by
    rw [ungradedStasheffMul_succ_apply, Fin.sum_univ_zero]
  rw [relation, left_diff_eq_zero hF b (k := 0) rfl, left_mul_eq_zero hF b (k := 0) rfl, hA, hB,
    hD, hM, add_zero, add_zero, add_zero, add_zero, add_eq_zero_iff_eq_of_charTwo R] at hrel
  exact hrel.symm

/-- Every composite term of a family `F` after the operations of `M`, with right inputs
`a₁, …, aₙ₊₁, ιA t`, has `ιA t` among the inputs of `F` or of an operation of `M` with at least two
algebra inputs, so they all vanish. -/
private theorem comp_family_act_snoc_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedBimoduleComp F Mm.act i (n + 2) b (Fin.snoc a (ιA t)) m = 0 := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rw [ungradedBimoduleComp_def]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases hq : (q : ℕ) = n + 2
  · rw [hMm.act_eq_zero_of_right (i := i - p) (l := ⟨n + 1, by omega⟩) (t := t) (by omega) _
      (by rw [← hcl]; congr 1), LinearMap.zero_apply, map_zero]
  · have := q.isLt
    rw [hF _ _ _ _ ⟨n + 1 - q, by omega⟩ t (by rw [← hcl]; congr 1; ext; simp; omega),
      LinearMap.zero_apply]

/-- Among the composite terms of the operations of `M'` after a family `F`, with right inputs
`a₁, …, aₙ₊₁, ιA t`, only `m'_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)` survives. -/
private theorem comp_act_family_snoc (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedBimoduleComp Mm'.act F i (n + 2) b (Fin.snoc a (ιA t)) m =
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) := by
  set c : Fin (n + 2) → A := Fin.snoc a (ιA t) with hc
  have hcl : c (Fin.last (n + 1)) = ιA t := by simp [hc]
  rw [ungradedBimoduleComp_def, sum_eq_single (0 : Fin (i + 1)) (fun p _ hp => by
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      refine sum_eq_zero fun q _ => ?_
      by_cases hq : (q : ℕ) = n + 2
      · rw [hF _ _ _ _ ⟨n + 1, by omega⟩ t (by rw [← hcl]; congr 1), LinearMap.zero_apply,
          map_zero]
      · have := q.isLt
        rw [hMm'.act_eq_zero_of_right (i := p) (l := ⟨n + 1 - q, by omega⟩) (t := t) (by omega) _
          (by rw [← hcl]; congr 1; ext; simp; omega), LinearMap.zero_apply]) (by simp),
    sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3)) (fun q _ hq => by
      have hq' : (q : ℕ) ≠ n + 1 := fun h => hq (Fin.ext h)
      have := q.isLt
      by_cases hq2 : (q : ℕ) = n + 2
      · rw [hF _ _ _ _ ⟨n + 1, by omega⟩ t (by rw [← hcl]; congr 1), LinearMap.zero_apply,
          map_zero]
      · rw [hMm'.act_eq_zero_of_right (i := (0 : Fin (i + 1))) (l := ⟨n + 1 - q, by omega⟩)
          (t := t) (by simp; omega) _ (by rw [← hcl]; congr 1; ext; simp; omega),
          LinearMap.zero_apply]) (by simp)]
  have hcc (l : Fin (n + 1)) : c l.castSucc = a l := by simp [hc]
  exact family_apply_congr Mm'.act rfl (by simp) (fun l => l.elim0)
    (fun l => by have := l.isLt; rw [← hcl]; congr 1; ext; simp at this ⊢; omega)
    (family_apply_congr F (by simp) rfl
      (fun l => congrArg b (Fin.ext (by
        simp only [Fin.val_zero, zero_add]; exact (Fin.val_cast _ _).symm)))
      (fun l => by rw [← hcc]; rfl) rfl)

/-- The differential terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a family vanishing on right
units vanish: `dA (ιA t) = 0`, and the unit remains in the other terms. -/
private theorem right_diff_snoc_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffDiff (fun n => F i n b) dA (n + 2) (Fin.snoc a (ιA t)) m = 0 := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rw [ungradedStasheffDiff_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : l = Fin.last (n + 1)
  · subst hl
    rw [(F i (n + 2) b).map_coord_zero (Fin.last (n + 1)) (by simp [hcl, ht]),
      LinearMap.zero_apply]
  · rw [hF _ _ _ _ (Fin.last (n + 1)) t (by rw [Function.update_of_ne (Ne.symm hl), hcl]),
      LinearMap.zero_apply]

/-- Among the product terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a family vanishing on right
units, only the one with the product `aₙ₊₁ * ιA t` survives. -/
private theorem right_mul_snoc
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul (fun n => F i n b) (n + 2) (Fin.snoc a (ιA t)) m =
      F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  rw [ungradedStasheffMul_succ_apply, sum_eq_single (Fin.last n)]
  · congr 2
    funext k
    by_cases hk : k = Fin.last n
    · subst hk
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, Fin.snoc_castSucc,
        Fin.succ_last, Fin.snoc_last]
    · have hk' : (k : ℕ) < n := Fin.val_lt_last hk
      rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hk'), Fin.snoc_castSucc,
        Function.update_of_ne hk]
  · intro l _ hl
    have hl' : (l : ℕ) < n := Fin.val_lt_last hl
    rw [hF _ _ _ _ (Fin.last n) t
      (by rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl'), Fin.succ_last,
        Fin.snoc_last]), LinearMap.zero_apply]
  · simp

/-- **A right unit acting on the output of a component of a family** whose relation with the right
inputs `a₁, …, aₙ₊₁, ιA t` vanishes and which vanishes on right units, for strictly unital bimodules
over a ring of characteristic two: of the relation, only the terms
`m'_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)` and `F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`
remain. -/
private theorem act_zero_one_family [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M)
    (hrel : relation Mm Mm' F i (n + 2) b (Fin.snoc a (ιA t)) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
      F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rwa [relation, left_diff_eq_zero hF b hcl, left_mul_eq_zero hF b hcl,
    comp_family_act_snoc_eq_zero hMm hF, comp_act_family_snoc hMm' hF,
    right_diff_snoc_eq_zero hF ht, right_mul_snoc hF, zero_add, add_zero, add_zero, add_zero,
    add_eq_zero_iff_eq_of_charTwo R] at hrel

/-- **Twisting by a matrix preserves the summands of the right units, for a family.** If a right
unit commutes with the components of a family `F` as in `act_zero_one_family_zero` and
`act_zero_one_family`, the `z`-component of the twisted component of its family of matrix
components is fixed by `m'_{0,1,1}(·, ιA t)` whenever that of the argument is fixed by
`m_{0,1,1}(·, ιA t)`. -/
private theorem act_zero_one_matrix_twisted_family (X : Type*) [Fintype X] [DecidableEq X]
    {Fm : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M'))}
    (hFm : ∀ i j, Fm i j = (ungradedMatrixAct X j).compMultilinearMap (F i j)) {t : T}
    (h0 : ∀ i (b : Fin i → B) (a : Fin 0 → A) (m : M),
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
        F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m))
    (hs : ∀ i n (b : Fin i → B) (a : Fin (n + 1) → A) (m : M),
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
        F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m)
    {β : Matrix X X A} {z : X} (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B)
    {φ : X → M} (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t)
        ((∑ᶠ n, ungradedBimoduleLeftFamily Fm n (fun _ => β) i) b φ z) =
      (∑ᶠ n, ungradedBimoduleLeftFamily Fm n (fun _ => β) i) b φ z := by
  -- The terms without right inputs commute with the right unit by `h0`, and along every path ending
  -- at `z` the others are fixed by it by `hs`.
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily Fm n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hFm, LinearMap.compMultilinearMap_apply,
      ungradedMatrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        rw [h0, hφ]
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hs, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply,
      map_zero]

end Family

namespace UngradedAInfinityBimoduleHom

/-! ### Strictly unital morphisms -/

section Morphism

/-- A morphism of ungraded `A∞` bimodules is **strictly unital** for families `ιB` of elements of
`B` and `ιA` of elements of `A`, typically their idempotents, when every component `f_{i,1,j}`
vanishes as soon as one of its left inputs is some `ιB s` or one of its right inputs is some
`ιA t`. The component `f_{0,1,0}` has no algebra input and is not constrained. -/
def IsStrictlyUnital (f : UngradedAInfinityBimoduleHom Mm Mm') (ιB : S → B) (ιA : T → A) :
    Prop :=
  ∀ i j (b : Fin i → B) (a : Fin j → A),
    ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → f.map i j b a = 0

/-- The defining property of a strictly unital morphism, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff {f : UngradedAInfinityBimoduleHom Mm Mm'} :
    f.IsStrictlyUnital ιB ιA ↔ ∀ i j (b : Fin i → B) (a : Fin j → A),
      ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → f.map i j b a = 0 :=
  Iff.rfl

variable {f : UngradedAInfinityBimoduleHom Mm Mm'}

/-- A component of a strictly unital morphism vanishes on a unit left input. -/
theorem IsStrictlyUnital.map_eq_zero_of_left (hf : f.IsStrictlyUnital ιB ιA) {i j : ℕ}
    {b : Fin i → B} (a : Fin j → A) {l : Fin i} {s : S} (hl : b l = ιB s) : f.map i j b a = 0 :=
  hf i j b a (Or.inl ⟨l, s, hl⟩)

/-- A component of a strictly unital morphism vanishes on a unit right input. -/
theorem IsStrictlyUnital.map_eq_zero_of_right (hf : f.IsStrictlyUnital ιB ιA) {i j : ℕ}
    (b : Fin i → B) {a : Fin j → A} {l : Fin j} {t : T} (hl : a l = ιA t) : f.map i j b a = 0 :=
  hf i j b a (Or.inr ⟨l, t, hl⟩)

variable (Mm) in
/-- The identity morphism is strictly unital: its components with an algebra input vanish. -/
theorem isStrictlyUnital_id [CharP R 2] : (id Mm).IsStrictlyUnital ιB ιA := by
  rintro i j b a (⟨l, -, -⟩ | ⟨l, -, -⟩) <;>
    simp [id_map_eq_zero (show i + j ≠ 0 by have := l.isLt; omega)]

/-- **A composite of strictly unital morphisms is strictly unital**: each composite term has the
unit among the algebra inputs of one of the two factors. -/
theorem IsStrictlyUnital.comp [CharP R 2] {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Mm'' : UngradedAInfinityBimodule dB dA M''} {g : UngradedAInfinityBimoduleHom Mm' Mm''}
    (hg : g.IsStrictlyUnital ιB ιA) (hf : f.IsStrictlyUnital ιB ιA) :
    (g.comp f).IsStrictlyUnital ιB ιA := by
  intro i j b a hu
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.zero_apply, comp_map_apply, ungradedBimoduleComp_def]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  rcases hu with ⟨l, s, hl⟩ | ⟨l, t, hl⟩
  · by_cases hlp : (l : ℕ) < p
    · rw [hg.map_eq_zero_of_left (l := ⟨l, hlp⟩) (s := s) _ hl, LinearMap.zero_apply]
    · have := l.isLt
      rw [hf.map_eq_zero_of_left (l := ⟨l - p, by omega⟩) (s := s) _
        (by rw [← hl]; congr 1; ext; simp; omega), LinearMap.zero_apply, map_zero]
  · by_cases hlq : (l : ℕ) < q
    · rw [hf.map_eq_zero_of_right (l := ⟨l, hlq⟩) (t := t) _ hl, LinearMap.zero_apply, map_zero]
    · have := l.isLt
      rw [hg.map_eq_zero_of_right (l := ⟨l - q, by omega⟩) (t := t) _
        (by rw [← hl]; congr 1; ext; simp; omega), LinearMap.zero_apply]

/-- **The morphism of matrix bimodules of a strictly unital morphism is strictly unital**, for the
same units on the left and the diagonal matrices of units on the right. -/
theorem IsStrictlyUnital.matrix (hf : f.IsStrictlyUnital ιB ιA) (X : Type*) [Fintype X]
    [DecidableEq X] :
    (f.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) := by
  refine isStrictlyUnital_iff.2 fun i j b F hbF => LinearMap.ext fun φ => funext fun z => ?_
  rw [matrix_map_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · rcases hbF with ⟨l, s, hl⟩ | ⟨l, e, hl⟩
    · rw [hf.map_eq_zero_of_left _ hl, LinearMap.zero_apply]
    · by_cases hx : x l.castSucc = x l.succ
      · rw [hf.map_eq_zero_of_right b (l := l) (t := e (x l.castSucc)) (by simp [hl, ← hx]),
          LinearMap.zero_apply]
      · rw [(f.map i j b).map_coord_zero l (by simp [hl, Matrix.diagonal_apply_ne _ hx]),
          LinearMap.zero_apply]
  · rfl

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA)
include hMm hMm'

/-- **A right unit commutes with the components without right inputs of a strictly unital
morphism.** For strictly unital bimodules over a ring of characteristic two and a cycle `ιA t`,
`m'_{0,1,1}(f_{i,1,0}(b₁, …, bᵢ, m), ιA t) = f_{i,1,0}(b₁, …, bᵢ, m_{0,1,1}(m, ιA t))`. -/
theorem IsStrictlyUnital.act_zero_one_map_zero (hf : f.IsStrictlyUnital ιB ιA) {t : T}
    (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (f.map i 0 b a m) =
      f.map i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) :=
  act_zero_one_family_zero hMm hMm' (fun _ _ b _ _ _ hl => hf.map_eq_zero_of_right b hl) ht b a m
    (f.stasheff i 1 b _ m)

/-- **A right unit acting on the output of a component of a strictly unital morphism.** For
strictly unital bimodules over a ring of characteristic two and a cycle `ιA t`,
`m'_{0,1,1}(f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_map (hf : f.IsStrictlyUnital ιB ιA) {t : T}
    (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (f.map i (n + 1) b a m) =
      f.map i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m :=
  act_zero_one_family hMm hMm' (fun _ _ b _ _ _ hl => hf.map_eq_zero_of_right b hl) ht b a m
    (f.stasheff i (n + 2) b _ m)

/-- **Twisting a strictly unital morphism preserves the summands of the right units.** For strictly
unital bimodules over a ring of characteristic two, let the unit `ιA t` be a cycle and a right unit
for the column `z` of the matrix `β`, `β y z * ιA t = β y z`. If `m_{0,1,1}(φ z, ιA t) = φ z`, then
the `z`-component of every twisted component `f^β_{i+1}(b, φ)` of the morphism of matrix bimodules
is fixed by `m'_{0,1,1}(·, ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply (hf : f.IsStrictlyUnital ιB ιA)
    (X : Type*) [Fintype X] [DecidableEq X] {t : T} (ht : dA (ιA t) = 0) {β : Matrix X X A}
    {z : X} (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) ((f.matrix X).twistedLeftMap β i b φ z) =
      (f.matrix X).twistedLeftMap β i b φ z := by
  simp only [twistedLeftMap_def]
  exact act_zero_one_matrix_twisted_family X (f.matrix_map X)
    (fun _ => hf.act_zero_one_map_zero hMm hMm' ht) (fun _ _ => hf.act_zero_one_map hMm hMm' ht)
    hβ b hφ

end Morphism

/-- **Twisted components of a strictly unital morphism vanish on a left unit.** If `f` is strictly
unital, the twisted component `f^β_{i+1}` vanishes as soon as one of its left inputs is some
`ιB s`. -/
theorem IsStrictlyUnital.twistedLeftMap_eq_zero {f : UngradedAInfinityBimoduleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιB ιA) (β : A) {i : ℕ} {b : Fin i → B} {l : Fin i} {s : S}
    (hl : b l = ιB s) : f.twistedLeftMap β i b = 0 := by
  rw [twistedLeftMap_def]
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily f.map n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply]
    refine sum_eq_zero fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hf.map_eq_zero_of_left _ hl]
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply]

/-! ### Strictly unital homotopies -/

namespace Homotopy

variable {f g : UngradedAInfinityBimoduleHom Mm Mm'}

/-- A homotopy between morphisms of ungraded `A∞` bimodules is **strictly unital** for families
`ιB` and `ιA` when every component `h_{i,1,j}` vanishes as soon as one of its left inputs is some
`ιB s` or one of its right inputs is some `ιA t`. -/
def IsStrictlyUnital (H : Homotopy f g) (ιB : S → B) (ιA : T → A) : Prop :=
  ∀ i j (b : Fin i → B) (a : Fin j → A),
    ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → H.map i j b a = 0

/-- The defining property of a strictly unital homotopy, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff {H : Homotopy f g} :
    H.IsStrictlyUnital ιB ιA ↔ ∀ i j (b : Fin i → B) (a : Fin j → A),
      ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → H.map i j b a = 0 :=
  Iff.rfl

variable {H : Homotopy f g}

/-- A component of a strictly unital homotopy vanishes on a unit left input. -/
theorem IsStrictlyUnital.map_eq_zero_of_left (hH : H.IsStrictlyUnital ιB ιA) {i j : ℕ}
    {b : Fin i → B} (a : Fin j → A) {l : Fin i} {s : S} (hl : b l = ιB s) : H.map i j b a = 0 :=
  hH i j b a (Or.inl ⟨l, s, hl⟩)

/-- A component of a strictly unital homotopy vanishes on a unit right input. -/
theorem IsStrictlyUnital.map_eq_zero_of_right (hH : H.IsStrictlyUnital ιB ιA) {i j : ℕ}
    (b : Fin i → B) {a : Fin j → A} {l : Fin j} {t : T} (hl : a l = ιA t) : H.map i j b a = 0 :=
  hH i j b a (Or.inr ⟨l, t, hl⟩)

/-- **The homotopy of matrix bimodules of a strictly unital homotopy is strictly unital**, for the
same units on the left and the diagonal matrices of units on the right. -/
theorem IsStrictlyUnital.matrix (hH : H.IsStrictlyUnital ιB ιA) (X : Type*) [Fintype X]
    [DecidableEq X] :
    (H.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) := by
  refine isStrictlyUnital_iff.2 fun i j b F hbF => LinearMap.ext fun φ => funext fun z => ?_
  rw [matrix_map_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · rcases hbF with ⟨l, s, hl⟩ | ⟨l, e, hl⟩
    · rw [hH.map_eq_zero_of_left _ hl, LinearMap.zero_apply]
    · by_cases hx : x l.castSucc = x l.succ
      · rw [hH.map_eq_zero_of_right b (l := l) (t := e (x l.castSucc)) (by simp [hl, ← hx]),
          LinearMap.zero_apply]
      · rw [(H.map i j b).map_coord_zero l (by simp [hl, Matrix.diagonal_apply_ne _ hx]),
          LinearMap.zero_apply]
  · rfl

/-- **Twisted components of a strictly unital homotopy vanish on a left unit.** -/
theorem IsStrictlyUnital.twistedLeftMap_eq_zero (hH : H.IsStrictlyUnital ιB ιA) (β : A) {i : ℕ}
    {b : Fin i → B} {l : Fin i} {s : S} (hl : b l = ιB s) : H.twistedLeftMap β i b = 0 := by
  rw [twistedLeftMap_def]
  by_cases hfin : (Function.support fun n =>
      ungradedBimoduleLeftFamily H.map n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply]
    refine sum_eq_zero fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hH.map_eq_zero_of_left _ hl]
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply]

variable (hf : f.IsStrictlyUnital ιB ιA) (hg : g.IsStrictlyUnital ιB ιA)
include hf hg

/-- The relation of a homotopy between strictly unital morphisms vanishes on inputs with a right
unit: its right-hand side is the sum of the components of the two morphisms there. -/
private theorem relation_eq_zero_of_right {i j : ℕ} (b : Fin i → B) {a : Fin j → A} {l : Fin j}
    {t : T} (hl : a l = ιA t) (m : M) : relation Mm Mm' H.map i j b a m = 0 := by
  rw [relation, H.stasheff, hf.map_eq_zero_of_right b hl, hg.map_eq_zero_of_right b hl,
    LinearMap.zero_apply, add_zero]

variable [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA)
include hMm hMm'

/-- **A right unit commutes with the components without right inputs of a strictly unital
homotopy** between strictly unital morphisms, for strictly unital bimodules over a ring of
characteristic two and a cycle `ιA t`. -/
theorem IsStrictlyUnital.act_zero_one_map_zero (hH : H.IsStrictlyUnital ιB ιA) {t : T}
    (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (H.map i 0 b a m) =
      H.map i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) :=
  act_zero_one_family_zero hMm hMm' (fun _ _ b _ _ _ hl => hH.map_eq_zero_of_right b hl) ht b a m
    (relation_eq_zero_of_right hf hg b (l := 0) (t := t) rfl m)

/-- **A right unit acting on the output of a component of a strictly unital homotopy** between
strictly unital morphisms, for strictly unital bimodules over a ring of characteristic two and a
cycle `ιA t`:
`m'_{0,1,1}(h_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = h_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_map (hH : H.IsStrictlyUnital ιB ιA) {t : T}
    (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (H.map i (n + 1) b a m) =
      H.map i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m :=
  act_zero_one_family hMm hMm' (fun _ _ b _ _ _ hl => hH.map_eq_zero_of_right b hl) ht b a m
    (relation_eq_zero_of_right hf hg b (l := Fin.last (n + 1)) (t := t) (by simp) m)

/-- **Twisting a strictly unital homotopy preserves the summands of the right units.** Under the
hypotheses of
`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`,
for a strictly unital homotopy between strictly unital morphisms, the `z`-component of every
twisted component `h^β_{i+1}(b, φ)` of the homotopy of matrix bimodules is fixed by
`m'_{0,1,1}(·, ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply (hH : H.IsStrictlyUnital ιB ιA)
    (X : Type*) [Fintype X] [DecidableEq X] {t : T} (ht : dA (ιA t) = 0) {β : Matrix X X A}
    {z : X} (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) ((H.matrix X).twistedLeftMap β i b φ z) =
      (H.matrix X).twistedLeftMap β i b φ z := by
  simp only [twistedLeftMap_def]
  exact act_zero_one_matrix_twisted_family X (H.matrix_map X)
    (fun _ => hH.act_zero_one_map_zero hf hg hMm hMm' ht)
    (fun _ _ => hH.act_zero_one_map hf hg hMm hMm' ht) hβ b hφ

end Homotopy

end UngradedAInfinityBimoduleHom

end TauCeti
