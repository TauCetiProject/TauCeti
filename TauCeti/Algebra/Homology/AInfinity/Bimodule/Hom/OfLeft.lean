/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.StrictUnit
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.RightDG

/-!
# Morphisms of right differential graded `A∞` bimodules with no right input

Let `M` and `M'` be ungraded `A∞` bimodules, left over `B` and right over `A`, which are right
differential graded (`TauCeti.UngradedAInfinityBimodule.IsRightDG`): `m_{0,1,1}` is a right action
of `A` and every other operation with a right input vanishes. Consider a family of components
`f_{i,1,0} : B^{⊗ i} ⊗ M → M'`, with all components with a right input zero. Its relations with one
right input say that each `f_{i,1,0}` is right `A`-linear, those with more right inputs are empty,
and those with no right input are the relations of a morphism of left `A∞` modules over `B`. This
file constructs the morphism of bimodules given by such a family
(`TauCeti.UngradedAInfinityBimoduleHom.ofLeftFamily`), and records the converse statements for a
morphism whose components with a right input vanish. These morphisms are closed under composition.

They are the morphisms which induce maps of ordinary tensor products over `A`. The maps of bar
resolutions induced by morphisms of bimodules are of this kind. The constructor for components with
no left input is `TauCeti.UngradedAInfinityBimoduleHom.ofRightFamily`.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.ofLeftFamily`: a right `A`-linear family of left-module
  components, as a morphism of right differential graded bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.stasheff_left`: the components with no right input of any
  morphism satisfy the relations of a morphism of left modules.
* `TauCeti.UngradedAInfinityBimoduleHom.map_op_smul`: the components with no right input of a
  morphism whose other components vanish are right `A`-linear.
* `TauCeti.UngradedAInfinityBimoduleHom.comp_map_zero_right` and
  `TauCeti.UngradedAInfinityBimoduleHom.comp_map_add_one_right`: the components of composites.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms of type `AA` bimodules).
-/

public section

open Finset MulOpposite

namespace TauCeti

open UngradedAInfinityBimodule
open UngradedAInfinityRightModuleHom (compMap_apply_of_map_add_one_eq_zero_left
  compMap_apply_of_map_add_one_eq_zero_right)

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

namespace UngradedAInfinityBimoduleHom

/-! ### The components with no right input -/

/-- The components with no right input of a morphism of bimodules satisfy the relations of a
morphism of left `A∞` modules over `B`. -/
theorem stasheff_left (f : UngradedAInfinityBimoduleHom Mm Mm') (i : ℕ) (b : Fin i → B)
    (a : Fin 0 → A) (m : M) :
    ∑ p : Fin (i + 1), f.map p 0 (fun l => b ⟨l, by omega⟩) a
        (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
      ∑ p : Fin (i + 1), Mm'.act p 0 (fun l => b ⟨l, by omega⟩) a
        (f.map (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) +
      ungradedStasheffDiff (ungradedBimoduleLeftFamily f.map 0 a) dB i b m +
      ungradedStasheffMul (ungradedBimoduleLeftFamily f.map 0 a) i b m = 0 := by
  rw [← relationLHS_zero_right]
  exact f.relationLHS_eq_zero i 0 b a m

/-- Two morphisms whose components with a right input vanish are equal when their components with no
right input are. -/
theorem ext_of_map_add_one_right {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (hf : ∀ i j, f.map i (j + 1) = 0) (hg : ∀ i j, g.map i (j + 1) = 0)
    (h : ∀ (i : ℕ) (b : Fin i → B) (m : M), f.map i 0 b Fin.elim0 m = g.map i 0 b Fin.elim0 m) :
    f = g := by
  refine UngradedAInfinityBimoduleHom.ext (funext fun i => funext fun j => ?_)
  cases j with
  | zero =>
    refine MultilinearMap.ext fun b => MultilinearMap.ext fun a => LinearMap.ext fun m => ?_
    rw [Subsingleton.elim a Fin.elim0, h]
  | succ j => rw [hf, hg]

section Comp

variable [CharP R 2] {M'' : Type*} [AddCommGroup M''] [Module R M'']
  {Mm'' : UngradedAInfinityBimodule dB dA M''} (g : UngradedAInfinityBimoduleHom Mm' Mm'')
  (f : UngradedAInfinityBimoduleHom Mm Mm')

/-- The components with no right input of a composite are the composite terms, in the left inputs,
of the components with no right input. -/
theorem comp_map_zero_right (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    (g.comp f).map i 0 b a m =
      ∑ p : Fin (i + 1), g.map p 0 (fun l => b ⟨l, by omega⟩) a
        (f.map (i - p) 0 (fun l => b ⟨p + l, by omega⟩) a m) := by
  rw [comp_map_apply, ungradedBimoduleComp_zero_right]

variable {g f}

/-- If the components with a right input of two morphisms vanish, then so do those of their
composite. -/
theorem comp_map_add_one_right (hg : ∀ i j, g.map i (j + 1) = 0)
    (hf : ∀ i j, f.map i (j + 1) = 0) (i j : ℕ) : (g.comp f).map i (j + 1) = 0 := by
  have hg0 {i j : ℕ} (hj : j ≠ 0) : g.map i j = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hg i j
  have hf0 {i j : ℕ} (hj : j ≠ 0) : f.map i j = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact hf i j
  ext b a m
  rw [comp_map_apply, ungradedBimoduleComp_def]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  rcases eq_or_ne (q : ℕ) 0 with hq | hq
  · rw [hg0 (by omega)]
    rfl
  · rw [hf0 hq]
    exact map_zero _

end Comp

/-! ### Right differential graded bimodules -/

section RightDG

variable [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ M'] (hMm : Mm.IsRightDG) (hMm' : Mm'.IsRightDG)

include hMm hMm' in
/-- Between right differential graded bimodules, the relation with one right input of a family whose
components with a right input vanish compares its component with no right input with the right
actions; the relations with more right inputs are empty. -/
private theorem relationLHS_of_map_add_one_right {F : (i j : ℕ) → MultilinearMap (RingHom.id R)
      (fun _ : Fin i => B) (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))}
    (hF : ∀ i j, F i (j + 1) = 0) (i j : ℕ) (b : Fin i → B) (a : Fin (j + 1) → A) (m : M) :
    relationLHS Mm Mm' F i (j + 1) b a m =
      if j = 0 then F i 0 b Fin.elim0 (op (a 0) • m) + op (a 0) • F i 0 b Fin.elim0 m else 0 := by
  have hF0 {i j : ℕ} (hj : j ≠ 0) (b : Fin i → B) (a : Fin j → A) (m : M) : F i j b a m = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hF]
    rfl
  -- The component of the family takes no right input, so the operation takes all of them.
  have h1 : ungradedBimoduleComp F Mm.act i (j + 1) b a m =
      F i 0 b Fin.elim0 (Mm.act 0 (j + 1) Fin.elim0 a m) := by
    rw [ungradedBimoduleComp_eq_sum_compMap, Fintype.sum_eq_single (Fin.last i) fun p hp => ?_,
      compMap_apply_of_map_add_one_eq_zero_left _ _ fun k => by rw [hF]; rfl]
    · exact ungradedFamily_apply_congr F rfl rfl (fun _ => rfl) (fun _ => rfl)
        (ungradedFamily_apply_congr Mm.act (by simp) rfl
          (fun l => absurd l.isLt (by simp)) (fun _ => rfl) rfl)
    · have := Fin.val_lt_last hp
      rw [compMap_apply_of_map_add_one_eq_zero_left _ _ fun k => by rw [hF]; rfl,
        hMm.act_eq_zero j.succ_ne_zero (by omega)]
      exact map_zero _
  have h2 : ungradedBimoduleComp Mm'.act F i (j + 1) b a m =
      Mm'.act 0 (j + 1) Fin.elim0 a (F i 0 b Fin.elim0 m) := by
    rw [ungradedBimoduleComp_eq_sum_compMap, Fintype.sum_eq_single 0 fun p hp => ?_,
      compMap_apply_of_map_add_one_eq_zero_right _ _ fun k => by rw [hF]; rfl]
    · exact ungradedFamily_apply_congr Mm'.act rfl rfl (fun l => l.elim0) (fun _ => rfl)
        congr($(ungradedFamily_sub_zero F i b) 0 Fin.elim0 m)
    · have := Fin.val_ne_zero_iff.mpr hp
      rw [compMap_apply_of_map_add_one_eq_zero_right _ _ fun k => by rw [hF]; rfl,
        hMm'.act_eq_zero j.succ_ne_zero (by omega)]
      rfl
  have h3 : ungradedStasheffMul (fun n => F i n b) (j + 1) a m = 0 := by
    rw [ungradedStasheffMul_succ_apply]
    exact sum_eq_zero fun l _ => hF0 l.pos.ne' _ _ _
  rw [relationLHS_def, add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero
      (ungradedBimoduleLeftFamily F (j + 1) a) fun _ _ _ _ => by
        rw [ungradedBimoduleLeftFamily_apply, hF0 j.succ_ne_zero],
    add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero (fun n => F i n b)
      fun _ hk _ _ => hF0 hk _ _ _, h1, h2]
  split_ifs with hj
  · subst hj
    rw [hMm.act_zero_one, hMm'.act_zero_one]
  · rw [hMm.act_eq_zero j.succ_ne_zero (by omega), hMm'.act_eq_zero j.succ_ne_zero (by omega)]
    simp

variable [CharP R 2]

include hMm hMm' in
/-- **Right linearity.** Let `f` be a morphism of right differential graded bimodules whose
components with a right input vanish. Then its components with no right input are right
`A`-linear. -/
theorem map_op_smul {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : ∀ i j, f.map i (j + 1) = 0)
    (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) (c : A) (m : M) :
    f.map i 0 b a (op c • m) = op c • f.map i 0 b a m := by
  have h := f.relationLHS_eq_zero i 1 b (fun _ => c) m
  rw [relationLHS_of_map_add_one_right hMm hMm' hf, ite_eq_left rfl,
    add_eq_zero_iff_eq_of_charTwo R] at h
  rw [Subsingleton.elim a Fin.elim0, h]

/-- The family of bimodule components with no right input given by left-module components. -/
private noncomputable def ofLeftMap
    (φ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M')) :
    (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))
  | i, 0 => (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R) (fun _ : Fin 0 => A)
      (M →ₗ[R] M')).toLinearMap.compMultilinearMap (φ i)
  | _, _ + 1 => 0

omit [CharP R 2] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ M'] in
private theorem ofLeftMap_zero_right
    (φ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M')) (i : ℕ)
    (b : Fin i → B) (a : Fin 0 → A) : ofLeftMap φ i 0 b a = φ i b :=
  rfl

/-- **A morphism of right differential graded bimodules with no right input.** Over a ring of
characteristic two, let `φ i : B^{⊗ i} ⊗ M → M'` be a family of right `A`-linear components
satisfying the relations of a morphism of the left `A∞` modules over `B` underlying `M` and `M'`.
Then `f_{i,1,0} = φ i`, with all the components with a right input zero, is a morphism of
bimodules. -/
noncomputable def ofLeftFamily
    (φ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M'))
    (hsmul : ∀ (i : ℕ) (b : Fin i → B) (c : A) (m : M), φ i b (op c • m) = op c • φ i b m)
    (hφ : ∀ (i : ℕ) (b : Fin i → B) (m : M),
      ∑ p : Fin (i + 1), φ p (fun l => b ⟨l, by omega⟩)
          (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
        ∑ p : Fin (i + 1), Mm'.act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
          (φ (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
        ungradedStasheffDiff φ dB i b m + ungradedStasheffMul φ i b m = 0) :
    UngradedAInfinityBimoduleHom Mm Mm' where
  map := ofLeftMap φ
  stasheff i j b a m := by
    refine (relationLHS_def (Mm := Mm) (Mm' := Mm') _ i j b a m).symm.trans ?_
    cases j with
    | zero =>
      have hL : ungradedBimoduleLeftFamily (ofLeftMap φ) 0 (Fin.elim0 : Fin 0 → A) = φ :=
        funext fun n => MultilinearMap.ext fun b => by
          rw [ungradedBimoduleLeftFamily_apply, ofLeftMap_zero_right]
      rw [Subsingleton.elim a Fin.elim0, relationLHS_zero_right, hL]
      simp only [ofLeftMap_zero_right]
      exact hφ i b m
    | succ j =>
      rw [relationLHS_of_map_add_one_right hMm hMm' fun _ _ => rfl]
      simp only [ofLeftMap_zero_right, hsmul, add_self_eq_zero_of_charTwo R, ite_self]

section

variable {φ : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B) (M →ₗ[R] M')}
  (hsmul : ∀ (i : ℕ) (b : Fin i → B) (c : A) (m : M), φ i b (op c • m) = op c • φ i b m)
  (hφ : ∀ (i : ℕ) (b : Fin i → B) (m : M),
    ∑ p : Fin (i + 1), φ p (fun l => b ⟨l, by omega⟩)
        (Mm.act (i - p) 0 (fun l => b ⟨p + l, by omega⟩) Fin.elim0 m) +
      ∑ p : Fin (i + 1), Mm'.act p 0 (fun l => b ⟨l, by omega⟩) Fin.elim0
        (φ (i - p) (fun l => b ⟨p + l, by omega⟩) m) +
      ungradedStasheffDiff φ dB i b m + ungradedStasheffMul φ i b m = 0)

/-- The components of `ofLeftFamily` with no right input are the given family. -/
@[simp]
theorem ofLeftFamily_map_zero_right (i : ℕ) (b : Fin i → B) (a : Fin 0 → A) :
    (ofLeftFamily hMm hMm' φ hsmul hφ).map i 0 b a = φ i b :=
  (rfl)

/-- The components of `ofLeftFamily` with a right input vanish. -/
@[simp]
theorem ofLeftFamily_map_add_one_right (i j : ℕ) :
    (ofLeftFamily hMm hMm' φ hsmul hφ).map i (j + 1) = 0 :=
  (rfl)

/-- A bimodule morphism with no right input is strictly unital, for any elements of `A`, when its
components vanish on the units of `B`. -/
theorem isStrictlyUnital_ofLeftFamily {S T : Type*} {ιB : S → B} {ιA : T → A}
    (hu : ∀ i (b : Fin i → B) (l : Fin i) (s : S), b l = ιB s → φ i b = 0) :
    (ofLeftFamily hMm hMm' φ hsmul hφ).IsStrictlyUnital ιB ιA :=
  isStrictlyUnital_iff.mpr fun i j b a h => by
    cases j with
    | zero =>
      obtain ⟨l, s, hl⟩ | ⟨l, -⟩ := h
      · rw [ofLeftFamily_map_zero_right, hu i b l s hl]
      · exact l.elim0
    | succ j =>
      rw [ofLeftFamily_map_add_one_right]
      rfl

end

end RightDG

end UngradedAInfinityBimoduleHom

end TauCeti
