/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.StrictUnit
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Hom.Ungraded

/-!
# Morphisms of `A∞` bimodules with no left input

Let `M` and `M'` be ungraded `A∞` bimodules, left over `(B, dB)` and right over `(A, dA)`, and let
`φ` be a family of components `φ_{n+1} : M ⊗ A^{⊗ n} → M'` satisfying the relations of a morphism
of the underlying right modules. If `φ` commutes strictly with the operations which have a left
input, that is, for every `i ≥ 1` and `b₁, …, bᵢ` the composite terms in the right inputs of `φ`
after `m_{i,1,•}(b₁, …, bᵢ, ·)` and of `m'_{i,1,•}(b₁, …, bᵢ, ·)` after `φ` agree, then `φ` is a
morphism of bimodules whose components with a left input vanish
(`TauCeti.UngradedAInfinityBimoduleHom.ofRightFamily`). A homotopy between bimodule morphisms `f`
and `g` arises in a similar way, when for `i ≥ 1` the two kinds of composite terms sum to the
components of `f` and `g`, instead of agreeing
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.ofRightFamily`). The section and the homotopy of the
bar resolution of an `A∞` bimodule are constructed in these ways. Both constructions are strictly
unital when `φ` vanishes on the units of `A`.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.ofRightFamily`: a family of right-module components
  commuting with the left operations, as a morphism of bimodules.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.ofRightFamily`: a family of right-module components
  as a homotopy of morphisms of bimodules.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.ofRightFamily_comp_map_apply` and
  `TauCeti.UngradedAInfinityBimoduleHom.comp_ofRightFamily_map_apply`: the components of the
  composites with a morphism with no left input are composite terms in the right inputs.
* `TauCeti.UngradedAInfinityBimoduleHom.isStrictlyUnital_ofRightFamily` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.isStrictlyUnital_ofRightFamily`: a morphism or a
  homotopy with no left input is strictly unital when its components vanish on the units of `A`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (morphisms of type `AA` bimodules).
-/

public section

open Finset

namespace TauCeti

open UngradedAInfinityRightModuleHom (compMap compMap_apply relation)

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

namespace UngradedAInfinityBimoduleHom

/-! ### Morphisms and homotopies with no left input -/

/-- The family of bimodule components with no left input given by right-module components. -/
private noncomputable def ofRightMap
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) :
    (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))
  | 0, j => MultilinearMap.constOfIsEmpty (RingHom.id R) _ (φ j)
  | _ + 1, _ => 0

private theorem ofRightMap_apply_of_eq_zero
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {i : ℕ}
    (hi : i = 0) (j : ℕ) (b : Fin i → B) : ofRightMap φ i j b = φ j := by
  subst hi
  rfl

private theorem ofRightMap_apply_of_ne_zero
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {i : ℕ}
    (hi : i ≠ 0) (j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ofRightMap φ i j b a m = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rfl

/-- The composite terms of a family with no left input after a family of bimodule components. -/
private theorem ungradedBimoduleComp_ofRightMap_left {N : Type*} [AddCommGroup N] [Module R N]
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (N →ₗ[R] M)))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (x : N) :
    ungradedBimoduleComp (ofRightMap φ) F i j b a x =
      ∑ k : Fin (j + 1), φ (j - k) (fun l => a ⟨k + l, by omega⟩)
        (F i k b (fun l => a ⟨l, by omega⟩) x) := by
  rw [ungradedBimoduleComp_def, Fintype.sum_eq_single 0 fun p hp => sum_eq_zero fun q _ =>
    ofRightMap_apply_of_ne_zero φ (Fin.val_ne_zero_iff.mpr hp) _ _ _ _]
  refine sum_congr rfl fun q _ => ?_
  rw [ofRightMap_apply_of_eq_zero φ (Fin.val_zero _)]
  rw [congrFun (ungradedFamily_sub_zero F i b) q]

/-- The composite terms of a family of bimodule components after a family with no left input. -/
private theorem ungradedBimoduleComp_ofRightMap_right {N : Type*} [AddCommGroup N] [Module R N]
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] N)))
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (i j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    ungradedBimoduleComp F (ofRightMap φ) i j b a m =
      ∑ k : Fin (j + 1), F i (j - k) b (fun l => a ⟨k + l, by omega⟩)
        (φ k (fun l => a ⟨l, by omega⟩) m) := by
  rw [ungradedBimoduleComp_def, Fintype.sum_eq_single (Fin.last i) fun p hp =>
    sum_eq_zero fun q _ => by
      rw [ofRightMap_apply_of_ne_zero φ (by have := Fin.val_lt_last hp; omega), map_zero]]
  refine sum_congr rfl fun q _ => ?_
  rw [ofRightMap_apply_of_eq_zero φ (by simp)]
  exact ungradedFamily_apply_congr F rfl rfl (fun _ => rfl) (fun _ => rfl) rfl

/-- With a left input, the relation of a family with no left input consists of its composite terms
with the operations which take all the left inputs. -/
private theorem relationLHS_ofRightMap
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')) {i : ℕ}
    (hi : i ≠ 0) (j : ℕ) (b : Fin i → B) (a : Fin j → A) (m : M) :
    relationLHS Mm Mm' (ofRightMap φ) i j b a m =
      compMap φ (fun n => Mm.act i n b) j a m + compMap (fun n => Mm'.act i n b) φ j a m := by
  rw [relationLHS_def, add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero
      (ungradedBimoduleLeftFamily (ofRightMap φ) j a)
      fun _ hk _ _ => by rw [ungradedBimoduleLeftFamily_apply, ofRightMap_apply_of_ne_zero φ hk],
    add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero (fun n => ofRightMap φ i n b)
      fun _ _ _ _ => ofRightMap_apply_of_ne_zero φ hi _ _ _ _,
    ungradedBimoduleComp_ofRightMap_left, ungradedBimoduleComp_ofRightMap_right, compMap_apply,
    compMap_apply]

/-- A family with no left input vanishes on left units, having no component with a left input, and
on right units when the given right-module components do. -/
private theorem ofRightMap_apply_eq_zero {S T : Type*} {ιB : S → B} {ιA : T → A}
    {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')}
    (hu : ∀ n (a : Fin n → A) (l : Fin n) (t : T), a l = ιA t → φ n a = 0) {i j : ℕ}
    (b : Fin i → B) (a : Fin j → A) (h : (∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) :
    ofRightMap φ i j b a = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨l, -⟩ | ⟨l, t, hl⟩ := h
    · exact l.elim0
    · rw [ofRightMap_apply_of_eq_zero φ rfl, hu j a l t hl]
  · exact LinearMap.ext fun m => ofRightMap_apply_of_ne_zero φ hi j b a m

/-- **A bimodule morphism with no left input.** Over a ring of characteristic two, let `φ` be a
family of components satisfying the relations of a morphism of the underlying right modules and
commuting strictly with the operations which have a left input. Then `φ` is a morphism of bimodules:
its components with no left input are `φ`, and its components with a left input vanish. -/
noncomputable def ofRightFamily [CharP R 2]
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (h0 : ∀ n, relation Mm.toRightModule Mm'.toRightModule φ n = 0)
    (hφ : ∀ i ≠ 0, ∀ (b : Fin i → B) (j : ℕ) (a : Fin j → A) (m : M),
      compMap φ (fun n => Mm.act i n b) j a m = compMap (fun n => Mm'.act i n b) φ j a m) :
    UngradedAInfinityBimoduleHom Mm Mm' where
  map := ofRightMap φ
  stasheff i j b a m := by
    refine (relationLHS_def (Mm := Mm) (Mm' := Mm') _ i j b a m).symm.trans ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [relationLHS_zero_left]
      exact congr($(h0 j) a m)
    · rw [relationLHS_ofRightMap _ hi, hφ i hi, add_self_eq_zero_of_charTwo R]

section

variable [CharP R 2]
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')}
  (h0 : ∀ n, relation Mm.toRightModule Mm'.toRightModule φ n = 0)
  (hφ : ∀ i ≠ 0, ∀ (b : Fin i → B) (j : ℕ) (a : Fin j → A) (m : M),
    compMap φ (fun n => Mm.act i n b) j a m = compMap (fun n => Mm'.act i n b) φ j a m)

/-- The components of `ofRightFamily` with no left input are the given family. -/
@[simp]
theorem ofRightFamily_map_zero (j : ℕ) (b : Fin 0 → B) :
    (ofRightFamily φ h0 hφ).map 0 j b = φ j :=
  (rfl)

/-- The components of `ofRightFamily` with a left input vanish. -/
@[simp]
theorem ofRightFamily_map_add_one (i j : ℕ) : (ofRightFamily φ h0 hφ).map (i + 1) j = 0 :=
  (rfl)

/-- A bimodule morphism with no left input is strictly unital, for any elements of `B`, when its
components vanish on the units of `A`. -/
theorem isStrictlyUnital_ofRightFamily {S T : Type*} {ιB : S → B} {ιA : T → A}
    (hu : ∀ n (a : Fin n → A) (l : Fin n) (t : T), a l = ιA t → φ n a = 0) :
    (ofRightFamily φ h0 hφ).IsStrictlyUnital ιB ιA :=
  isStrictlyUnital_iff.mpr fun _ _ b a h => ofRightMap_apply_eq_zero hu b a h

variable {N : Type*} [AddCommGroup N] [Module R N] {Nm : UngradedAInfinityBimodule dB dA N}

/-- A bimodule morphism with no left input after a morphism `f`: its components are the composite
terms in the right inputs. -/
theorem ofRightFamily_comp_map_apply (f : UngradedAInfinityBimoduleHom Nm Mm) (i j : ℕ)
    (b : Fin i → B) (a : Fin j → A) (x : N) :
    ((ofRightFamily φ h0 hφ).comp f).map i j b a x =
      compMap φ (fun n => f.map i n b) j a x := by
  rw [comp_map_apply, compMap_apply]
  exact ungradedBimoduleComp_ofRightMap_left φ f.map i j b a x

/-- A morphism `f` after a bimodule morphism with no left input: its components are the composite
terms in the right inputs. -/
theorem comp_ofRightFamily_map_apply (f : UngradedAInfinityBimoduleHom Mm' Nm) (i j : ℕ)
    (b : Fin i → B) (a : Fin j → A) (m : M) :
    (f.comp (ofRightFamily φ h0 hφ)).map i j b a m =
      compMap (fun n => f.map i n b) φ j a m := by
  rw [comp_map_apply, compMap_apply]
  exact ungradedBimoduleComp_ofRightMap_right f.map φ i j b a m

end

/-- **A homotopy of bimodule morphisms with no left input.** A family `φ` of components with no left
input is a homotopy between bimodule morphisms `f` and `g` when it satisfies the relations of a
homotopy between their components with no left input and, for `i ≥ 1` left inputs, its composite
terms with the operations sum to the components of `f` and `g`. -/
noncomputable def Homotopy.ofRightFamily {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (h0 : ∀ n, relation Mm.toRightModule Mm'.toRightModule φ n =
      f.map 0 n Fin.elim0 + g.map 0 n Fin.elim0)
    (hφ : ∀ i ≠ 0, ∀ (b : Fin i → B) (j : ℕ) (a : Fin j → A) (m : M),
      compMap φ (fun n => Mm.act i n b) j a m + compMap (fun n => Mm'.act i n b) φ j a m =
        f.map i j b a m + g.map i j b a m) :
    Homotopy f g where
  map := ofRightMap φ
  stasheff i j b a m := by
    refine (relationLHS_def (Mm := Mm) (Mm' := Mm') _ i j b a m).symm.trans ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [relationLHS_zero_left, Subsingleton.elim b Fin.elim0]
      exact congr($(h0 j) a m)
    · rw [relationLHS_ofRightMap _ hi, hφ i hi]

section

variable {f g : UngradedAInfinityBimoduleHom Mm Mm'}
  {φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M')}
  (h0 : ∀ n, relation Mm.toRightModule Mm'.toRightModule φ n =
    f.map 0 n Fin.elim0 + g.map 0 n Fin.elim0)
  (hφ : ∀ i ≠ 0, ∀ (b : Fin i → B) (j : ℕ) (a : Fin j → A) (m : M),
    compMap φ (fun n => Mm.act i n b) j a m + compMap (fun n => Mm'.act i n b) φ j a m =
      f.map i j b a m + g.map i j b a m)

/-- The components of `Homotopy.ofRightFamily` with no left input are the given family. -/
@[simp]
theorem Homotopy.ofRightFamily_map_zero (j : ℕ) (b : Fin 0 → B) :
    (Homotopy.ofRightFamily φ h0 hφ).map 0 j b = φ j :=
  (rfl)

/-- The components of `Homotopy.ofRightFamily` with a left input vanish. -/
@[simp]
theorem Homotopy.ofRightFamily_map_add_one (i j : ℕ) :
    (Homotopy.ofRightFamily φ h0 hφ).map (i + 1) j = 0 :=
  (rfl)

/-- A homotopy of bimodule morphisms with no left input is strictly unital, for any elements of `B`,
when its components vanish on the units of `A`. -/
theorem Homotopy.isStrictlyUnital_ofRightFamily {S T : Type*} {ιB : S → B} {ιA : T → A}
    (hu : ∀ n (a : Fin n → A) (l : Fin n) (t : T), a l = ιA t → φ n a = 0) :
    (Homotopy.ofRightFamily φ h0 hφ).IsStrictlyUnital ιB ιA :=
  Homotopy.isStrictlyUnital_iff.mpr fun _ _ b a h => ofRightMap_apply_eq_zero hu b a h

end

end UngradedAInfinityBimoduleHom

end TauCeti
