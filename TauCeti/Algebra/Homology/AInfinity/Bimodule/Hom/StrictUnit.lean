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

open UngradedAInfinityBimoduleHom (relationLHS relationLHS_def)

variable {R A B M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {dB : B →ₗ[R] B}
  {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {S T : Type*} {ιB : S → B} {ιA : T → A}

/-! ### Families of components vanishing on right units -/

section Family

variable {F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M'))}

/-- A family vanishing on every right unit vanishes in particular on the right units of its
components with at least two algebra inputs, the form taken by the family lemmas such as
`ungradedBimoduleComp_snoc`. -/
private theorem family_eq_zero_of_right_of_two_le
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0) :
    ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), 2 ≤ i + j → a l = ιA t →
      F i j b a = 0 :=
  fun _ _ _ _ l t _ => hF _ _ _ _ l t

/-- **A right unit commutes with the components without right inputs of a family** whose relation
with the single right input `ιA t` vanishes and which vanishes on right units, for strictly unital
bimodules over a ring of characteristic two. -/
private theorem act_zero_one_family_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} (ht : dA (ιA t) = 0) {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M)
    (hrel : relationLHS Mm Mm' F i 1 b (fun _ => ιA t) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  -- The components with at least two algebra inputs of `F` and of the operations vanish on `ιA t`.
  have hF₂ := family_eq_zero_of_right_of_two_le hF
  have hMm₂ := hMm.act_eq_zero_of_right_family
  have hMm₂' := hMm'.act_eq_zero_of_right_family
  -- Of the composite terms only `m'_{0,1,1}(F_{i,1,0}(b, m), ιA t)` and
  -- `F_{i,1,0}(b, m_{0,1,1}(m, ιA t))` survive, since `F_{0,1,1}(·, ιA t) = 0`; the differential
  -- term in the right input vanishes since `dA (ιA t) = 0`, and there is no product term in it.
  rw [relationLHS_def, ungradedBimoduleComp_one hF₂ hMm₂ b a,
    ungradedBimoduleComp_one hMm₂' hF₂ b a, hF _ _ _ _ 0 t rfl,
    ungradedStasheffDiff_leftFamily_eq_zero_of_right hF₂ b (k := 0) rfl,
    ungradedStasheffMul_leftFamily_eq_zero_of_right hF₂ b (k := 0) rfl,
    ungradedStasheffDiff_one_eq_zero ht, ungradedStasheffMul_succ_apply, Fin.sum_univ_zero] at hrel
  simp only [add_zero, zero_add, LinearMap.zero_apply, map_zero] at hrel
  exact ((add_eq_zero_iff_eq_of_charTwo R).1 hrel).symm

/-- **A right unit acting on the output of a component of a family** whose relation with the right
inputs `a₁, …, aₙ₊₁, ιA t` vanishes and which vanishes on right units, for strictly unital bimodules
over a ring of characteristic two: of the relation, only the terms
`m'_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)` and `F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`
remain. -/
private theorem act_zero_one_family [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j) (t : T), a l = ιA t → F i j b a = 0)
    {t : T} (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M)
    (hrel : relationLHS Mm Mm' F i (n + 2) b (Fin.snoc a (ιA t)) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
      F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  -- The components with at least two algebra inputs of `F` and of the operations vanish on `ιA t`.
  have hF₂ := family_eq_zero_of_right_of_two_le hF
  have hMm₂ := hMm.act_eq_zero_of_right_family
  have hMm₂' := hMm'.act_eq_zero_of_right_family
  -- Of the composite terms of `F` after the operations of `M` only
  -- `F_{0,1,1}(m_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)` survives, and it vanishes.
  rw [relationLHS_def,
    ungradedStasheffDiff_leftFamily_eq_zero_of_right hF₂ b hcl,
    ungradedStasheffMul_leftFamily_eq_zero_of_right hF₂ b hcl,
    ungradedBimoduleComp_snoc hF₂ hMm₂, hF _ _ _ _ 0 t rfl,
    ungradedBimoduleComp_snoc hMm₂' hF₂,
    ungradedStasheffDiff_snoc_eq_zero hF₂ ht, ungradedStasheffMul_snoc hF₂] at hrel
  simp only [add_zero, zero_add, LinearMap.zero_apply] at hrel
  rwa [add_eq_zero_iff_eq_of_charTwo R] at hrel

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

/-- The morphism of right modules underlying a strictly unital morphism is strictly unital. -/
theorem IsStrictlyUnital.toRightModuleHom (hf : f.IsStrictlyUnital ιB ιA) :
    f.toRightModuleHom.IsStrictlyUnital ιA :=
  UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.mpr fun n a l t hl => by
    rw [toRightModuleHom_map, hf.map_eq_zero_of_right Fin.elim0 hl]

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
    (f.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) :=
  isStrictlyUnital_iff.2 fun i j b _ hbG => by
    rw [matrix_map]
    exact ungradedMatrixAct_compMultilinearMap_apply_eq_zero X (hf i j b) hbG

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
    (f.relationLHS_eq_zero i 1 b _ m)

/-- **A right unit acting on the output of a component of a strictly unital morphism.** For
strictly unital bimodules over a ring of characteristic two and a cycle `ιA t`,
`m'_{0,1,1}(f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_map (hf : f.IsStrictlyUnital ιB ιA) {t : T}
    (ht : dA (ιA t) = 0) {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (f.map i (n + 1) b a m) =
      f.map i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m :=
  act_zero_one_family hMm hMm' (fun _ _ b _ _ _ hl => hf.map_eq_zero_of_right b hl) ht b a m
    (f.relationLHS_eq_zero i (n + 2) b _ m)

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
  exact UngradedAInfinityBimodule.act_zero_one_finsum_leftFamily_matrix_apply X (f.matrix_map X)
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
  exact UngradedAInfinityBimodule.finsum_leftFamily_apply_eq_zero β fun _ _ =>
    hf.map_eq_zero_of_left _ hl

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
    (H.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) :=
  isStrictlyUnital_iff.2 fun i j b _ hbG => by
    rw [Homotopy.matrix_map]
    exact ungradedMatrixAct_compMultilinearMap_apply_eq_zero X (hH i j b) hbG

/-- **Twisted components of a strictly unital homotopy vanish on a left unit.** -/
theorem IsStrictlyUnital.twistedLeftMap_eq_zero (hH : H.IsStrictlyUnital ιB ιA) (β : A) {i : ℕ}
    {b : Fin i → B} {l : Fin i} {s : S} (hl : b l = ιB s) : H.twistedLeftMap β i b = 0 := by
  rw [twistedLeftMap_def]
  exact UngradedAInfinityBimodule.finsum_leftFamily_apply_eq_zero β fun _ _ =>
    hH.map_eq_zero_of_left _ hl

variable (hf : f.IsStrictlyUnital ιB ιA) (hg : g.IsStrictlyUnital ιB ιA)
include hf hg

/-- The relation of a homotopy between strictly unital morphisms vanishes on inputs with a right
unit: its right-hand side is the sum of the components of the two morphisms there. -/
private theorem relation_eq_zero_of_right {i j : ℕ} (b : Fin i → B) {a : Fin j → A} {l : Fin j}
    {t : T} (hl : a l = ιA t) (m : M) : relationLHS Mm Mm' H.map i j b a m = 0 := by
  rw [H.relationLHS_eq, hf.map_eq_zero_of_right b hl, hg.map_eq_zero_of_right b hl,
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
  exact UngradedAInfinityBimodule.act_zero_one_finsum_leftFamily_matrix_apply X (H.matrix_map X)
    (fun _ => hH.act_zero_one_map_zero hf hg hMm hMm' ht)
    (fun _ _ => hH.act_zero_one_map hf hg hMm hMm' ht) hβ b hφ

end Homotopy

end UngradedAInfinityBimoduleHom

end TauCeti
