/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Twisted

/-!
# Strictly unital morphisms and homotopies of ungraded `A∞` bimodules

Let `M` and `M'` be ungraded `A∞` bimodules `_B M_A` and `_B M'_A`
(`TauCeti.UngradedAInfinityBimodule`), strictly unital for families `ιB` of elements of `B` and
`ιA` of elements of `A`, typically their idempotents. A morphism `f` from `M` to `M'`
(`TauCeti.UngradedAInfinityBimoduleHom`) is **strictly unital**
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`) when every component `f_{i,1,j}`
vanishes as soon as one of its left inputs is some `ιB s` or one of its right inputs is some
`ιA t`; the component `f_{0,1,0}` has no algebra input and is not constrained. Homotopies are
strictly unital in the same sense
(`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital`).
These are the morphisms and homotopies of type `AA` bimodules of bordered Heegaard Floer homology
(Lipshitz, Ozsváth and Thurston, *Bimodules in bordered Heegaard Floer homology*, §2.2), as for
morphisms of right modules (`TauCeti.UngradedAInfinityRightModuleHom.IsStrictlyUnital`). The
identity is strictly unital, and so is a composite of strictly unital morphisms.

**Right units on the outputs.** Over a ring of characteristic two, let the unit `ιA t` be a cycle,
`dA (ιA t) = 0`. For a strictly unital morphism of strictly unital bimodules, the relation with an
extra right input `ιA t` reduces to two terms, the others containing `ιA t` among the inputs of a
component of `f` or of an operation with at least two algebra inputs:

* `m'_{0,1,1}(f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`
  (`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map`);
* `m'_{0,1,1}(f_{i,1,0}(b, m), ιA t) = f_{i,1,0}(b, m_{0,1,1}(m, ιA t))`
  (`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map_zero`).

The same holds for a strictly unital homotopy between strictly unital morphisms, whose relation
differs from that of a morphism by the components of the two morphisms, which vanish on the extra
unit input (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.act_zero_one_map` and
`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital.act_zero_one_map_zero`).

**Twisted matrices.** For a matrix `β` over `A` with `β y z * ιA t = β y z` for every `y`, the
components of the morphism of matrix bimodules of `f` twisted by `β`
(`TauCeti.UngradedAInfinityBimoduleHom.twistedLeftMap`) are path sums of the components of `f`
whose last right input is an entry of the column `z` of `β`. So if `m_{0,1,1}(φ z, ιA t) = φ z`,
the `z`-component of every twisted component `f^β_{i+1}(b, φ)` is fixed by `m'_{0,1,1}(·, ιA t)`
(`TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`),
and likewise for homotopies. This is what makes the morphisms and homotopies of box tensor products
induced by those of type `AA` bimodules preserve the box tensor products over the idempotents.

## Main definitions

* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital`: a strictly unital morphism.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsStrictlyUnital`: a strictly unital homotopy.

## Main results

* `TauCeti.UngradedAInfinityBimoduleHom.isStrictlyUnital_id` and
  `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.comp`: the identity and composites of
  strictly unital morphisms are strictly unital.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map` and
  `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_map_zero`: a right unit
  acting on the output of a component.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply`
  and its homotopy counterpart: twisted components of matrix bimodules preserve the summands of the
  right units.
* `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.matrix` and
  `TauCeti.UngradedAInfinityBimoduleHom.IsStrictlyUnital.twistedLeftMap_eq_zero`: the morphism of
  matrix bimodules of a strictly unital morphism is strictly unital, and twisted components vanish
  on a unit left input.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (strictly unital type `AA` bimodules,
  morphisms and homotopies).
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityBimoduleHom

variable {R A B M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {dB : B →ₗ[R] B} {dA : A →ₗ[R] A} {Mm : UngradedAInfinityBimodule dB dA M}
  {Mm' : UngradedAInfinityBimodule dB dA M'} {Mm'' : UngradedAInfinityBimodule dB dA M''}
  {S T : Type*} {ιB : S → B} {ιA : T → A}

/-! ### Strictly unital morphisms and homotopies -/

/-- A morphism of ungraded `A∞` bimodules is **strictly unital** for families `ιB` of elements of
`B` and `ιA` of elements of `A`, typically their idempotents, when every component `f_{i,1,j}`
vanishes as soon as one of its left inputs is some `ιB s` or one of its right inputs is some
`ιA t`. The component `f_{0,1,0}` has no algebra input and is not constrained. -/
def IsStrictlyUnital (f : UngradedAInfinityBimoduleHom Mm Mm') (ιB : S → B) (ιA : T → A) : Prop :=
  ∀ i j (b : Fin i → B) (a : Fin j → A),
    ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → f.map i j b a = 0

/-- The defining property of a strictly unital morphism, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff {f : UngradedAInfinityBimoduleHom Mm Mm'} :
    f.IsStrictlyUnital ιB ιA ↔ ∀ i j (b : Fin i → B) (a : Fin j → A),
      ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → f.map i j b a = 0 :=
  Iff.rfl

/-- A component of a strictly unital morphism vanishes on a unit left input. -/
theorem IsStrictlyUnital.map_eq_zero_of_left {f : UngradedAInfinityBimoduleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιB ιA) {i j : ℕ} {b : Fin i → B} (a : Fin j → A) {l : Fin i} {s : S}
    (hl : b l = ιB s) : f.map i j b a = 0 :=
  hf i j b a (Or.inl ⟨l, s, hl⟩)

/-- A component of a strictly unital morphism vanishes on a unit right input. -/
theorem IsStrictlyUnital.map_eq_zero_of_right {f : UngradedAInfinityBimoduleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ιB ιA) {i j : ℕ} (b : Fin i → B) {a : Fin j → A} {l : Fin j} {t : T}
    (hl : a l = ιA t) : f.map i j b a = 0 :=
  hf i j b a (Or.inr ⟨l, t, hl⟩)

/-- **The identity morphism is strictly unital**: its components with an algebra input vanish. -/
theorem isStrictlyUnital_id [CharP R 2] : (id Mm).IsStrictlyUnital ιB ιA := by
  rintro i j b a (⟨l, -, -⟩ | ⟨l, -, -⟩) <;>
  · rw [id_map_eq_zero (by have := l.isLt; omega), zero_apply, zero_apply]

/-- **A composite of strictly unital morphisms is strictly unital.** In each composite term
`g_{p,1,j-q}(b₁, …, b_p, f_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)`, the unit
input lies among the inputs of `f` or among those of `g`. -/
theorem IsStrictlyUnital.comp [CharP R 2] {g : UngradedAInfinityBimoduleHom Mm' Mm''}
    {f : UngradedAInfinityBimoduleHom Mm Mm'} (hg : g.IsStrictlyUnital ιB ιA)
    (hf : f.IsStrictlyUnital ιB ιA) : (g.comp f).IsStrictlyUnital ιB ιA := by
  refine fun i j b a hu => LinearMap.ext fun m => ?_
  rw [comp_map_apply, ungradedBimoduleComp_def, LinearMap.zero_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  rcases hu with ⟨l, s, hl⟩ | ⟨l, t, hl⟩
  · by_cases hlp : (l : ℕ) < p
    · rw [hg.map_eq_zero_of_left (l := ⟨l, hlp⟩) _ hl, LinearMap.zero_apply]
    · rw [hf.map_eq_zero_of_left (l := ⟨l - p, by have := l.isLt; omega⟩) _
        (by rw [← hl]; congr 1; ext; simp; omega), LinearMap.zero_apply, map_zero]
  · by_cases hlq : (l : ℕ) < q
    · rw [hf.map_eq_zero_of_right (l := ⟨l, hlq⟩) _ hl, LinearMap.zero_apply, map_zero]
    · rw [hg.map_eq_zero_of_right (l := ⟨l - q, by have := l.isLt; omega⟩) _
        (by rw [← hl]; congr 1; ext; simp; omega), LinearMap.zero_apply]

/-- A homotopy between morphisms of ungraded `A∞` bimodules is **strictly unital** for families
`ιB` and `ιA` when every component `h_{i,1,j}` vanishes as soon as one of its left inputs is some
`ιB s` or one of its right inputs is some `ιA t`. -/
def Homotopy.IsStrictlyUnital {f g : UngradedAInfinityBimoduleHom Mm Mm'} (H : Homotopy f g)
    (ιB : S → B) (ιA : T → A) : Prop :=
  ∀ i j (b : Fin i → B) (a : Fin j → A),
    ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → H.map i j b a = 0

/-- The defining property of a strictly unital homotopy, for proving strict unitality without
unfolding the definition. -/
theorem Homotopy.isStrictlyUnital_iff {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f g} : H.IsStrictlyUnital ιB ιA ↔ ∀ i j (b : Fin i → B) (a : Fin j → A),
      ((∃ l s, b l = ιB s) ∨ ∃ l t, a l = ιA t) → H.map i j b a = 0 :=
  Iff.rfl

/-- A component of a strictly unital homotopy vanishes on a unit left input. -/
theorem Homotopy.IsStrictlyUnital.map_eq_zero_of_left {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f g} (hH : H.IsStrictlyUnital ιB ιA) {i j : ℕ} {b : Fin i → B} (a : Fin j → A)
    {l : Fin i} {s : S} (hl : b l = ιB s) : H.map i j b a = 0 :=
  hH i j b a (Or.inl ⟨l, s, hl⟩)

/-- A component of a strictly unital homotopy vanishes on a unit right input. -/
theorem Homotopy.IsStrictlyUnital.map_eq_zero_of_right {f g : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f g} (hH : H.IsStrictlyUnital ιB ιA) {i j : ℕ} (b : Fin i → B) {a : Fin j → A}
    {l : Fin j} {t : T} (hl : a l = ιA t) : H.map i j b a = 0 :=
  hH i j b a (Or.inr ⟨l, t, hl⟩)

/-- **The twisted components of a strictly unital morphism vanish on a unit left input**: each
summand `f_{i,1,n}(b, ·, β, …, β)` does. -/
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

/-! ### Right units on the outputs of components -/

section RightUnit

variable {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- Components with equal numbers of inputs, equal inputs and equal module inputs agree. -/
private theorem map_apply_congr
    (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (P →ₗ[R] Q)))
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') {b : Fin i → B} {b' : Fin i' → B}
    {a : Fin j → A} {a' : Fin j' → A} (hb : ∀ l, b l = b' (Fin.cast hi l))
    (ha : ∀ l, a l = a' (Fin.cast hj l)) {m m' : P} (hm : m = m') :
    F i j b a m = F i' j' b' a' m' := by
  subst hi hj hm
  simp only [Fin.cast_eq_self] at hb ha
  rw [funext hb, funext ha]

variable {t : T}
  (F : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
    (MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M →ₗ[R] M')))

/-- The differential terms in the left inputs of a relation of a family `F` vanish when one of the
right inputs is the unit `ιA t`, if the components of `F` vanish on it. -/
private theorem ungradedStasheffDiff_left_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} (hk : c k = ιA t) (m : M) :
    ungradedStasheffDiff (ungradedBimoduleLeftFamily F j c) dB i b m = 0 := by
  rw [ungradedStasheffDiff_apply]
  refine sum_eq_zero fun l _ => ?_
  rw [ungradedBimoduleLeftFamily_apply, hF _ _ _ _ k hk, LinearMap.zero_apply]

/-- The product terms in the left inputs of a relation of a family `F` vanish when one of the
right inputs is the unit `ιA t`, if the components of `F` vanish on it. -/
private theorem ungradedStasheffMul_left_eq_zero
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i j : ℕ} (b : Fin i → B) {c : Fin j → A} {k : Fin j} (hk : c k = ιA t) (m : M) :
    ungradedStasheffMul (ungradedBimoduleLeftFamily F j c) i b m = 0 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [ungradedStasheffMul_succ_apply]
    refine sum_eq_zero fun l _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hF _ _ _ _ k hk, LinearMap.zero_apply]

/-- The composite terms of a family `F` after the operations of a strictly unital `M`, with right
inputs `a₁, …, aₙ₊₁, ιA t`, vanish: each has `ιA t` among the inputs of a component of `F` or of an
operation with at least two algebra inputs. -/
private theorem ungradedBimoduleComp_act_snoc_eq_zero (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedBimoduleComp F Mm.act i (n + 2) b (Fin.snoc a (ιA t)) m = 0 := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rw [ungradedBimoduleComp_def]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases hq : (q : ℕ) = n + 2
  · rw [hMm.act_eq_zero_of_right (i := i - p) (l := ⟨n + 1, by omega⟩) (t := t) (by omega) _
      (by rw [← hcl]; congr 1), LinearMap.zero_apply, map_zero]
  · have := q.isLt
    rw [hF _ _ _ _ ⟨n + 1 - q, by omega⟩ (by rw [← hcl]; congr 1; ext; simp; omega),
      LinearMap.zero_apply]

/-- Among the composite terms of the operations of a strictly unital `M'` after a family `F`, with
right inputs `a₁, …, aₙ₊₁, ιA t`, only `m'_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t)`
survives. -/
private theorem ungradedBimoduleComp_snoc (hMm' : Mm'.IsStrictlyUnital ιB ιA)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedBimoduleComp Mm'.act F i (n + 2) b (Fin.snoc a (ιA t)) m =
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) := by
  set c : Fin (n + 2) → A := Fin.snoc a (ιA t) with hc
  have hcl : c (Fin.last (n + 1)) = ιA t := by simp [hc]
  rw [ungradedBimoduleComp_def, sum_eq_single (0 : Fin (i + 1)) (fun p _ hp => by
      have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
      refine sum_eq_zero fun q _ => ?_
      by_cases hq : (q : ℕ) = n + 2
      · rw [hF _ _ _ _ ⟨n + 1, by omega⟩ (by rw [← hcl]; congr 1), LinearMap.zero_apply,
          map_zero]
      · have := q.isLt
        rw [hMm'.act_eq_zero_of_right (i := p) (l := ⟨n + 1 - q, by omega⟩) (t := t) (by omega)
          _ (by rw [← hcl]; congr 1; ext; simp; omega), LinearMap.zero_apply]) (by simp),
    sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3)) (fun q _ hq => by
      have hq' : (q : ℕ) ≠ n + 1 := fun h => hq (Fin.ext h)
      have := q.isLt
      by_cases hq2 : (q : ℕ) = n + 2
      · rw [hF _ _ _ _ ⟨n + 1, by omega⟩ (by rw [← hcl]; congr 1), LinearMap.zero_apply,
          map_zero]
      · rw [hMm'.act_eq_zero_of_right (i := (0 : Fin (i + 1))) (l := ⟨n + 1 - q, by omega⟩)
          (t := t) (by simp; omega) _ (by rw [← hcl]; congr 1; ext; simp; omega),
          LinearMap.zero_apply]) (by simp)]
  have hcc (l : Fin (n + 1)) : c l.castSucc = a l := by simp [hc]
  exact (map_apply_congr Mm'.act rfl (by simp) (fun l => l.elim0)
    (fun l => by rw [Fin.fin_one_eq_zero l, ← hcl]; congr 1)
    (map_apply_congr F (by simp) rfl (fun l => by simp) (fun l => by rw [← hcc]; rfl)
      rfl)).symm

/-- The differential terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a relation of a family `F`
vanish: `dA (ιA t) = 0`, and the unit remains in the other terms. -/
private theorem ungradedStasheffDiff_snoc_eq_zero (ht : dA (ιA t) = 0)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffDiff (fun k => F i k b) dA (n + 2) (Fin.snoc a (ιA t)) m = 0 := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rw [ungradedStasheffDiff_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : l = Fin.last (n + 1)
  · subst hl
    rw [(F i (n + 2) b).map_coord_zero (Fin.last (n + 1)) (by simp [ht]), LinearMap.zero_apply]
  · rw [hF _ _ _ _ (Fin.last (n + 1)) (by rw [Function.update_of_ne (Ne.symm hl), hcl]),
      LinearMap.zero_apply]

/-- Among the product terms in the right inputs `a₁, …, aₙ₊₁, ιA t` of a relation of a family `F`,
only the one with the product `aₙ₊₁ * ιA t` survives. -/
private theorem ungradedStasheffMul_snoc
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul (fun k => F i k b) (n + 2) (Fin.snoc a (ιA t)) m =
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
    rw [hF _ _ _ _ (Fin.last n) (by rw [Fin.contractNth_apply_of_gt _ _ _ _
      (by simpa using hl'), Fin.succ_last, Fin.snoc_last]), LinearMap.zero_apply]
  · simp

/-- **A right unit acting on the output of a component, for a family of components.** Let `M` and
`M'` be strictly unital, let `ιA t` be a cycle, and let the components of `F` vanish on the input
`ιA t`. If the left-hand side of the relation of `F` with right inputs `a₁, …, aₙ₊₁, ιA t`
vanishes, then over a ring of characteristic two
`m'_{0,1,1}(F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = F_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`: every
other term of the relation has `ιA t` among the inputs of a component of `F` or of an operation
with at least two algebra inputs. -/
private theorem act_zero_one_family_snoc [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M)
    (hrel : ungradedBimoduleComp F Mm.act i (n + 2) b (Fin.snoc a (ιA t)) m +
        ungradedBimoduleComp Mm'.act F i (n + 2) b (Fin.snoc a (ιA t)) m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F (n + 2) (Fin.snoc a (ιA t))) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F (n + 2) (Fin.snoc a (ιA t))) i b m +
        ungradedStasheffDiff (fun k => F i k b) dA (n + 2) (Fin.snoc a (ιA t)) m +
        ungradedStasheffMul (fun k => F i k b) (n + 2) (Fin.snoc a (ιA t)) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
      F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  rwa [ungradedBimoduleComp_act_snoc_eq_zero F hMm hF, ungradedBimoduleComp_snoc F hMm' hF,
    ungradedStasheffDiff_left_eq_zero F hF b hcl, ungradedStasheffMul_left_eq_zero F hF b hcl,
    ungradedStasheffDiff_snoc_eq_zero F ht hF, ungradedStasheffMul_snoc F hF, zero_add, add_zero,
    add_zero, add_zero, add_eq_zero_iff_eq_of_charTwo R] at hrel

/-- **A right unit acting on the output of a component without right inputs, for a family of
components.** Under the hypotheses of `act_zero_one_family_snoc`, if the left-hand side of the
relation of `F` with the single right input `ιA t` vanishes, then over a ring of characteristic
two `m'_{0,1,1}(F_{i,1,0}(b, m), ιA t) = F_{i,1,0}(b, m_{0,1,1}(m, ιA t))`. -/
private theorem act_zero_one_family_zero [CharP R 2] (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    (hF : ∀ i j (b : Fin i → B) (a : Fin j → A) (l : Fin j), a l = ιA t → F i j b a = 0)
    {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M)
    (hrel : ungradedBimoduleComp F Mm.act i 1 b (fun _ => ιA t) m +
        ungradedBimoduleComp Mm'.act F i 1 b (fun _ => ιA t) m +
        ungradedStasheffDiff (ungradedBimoduleLeftFamily F 1 fun _ => ιA t) dB i b m +
        ungradedStasheffMul (ungradedBimoduleLeftFamily F 1 fun _ => ιA t) i b m +
        ungradedStasheffDiff (fun k => F i k b) dA 1 (fun _ => ιA t) m +
        ungradedStasheffMul (fun k => F i k b) 1 (fun _ => ιA t) m = 0) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  -- Among the composite terms of `F` after the operations of `M`, only
  -- `F_{i,1,0}(b, m_{0,1,1}(m, ιA t))` survives.
  have h₁ : ungradedBimoduleComp F Mm.act i 1 b (fun _ => ιA t) m =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
    rw [ungradedBimoduleComp_def, sum_eq_single (Fin.last i) (fun p _ hp => by
        have hp' : (p : ℕ) < i := Fin.val_lt_last hp
        refine sum_eq_zero fun q _ => ?_
        by_cases hq : (q : ℕ) = 1
        · rw [hMm.act_eq_zero_of_right (i := i - p) (l := ⟨0, by omega⟩) (t := t) (by omega) _
            rfl, LinearMap.zero_apply, map_zero]
        · rw [hF _ _ _ _ ⟨0, by have := q.isLt; omega⟩ rfl, LinearMap.zero_apply]) (by simp),
      sum_eq_single (1 : Fin 2) (fun q _ hq => by
        have hq' : (q : ℕ) ≠ 1 := fun h => hq (Fin.ext h)
        rw [hF _ _ _ _ ⟨0, by have := q.isLt; omega⟩ rfl, LinearMap.zero_apply]) (by simp)]
    exact map_apply_congr F (by simp) (by simp) (fun l => rfl) (fun l => absurd l.isLt (by simp))
      (map_apply_congr Mm.act (by simp) rfl (fun l => absurd l.isLt (by simp)) (fun l => rfl) rfl)
  -- Among the composite terms of the operations of `M'` after `F`, only
  -- `m'_{0,1,1}(F_{i,1,0}(b, m), ιA t)` survives.
  have h₂ : ungradedBimoduleComp Mm'.act F i 1 b (fun _ => ιA t) m =
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) := by
    rw [ungradedBimoduleComp_def, sum_eq_single (0 : Fin (i + 1)) (fun p _ hp => by
        have hp' : (p : ℕ) ≠ 0 := fun h => hp (Fin.ext h)
        refine sum_eq_zero fun q _ => ?_
        by_cases hq : (q : ℕ) = 1
        · rw [hF _ _ _ _ ⟨0, by omega⟩ rfl, LinearMap.zero_apply, map_zero]
        · rw [hMm'.act_eq_zero_of_right (i := p) (l := ⟨0, by have := q.isLt; omega⟩) (t := t)
            (by have := q.isLt; omega) _ rfl, LinearMap.zero_apply]) (by simp),
      sum_eq_single (0 : Fin 2) (fun q _ hq => by
        have hq' : (q : ℕ) ≠ 0 := fun h => hq (Fin.ext h)
        rw [hF _ _ _ _ ⟨0, by have := q.isLt; omega⟩ rfl, LinearMap.zero_apply, map_zero])
        (by simp)]
    exact map_apply_congr Mm'.act rfl (by simp) (fun l => l.elim0) (fun l => rfl)
      (map_apply_congr F (by simp) rfl (fun l => by congr 1; ext; simp; rfl) (fun l => l.elim0) rfl)
  -- The differential term in the right input vanishes since `dA (ιA t) = 0`, and there is no
  -- product term in the right inputs.
  have h₅ : ungradedStasheffDiff (fun k => F i k b) dA 1 (fun _ => ιA t) m = 0 := by
    rw [ungradedStasheffDiff_apply, Fin.sum_univ_one, (F i 1 b).map_coord_zero 0 (by simp [ht]),
      LinearMap.zero_apply]
  rwa [h₁, h₂, ungradedStasheffDiff_left_eq_zero F hF b (k := 0) rfl,
    ungradedStasheffMul_left_eq_zero F hF b (k := 0) rfl, h₅, ungradedStasheffMul_succ_apply,
    Fin.sum_univ_zero, add_zero, add_zero, add_zero, add_zero, add_comm,
    add_eq_zero_iff_eq_of_charTwo R] at hrel

variable {F} {f g : UngradedAInfinityBimoduleHom Mm Mm'}

/-- **A right unit acting on the output of a component of a morphism.** For a strictly unital
morphism of strictly unital bimodules over a ring of characteristic two, with `dA (ιA t) = 0`,
`m'_{0,1,1}(f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = f_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_map [CharP R 2] (hf : f.IsStrictlyUnital ιB ιA)
    (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (f.map i (n + 1) b a m) =
      f.map i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m :=
  act_zero_one_family_snoc f.map hMm hMm' ht (fun _ _ b _ _ hl => hf.map_eq_zero_of_right b hl) b a
    m (f.stasheff _ _ _ _ _)

/-- **A right unit acting on the output of a component of a morphism without right inputs.** For
a strictly unital morphism of strictly unital bimodules over a ring of characteristic two, with
`dA (ιA t) = 0`, `m'_{0,1,1}(f_{i,1,0}(b, m), ιA t) = f_{i,1,0}(b, m_{0,1,1}(m, ιA t))`. -/
theorem IsStrictlyUnital.act_zero_one_map_zero [CharP R 2] (hf : f.IsStrictlyUnital ιB ιA)
    (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (f.map i 0 b a m) =
      f.map i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) :=
  act_zero_one_family_zero f.map hMm hMm' ht (fun _ _ b _ _ hl => hf.map_eq_zero_of_right b hl) b a
    m (f.stasheff _ _ _ _ _)

/-- **A right unit acting on the output of a component of a homotopy.** For a strictly unital
homotopy between strictly unital morphisms of strictly unital bimodules over a ring of
characteristic two, with `dA (ιA t) = 0`,
`m'_{0,1,1}(h_{i,1,n+1}(b, m, a₁, …, aₙ₊₁), ιA t) = h_{i,1,n+1}(b, m, a₁, …, aₙ₊₁ ιA t)`: the
defect `f + g` of the relation with the extra right input `ιA t` vanishes. -/
theorem Homotopy.IsStrictlyUnital.act_zero_one_map [CharP R 2] {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιB ιA) (hf : f.IsStrictlyUnital ιB ιA) (hg : g.IsStrictlyUnital ιB ιA)
    (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    {i n : ℕ} (b : Fin i → B) (a : Fin (n + 1) → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (H.map i (n + 1) b a m) =
      H.map i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m := by
  have hcl : (Fin.snoc a (ιA t) : Fin (n + 2) → A) (Fin.last (n + 1)) = ιA t := by simp
  refine act_zero_one_family_snoc H.map hMm hMm' ht
    (fun _ _ b _ _ hl => hH.map_eq_zero_of_right b hl) b a m ((H.stasheff _ _ _ _ _).trans ?_)
  rw [hf.map_eq_zero_of_right b hcl, hg.map_eq_zero_of_right b hcl, LinearMap.zero_apply,
    add_zero]

/-- **A right unit acting on the output of a component of a homotopy without right inputs.** For
a strictly unital homotopy between strictly unital morphisms of strictly unital bimodules over a
ring of characteristic two, with `dA (ιA t) = 0`,
`m'_{0,1,1}(h_{i,1,0}(b, m), ιA t) = h_{i,1,0}(b, m_{0,1,1}(m, ιA t))`. -/
theorem Homotopy.IsStrictlyUnital.act_zero_one_map_zero [CharP R 2] {H : Homotopy f g}
    (hH : H.IsStrictlyUnital ιB ιA) (hf : f.IsStrictlyUnital ιB ιA) (hg : g.IsStrictlyUnital ιB ιA)
    (hMm : Mm.IsStrictlyUnital ιB ιA) (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0)
    {i : ℕ} (b : Fin i → B) (a : Fin 0 → A) (m : M) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (H.map i 0 b a m) =
      H.map i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m) := by
  refine act_zero_one_family_zero H.map hMm hMm' ht
    (fun _ _ b _ _ hl => hH.map_eq_zero_of_right b hl) b a m ((H.stasheff _ _ _ _ _).trans ?_)
  rw [hf.map_eq_zero_of_right b (l := 0) rfl, hg.map_eq_zero_of_right b (l := 0) rfl,
    LinearMap.zero_apply, add_zero]

/-! ### Twisted matrices -/

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- **Twisted path sums of a family preserve the summands of the right units.** Let `G` be the
path sums of a family `F` of components. If, for the left inputs `b`, a right unit `ιA t` acting
on the outputs of the components `F_{i,1,·}(b, ·)` moves into their last right input, or into their
module input when there is no right input, then for a matrix `β` with `β y z * ιA t = β y z` and a
row vector with `m_{0,1,1}(φ z, ιA t) = φ z`, the `z`-component of `G` twisted by `β` is fixed by
`m'_{0,1,1}(·, ιA t)`. -/
private theorem act_zero_one_matrix_family_apply
    (G : (i j : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i => B)
      (MultilinearMap (RingHom.id R) (fun _ : Fin j => Matrix X X A) ((X → M) →ₗ[R] X → M')))
    (hG : ∀ i j, G i j = (ungradedMatrixAct X j).compMultilinearMap (F i j)) {i : ℕ}
    (b : Fin i → B)
    (hsnoc : ∀ n (a : Fin (n + 1) → A) (m : M),
      Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i (n + 1) b a m) =
        F i (n + 1) b (Function.update a (Fin.last n) (a (Fin.last n) * ιA t)) m)
    (hzero : ∀ (a : Fin 0 → A) (m : M), Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) (F i 0 b a m) =
      F i 0 b a (Mm.act 0 1 Fin.elim0 (fun _ => ιA t) m))
    {β : Matrix X X A} {z : X} (hβ : ∀ y, β y z * ιA t = β y z) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t)
        ((∑ᶠ n, ungradedBimoduleLeftFamily G n (fun _ => β) i) b φ z) =
      (∑ᶠ n, ungradedBimoduleLeftFamily G n (fun _ => β) i) b φ z := by
  -- The terms without right inputs commute with `m'_{0,1,1}(·, ιA t)` by `hzero`, and along every
  -- path ending at `z` the others are fixed by it by `hsnoc`.
  by_cases hfin : (Function.support fun n => ungradedBimoduleLeftFamily G n (fun _ => β) i).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, hG, LinearMap.compMultilinearMap_apply,
      ungradedMatrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        rw [hzero, hφ]
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hsnoc, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply,
      map_zero]

/-- **Twisting the morphism of matrix bimodules preserves the summands of the right units.** For
a strictly unital morphism `f` of strictly unital bimodules over a ring of characteristic two, let
the unit `ιA t` be a cycle and a right unit for the column `z` of the matrix `β`,
`β y z * ιA t = β y z`. If `m_{0,1,1}(φ z, ιA t) = φ z`, then the `z`-component of every twisted
component `f^β_{i+1}(b, φ)` of the morphism of matrix bimodules is fixed by
`m'_{0,1,1}(·, ιA t)`. -/
theorem IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply [CharP R 2]
    (hf : f.IsStrictlyUnital ιB ιA) (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0) {β : Matrix X X A} {z : X}
    (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) ((f.matrix X).twistedLeftMap β i b φ z) =
      (f.matrix X).twistedLeftMap β i b φ z := by
  rw [twistedLeftMap_def]
  exact act_zero_one_matrix_family_apply X _ (matrix_map X f) b
    (fun _ a m => hf.act_zero_one_map hMm hMm' ht b a m)
    (fun a m => hf.act_zero_one_map_zero hMm hMm' ht b a m) hβ hφ

/-- **Twisting the homotopy of matrix bimodules preserves the summands of the right units.** For a
strictly unital homotopy `H` between strictly unital morphisms of strictly unital bimodules over a
ring of characteristic two, let the unit `ιA t` be a cycle and a right unit for the column `z` of
the matrix `β`. If `m_{0,1,1}(φ z, ιA t) = φ z`, then the `z`-component of every twisted component
`h^β_{i+1}(b, φ)` of the homotopy of matrix bimodules is fixed by `m'_{0,1,1}(·, ιA t)`. -/
theorem Homotopy.IsStrictlyUnital.act_zero_one_matrix_twistedLeftMap_apply [CharP R 2]
    {H : Homotopy f g} (hH : H.IsStrictlyUnital ιB ιA) (hf : f.IsStrictlyUnital ιB ιA)
    (hg : g.IsStrictlyUnital ιB ιA) (hMm : Mm.IsStrictlyUnital ιB ιA)
    (hMm' : Mm'.IsStrictlyUnital ιB ιA) (ht : dA (ιA t) = 0) {β : Matrix X X A} {z : X}
    (hβ : ∀ y, β y z * ιA t = β y z) {i : ℕ} (b : Fin i → B) {φ : X → M}
    (hφ : Mm.act 0 1 Fin.elim0 (fun _ => ιA t) (φ z) = φ z) :
    Mm'.act 0 1 Fin.elim0 (fun _ => ιA t) ((H.matrix X).twistedLeftMap β i b φ z) =
      (H.matrix X).twistedLeftMap β i b φ z := by
  rw [Homotopy.twistedLeftMap_def]
  exact act_zero_one_matrix_family_apply X _ (Homotopy.matrix_map X H) b
    (fun _ a m => hH.act_zero_one_map hf hg hMm hMm' ht b a m)
    (fun a m => hH.act_zero_one_map_zero hf hg hMm hMm' ht b a m) hβ hφ

/-- **The morphism of matrix bimodules of a strictly unital morphism is strictly unital**, for the
same units on the left and the diagonal matrices of units on the right. -/
theorem IsStrictlyUnital.matrix (hf : f.IsStrictlyUnital ιB ιA) :
    (f.matrix X).IsStrictlyUnital ιB fun e : X → T => Matrix.diagonal fun x => ιA (e x) := by
  refine fun i j b G hbG => LinearMap.ext fun φ => funext fun z => ?_
  rw [matrix_map_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  split_ifs
  · rcases hbG with ⟨l, s, hl⟩ | ⟨l, e, hl⟩
    · rw [hf.map_eq_zero_of_left _ hl, LinearMap.zero_apply]
    · by_cases hx : x l.castSucc = x l.succ
      · rw [hf.map_eq_zero_of_right b (l := l) (t := e (x l.castSucc)) (by simp [hl, ← hx]),
          LinearMap.zero_apply]
      · rw [(f.map i j b).map_coord_zero l (by simp [hl, Matrix.diagonal_apply_ne _ hx]),
          LinearMap.zero_apply]
  · rfl

end RightUnit


end UngradedAInfinityBimoduleHom

end TauCeti
