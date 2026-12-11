/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.Basic
public import TauCeti.CategoryTheory.Subobject.Cokernel
import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Harder–Narasimhan filtrations for stability functions

Let `Z` be a stability function on an abelian category `C`. A *Harder–Narasimhan filtration* of
an object `E` (Bridgeland, *Stability conditions on triangulated categories*, Definition 2.3) is a
chain of subobjects `0 = E₀ ≤ E₁ ≤ ⋯ ≤ Eₙ = E` whose factors `Eᵢ₊₁ / Eᵢ` are semistable with
strictly decreasing phases. The steps are indexed by all natural numbers, with `Eᵢ = E` for
`i ≥ n`, so that a filtration is determined by its number of factors and its chain of subobjects.
The zero object has the filtration with no factors, and a semistable object the filtration with
one factor.

Harder–Narasimhan filtrations are unique (the remark after Bridgeland's Definition 2.3). The
argument only uses that there are no nonzero morphisms from a semistable object to a semistable
object of smaller phase: a morphism `E ⟶ E'` maps the steps of a filtration of `E` whose factors
have larger phases than the later factors of a filtration of `E'` into the corresponding step of
`E'`. Applied to the identity of `E` and two filtrations, this identifies their steps one at a
time. Uniqueness also shows that an object is semistable exactly when its Harder–Narasimhan
filtrations have one factor.

## Main definitions

* `CategoryTheory.StabilityFunction.HNFiltration Z E`: Harder–Narasimhan filtrations of `E` with
  respect to `Z`.
* `CategoryTheory.StabilityFunction.HNFiltration.factor`: the factor `Eᵢ₊₁ / Eᵢ`.
* `CategoryTheory.StabilityFunction.HNFiltration.ofIsZero`,
  `CategoryTheory.StabilityFunction.HNFiltration.single`: the filtration of a zero object, with no
  factors, and of a semistable object, with one factor.

## Main results

* `CategoryTheory.StabilityFunction.HNFiltration.factors_chain_comp_of_phase_lt`: a morphism maps
  a step of a filtration into a step of another when the earlier factors of the first have larger
  phases than the later factors of the second.
* `CategoryTheory.StabilityFunction.HNFiltration.hom_eq_zero_of_phase_lt`: there is no nonzero
  morphism from an object whose factors all have larger phases than those of the target.
* `CategoryTheory.StabilityFunction.HNFiltration.instSubsingleton`: Harder–Narasimhan filtrations
  are unique.
* `CategoryTheory.StabilityFunction.HNFiltration.n_eq_zero_iff`,
  `CategoryTheory.StabilityFunction.HNFiltration.n_eq_one_iff`: a filtration has no factors
  exactly when the object is zero, and one factor exactly when the object is semistable.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 2.3 and the remark after it.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- A Harder–Narasimhan filtration of `E` with respect to the stability function `Z`: a chain of
subobjects `0 = E₀ ≤ E₁ ≤ ⋯` of `E` with `Eᵢ = E` for `i ≥ n`, whose factors `Eᵢ₊₁ / Eᵢ` for
`i < n` are semistable with strictly decreasing phases (Bridgeland, Definition 2.3). Since
semistable objects are nonzero, the first `n` inclusions are strict. -/
@[ext]
structure HNFiltration (Z : StabilityFunction C) (E : C) where
  /-- The number of factors. -/
  n : ℕ
  /-- The steps `E₀ ≤ E₁ ≤ ⋯` of the filtration. -/
  chain : ℕ → Subobject E
  chain_zero : chain 0 = ⊥
  monotone_chain : Monotone chain
  chain_eq_top (i : ℕ) : n ≤ i → chain i = ⊤
  /-- The factor `Eᵢ₊₁ / Eᵢ` is semistable for `i < n`. -/
  isSemistable_factor (i : ℕ) : i < n →
    Z.IsSemistable (cokernel (Subobject.ofLE (chain i) (chain (i + 1)) (monotone_chain i.le_succ)))
  /-- The phases of the factors are strictly decreasing. -/
  phase_factor_lt ⦃i j : ℕ⦄ : i < j → j < n →
    Z.phase (cokernel (Subobject.ofLE (chain j) (chain (j + 1)) (monotone_chain j.le_succ))) <
      Z.phase (cokernel (Subobject.ofLE (chain i) (chain (i + 1)) (monotone_chain i.le_succ)))

attribute [simp] HNFiltration.chain_zero

namespace HNFiltration

variable {Z : StabilityFunction C} {E E' : C}

/-- The `i`-th factor `Eᵢ₊₁ / Eᵢ` of a Harder–Narasimhan filtration. -/
noncomputable abbrev factor (F : Z.HNFiltration E) (i : ℕ) : C :=
  cokernel (Subobject.ofLE (F.chain i) (F.chain (i + 1)) (F.monotone_chain i.le_succ))

/-- The phases of the factors of a Harder–Narasimhan filtration are decreasing. -/
lemma phase_factor_le (F : Z.HNFiltration E) {i j : ℕ} (hij : i ≤ j) (hj : j < F.n) :
    Z.phase (F.factor j) ≤ Z.phase (F.factor i) := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (F.phase_factor_lt hij hj).le
  · exact le_rfl

/-- The first `n` inclusions of a Harder–Narasimhan filtration are strict. -/
lemma chain_lt_chain_succ (F : Z.HNFiltration E) {i : ℕ} (hi : i < F.n) :
    F.chain i < F.chain (i + 1) :=
  lt_of_le_of_ne (F.monotone_chain i.le_succ) fun h =>
    (F.isSemistable_factor i hi).not_isZero
      ((SubquotientPresentation.quotient _ _ (F.monotone_chain i.le_succ)).isZero_iff_B_eq_Z.2
        (by rwa [SubquotientPresentation.quotient_B, SubquotientPresentation.quotient_Z]))

/-- Let `F` and `G` be Harder–Narasimhan filtrations of `E` and `E'`, and `f : E ⟶ E'`. If each
of the first `k` factors of `F` has larger phase than each factor of `G` from the `l`-th on, then
`f` maps the `k`-th step of `F` into the `l`-th step of `G`. -/
theorem factors_chain_comp_of_phase_lt (F : Z.HNFiltration E) (G : Z.HNFiltration E')
    (f : E ⟶ E') {k l : ℕ}
    (h : ∀ i < k, i < F.n → ∀ j, l ≤ j → j < G.n → Z.phase (G.factor j) < Z.phase (F.factor i)) :
    (G.chain l).Factors ((F.chain k).arrow ≫ f) := by
  induction k with
  | zero =>
    rw [F.chain_zero, Subobject.bot_arrow, zero_comp]
    exact Subobject.factors_zero
  | succ k ih =>
    have hk := ih fun i hi => h i (by omega)
    by_cases hkn : F.n ≤ k
    · rwa [F.chain_eq_top (k + 1) (by omega), ← F.chain_eq_top k hkn]
    rw [not_le] at hkn
    -- Descend along `G`, from the steps equal to `E'` down to the `l`-th step.
    suffices ∀ d j, l ≤ j → G.n ≤ j + d → (G.chain j).Factors ((F.chain (k + 1)).arrow ≫ f) from
      this G.n l le_rfl (by omega)
    intro d
    induction d with
    | zero =>
      intro j _ hj
      rw [G.chain_eq_top j (by omega)]
      exact Subobject.top_factors _
    | succ d ihd =>
      intro j hlj hj
      by_cases hjn : G.n ≤ j
      · rw [G.chain_eq_top j hjn]
        exact Subobject.top_factors _
      rw [not_le] at hjn
      -- The morphism `F.factor k ⟶ G.factor j` induced by `f` vanishes, as the source has larger
      -- phase, so `f` maps `F.chain (k + 1)` into the kernel `G.chain j` of the projection.
      let P := SubquotientPresentation.quotient _ _ (F.monotone_chain k.le_succ)
      let P' := SubquotientPresentation.quotient _ _ (G.monotone_chain j.le_succ)
      have hZ : (Subobject.exists f).obj P.Z ≤ P'.Z := by
        simp only [P, P', SubquotientPresentation.quotient_Z]
        exact Subobject.exists_le_of_factors (ihd (j + 1) (by omega) (by omega))
      have hB : (Subobject.exists f).obj P.B ≤ P'.B := by
        simp only [P, P', SubquotientPresentation.quotient_B]
        exact Subobject.exists_le_of_factors (Subobject.factors_of_le _ (G.monotone_chain hlj) hk)
      have hπ : P.liftZ P' f hZ ≫ P'.π = 0 := by
        rw [← P.π_mapInduced P' f hZ hB,
          (F.isSemistable_factor k hkn).hom_eq_zero_of_phase_lt (G.isSemistable_factor j hjn)
            (h k (by omega) hkn j hlj hjn) (P.mapInduced P' f hZ hB), comp_zero]
      have hP := (P'.factors_B_iff _).2 hπ
      simp only [P, P', SubquotientPresentation.liftZ_arrow] at hP
      rwa [SubquotientPresentation.quotient_B, SubquotientPresentation.quotient_Z] at hP

/-- There is no nonzero morphism `E ⟶ E'` when every factor of a Harder–Narasimhan filtration of
`E` has larger phase than every factor of one of `E'`. -/
theorem hom_eq_zero_of_phase_lt (F : Z.HNFiltration E) (G : Z.HNFiltration E') (f : E ⟶ E')
    (h : ∀ i < F.n, ∀ j < G.n, Z.phase (G.factor j) < Z.phase (F.factor i)) : f = 0 := by
  have hf := F.factors_chain_comp_of_phase_lt G f (k := F.n) (l := 0)
    fun i hi _ j _ hj => h i hi j hj
  rw [F.chain_eq_top F.n le_rfl, G.chain_zero, Subobject.bot_factors_iff_zero] at hf
  rwa [← cancel_epi (⊤ : Subobject E).arrow, comp_zero]

/-- If each of the first `k` factors of a Harder–Narasimhan filtration `F` of `E` has larger phase
than each factor of another one `G` from the `l`-th on, then the `k`-th step of `F` lies in the
`l`-th step of `G`. -/
theorem chain_le_chain_of_phase_lt (F G : Z.HNFiltration E) {k l : ℕ}
    (h : ∀ i < k, i < F.n → ∀ j, l ≤ j → j < G.n → Z.phase (G.factor j) < Z.phase (F.factor i)) :
    F.chain k ≤ G.chain l :=
  Subobject.le_of_factors (by simpa using F.factors_chain_comp_of_phase_lt G (𝟙 E) h)

/-- Two Harder–Narasimhan filtrations of `E` agreeing at the `i`-th step, where `i` is less than
both numbers of factors, have factors of the same phase there. -/
private lemma phase_factor_eq_of_chain_eq (F G : Z.HNFiltration E) {i : ℕ} (hF : i < F.n)
    (hG : i < G.n) (hi : F.chain i = G.chain i) :
    Z.phase (F.factor i) = Z.phase (G.factor i) := by
  -- A filtration whose `i`-th factor has strictly larger phase would have its `(i + 1)`-st step
  -- inside the `i`-th step of the other filtration, which is its own `i`-th step.
  have key (F G : Z.HNFiltration E) (hF : i < F.n) (hi : F.chain i = G.chain i)
      (hlt : Z.phase (G.factor i) < Z.phase (F.factor i)) : False := by
    have hle := F.chain_le_chain_of_phase_lt G (k := i + 1) (l := i)
      fun a ha _ b hb hbG => (G.phase_factor_le hb hbG).trans_lt
        (hlt.trans_le (F.phase_factor_le (by omega) hF))
    exact (F.chain_lt_chain_succ hF).not_ge (hle.trans hi.ge)
  rcases lt_trichotomy (Z.phase (F.factor i)) (Z.phase (G.factor i)) with hlt | heq | hlt
  · exact (key G F hG hi.symm hlt).elim
  · exact heq
  · exact (key F G hF hi hlt).elim

/-- Two Harder–Narasimhan filtrations of `E` agree at every step up to both numbers of
factors. -/
private lemma chain_eq_of_le (F G : Z.HNFiltration E) :
    ∀ i, i ≤ F.n → i ≤ G.n → F.chain i = G.chain i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hF hG
    have hi := ih (by omega) (by omega)
    have hφ := F.phase_factor_eq_of_chain_eq G (by omega) (by omega) hi
    -- Every earlier factor of one filtration has phase larger than every later factor of the
    -- other, so each `(i + 1)`-st step lies in the other.
    have le (F G : Z.HNFiltration E) (hF : i < F.n)
        (hφ : Z.phase (F.factor i) = Z.phase (G.factor i)) : F.chain (i + 1) ≤ G.chain (i + 1) :=
      F.chain_le_chain_of_phase_lt G fun a ha _ b hb hbG =>
        (G.phase_factor_lt (i := i) (by omega) hbG).trans_le
          (hφ ▸ F.phase_factor_le (i := a) (by omega) hF)
    exact le_antisymm (le F G (by omega) hφ) (le G F (by omega) hφ.symm)

/-- Two Harder–Narasimhan filtrations of the same object have the same number of factors. -/
private lemma n_le_n_of_hnFiltration (F G : Z.HNFiltration E) : G.n ≤ F.n := by
  by_contra! h
  have hF := F.chain_eq_of_le G F.n le_rfl h.le
  rw [F.chain_eq_top F.n le_rfl] at hF
  exact (G.chain_lt_chain_succ h).not_ge (hF ▸ le_top)

/-- Harder–Narasimhan filtrations are unique (Bridgeland, the remark after Definition 2.3). -/
instance instSubsingleton : Subsingleton (Z.HNFiltration E) := by
  refine ⟨fun F G => ?_⟩
  have hn : F.n = G.n := le_antisymm (G.n_le_n_of_hnFiltration F) (F.n_le_n_of_hnFiltration G)
  refine HNFiltration.ext hn (funext fun i => ?_)
  rcases le_or_gt i F.n with hi | hi
  · exact F.chain_eq_of_le G i hi (hn ▸ hi)
  · rw [F.chain_eq_top i hi.le, G.chain_eq_top i (hn ▸ hi.le)]

/-- The Harder–Narasimhan filtration of a zero object, with no factors. -/
noncomputable def ofIsZero (hE : IsZero E) : Z.HNFiltration E where
  n := 0
  chain _ := ⊤
  chain_zero := by
    have := Subobject.subsingleton_of_isZero hE
    exact Subsingleton.elim _ _
  monotone_chain := monotone_const
  chain_eq_top _ _ := rfl
  isSemistable_factor _ hi := absurd hi (Nat.not_lt_zero _)
  phase_factor_lt _ _ _ hj := absurd hj (Nat.not_lt_zero _)

/-- The filtration of a zero object has no factors. -/
@[simp]
lemma ofIsZero_n (hE : IsZero E) : (ofIsZero (Z := Z) hE).n = 0 := (rfl)

/-- The filtration of a zero object is `⊤` after step `0` (step `0` is `⊥` by `chain_zero`). -/
@[simp]
lemma ofIsZero_chain_succ (hE : IsZero E) (i : ℕ) :
    (ofIsZero (Z := Z) hE).chain (i + 1) = ⊤ := (rfl)

/-- A quotient `T / B` of subobjects of `E` with `B = ⊥` and `T = ⊤` is semistable exactly when
`E` is. -/
private lemma isSemistable_cokernel_ofLE_iff {B T : Subobject E} (hB : B = ⊥) (hT : T = ⊤)
    (h : B ≤ T) : Z.IsSemistable (cokernel (Subobject.ofLE B T h)) ↔ Z.IsSemistable E :=
  Z.isSemistable_iff_of_iso (Subobject.cokernelOfLEIsoOfEq
    (hB.trans SubquotientPresentation.refl_B.symm) (hT.trans SubquotientPresentation.refl_Z.symm) _
    (SubquotientPresentation.refl E).le ≪≫ (SubquotientPresentation.refl E).iso)

/-- The Harder–Narasimhan filtration `0 ≤ E` of a semistable object `E`, with one factor. -/
noncomputable def single (hE : Z.IsSemistable E) : Z.HNFiltration E where
  n := 1
  chain i := if i = 0 then ⊥ else ⊤
  chain_zero := by simp
  monotone_chain i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  chain_eq_top i hi := by simp [show i ≠ 0 by omega]
  isSemistable_factor i hi := by
    obtain rfl : i = 0 := by omega
    exact (isSemistable_cokernel_ofLE_iff (by simp) (by simp) _).2 hE
  phase_factor_lt _ _ _ hj := by omega

/-- The filtration of a semistable object has one factor. -/
@[simp]
lemma single_n (hE : Z.IsSemistable E) : (single hE).n = 1 := (rfl)

/-- The filtration of a semistable object reaches `⊤` after one step. -/
@[simp]
lemma single_chain_succ (hE : Z.IsSemistable E) (i : ℕ) : (single hE).chain (i + 1) = ⊤ := (rfl)

/-- A Harder–Narasimhan filtration has no factors exactly when the object is zero. -/
theorem n_eq_zero_iff (F : Z.HNFiltration E) : F.n = 0 ↔ IsZero E := by
  refine ⟨fun h => by_contra fun hE => ?_, fun hE => by
    rw [Subsingleton.elim F (ofIsZero hE), ofIsZero_n]⟩
  have := Subobject.nontrivial_of_not_isZero hE
  exact bot_ne_top (F.chain_zero.symm.trans (F.chain_eq_top 0 h.le))

/-- A Harder–Narasimhan filtration has exactly one factor exactly when the object is
semistable. -/
theorem n_eq_one_iff (F : Z.HNFiltration E) : F.n = 1 ↔ Z.IsSemistable E := by
  refine ⟨fun h => ?_, fun hE => by rw [Subsingleton.elim F (single hE), single_n]⟩
  exact (isSemistable_cokernel_ofLE_iff F.chain_zero (F.chain_eq_top 1 h.le) _).1
    (F.isSemistable_factor 0 (by omega))

end HNFiltration

end StabilityFunction

end CategoryTheory
