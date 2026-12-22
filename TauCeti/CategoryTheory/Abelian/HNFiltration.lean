/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
import TauCeti.CategoryTheory.Abelian.SubquotientPresentation

/-!
# Harder–Narasimhan filtrations in abelian categories

Let `P` be a class of objects of an abelian category `C`, the *semistable* objects, and `φ : C → T`
a function to a type `T` with `[LT T]`, the *phase*. A *Harder–Narasimhan filtration* of an object
`E` with respect to `P` and `φ` is a chain of subobjects `⊥ = E₀ ≤ E₁ ≤ ⋯ ≤ Eₙ = ⊤` of `E` whose
factors `Eᵢ₊₁ / Eᵢ` lie in `P` with strictly decreasing phases. For a stability function these are
the semistable objects and their phases in `ℝ` (Bridgeland, *Stability conditions on triangulated
categories*, Definition 2.3; `CategoryTheory.StabilityFunction.HNFiltration`). The steps are indexed
by all natural numbers, with `Eᵢ = ⊤` for `i ≥ n`, so that a filtration is determined by its number
of factors and its chain of subobjects. A zero object has the filtration with no factors, and when
`P` is closed under isomorphisms, an object of `P` has the filtration with one factor.

For `[LinearOrder T]`, Harder–Narasimhan filtrations are unique when objects of `P` are nonzero
(`CategoryTheory.ObjectProperty.NotIsZero`) and `P` and `φ` have *hom-vanishing*
(`CategoryTheory.ObjectProperty.HomVanishing`): there is no nonzero morphism from an object of `P`
to an object of `P` of smaller phase (the remark after Bridgeland's Definition 2.3). Under
hom-vanishing, a morphism `E ⟶ E'` maps the steps of a filtration of `E` whose factors have larger
phases than the later factors of a filtration of `E'` into the corresponding step of `E'`. Applied
to the identity of `E` and two filtrations, this identifies their steps one at a time. When the
filtrations of `E` are unique and `P` is closed under isomorphisms, `E` lies in `P` exactly when its
Harder–Narasimhan filtrations have one factor.

Under the uniqueness hypotheses, with `P` closed under isomorphisms, the first factor of a
nonempty filtration embeds into `E` and the last is a quotient of `E`. Their phases are the
greatest phase of an object of `P` mapping nontrivially to `E` and the least phase of one
receiving a nonzero map from `E`, respectively.

## Main definitions

* `CategoryTheory.Abelian.HNFiltration P φ E`: Harder–Narasimhan filtrations of `E` with respect
  to `P` and `φ`.
* `CategoryTheory.Abelian.HNFiltration.factor`: the factor `Eᵢ₊₁ / Eᵢ`.
* `CategoryTheory.Abelian.HasHNProperty P φ`: every object has a Harder–Narasimhan filtration.
* `CategoryTheory.ObjectProperty.HomVanishing`: with `CategoryTheory.ObjectProperty.NotIsZero`
  (`TauCeti.CategoryTheory.ObjectProperty.ContainsZero`), the hypotheses under which
  Harder–Narasimhan filtrations are unique.
* `CategoryTheory.Abelian.HNFiltration.ofIsZero`, `CategoryTheory.Abelian.HNFiltration.single`:
  the filtration of a zero object, with no factors, and, when `P` is closed under isomorphisms, of
  an object of `P`, with one factor.

## Main results

* `CategoryTheory.Abelian.HNFiltration.factors_chain_comp_of_phase_lt`: under hom-vanishing, a
  morphism maps a step of a filtration into a step of another when the earlier factors of the
  first have larger phases than the later factors of the second.
* `CategoryTheory.Abelian.HNFiltration.hom_eq_zero_of_phase_lt`: under hom-vanishing, there is no
  nonzero morphism from an object whose factors all have larger phases than those of the target.
* `CategoryTheory.Abelian.HNFiltration.phase_factor_eq_of_isSemistable`: if `E` lies in `P`,
  every factor has phase `φ E`.
* `CategoryTheory.Abelian.HNFiltration.isGreatest_phase_factor_zero` and
  `CategoryTheory.Abelian.HNFiltration.isLeast_phase_factor_last`: the first and last factors
  attain the extreme phases of nonzero maps from and to objects of `P`.
* `CategoryTheory.Abelian.HNFiltration.instSubsingleton`: for `[LinearOrder T]`, when objects of
  `P` are nonzero and `P` and `φ` have hom-vanishing, Harder–Narasimhan filtrations are unique.
* `CategoryTheory.Abelian.HNFiltration.n_eq_zero_iff`: when objects of `P` are nonzero, a
  filtration has no factors exactly when the object is zero.
* `CategoryTheory.Abelian.HNFiltration.n_eq_one_iff`: when `P` is closed under isomorphisms and the
  filtrations of `E` are unique, a filtration of `E` has one factor exactly when `E` lies in `P`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 2.3 and the remark after it.
-/

public section

open TauCeti (SubquotientPresentation)

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {T : Type*}

namespace Abelian

/-- A Harder–Narasimhan filtration of `E` with respect to a class `P` of semistable objects and a
phase function `φ`: a chain of subobjects `⊥ = E₀ ≤ E₁ ≤ ⋯` of `E` with `Eᵢ = ⊤` for `i ≥ n`,
whose factors `Eᵢ₊₁ / Eᵢ` for `i < n` lie in `P` with strictly decreasing phases (Bridgeland,
Definition 2.3, for a stability function). -/
@[ext]
structure HNFiltration [LT T] (P : ObjectProperty C) (φ : C → T) (E : C) where
  /-- The number of factors. -/
  n : ℕ
  /-- The steps `E₀ ≤ E₁ ≤ ⋯` of the filtration. -/
  chain : ℕ → Subobject E
  chain_zero : chain 0 = ⊥
  monotone_chain : Monotone chain
  chain_eq_top (i : ℕ) : n ≤ i → chain i = ⊤
  /-- The factor `Eᵢ₊₁ / Eᵢ` is semistable, that is, lies in `P`, for `i < n`. -/
  isSemistable_factor (i : ℕ) : i < n →
    P (cokernel (Subobject.ofLE (chain i) (chain (i + 1)) (monotone_chain i.le_succ)))
  /-- The phases of the factors are strictly decreasing. -/
  phase_factor_lt ⦃i j : ℕ⦄ : i < j → j < n →
    φ (cokernel (Subobject.ofLE (chain j) (chain (j + 1)) (monotone_chain j.le_succ))) <
      φ (cokernel (Subobject.ofLE (chain i) (chain (i + 1)) (monotone_chain i.le_succ)))

attribute [simp] HNFiltration.chain_zero

/-- `P` and `φ` have the *Harder–Narasimhan property* when every object has a Harder–Narasimhan
filtration (Bridgeland, after Definition 2.3, for a stability function). -/
structure HasHNProperty [LT T] (P : ObjectProperty C) (φ : C → T) : Prop where
  /-- Every object has a Harder–Narasimhan filtration. -/
  nonempty_hnFiltration (E : C) : Nonempty (HNFiltration P φ E)

end Abelian

namespace ObjectProperty

/-- *Hom-vanishing* for a class `P` of semistable objects and a phase function `φ`: every morphism
from an object of `P` to an object of `P` of smaller phase is zero. When objects of `P` are also
nonzero and `T` is linearly ordered, Harder–Narasimhan filtrations are unique (the remark after
Bridgeland's Definition 2.3). -/
class HomVanishing [HasZeroMorphisms C] [LT T] (P : ObjectProperty C) (φ : C → T) : Prop where
  /-- A morphism from an object of `P` to an object of `P` of smaller phase is zero. -/
  hom_eq_zero ⦃X Y : C⦄ (f : X ⟶ Y) : P X → P Y → φ Y < φ X → f = 0

end ObjectProperty

namespace Abelian.HNFiltration

open ObjectProperty

variable {P : ObjectProperty C} {φ : C → T} {E E' : C}

section LT

variable [LT T]

/-- The `i`-th factor `Eᵢ₊₁ / Eᵢ` of a Harder–Narasimhan filtration. -/
noncomputable abbrev factor (F : HNFiltration P φ E) (i : ℕ) : C :=
  cokernel (Subobject.ofLE (F.chain i) (F.chain (i + 1)) (F.monotone_chain i.le_succ))

/-- The first factor embeds into the filtered object, since the initial step is zero. -/
theorem exists_mono_factor_zero (F : HNFiltration P φ E) :
    ∃ f : F.factor 0 ⟶ E, Mono f := by
  have h : Subobject.ofLE (F.chain 0) (F.chain 1) (F.monotone_chain (Nat.zero_le 1)) = 0 := by
    rw [← cancel_mono (F.chain 1).arrow, Subobject.ofLE_arrow, zero_comp]
    exact Subobject.mk_eq_bot_iff_zero.mp (by rw [Subobject.mk_arrow, F.chain_zero])
  let e := cokernelIsoOfEq h ≪≫ cokernelZeroIsoTarget
  exact ⟨e.hom ≫ (F.chain 1).arrow, inferInstance⟩

/-- The last factor is a quotient of the filtered object. -/
theorem exists_epi_factor_last (F : HNFiltration P φ E) :
    ∃ f : E ⟶ F.factor (F.n - 1), Epi f := by
  have : IsIso (F.chain (F.n - 1 + 1)).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (F.chain_eq_top _ (by omega))
  exact ⟨inv (F.chain (F.n - 1 + 1)).arrow ≫ cokernel.π
    (Subobject.ofLE _ _ (F.monotone_chain (F.n - 1).le_succ)), inferInstance⟩

/-- When objects of `P` are nonzero, the first `n` inclusions of a Harder–Narasimhan filtration
are strict. -/
lemma chain_lt_chain_succ [P.NotIsZero] (F : HNFiltration P φ E) {i : ℕ} (hi : i < F.n) :
    F.chain i < F.chain (i + 1) :=
  lt_of_le_of_ne (F.monotone_chain i.le_succ) fun h =>
    NotIsZero.not_isZero (F.isSemistable_factor i hi)
      ((SubquotientPresentation.quotient _ _ (F.monotone_chain i.le_succ)).isZero_iff_B_eq_Z.2
        (by rwa [SubquotientPresentation.quotient_B, SubquotientPresentation.quotient_Z]))

/-- When objects of `P` are nonzero, a Harder–Narasimhan filtration has no factors exactly when
the object is zero. -/
theorem n_eq_zero_iff [P.NotIsZero] (F : HNFiltration P φ E) : F.n = 0 ↔ IsZero E := by
  refine ⟨fun h => by_contra fun hE => ?_, fun hE => Nat.eq_zero_of_not_pos fun hn => ?_⟩
  · have := Subobject.nontrivial_of_not_isZero hE
    exact bot_ne_top (F.chain_zero.symm.trans (F.chain_eq_top 0 h.le))
  · have := Subobject.subsingleton_of_isZero hE
    exact (F.chain_lt_chain_succ hn).ne (Subsingleton.elim _ _)

/-- Let `F` and `G` be Harder–Narasimhan filtrations of `E` and `E'`, and `f : E ⟶ E'`. Under
hom-vanishing, if each of the first `k` factors of `F` has larger phase than each factor of `G`
from the `l`-th on, then `f` maps the `k`-th step of `F` into the `l`-th step of `G`. -/
theorem factors_chain_comp_of_phase_lt [P.HomVanishing φ] (F : HNFiltration P φ E)
    (G : HNFiltration P φ E') (f : E ⟶ E') {k l : ℕ}
    (h : ∀ i < k, i < F.n → ∀ j, l ≤ j → j < G.n → φ (G.factor j) < φ (F.factor i)) :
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
      let Q := SubquotientPresentation.quotient _ _ (F.monotone_chain k.le_succ)
      let Q' := SubquotientPresentation.quotient _ _ (G.monotone_chain j.le_succ)
      have hZ : (Subobject.exists f).obj Q.Z ≤ Q'.Z := by
        simp only [Q, Q', SubquotientPresentation.quotient_Z]
        exact Subobject.exists_le_of_factors (ihd (j + 1) (by omega) (by omega))
      have hB : (Subobject.exists f).obj Q.B ≤ Q'.B := by
        simp only [Q, Q', SubquotientPresentation.quotient_B]
        exact Subobject.exists_le_of_factors (Subobject.factors_of_le _ (G.monotone_chain hlj) hk)
      have hπ : Q.liftZ Q' f hZ ≫ Q'.π = 0 := by
        rw [← Q.π_mapInduced Q' f hZ hB,
          HomVanishing.hom_eq_zero (Q.mapInduced Q' f hZ hB) (F.isSemistable_factor k hkn)
            (G.isSemistable_factor j hjn) (h k (by omega) hkn j hlj hjn), comp_zero]
      have hQ := (Q'.factors_B_iff _).2 hπ
      simp only [Q, Q', SubquotientPresentation.liftZ_arrow] at hQ
      rwa [SubquotientPresentation.quotient_B, SubquotientPresentation.quotient_Z] at hQ

/-- Under hom-vanishing, there is no nonzero morphism `E ⟶ E'` when every factor of a
Harder–Narasimhan filtration of `E` has larger phase than every factor of one of `E'`. -/
theorem hom_eq_zero_of_phase_lt [P.HomVanishing φ] (F : HNFiltration P φ E)
    (G : HNFiltration P φ E') (f : E ⟶ E')
    (h : ∀ i < F.n, ∀ j < G.n, φ (G.factor j) < φ (F.factor i)) : f = 0 := by
  have hf := F.factors_chain_comp_of_phase_lt G f (k := F.n) (l := 0)
    fun i hi _ j _ hj => h i hi j hj
  rw [F.chain_eq_top F.n le_rfl, G.chain_zero, Subobject.bot_factors_iff_zero] at hf
  rwa [← cancel_epi (⊤ : Subobject E).arrow, comp_zero]

/-- Under hom-vanishing, if each of the first `k` factors of a Harder–Narasimhan filtration `F` of
`E` has larger phase than each factor of another one `G` from the `l`-th on, then the `k`-th step
of `F` lies in the `l`-th step of `G`. -/
theorem chain_le_chain_of_phase_lt [P.HomVanishing φ] (F G : HNFiltration P φ E) {k l : ℕ}
    (h : ∀ i < k, i < F.n → ∀ j, l ≤ j → j < G.n → φ (G.factor j) < φ (F.factor i)) :
    F.chain k ≤ G.chain l :=
  Subobject.le_of_factors (by simpa using F.factors_chain_comp_of_phase_lt G (𝟙 E) h)

/-- The Harder–Narasimhan filtration of a zero object, with no factors. -/
noncomputable def ofIsZero (hE : IsZero E) : HNFiltration P φ E where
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
lemma ofIsZero_n (hE : IsZero E) : (ofIsZero (P := P) (φ := φ) hE).n = 0 := (rfl)

/-- The filtration of a zero object is `⊤` after step `0` (step `0` is `⊥` by `chain_zero`). -/
@[simp]
lemma ofIsZero_chain_succ (hE : IsZero E) (i : ℕ) :
    (ofIsZero (P := P) (φ := φ) hE).chain (i + 1) = ⊤ := (rfl)

/-- The Harder–Narasimhan filtration `0 ≤ E` of an object `E` of `P`, with one factor. -/
noncomputable def single [P.IsClosedUnderIsomorphisms] (hE : P E) : HNFiltration P φ E where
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
    exact (P.prop_iff_of_iso ((SubquotientPresentation.quotient _ _ _).isoOfEq
      (SubquotientPresentation.refl E) (by simp) (by simp))).2 hE
  phase_factor_lt _ _ _ hj := by omega

/-- The filtration of an object of `P` has one factor. -/
@[simp]
lemma single_n [P.IsClosedUnderIsomorphisms] (hE : P E) : (single (φ := φ) hE).n = 1 := (rfl)

/-- The filtration of an object of `P` reaches `⊤` after one step. -/
@[simp]
lemma single_chain_succ [P.IsClosedUnderIsomorphisms] (hE : P E) (i : ℕ) :
    (single (φ := φ) hE).chain (i + 1) = ⊤ := (rfl)

/-- When `P` is closed under isomorphisms and the Harder–Narasimhan filtrations of `E` are unique, a
Harder–Narasimhan filtration of `E` has exactly one factor exactly when `E` lies in `P`. -/
theorem n_eq_one_iff [P.IsClosedUnderIsomorphisms] [Subsingleton (HNFiltration P φ E)]
    (F : HNFiltration P φ E) : F.n = 1 ↔ P E := by
  refine ⟨fun h => ?_, fun hE => by rw [Subsingleton.elim F (single hE), single_n]⟩
  exact (P.prop_iff_of_iso ((SubquotientPresentation.quotient _ _ _).isoOfEq
    (SubquotientPresentation.refl E) (by simp)
    (by simpa using F.chain_eq_top 1 h.le))).1 (F.isSemistable_factor 0 (by omega))

end LT

section Preorder

variable [Preorder T]

/-- The phases of the factors of a Harder–Narasimhan filtration are decreasing. -/
lemma phase_factor_le (F : HNFiltration P φ E) {i j : ℕ} (hij : i ≤ j) (hj : j < F.n) :
    φ (F.factor j) ≤ φ (F.factor i) := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (F.phase_factor_lt hij hj).le
  · exact le_rfl

end Preorder

section LinearOrder

/-- A nonzero map forces the last phase of the source to be at most the first phase of the
target. -/
theorem phase_factor_last_le_phase_factor_zero_of_ne_zero [LinearOrder T] [P.HomVanishing φ]
    (F : HNFiltration P φ E) (G : HNFiltration P φ E') {f : E ⟶ E'} (hf : f ≠ 0) :
    φ (F.factor (F.n - 1)) ≤ φ (G.factor 0) := by
  by_contra! h
  exact hf (F.hom_eq_zero_of_phase_lt G f fun i hi j hj ↦
    (G.phase_factor_le (Nat.zero_le j) hj).trans_lt
      (h.trans_le (F.phase_factor_le (by omega) (by omega))))

variable [LinearOrder T] [P.NotIsZero] [P.HomVanishing φ]

/-- Every factor of a filtration of an object of `P` has the phase of that object. -/
theorem phase_factor_eq_of_isSemistable (F : HNFiltration P φ E) (hE : P E)
    {i : ℕ} (hi : i < F.n) : φ (F.factor i) = φ E := by
  obtain ⟨m, hm⟩ := F.exists_mono_factor_zero
  obtain ⟨p, hp⟩ := F.exists_epi_factor_last
  have h₀ := F.isSemistable_factor 0 (by omega)
  have hlast := F.isSemistable_factor (F.n - 1) (by omega)
  refine le_antisymm ((F.phase_factor_le (Nat.zero_le i) hi).trans ?_)
    (le_trans ?_ (F.phase_factor_le (j := F.n - 1) (by omega) (by omega)))
  · exact le_of_not_gt fun h ↦ NotIsZero.not_isZero h₀
      (IsZero.of_mono_eq_zero m (HomVanishing.hom_eq_zero m h₀ hE h))
  · exact le_of_not_gt fun h ↦ NotIsZero.not_isZero hlast
      (IsZero.of_epi_eq_zero p (HomVanishing.hom_eq_zero p hE hlast h))

/-- The first factor has the greatest phase among objects of `P` mapping nontrivially to `E`. -/
theorem isGreatest_phase_factor_zero [P.IsClosedUnderIsomorphisms] (F : HNFiltration P φ E)
    (hn : 0 < F.n) :
    IsGreatest {t | ∃ (A : C) (f : A ⟶ E), P A ∧ f ≠ 0 ∧ φ A = t} (φ (F.factor 0)) := by
  obtain ⟨m, hm⟩ := F.exists_mono_factor_zero
  have h₀ := F.isSemistable_factor 0 hn
  refine ⟨⟨_, m, h₀, fun h ↦ NotIsZero.not_isZero h₀ (IsZero.of_mono_eq_zero m h), rfl⟩, ?_⟩
  rintro _ ⟨A, f, hA, hf, rfl⟩
  let G : HNFiltration P φ A := single hA
  exact (G.phase_factor_eq_of_isSemistable hA (i := G.n - 1) (by simp [G])).symm.le.trans
    (G.phase_factor_last_le_phase_factor_zero_of_ne_zero F hf)

/-- The last factor has the least phase among objects of `P` receiving a nonzero map from `E`. -/
theorem isLeast_phase_factor_last [P.IsClosedUnderIsomorphisms] (F : HNFiltration P φ E)
    (hn : 0 < F.n) :
    IsLeast {t | ∃ (B : C) (f : E ⟶ B), P B ∧ f ≠ 0 ∧ φ B = t} (φ (F.factor (F.n - 1))) := by
  obtain ⟨p, hp⟩ := F.exists_epi_factor_last
  have hlast := F.isSemistable_factor (F.n - 1) (by omega)
  refine ⟨⟨_, p, hlast, fun h ↦ NotIsZero.not_isZero hlast (IsZero.of_epi_eq_zero p h), rfl⟩, ?_⟩
  rintro _ ⟨B, f, hB, hf, rfl⟩
  let G : HNFiltration P φ B := single hB
  exact (F.phase_factor_last_le_phase_factor_zero_of_ne_zero G hf).trans
    (G.phase_factor_eq_of_isSemistable hB (i := 0) (by simp [G])).le

/-- Two Harder–Narasimhan filtrations of `E` agree at every step up to both numbers of
factors. -/
private lemma chain_eq_of_le (F G : HNFiltration P φ E) :
    ∀ i, i ≤ F.n → i ≤ G.n → F.chain i = G.chain i := by
  -- A filtration whose `i`-th factor has strictly larger phase than that of another filtration
  -- with the same `i`-th step would have its `(i + 1)`-st step inside that `i`-th step.
  have key (F G : HNFiltration P φ E) {i : ℕ} (hF : i < F.n) (hi : F.chain i = G.chain i)
      (hlt : φ (G.factor i) < φ (F.factor i)) : False := by
    have hle := F.chain_le_chain_of_phase_lt G (k := i + 1) (l := i)
      fun a ha _ b hb hbG => (G.phase_factor_le hb hbG).trans_lt
        (hlt.trans_le (F.phase_factor_le (by omega) hF))
    exact (F.chain_lt_chain_succ hF).not_ge (hle.trans hi.ge)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hF hG
    have hi := ih (by omega) (by omega)
    -- The `i`-th factors have the same phase: by `key`, neither is larger.
    have hφ : φ (F.factor i) = φ (G.factor i) := by
      rcases lt_trichotomy (φ (F.factor i)) (φ (G.factor i)) with hlt | heq | hlt
      · exact (key G F (by omega) hi.symm hlt).elim
      · exact heq
      · exact (key F G (by omega) hi hlt).elim
    -- Every earlier factor of one filtration has phase larger than every later factor of the
    -- other, so each `(i + 1)`-st step lies in the other.
    have le (F G : HNFiltration P φ E) (hF : i < F.n)
        (hφ : φ (F.factor i) = φ (G.factor i)) : F.chain (i + 1) ≤ G.chain (i + 1) :=
      F.chain_le_chain_of_phase_lt G fun a ha _ b hb hbG =>
        (G.phase_factor_lt (i := i) (by omega) hbG).trans_le
          (hφ.symm.trans_le (F.phase_factor_le (i := a) (by omega) hF))
    exact le_antisymm (le F G (by omega) hφ) (le G F (by omega) hφ.symm)

/-- No Harder–Narasimhan filtration of `E` has more factors than another. -/
private lemma n_le_n_of_hnFiltration (F G : HNFiltration P φ E) : G.n ≤ F.n := by
  by_contra! h
  have hF := F.chain_eq_of_le G F.n le_rfl h.le
  rw [F.chain_eq_top F.n le_rfl] at hF
  exact (G.chain_lt_chain_succ h).not_ge (le_top.trans_eq hF)

/-- For phases in a linear order, when objects of `P` are nonzero, hom-vanishing makes
Harder–Narasimhan filtrations unique (Bridgeland, the remark after Definition 2.3). -/
instance instSubsingleton : Subsingleton (HNFiltration P φ E) := by
  refine ⟨fun F G => ?_⟩
  have hn : F.n = G.n := le_antisymm (G.n_le_n_of_hnFiltration F) (F.n_le_n_of_hnFiltration G)
  refine HNFiltration.ext hn (funext fun i => ?_)
  rcases le_or_gt i F.n with hi | hi
  · exact F.chain_eq_of_le G i hi (hn ▸ hi)
  · rw [F.chain_eq_top i hi.le, G.chain_eq_top i (hn ▸ hi.le)]

end LinearOrder

end Abelian.HNFiltration

end CategoryTheory
