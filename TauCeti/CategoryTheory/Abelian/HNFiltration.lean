/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.Abelian.OrthogonalClosed
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Order.Fin.Basic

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

When `P` is closed under isomorphisms and isomorphic objects of `P` have the same phase,
Harder–Narasimhan filtrations can be assembled from an exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`. If
every factor of a filtration of `X₁` has larger phase than every factor of a filtration of `X₃`,
then the images in `X₂` of the steps of the first, followed by the preimages of the steps of the
second, are a Harder–Narasimhan filtration of `X₂`. When `X₁` and `X₃` lie in `P` and
`φ X₃ < φ X₁`, this gives the filtration `0 ≤ X₁ ≤ X₂` with two factors.

A filtration only depends on `P` and on the order of the phases of objects of `P`: replacing `P` by
an equivalent class, and `φ` by a function ordering its objects in the same way, gives the same
filtrations.

Isomorphic objects of `P` have the same phase under the hypotheses for uniqueness. This can also
hold when filtrations are not unique: for `P` the nonzero finite-dimensional vector spaces and `φ`
the dimension, a space of dimension `3` has a filtration with one factor, and filtrations with two
factors, of dimensions `2` and `1`.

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
* `CategoryTheory.Abelian.HNFiltration.ofShortExact`: for a short exact sequence, when `P` is
  closed under isomorphisms and isomorphic objects of `P` have the same phase, the filtration of the
  middle object made of a filtration of the first object followed by one of the last object whose
  factors all have smaller phases;
  `CategoryTheory.Abelian.HNFiltration.ofShortExactFactorIsoOfLT` and
  `CategoryTheory.Abelian.HNFiltration.ofShortExactFactorIsoAdd` identify its factors, and
  `CategoryTheory.Abelian.HNFiltration.image_phase_factor_ofShortExact` gives the set of their
  phases.
* `CategoryTheory.Abelian.HNFiltration.factorZeroIso`: the isomorphism from the factor of a
  filtration with at most one factor to the object.
* `CategoryTheory.Abelian.HNFiltration.congr`: the equivalence between the filtrations for
  equivalent classes of semistable objects and phase functions ordering them in the same way.

## Main results

* `CategoryTheory.ObjectProperty.HomVanishing.phase_eq_of_iso`: for `[LinearOrder T]`, when objects
  of `P` are nonzero and `P` and `φ` have hom-vanishing, isomorphic objects of `P` have the same
  phase.
* `CategoryTheory.Abelian.HNFiltration.factors_chain_of_phase_lt`: under hom-vanishing, a morphism
  from an object of `P` factors through a step when the later factors have smaller phases.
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

omit [Abelian C] in
/-- For phases in a linear order, when objects of `P` are nonzero, hom-vanishing makes the phase
invariant under isomorphisms between objects of `P`. -/
lemma HomVanishing.phase_eq_of_iso [HasZeroMorphisms C] [LinearOrder T] {P : ObjectProperty C}
    (φ : C → T) [P.NotIsZero] [P.HomVanishing φ] ⦃X Y : C⦄ (e : X ≅ Y) (hX : P X) (hY : P Y) :
    φ X = φ Y := by
  have le {X Y : C} (e : X ≅ Y) (hX : P X) (hY : P Y) : φ X ≤ φ Y :=
    le_of_not_gt fun h =>
      NotIsZero.not_isZero hX (.of_mono_eq_zero e.hom (hom_eq_zero e.hom hX hY h))
  exact (le e hX hY).antisymm (le e.symm hY hX)

end ObjectProperty

namespace Abelian.HNFiltration

open ObjectProperty

variable {P : ObjectProperty C} {φ : C → T} {E E' : C}

section LT

variable [LT T]

/-- The `i`-th factor `Eᵢ₊₁ / Eᵢ` of a Harder–Narasimhan filtration. -/
noncomputable abbrev factor (F : HNFiltration P φ E) (i : ℕ) : C :=
  cokernel (Subobject.ofLE (F.chain i) (F.chain (i + 1)) (F.monotone_chain i.le_succ))

section Extensions

variable (F : HNFiltration P φ E) (Q : ObjectProperty C) [Q.ContainsZero]
  [Q.IsClosedUnderExtensions]

/-- An extension-closed property containing zero holds for a step of a Harder–Narasimhan
filtration if it holds for the factors before that step. -/
lemma prop_chain_of_forall_factor {k : ℕ}
    (h : ∀ i < k, Q (F.factor i)) : Q (F.chain k : C) := by
  induction k with
  | zero =>
    have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
    rw [F.chain_zero]
    exact Q.prop_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero)
  | succ k ih =>
    exact Q.prop_X₂_of_shortExact (TauCeti.cokernelSequence_shortExact
      (Subobject.ofLE _ _ (F.monotone_chain k.le_succ)))
      (ih fun i hi ↦ h i (by omega)) (h k k.lt_succ_self)

/-- An extension-closed property containing zero holds for the quotient by a step if it
holds for the remaining factors, starting with the factor at that step. -/
lemma prop_cokernel_arrow_of_forall_factor {k : ℕ}
    (h : ∀ i, k ≤ i → i < F.n → Q (F.factor i)) : Q (cokernel (F.chain k).arrow) := by
  by_cases hk : F.n ≤ k
  · have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
    have : IsIso (F.chain k).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).2 (F.chain_eq_top _ hk)
    exact Q.prop_of_isZero (isZero_cokernel_of_epi _)
  · have hQ := Q.prop_X₂_of_shortExact (TauCeti.cokernelCompSequence_shortExact
      (Subobject.ofLE _ _ (F.monotone_chain k.le_succ)) (F.chain (k + 1)).arrow)
      (h k le_rfl (not_le.mp hk))
      (prop_cokernel_arrow_of_forall_factor (k := k + 1) fun i hi ↦ h i (by omega))
    simpa only [TauCeti.cokernelCompSequence_X₂, Subobject.ofLE_arrow] using hQ
termination_by F.n - k

/-- An extension-closed property containing zero holds for an object if it holds for every
factor of its Harder–Narasimhan filtration. -/
lemma prop_of_forall_factor (h : ∀ i < F.n, Q (F.factor i)) : Q E := by
  have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
  have : IsIso (F.chain F.n).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (F.chain_eq_top _ le_rfl)
  exact Q.prop_of_iso (asIso (F.chain F.n).arrow) (F.prop_chain_of_forall_factor Q h)

end Extensions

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

/-- Under hom-vanishing, a morphism to `E` from an object of `P` factors through the `l`-th step of a
Harder–Narasimhan filtration of `E` if every factor from the `l`-th on has smaller phase than the
object. -/
theorem factors_chain_of_phase_lt [P.HomVanishing φ] (F : HNFiltration P φ E) {A : C} (hA : P A)
    (f : A ⟶ E) {l : ℕ} (h : ∀ j, l ≤ j → j < F.n → φ (F.factor j) < φ A) :
    (F.chain l).Factors f := by
  -- There is no nonzero morphism from `A` to the quotient by the `l`-th step.
  have hQ : (ObjectProperty.singleton A).rightOrthogonal (cokernel (F.chain l).arrow) := by
    refine F.prop_cokernel_arrow_of_forall_factor _ fun j hj hjn ↦ ?_
    rintro _ g ⟨⟩
    exact HomVanishing.hom_eq_zero g hA (F.isSemistable_factor j hjn) (h j hj hjn)
  have hf : f ≫ cokernel.π (F.chain l).arrow = 0 := hQ _ ((ObjectProperty.singleton_iff _ _).2 rfl)
  exact (Subobject.factors_iff _ _).2
    ⟨Abelian.monoLift (F.chain l).arrow f hf, Abelian.monoLift_comp (F.chain l).arrow f hf⟩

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

/-- The isomorphism from the first factor of a Harder–Narasimhan filtration of `E` with at most one
factor to `E`. -/
noncomputable def factorZeroIso (F : HNFiltration P φ E) (h : F.n ≤ 1) : F.factor 0 ≅ E :=
  (SubquotientPresentation.quotient _ _ _).isoOfEq (SubquotientPresentation.refl E) (by simp)
    (by simpa using F.chain_eq_top 1 h)

/-- `factorZeroIso` is the isomorphism between two objects presented inside `E` by `⊥ ≤ ⊤`. -/
lemma factorZeroIso_def (F : HNFiltration P φ E) (h : F.n ≤ 1) :
    F.factorZeroIso h = (SubquotientPresentation.quotient (F.chain 0) (F.chain 1)
      (F.monotone_chain zero_le_one)).isoOfEq (SubquotientPresentation.refl E) (by simp)
        (by simpa using F.chain_eq_top 1 h) := (rfl)

/-- `factorZeroIso` is induced by the inclusion of the first step, which is `⊤`. -/
@[reassoc (attr := simp)]
lemma π_factorZeroIso_hom (F : HNFiltration P φ E) (h : F.n ≤ 1) :
    cokernel.π (Subobject.ofLE _ (F.chain 1) (F.monotone_chain zero_le_one)) ≫
      (F.factorZeroIso h).hom = (F.chain 1).arrow := by
  simp [factorZeroIso_def]

/-- When isomorphic objects of `P` have the same phase, the factor of the filtration of an object
`E` of `P` has the phase of `E`. -/
lemma phase_factor_single [P.IsClosedUnderIsomorphisms] (hE : P E)
    (hφ : ∀ ⦃X Y : C⦄, (X ≅ Y) → P X → P Y → φ X = φ Y) {i : ℕ}
    (hi : i < (single (φ := φ) hE).n) : φ ((single (φ := φ) hE).factor i) = φ E := by
  obtain rfl : i = 0 := by simpa using hi
  exact hφ (factorZeroIso _ (single_n hE).le) (isSemistable_factor _ _ hi) hE

/-- When `P` is closed under isomorphisms and the Harder–Narasimhan filtrations of `E` are unique, a
Harder–Narasimhan filtration of `E` has exactly one factor exactly when `E` lies in `P`. -/
theorem n_eq_one_iff [P.IsClosedUnderIsomorphisms] [Subsingleton (HNFiltration P φ E)]
    (F : HNFiltration P φ E) : F.n = 1 ↔ P E := by
  refine ⟨fun h => ?_, fun hE => by rw [Subsingleton.elim F (single hE), single_n]⟩
  exact P.prop_of_iso (F.factorZeroIso h.le) (F.isSemistable_factor 0 (by omega))

/-! ### Changing the phase function -/

section Congr

variable {T' : Type*} [LT T'] {Q : ObjectProperty C} {ψ : C → T'}

/-- Harder–Narasimhan filtrations only depend on the class of semistable objects and on the order
of their phases: if `P` and `Q` have the same objects, and `φ` and `ψ` order them in the same way,
then the filtrations of `E` for `P` and `φ` are those for `Q` and `ψ`, with the same steps. -/
def congr (hP : ∀ X, P X ↔ Q X) (hφ : ∀ ⦃X Y : C⦄, P X → P Y → (φ X < φ Y ↔ ψ X < ψ Y)) (E : C) :
    HNFiltration P φ E ≃ HNFiltration Q ψ E where
  toFun F := { F with
    isSemistable_factor := fun i hi ↦ (hP _).1 (F.isSemistable_factor i hi)
    phase_factor_lt := fun i j hij hj ↦ (hφ (F.isSemistable_factor j hj)
      (F.isSemistable_factor i (hij.trans hj))).1 (F.phase_factor_lt hij hj) }
  invFun F := { F with
    isSemistable_factor := fun i hi ↦ (hP _).2 (F.isSemistable_factor i hi)
    phase_factor_lt := fun i j hij hj ↦ (hφ ((hP _).2 (F.isSemistable_factor j hj))
      ((hP _).2 (F.isSemistable_factor i (hij.trans hj)))).2 (F.phase_factor_lt hij hj) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (hP : ∀ X, P X ↔ Q X) (hφ : ∀ ⦃X Y : C⦄, P X → P Y → (φ X < φ Y ↔ ψ X < ψ Y))

/-- `congr` preserves the number of factors. -/
@[simp]
lemma congr_n (F : HNFiltration P φ E) : (congr hP hφ E F).n = F.n := (rfl)

/-- `congr` preserves the steps of the filtration. -/
@[simp]
lemma congr_chain (F : HNFiltration P φ E) : (congr hP hφ E F).chain = F.chain := (rfl)

/-- `congr` preserves the factors of the filtration. -/
@[simp]
lemma congr_factor (F : HNFiltration P φ E) (i : ℕ) :
    (congr hP hφ E F).factor i = F.factor i := (rfl)

/-- The inverse of `congr` preserves the number of factors. -/
@[simp]
lemma congr_symm_n (F : HNFiltration Q ψ E) : ((congr hP hφ E).symm F).n = F.n := (rfl)

/-- The inverse of `congr` preserves the steps of the filtration. -/
@[simp]
lemma congr_symm_chain (F : HNFiltration Q ψ E) :
    ((congr hP hφ E).symm F).chain = F.chain := (rfl)

/-- The inverse of `congr` preserves the factors of the filtration. -/
@[simp]
lemma congr_symm_factor (F : HNFiltration Q ψ E) (i : ℕ) :
    ((congr hP hφ E).symm F).factor i = F.factor i := (rfl)

include hP hφ in
/-- The Harder–Narasimhan property only depends on the class of semistable objects and on the
order of their phases. -/
theorem _root_.CategoryTheory.Abelian.hasHNProperty_congr :
    HasHNProperty P φ ↔ HasHNProperty Q ψ :=
  ⟨fun h ↦ ⟨fun E ↦ (congr hP hφ E).nonempty_congr.1 (h.nonempty_hnFiltration E)⟩,
    fun h ↦ ⟨fun E ↦ (congr hP hφ E).nonempty_congr.2 (h.nonempty_hnFiltration E)⟩⟩

end Congr

end LT

section Preorder

variable [Preorder T]

/-- The phases of the factors of a Harder–Narasimhan filtration are decreasing. -/
lemma phase_factor_le (F : HNFiltration P φ E) {i j : ℕ} (hij : i ≤ j) (hj : j < F.n) :
    φ (F.factor j) ≤ φ (F.factor i) := by
  rcases hij.lt_or_eq with hij | rfl
  · exact (F.phase_factor_lt hij hj).le
  · exact le_rfl

/-- The factors of phase strictly above `b` form an initial segment, as in
`TauCeti.HNFiltration.exists_castSucc_lt_iff_lt_phase` for slicings. -/
theorem exists_lt_iff_lt_phase_factor (F : HNFiltration P φ E) (b : T) :
    ∃ k ≤ F.n, ∀ i < F.n, i < k ↔ b < φ (F.factor i) := by
  obtain ⟨k, hk⟩ := Fin.exists_forall_iff_val_lt
    (Q := fun i : Fin F.n ↦ b < φ (F.factor i))
    fun _ j hij h ↦ h.trans_le (F.phase_factor_le hij j.isLt)
  exact ⟨k, Nat.lt_succ_iff.mp k.isLt, fun i hi ↦ (hk ⟨i, hi⟩).symm⟩

end Preorder

section LinearOrder

/-- If two extension-closed classes containing zero cover the semistable objects above and
at or below `b`, respectively, cutting the filtration gives a step in the first class with
quotient in the second. -/
theorem exists_chain_of_phase [LinearOrder T] (F : HNFiltration P φ E) (b : T)
    (Q R : ObjectProperty C) [Q.ContainsZero] [Q.IsClosedUnderExtensions]
    [R.ContainsZero] [R.IsClosedUnderExtensions]
    (hQ : ∀ Y, P Y → b < φ Y → Q Y) (hR : ∀ Y, P Y → φ Y ≤ b → R Y) :
    ∃ k ≤ F.n, Q (F.chain k : C) ∧ R (cokernel (F.chain k).arrow) := by
  obtain ⟨k, hk, h⟩ := F.exists_lt_iff_lt_phase_factor b
  refine ⟨k, hk, F.prop_chain_of_forall_factor Q ?_,
    F.prop_cokernel_arrow_of_forall_factor R ?_⟩
  · intro i hi
    have hin := hi.trans_le hk
    exact hQ _ (F.isSemistable_factor i hin) ((h i hin).mp hi)
  · intro i hi hin
    exact hR _ (F.isSemistable_factor i hin) (le_of_not_gt fun hlt ↦ hi.not_gt ((h i hin).mpr hlt))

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

section ShortExact

variable [LT T] {S : ShortComplex C} (hS : S.ShortExact) (F : HNFiltration P φ S.X₁)
  (G : HNFiltration P φ S.X₃)

/-- The chain of `ofShortExact`: the images of the steps of `F`, then the preimages of the steps
of `G`. -/
private noncomputable def shortExactChain (i : ℕ) : Subobject S.X₂ :=
  haveI := hS.mono_f
  if i ≤ F.n then (Subobject.map S.f).obj (F.chain i)
  else (Subobject.pullback S.g).obj (G.chain (i - F.n))

private lemma shortExactChain_of_le {i : ℕ} (hi : i ≤ F.n) :
    shortExactChain hS F G i = haveI := hS.mono_f; (Subobject.map S.f).obj (F.chain i) :=
  ite_eq_left hi

/-- At index `F.n` both descriptions of the chain apply: the image of `S.X₁` is the kernel of
`S.g`. -/
private lemma shortExactChain_add (j : ℕ) :
    shortExactChain hS F G (F.n + j) = (Subobject.pullback S.g).obj (G.chain j) := by
  have := hS.mono_f
  obtain rfl | hj := j.eq_zero_or_pos
  · rw [shortExactChain_of_le hS F G (by simp), add_zero, F.chain_eq_top F.n le_rfl,
      Subobject.map_top, G.chain_zero, Subobject.pullback_bot, ← imageSubobject_mono]
    exact S.exact_iff_image_eq_kernel.1 hS.exact
  · rw [shortExactChain, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private lemma monotone_shortExactChain : Monotone (shortExactChain hS F G) := by
  refine monotone_nat_of_le_succ fun i => ?_
  obtain hi | hi := lt_or_ge i F.n
  · have := hS.mono_f
    rw [shortExactChain_of_le hS F G hi.le, shortExactChain_of_le hS F G hi]
    exact (Subobject.map _).monotone (F.monotone_chain i.le_succ)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [shortExactChain_add, add_assoc, shortExactChain_add]
    exact (Subobject.pullback _).monotone (G.monotone_chain j.le_succ)

/-- The isomorphism from a factor of the chain before index `F.n` to that of `F`. -/
private noncomputable def shortExactFactorIsoOfLT {i : ℕ} (hi : i < F.n) :
    cokernel (Subobject.ofLE _ _ (monotone_shortExactChain hS F G i.le_succ)) ≅ F.factor i :=
  haveI := hS.mono_f
  (SubquotientPresentation.quotient _ _ _).isoOfEq
    ((SubquotientPresentation.ofMono S.f).subquotient _ _ (F.monotone_chain i.le_succ))
    (by simp [shortExactChain_of_le hS F G hi.le]) (by simp [shortExactChain_of_le hS F G hi])

/-- The isomorphism from a factor of the chain from index `F.n` on to that of `G`. -/
private noncomputable def shortExactFactorIsoAdd {i j : ℕ} (hi : F.n + j = i) :
    cokernel (Subobject.ofLE _ _ (monotone_shortExactChain hS F G i.le_succ)) ≅ G.factor j :=
  haveI := hS.epi_g
  (SubquotientPresentation.quotient _ _ _).isoOfEq
    ((SubquotientPresentation.ofEpiTop S.g).subquotient _ _ (G.monotone_chain j.le_succ))
    (by simp [← hi, shortExactChain_add]) (by simp [← hi, add_assoc, shortExactChain_add])

variable [P.IsClosedUnderIsomorphisms] (hφ : ∀ ⦃X Y : C⦄, (X ≅ Y) → P X → P Y → φ X = φ Y)
  (h : ∀ i < F.n, ∀ j < G.n, φ (G.factor j) < φ (F.factor i))

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the Harder–Narasimhan filtration of `X₂`
made of the images of the steps of a filtration `F` of `X₁`, followed by the preimages of the steps
of a filtration `G` of `X₃`, when isomorphic objects of `P` have the same phase and every factor of
`F` has larger phase than every factor of `G`. For `X₁` and `X₃` in `P` with `φ X₃ < φ X₁`, taking
`F` and `G` to be `single` gives the filtration `0 ≤ X₁ ≤ X₂`. Under the hypotheses for uniqueness
of filtrations, `ObjectProperty.HomVanishing.phase_eq_of_iso φ` is a proof of `hφ`. -/
noncomputable def ofShortExact : HNFiltration P φ S.X₂ where
  n := F.n + G.n
  chain := shortExactChain hS F G
  chain_zero := by
    have := hS.mono_f
    rw [shortExactChain_of_le hS F G (Nat.zero_le _), F.chain_zero, Subobject.map_bot]
  monotone_chain := monotone_shortExactChain hS F G
  chain_eq_top i hi := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans hi)
    rw [shortExactChain_add, G.chain_eq_top j (by omega), Subobject.pullback_top]
  isSemistable_factor i hi := by
    obtain hi' | hi' := lt_or_ge i F.n
    · exact P.prop_of_iso (shortExactFactorIsoOfLT hS F G hi').symm (F.isSemistable_factor i hi')
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      exact P.prop_of_iso (shortExactFactorIsoAdd hS F G rfl).symm
        (G.isSemistable_factor j (by omega))
  phase_factor_lt i j hij hj := by
    -- The factors are isomorphic to those of `F` and `G`, so have the same phases.
    have phase_eq {X Y : C} (e : X ≅ Y) (hY : P Y) : φ X = φ Y :=
      hφ e (P.prop_of_iso e.symm hY) hY
    have hF {i : ℕ} (hi : i < F.n) :=
      phase_eq (shortExactFactorIsoOfLT hS F G hi) (F.isSemistable_factor i hi)
    have hG {j : ℕ} (hj : j < G.n) :=
      phase_eq (shortExactFactorIsoAdd hS F G rfl) (G.isSemistable_factor j hj)
    obtain hj' | hj' := lt_or_ge j F.n
    · rw [hF hj', hF (hij.trans hj')]
      exact F.phase_factor_lt hij hj'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [hG (by omega)]
    obtain hi | hi := lt_or_ge i F.n
    · rw [hF hi]
      exact h i hi j (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [hG (by omega)]
      exact G.phase_factor_lt (by omega) (by omega)

/-- The number of factors of `ofShortExact` is the sum of those of the two filtrations. -/
@[simp]
lemma ofShortExact_n : (ofShortExact hS F G hφ h).n = F.n + G.n := (rfl)

/-- The first steps of `ofShortExact` are the images of the steps of `F`. -/
lemma ofShortExact_chain_of_le {i : ℕ} (hi : i ≤ F.n) :
    (ofShortExact hS F G hφ h).chain i = haveI := hS.mono_f; (Subobject.map S.f).obj (F.chain i) :=
  shortExactChain_of_le hS F G hi

/-- The steps of `ofShortExact` from the `F.n`-th on are the preimages of the steps of `G`. -/
@[simp]
lemma ofShortExact_chain_add (j : ℕ) :
    (ofShortExact hS F G hφ h).chain (F.n + j) = (Subobject.pullback S.g).obj (G.chain j) :=
  shortExactChain_add hS F G j

/-- `ofShortExact_chain_add`, for a step given by its index `i ≥ F.n`. -/
lemma ofShortExact_chain_of_ge {i : ℕ} (hi : F.n ≤ i) :
    (ofShortExact hS F G hφ h).chain i = (Subobject.pullback S.g).obj (G.chain (i - F.n)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp

/-- The isomorphism from the `i`-th factor of `ofShortExact`, for `i < F.n`, to that of `F`. -/
noncomputable def ofShortExactFactorIsoOfLT {i : ℕ} (hi : i < F.n) :
    (ofShortExact hS F G hφ h).factor i ≅ F.factor i :=
  shortExactFactorIsoOfLT hS F G hi

/-- `ofShortExactFactorIsoOfLT` is the isomorphism between two objects presented by the same
subobjects of `S.X₂`: the `i`-th factor of `ofShortExact` and that of `F`. Here `ofMono S.f`
presents `S.X₁`, and its `subquotient` at the `i`-th and `(i + 1)`-st steps of `F` presents the
`i`-th factor of `F`. -/
lemma ofShortExactFactorIsoOfLT_def {i : ℕ} (hi : i < F.n) :
    haveI := hS.mono_f
    ofShortExactFactorIsoOfLT hS F G hφ h hi =
      (SubquotientPresentation.quotient ((ofShortExact hS F G hφ h).chain i)
          ((ofShortExact hS F G hφ h).chain (i + 1))
          ((ofShortExact hS F G hφ h).monotone_chain i.le_succ)).isoOfEq
        ((SubquotientPresentation.ofMono S.f).subquotient _ _ (F.monotone_chain i.le_succ))
        (by simp [ofShortExact_chain_of_le hS F G hφ h hi.le])
        (by simp [ofShortExact_chain_of_le hS F G hφ h hi]) :=
  (rfl)

/-- `(ofShortExactFactorIsoOfLT hS F G hφ h hi).hom` is induced by the inverse of the isomorphism
that `S.f` restricts to, from the `(i + 1)`-st step of `F` onto its image. -/
@[reassoc (attr := simp)]
lemma π_ofShortExactFactorIsoOfLT_hom {i : ℕ} (hi : i < F.n) :
    haveI := hS.mono_f
    cokernel.π (Subobject.ofLE _ ((ofShortExact hS F G hφ h).chain (i + 1))
          ((ofShortExact hS F G hφ h).monotone_chain i.le_succ)) ≫
        (ofShortExactFactorIsoOfLT hS F G hφ h hi).hom =
      Subobject.ofLE _ ((SubquotientPresentation.ofMono S.f).preimage (F.chain (i + 1)))
          (by rw [ofShortExact_chain_of_le hS F G hφ h hi,
            SubquotientPresentation.preimage_ofMono]) ≫
        (SubquotientPresentation.ofMono S.f).preimageπ (F.chain (i + 1)) ≫ cokernel.π _ := by
  rw [ofShortExactFactorIsoOfLT_def, SubquotientPresentation.cokernel_π_isoOfEq_hom,
    SubquotientPresentation.π_subquotient', Subobject.ofLE_comp_ofLE_assoc]

/-- The first factors of `ofShortExact` have the phases of the factors of `F`. -/
lemma phase_factor_ofShortExact_of_lt {i : ℕ} (hi : i < F.n) :
    φ ((ofShortExact hS F G hφ h).factor i) = φ (F.factor i) :=
  hφ (ofShortExactFactorIsoOfLT hS F G hφ h hi)
    (isSemistable_factor _ i (by rw [ofShortExact_n]; omega)) (F.isSemistable_factor i hi)

/-- The isomorphism from the `(F.n + j)`-th factor of `ofShortExact` to the `j`-th factor of `G`. -/
noncomputable def ofShortExactFactorIsoAdd {i j : ℕ} (hi : F.n + j = i) :
    (ofShortExact hS F G hφ h).factor i ≅ G.factor j :=
  shortExactFactorIsoAdd hS F G hi

/-- `ofShortExactFactorIsoAdd` is the isomorphism between two objects presented by the same
subobjects of `S.X₂`: the `(F.n + j)`-th factor of `ofShortExact` and the `j`-th factor of `G`. Here
`ofEpiTop S.g` presents `S.X₃`, and its `subquotient` at the `j`-th and `(j + 1)`-st steps of `G`
presents the `j`-th factor of `G`. -/
lemma ofShortExactFactorIsoAdd_def {i j : ℕ} (hi : F.n + j = i) :
    haveI := hS.epi_g
    ofShortExactFactorIsoAdd hS F G hφ h hi =
      (SubquotientPresentation.quotient ((ofShortExact hS F G hφ h).chain i)
          ((ofShortExact hS F G hφ h).chain (i + 1))
          ((ofShortExact hS F G hφ h).monotone_chain i.le_succ)).isoOfEq
        ((SubquotientPresentation.ofEpiTop S.g).subquotient _ _ (G.monotone_chain j.le_succ))
        (by simp [← hi]) (by simp [← hi, add_assoc]) :=
  (rfl)

/-- `(ofShortExactFactorIsoAdd hS F G hφ h hi).hom` is induced by the restriction of `S.g` to a map
from the preimage of the `(j + 1)`-st step of `G` to that step. -/
@[reassoc (attr := simp)]
lemma π_ofShortExactFactorIsoAdd_hom {i j : ℕ} (hi : F.n + j = i) :
    cokernel.π (Subobject.ofLE _ ((ofShortExact hS F G hφ h).chain (i + 1))
          ((ofShortExact hS F G hφ h).monotone_chain i.le_succ)) ≫
        (ofShortExactFactorIsoAdd hS F G hφ h hi).hom =
      Subobject.ofLE _ ((Subobject.pullback S.g).obj (G.chain (j + 1)))
          (by rw [← ofShortExact_chain_add hS F G hφ h, ← add_assoc, hi]) ≫
        Subobject.pullbackπ S.g (G.chain (j + 1)) ≫ cokernel.π _ := by
  have := hS.epi_g
  rw [ofShortExactFactorIsoAdd_def, SubquotientPresentation.cokernel_π_isoOfEq_hom,
    SubquotientPresentation.π_subquotient', SubquotientPresentation.preimageπ_ofEpiTop]
  simp only [Category.assoc, Subobject.ofLE_comp_ofLE_assoc]

/-- The factors of `ofShortExact` from the `F.n`-th on have the phases of the factors of `G`. -/
lemma phase_factor_ofShortExact_add {i j : ℕ} (hi : F.n + j = i) (hj : j < G.n) :
    φ ((ofShortExact hS F G hφ h).factor i) = φ (G.factor j) :=
  hφ (ofShortExactFactorIsoAdd hS F G hφ h hi)
    (isSemistable_factor _ i (by rw [ofShortExact_n]; omega)) (G.isSemistable_factor j hj)

/-- The phases of the factors of `ofShortExact` are those of the factors of `F` and of `G`. -/
theorem image_phase_factor_ofShortExact :
    (fun i ↦ φ ((ofShortExact hS F G hφ h).factor i)) '' Set.Iio (ofShortExact hS F G hφ h).n =
      (fun i ↦ φ (F.factor i)) '' Set.Iio F.n ∪ (fun j ↦ φ (G.factor j)) '' Set.Iio G.n := by
  have hn : Set.Iio (F.n + G.n) = Set.Iio F.n ∪ (F.n + ·) '' Set.Iio G.n := by
    simpa using congrArg ((↑) : Finset ℕ → Set ℕ) (Finset.range_add_eq_union F.n G.n)
  rw [ofShortExact_n, hn, Set.image_union, Set.image_image]
  exact congrArg₂ _ (Set.image_congr fun i hi ↦ phase_factor_ofShortExact_of_lt hS F G hφ h
      (Set.mem_Iio.1 hi))
    (Set.image_congr fun j hj ↦ phase_factor_ofShortExact_add hS F G hφ h rfl
      (Set.mem_Iio.1 hj))

end ShortExact

end Abelian.HNFiltration

end CategoryTheory
