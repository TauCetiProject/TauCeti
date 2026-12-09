/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.StabilityFunction.HNFiltration
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Abelian.Subobject.SecondIsomorphism
import TauCeti.CategoryTheory.GrothendieckGroup.SubquotientPresentation

/-!
# The Harder–Narasimhan property of a stability function

A stability function `Z` on an abelian category has the *Harder–Narasimhan property* when every
object has a Harder–Narasimhan filtration. Bridgeland's Proposition 2.4 says that this holds as
soon as there is no infinite chain of subobjects `⋯ ⊂ E₂ ⊂ E₁` with strictly increasing phases
and no infinite chain of quotients `E₁ ↠ E₂ ↠ ⋯` with strictly decreasing phases. In particular
it holds when every object is Artinian and Noetherian, for instance for any stability function on
a category of finite-length objects. The Harder–Narasimhan property is the condition on the
stability function of a heart that makes it the heart of a pre-stability condition (Bridgeland,
Proposition 5.3).

We state the two chain conditions as well-foundedness of relations on the subobject lattice of
each object: a chain of quotients of `E` is a chain of their kernels, which increases.

## Main definitions

* `CategoryTheory.StabilityFunction.HasHNProperty`: every object has a Harder–Narasimhan
  filtration.

## Main results

* `CategoryTheory.StabilityFunction.hasHNProperty_of_wellFounded`: Bridgeland's Proposition 2.4.
* `StabilityFunction.nonempty_hnFiltration_of_isArtinianObject_of_isNoetherianObject`:
  an Artinian and Noetherian object has a Harder–Narasimhan filtration.
* `CategoryTheory.StabilityFunction.hasHNProperty_of_isArtinianObject_of_isNoetherianObject`: if
  every object is Artinian and Noetherian, every stability function has the Harder–Narasimhan
  property.

## Implementation notes

The proof follows Bridgeland's, and is carried out in the subobject lattice of a fixed object `E`.
The central charge of a subquotient `X / K` of `E`, for subobjects `K ≤ X`, is the difference of
the central charges of `X` and `K`, so phases of subquotients are computed from a function on the
lattice of subobjects. The second isomorphism theorem
(`CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup`) makes this function modular.

For subobjects `K < X`, a *maximal destabilising quotient* of `X / K` is a quotient `X / M`, with
`K ≤ M < X`, whose phase is at most that of every nonzero quotient `X / L` of `X / K`, with
equality only if `M ≤ L`; it is semistable. It exists by induction along the chain condition on
quotients: if `X / K` is not semistable, the chain condition on subobjects gives a semistable
subobject `A / K` of larger phase, and a maximal destabilising quotient of `X / A` is one of
`X / K`. The Harder–Narasimhan filtration of `E` is then built by induction along the chain
condition on subobjects: a filtration of the kernel `M` of a maximal destabilising quotient of
`X`, followed by `X / M`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 2.3 and Proposition 2.4 with its proof.
-/

public section

open TauCeti

namespace CategoryTheory

open Limits

universe w v u

namespace StabilityFunction

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- A stability function has the *Harder–Narasimhan property* if every object has a
Harder–Narasimhan filtration (Bridgeland, after Definition 2.3). -/
structure HasHNProperty (Z : StabilityFunction C) : Prop where
  /-- Every object has a Harder–Narasimhan filtration. -/
  nonempty_hnFiltration (E : C) : Nonempty (Z.HNFiltration E)

section Lattice

/-! ### Phases of subquotients of a fixed object -/

variable (Z : StabilityFunction C) {E : C}

/-- The central charge of the underlying object of a subobject. -/
private noncomputable def ch (A : Subobject E) : ℂ :=
  Z.centralCharge (AbelianK0.of (A : C))

/-- The argument of the central charge of the subquotient `X / K`, for subobjects `K ≤ X`. -/
private noncomputable def ar (K X : Subobject E) : ℝ :=
  (ch Z X - ch Z K).arg

/-- The central charge of an object presented as a subquotient `Q.Z / Q.B` of `E`. -/
private lemma centralCharge_of_presentation {Y : C} (Q : SubquotientPresentation E Y) :
    Z.centralCharge (AbelianK0.of Y) = ch Z Q.Z - ch Z Q.B := by
  rw [AbelianK0.of_eq_sub_of_subquotientPresentation Q, map_sub, ch, ch]

/-- The central charge of a subquotient `X / K`. -/
private lemma centralCharge_cokernel_ofLE {K X : Subobject E} (h : K ≤ X) :
    Z.centralCharge (AbelianK0.of (cokernel (Subobject.ofLE K X h))) = ch Z X - ch Z K := by
  rw [AbelianK0.of_cokernel_ofLE, map_sub, ch, ch]

/-- A subobject `S` of a subquotient `X / K` has the central charge of `L / K`, where `L` is the
preimage of `S` in `E`. -/
private lemma centralCharge_subobject_cokernel_ofLE {K X : Subobject E} (h : K ≤ X)
    (S : Subobject (cokernel (Subobject.ofLE K X h))) :
    Z.centralCharge (AbelianK0.of (S : C)) =
      ch Z ((SubquotientPresentation.quotient K X h).preimage S) - ch Z K := by
  have hS := centralCharge_of_presentation Z
    ((SubquotientPresentation.quotient K X h).subquotient ⊥ S bot_le)
  rw [SubquotientPresentation.subquotient_B, SubquotientPresentation.subquotient_Z,
    SubquotientPresentation.preimage_bot, SubquotientPresentation.quotient_B] at hS
  rw [← hS, AbelianK0.of_eq_add_of_cokernel (Subobject.ofLE ⊥ S bot_le),
    AbelianK0.of_eq_zero_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero), zero_add]

/-- The phase of a subquotient `X / K`. -/
private lemma phase_cokernel_ofLE {K X : Subobject E} (h : K ≤ X) :
    Z.phase (cokernel (Subobject.ofLE K X h)) = ar Z K X / Real.pi := by
  rw [phase_apply, centralCharge_cokernel_ofLE, ar]

/-- The phase of a subobject `S` of a subquotient `X / K` is that of `L / K`, where `L` is the
preimage of `S` in `E`. -/
private lemma phase_subobject_cokernel_ofLE {K X : Subobject E} (h : K ≤ X)
    (S : Subobject (cokernel (Subobject.ofLE K X h))) :
    Z.phase (S : C) = ar Z K ((SubquotientPresentation.quotient K X h).preimage S) / Real.pi := by
  rw [phase_apply, centralCharge_subobject_cokernel_ofLE, ar]

/-- The phase of the quotient of a subquotient `X / K` by a subobject `S` is that of `X / L`,
where `L` is the preimage of `S` in `E`. -/
private lemma phase_cokernel_arrow_cokernel_ofLE {K X : Subobject E} (h : K ≤ X)
    (S : Subobject (cokernel (Subobject.ofLE K X h))) :
    Z.phase (cokernel S.arrow) =
      ar Z ((SubquotientPresentation.quotient K X h).preimage S) X / Real.pi := by
  have hS := congrArg Z.centralCharge (AbelianK0.of_eq_add_of_cokernel S.arrow)
  rw [map_add, centralCharge_cokernel_ofLE, centralCharge_subobject_cokernel_ofLE] at hS
  rw [phase_apply, ar, eq_sub_of_add_eq' hS.symm, sub_sub_sub_cancel_right]

/-- A nonzero subquotient has positive phase. -/
private lemma ar_pos {K X : Subobject E} (h : K < X) : 0 < ar Z K X := by
  have hne : ¬ IsZero (cokernel (Subobject.ofLE K X h.le)) := fun hz =>
    h.ne ((SubquotientPresentation.quotient K X h.le).isZero_iff_B_eq_Z.1 hz)
  have hpos := (Z.phase_mem_Ioc hne).1
  rw [phase_cokernel_ofLE] at hpos
  exact (div_pos_iff_of_pos_right Real.pi_pos).1 hpos

/-- **See-saw for subquotients.** For `K < L < X`, the phase of `L / K` is at most that of
`X / K` exactly when the phase of `X / K` is at most that of `X / L`. -/
private lemma ar_le_ar_iff {K L X : Subobject E} (hKL : K < L) (hLX : L < X) :
    ar Z K L ≤ ar Z K X ↔ ar Z K X ≤ ar Z L X := by
  have hKL' := ar_pos Z hKL
  have hLX' := ar_pos Z hLX
  have hKX' := ar_pos Z (hKL.trans hLX)
  unfold ar at hKL' hLX' hKX' ⊢
  have hne {z : ℂ} (hz : 0 < z.arg) : z ≠ 0 := fun h => hz.ne' (h ▸ Complex.arg_zero)
  have hmem {x y : ℂ} (hx : 0 < x.arg) (hy : 0 < y.arg) :
      y.arg - x.arg ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Complex.arg_le_pi x], by linarith [Complex.arg_le_pi y]⟩
  rw [Complex.arg_le_arg_iff_of_sub_mem_Ioc (hne hKL') (hne hKX') (hmem hKL' hKX'),
    Complex.arg_le_arg_iff_of_sub_mem_Ioc (hne hKX') (hne hLX') (hmem hKX' hLX')]
  -- The central charge of `X / K` is the sum of those of `L / K` and `X / L`.
  simp only [Complex.sub_re, Complex.sub_im]
  constructor <;> intro h <;> linarith

/-- **Strict see-saw for subquotients.** For `K < L < X`, the phase of `X / K` is less than that
of `L / K` exactly when the phase of `X / L` is less than that of `X / K`. -/
private lemma ar_lt_ar_iff {K L X : Subobject E} (hKL : K < L) (hLX : L < X) :
    ar Z K X < ar Z K L ↔ ar Z L X < ar Z K X :=
  lt_iff_lt_of_le_iff_le (ar_le_ar_iff Z hKL hLX)

/-- For `K < L < X`, if the phases of `L / K` and `X / L` are at least `ψ`, the first one
strictly, then the phase of `X / K` is greater than `ψ`. -/
private lemma lt_ar_of_lt_of_le {K L X : Subobject E} (hKL : K < L) (hLX : L < X) {ψ : ℝ}
    (h₁ : ψ < ar Z K L) (h₂ : ψ ≤ ar Z L X) : ψ < ar Z K X := by
  by_contra! h
  have h₃ : ar Z L X < ar Z K X := (ar_lt_ar_iff Z hKL hLX).1 (h.trans_lt h₁)
  linarith

/-- The second isomorphism theorem: `(A ⊔ L) / L` and `A / (A ⊓ L)` have the same phase. -/
private lemma ar_sup_eq (A L : Subobject E) : ar Z L (A ⊔ L) = ar Z (A ⊓ L) A := by
  have h := congrArg Z.centralCharge
    (AbelianK0.of_congr (Subobject.cokernelOfLEInfIsoCokernelOfLESup A L))
  rw [centralCharge_cokernel_ofLE, centralCharge_cokernel_ofLE] at h
  rw [ar, ar, h]

/-- The lattice form of semistability of a subquotient `X / K`: it is nonzero, and no nonzero
subobject `L / K` has larger phase. -/
private def SS (K X : Subobject E) : Prop :=
  K < X ∧ ∀ L, K < L → L ≤ X → ar Z K L ≤ ar Z K X

/-- A semistable subquotient `X / K` has phase at most that of each of its nonzero quotients. -/
private lemma SS.ar_le_ar {K X : Subobject E} (h : SS Z K X) {L : Subobject E} (hKL : K ≤ L)
    (hLX : L < X) : ar Z K X ≤ ar Z L X := by
  rcases hKL.lt_or_eq with hKL | rfl
  · exact (ar_le_ar_iff Z hKL hLX).1 (h.2 L hKL hLX.le)
  · exact le_rfl

/-- A nonzero subquotient `X / K` whose nonzero quotients have phase at least its own is
semistable. -/
private lemma ss_of_forall {K X : Subobject E} (hKX : K < X)
    (h : ∀ L, K ≤ L → L < X → ar Z K X ≤ ar Z L X) : SS Z K X := by
  refine ⟨hKX, fun L hKL hLX => ?_⟩
  rcases hLX.lt_or_eq with hLX | rfl
  · exact (ar_le_ar_iff Z hKL hLX).2 (h L hKL.le hLX)
  · exact le_rfl

/-- A subquotient which is semistable in the lattice sense is semistable. -/
private lemma isSemistable_cokernel_ofLE {K X : Subobject E} (h : K ≤ X) (hss : SS Z K X) :
    Z.IsSemistable (cokernel (Subobject.ofLE K X h)) := by
  let P := SubquotientPresentation.quotient K X h
  refine ⟨fun hz => hss.1.ne (P.isZero_iff_B_eq_Z.1 hz), fun Y i _ hY => ?_⟩
  have hS : Subobject.mk i ≠ ⊥ := fun hb =>
    hY (IsZero.of_mono_eq_zero i (Subobject.mk_eq_bot_iff_zero.1 hb))
  have hKL : K < P.preimage (Subobject.mk i) :=
    lt_of_le_of_ne (P.B_le_preimage _) fun e => hS (P.preimage_eq_B_iff.1 e.symm)
  rw [← Z.phase_eq_of_iso (Subobject.underlyingIso i), phase_subobject_cokernel_ofLE,
    phase_cokernel_ofLE]
  exact div_le_div_of_nonneg_right (hss.2 _ hKL (P.preimage_le_Z _)) Real.pi_pos.le

/-- A nonzero subquotient `Y / K` which is not semistable has a nonzero proper subobject `L / K`
of larger phase. -/
private lemma exists_lt_ar_of_not_ss {K Y : Subobject E} (hKY : K < Y) (hY : ¬ SS Z K Y) :
    ∃ L, K < L ∧ L < Y ∧ ar Z K Y < ar Z K L := by
  obtain ⟨L, hKL, hLY, hlt⟩ : ∃ L, K < L ∧ L ≤ Y ∧ ar Z K Y < ar Z K L := by
    by_contra! hc
    exact hY ⟨hKY, hc⟩
  exact ⟨L, hKL, hLY.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt), hlt⟩

/-- `X / M` is a maximal destabilising quotient of `X / K`: a nonzero quotient whose phase is at
most that of every nonzero quotient `X / L` of `X / K`, with equality only if `M ≤ L`. -/
private def IsMDQ (K X M : Subobject E) : Prop :=
  K ≤ M ∧ M < X ∧ ∀ L, K ≤ L → L < X → ar Z M X ≤ ar Z L X ∧ (ar Z L X = ar Z M X → M ≤ L)

/-- A maximal destabilising quotient `X / M` has phase less than that of every nonzero quotient
`X / L` of `X / K` with `M ≰ L`. -/
private lemma IsMDQ.ar_lt {K X M L : Subobject E} (h : IsMDQ Z K X M) (hKL : K ≤ L) (hLX : L < X)
    (hML : ¬ M ≤ L) : ar Z M X < ar Z L X :=
  (h.2.2 L hKL hLX).1.lt_of_ne fun e => hML ((h.2.2 L hKL hLX).2 e.symm)

/-- A maximal destabilising quotient is semistable. -/
private lemma IsMDQ.ss {K X M : Subobject E} (h : IsMDQ Z K X M) : SS Z M X :=
  ss_of_forall Z h.2.1 fun L hML hLX => (h.2.2 L (h.1.trans hML) hLX).1

/-- Under the chain condition on subobjects of subquotients `· / K`, each nonzero `Y / K` has a
semistable subobject `A / K` of phase at least that of `Y / K`. -/
private lemma exists_ss {K : Subobject E}
    (hS : WellFounded fun A B : Subobject E => K < A ∧ A < B ∧ ar Z K B < ar Z K A)
    (Y : Subobject E) (hKY : K < Y) :
    ∃ A, K < A ∧ A ≤ Y ∧ SS Z K A ∧ ar Z K Y ≤ ar Z K A := by
  refine hS.induction (C := fun Y => K < Y → ∃ A, K < A ∧ A ≤ Y ∧ SS Z K A ∧ ar Z K Y ≤ ar Z K A)
    Y ?_ hKY
  intro Y ih hKY
  by_cases hY : SS Z K Y
  · exact ⟨Y, hKY, le_rfl, hY, le_rfl⟩
  obtain ⟨L, hKL, hLY, hlt⟩ := exists_lt_ar_of_not_ss Z hKY hY
  obtain ⟨A, hKA, hAL, hA, hle⟩ := ih L ⟨hKL, hLY, hlt⟩ hKL
  exact ⟨A, hKA, hAL.trans hLY.le, hA, hlt.le.trans hle⟩

/-- Under both chain conditions, each nonzero subquotient `X / K` has a maximal destabilising
quotient (the first step of the proof of Bridgeland's Proposition 2.4). -/
private lemma exists_isMDQ {X : Subobject E}
    (hS : ∀ K : Subobject E, WellFounded fun A B : Subobject E =>
      K < A ∧ A < B ∧ ar Z K B < ar Z K A)
    (hQ : WellFounded fun A B : Subobject E => B < A ∧ A < X ∧ ar Z A X < ar Z B X)
    (K : Subobject E) (hKX : K < X) : ∃ M, IsMDQ Z K X M := by
  refine hQ.induction (C := fun K => K < X → ∃ M, IsMDQ Z K X M) K ?_ hKX
  intro K ih hKX
  by_cases hK : SS Z K X
  · exact ⟨K, le_rfl, hKX, fun L hKL hLX => ⟨hK.ar_le_ar Z hKL hLX, fun _ => hKL⟩⟩
  -- Otherwise `X / K` has a semistable subobject `A / K` of larger phase, and the quotient
  -- `X / A` has smaller phase, so it has a maximal destabilising quotient `X / M`.
  obtain ⟨L, hKL, hLX, hlt⟩ := exists_lt_ar_of_not_ss Z hKX hK
  obtain ⟨A, hKA, hAL, hA, hLA⟩ := exists_ss Z (hS K) L hKL
  have hKXA : ar Z K X < ar Z K A := hlt.trans_le hLA
  have hAX : A < X := hAL.trans_lt hLX
  have hAXK : ar Z A X < ar Z K X := (ar_lt_ar_iff Z hKA hAX).1 hKXA
  obtain ⟨M, hAM, hMX, hM⟩ := ih A ⟨hKA, hAX, hAXK⟩ hAX
  have hMA : ar Z M X < ar Z K A := ((hM A le_rfl hAX).1.trans_lt hAXK).trans hKXA
  -- `X / M` is a maximal destabilising quotient of `X / K`. Quotients by `L ≥ A` are handled by
  -- that of `X / A`. Otherwise `(A ⊔ L) / L ≅ A / (A ⊓ L)` is a nonzero quotient of the
  -- semistable `A / K`, so has larger phase than `X / M`, and then so does `X / L`.
  refine ⟨M, hKA.le.trans hAM, hMX, fun L hKL hLX => ?_⟩
  by_cases hAL : A ≤ L
  · exact hM L hAL hLX
  have hsup : ar Z M X < ar Z L (A ⊔ L) := by
    rw [ar_sup_eq]
    exact hMA.trans_le (hA.ar_le_ar Z (le_inf hKA.le hKL) (inf_lt_left.2 hAL))
  have hlt : ar Z M X < ar Z L X := by
    by_cases hsupX : A ⊔ L = X
    · rwa [hsupX] at hsup
    have hsupX' : A ⊔ L < X := lt_of_le_of_ne (sup_le hAX.le hLX.le) hsupX
    exact lt_ar_of_lt_of_le Z (right_lt_sup.2 hAL) hsupX' hsup (hM _ le_sup_left hsupX').1
  exact ⟨hlt.le, fun h => (hlt.ne' h).elim⟩

/-- A Harder–Narasimhan filtration of `X / ⊥`, in the lattice of subobjects of `E`. -/
private structure LatticeHN (X : Subobject E) where
  n : ℕ
  chain : ℕ → Subobject E
  chain_zero : chain 0 = ⊥
  monotone_chain : Monotone chain
  chain_eq (i : ℕ) : n ≤ i → chain i = X
  ss (i : ℕ) : i < n → SS Z (chain i) (chain (i + 1))
  ar_lt ⦃i j : ℕ⦄ : i < j → j < n → ar Z (chain j) (chain (j + 1)) < ar Z (chain i) (chain (i + 1))

/-- The filtration `⊥ ≤ X` of a semistable `X / ⊥`, with one factor. -/
private noncomputable def LatticeHN.single {X : Subobject E} (h : SS Z ⊥ X) : LatticeHN Z X where
  n := 1
  chain i := if i = 0 then ⊥ else X
  chain_zero := by simp
  monotone_chain i j hij := by
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  chain_eq i hi := ite_eq_right (by omega)
  ss i hi := by
    obtain rfl : i = 0 := by omega
    simpa using h
  ar_lt _ _ _ _ := by omega

/-- The chain of `LatticeHN.snoc`: the chain of `F` up to index `F.n`, then `X`. -/
private noncomputable def LatticeHN.snocChain {M : Subobject E} (F : LatticeHN Z M)
    (X : Subobject E) (i : ℕ) : Subobject E :=
  if i ≤ F.n then F.chain i else X

/-- Up to index `F.n`, the chain of `LatticeHN.snoc` is that of `F`. -/
private lemma LatticeHN.snocChain_of_le {M : Subobject E} (F : LatticeHN Z M) (X : Subobject E)
    {i : ℕ} (hi : i ≤ F.n) : F.snocChain Z X i = F.chain i :=
  ite_eq_left hi

/-- After index `F.n`, the chain of `LatticeHN.snoc` is `X`. -/
private lemma LatticeHN.snocChain_of_lt {M : Subobject E} (F : LatticeHN Z M) (X : Subobject E)
    {i : ℕ} (hi : F.n < i) : F.snocChain Z X i = X :=
  ite_eq_right (by omega)

/-- A filtration of `M` followed by a semistable `X / M` whose phase is smaller than that of every
factor of the filtration of `M`. -/
private noncomputable def LatticeHN.snoc {M X : Subobject E} (F : LatticeHN Z M) (hMX : SS Z M X)
    (hlt : ∀ i < F.n, ar Z M X < ar Z (F.chain i) (F.chain (i + 1))) : LatticeHN Z X where
  n := F.n + 1
  chain := F.snocChain Z X
  chain_zero := by rw [F.snocChain_of_le Z X (Nat.zero_le _), F.chain_zero]
  monotone_chain i j hij := by
    unfold LatticeHN.snocChain
    split_ifs with hi hj hj
    · exact F.monotone_chain hij
    · exact (F.monotone_chain hi).trans ((F.chain_eq _ le_rfl).trans_le hMX.1.le)
    · omega
    · exact le_rfl
  chain_eq i hi := F.snocChain_of_lt Z X (by omega)
  ss i hi := by
    rcases (show i ≤ F.n by omega).lt_or_eq with hi' | rfl
    · rw [F.snocChain_of_le Z X hi'.le, F.snocChain_of_le Z X hi']
      exact F.ss i hi'
    · rw [F.snocChain_of_le Z X le_rfl, F.snocChain_of_lt Z X (Nat.lt_succ_self _),
        F.chain_eq _ le_rfl]
      exact hMX
  ar_lt i j hij hj := by
    rw [F.snocChain_of_le Z X (show i ≤ F.n by omega),
      F.snocChain_of_le Z X (show i + 1 ≤ F.n by omega)]
    rcases (show j ≤ F.n by omega).lt_or_eq with hj' | rfl
    · rw [F.snocChain_of_le Z X hj'.le, F.snocChain_of_le Z X hj']
      exact F.ar_lt hij hj'
    · rw [F.snocChain_of_le Z X le_rfl, F.snocChain_of_lt Z X (Nat.lt_succ_self _),
        F.chain_eq _ le_rfl]
      exact hlt i hij

/-- Under both chain conditions, each subobject `X` of `E` has a Harder–Narasimhan filtration in
the lattice of subobjects: a filtration of the kernel `M` of a maximal destabilising quotient of
`X`, followed by `X / M`. -/
private lemma nonempty_latticeHN
    (hS : ∀ K : Subobject E, WellFounded fun A B : Subobject E =>
      K < A ∧ A < B ∧ ar Z K B < ar Z K A)
    (hQ : ∀ X : Subobject E, WellFounded fun A B : Subobject E =>
      B < A ∧ A < X ∧ ar Z A X < ar Z B X)
    (X : Subobject E) : Nonempty (LatticeHN Z X) := by
  refine (hS ⊥).induction (C := fun X => Nonempty (LatticeHN Z X)) X ?_
  intro X ih
  rcases eq_or_ne X ⊥ with rfl | hX
  · exact ⟨⟨0, fun _ => ⊥, rfl, monotone_const, fun _ _ => rfl, fun _ h => absurd h (by omega),
      fun _ _ _ h => absurd h (by omega)⟩⟩
  have hX' : ⊥ < X := bot_lt_iff_ne_bot.2 hX
  obtain ⟨M, hMdq⟩ := exists_isMDQ Z hS (hQ X) ⊥ hX'
  have hMX := hMdq.2.1
  rcases eq_or_ne M ⊥ with rfl | hM
  · exact ⟨LatticeHN.single Z hMdq.ss⟩
  have hM' : ⊥ < M := bot_lt_iff_ne_bot.2 hM
  -- The quotient `X / M` has smaller phase than `X`, so `M` has larger phase than `X`.
  have hMX_lt : ar Z M X < ar Z ⊥ X := hMdq.ar_lt Z le_rfl hX' fun h => hM (le_bot_iff.1 h)
  have hr : ar Z ⊥ X < ar Z ⊥ M := (ar_lt_ar_iff Z hM' hMX).2 hMX_lt
  obtain ⟨F⟩ := ih M ⟨hM', hMX, hr⟩
  have hn : F.n ≠ 0 := fun h => hM (by rw [← F.chain_eq 0 (by omega), F.chain_zero])
  have hFn : F.chain (F.n - 1 + 1) = M := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), F.chain_eq _ le_rfl]
  -- The last factor `M / M'` of the filtration of `M` has larger phase than `X / M`: as `X / M` is
  -- maximal destabilising, `X / M'` has larger phase than `X / M`, and then so does `M / M'`.
  have hlast : ar Z M X < ar Z (F.chain (F.n - 1)) (F.chain (F.n - 1 + 1)) := by
    have hlt : F.chain (F.n - 1) < M := by
      have := (F.ss (F.n - 1) (by omega)).1
      rwa [hFn] at this
    have h₁ : ar Z M X < ar Z (F.chain (F.n - 1)) X :=
      hMdq.ar_lt Z bot_le (hlt.trans hMX) hlt.not_ge
    rw [hFn]
    exact h₁.trans ((ar_lt_ar_iff Z hlt hMX).2 h₁)
  refine ⟨F.snoc Z hMdq.ss fun i hi => hlast.trans_le ?_⟩
  rcases (show i ≤ F.n - 1 by omega).lt_or_eq with h | rfl
  · exact (F.ar_lt h (by omega)).le
  · exact le_rfl

/-- Under the chain conditions on the subquotients of `E`, the object `E` has a
Harder–Narasimhan filtration. -/
private lemma nonempty_hnFiltration_of_wellFounded
    (hS : ∀ K : Subobject E, WellFounded fun A B : Subobject E =>
      K < A ∧ A < B ∧ ar Z K B < ar Z K A)
    (hQ : ∀ X : Subobject E, WellFounded fun A B : Subobject E =>
      B < A ∧ A < X ∧ ar Z A X < ar Z B X) :
    Nonempty (Z.HNFiltration E) := by
  obtain ⟨F⟩ := nonempty_latticeHN Z hS hQ ⊤
  exact ⟨{
    n := F.n
    chain := F.chain
    chain_zero := F.chain_zero
    monotone_chain := F.monotone_chain
    chain_eq_top := F.chain_eq
    isSemistable_factor := fun i hi => isSemistable_cokernel_ofLE Z _ (F.ss i hi)
    phase_factor_lt := fun i j hij hj => by
      rw [phase_cokernel_ofLE, phase_cokernel_ofLE]
      exact div_lt_div_of_pos_right (F.ar_lt hij hj) Real.pi_pos }⟩

end Lattice

/-- **Bridgeland, Proposition 2.4.** A stability function has the Harder–Narasimhan property if
there is no infinite chain of subobjects `⋯ ⊂ E₃ ⊂ E₂ ⊂ E₁` of an object `E₁` with strictly
increasing phases, and no infinite chain of quotients `E₁ ↠ E₂ ↠ E₃ ↠ ⋯` with strictly
decreasing phases. The second condition is stated through the kernels of the quotients, which
form an increasing chain of subobjects of `E₁`. -/
theorem hasHNProperty_of_wellFounded {Z : StabilityFunction C}
    (hsub : ∀ E : C, WellFounded fun A B : Subobject E =>
      A < B ∧ Z.phase (B : C) < Z.phase (A : C))
    (hquot : ∀ E : C, WellFounded fun A B : Subobject E =>
      B < A ∧ Z.phase (cokernel A.arrow) < Z.phase (cokernel B.arrow)) :
    Z.HasHNProperty := by
  refine ⟨fun E => nonempty_hnFiltration_of_wellFounded Z (fun K => ?_) (fun X => ?_)⟩
  · -- Chains of subobjects of `E` above `K` are chains of subobjects of `E / K`.
    let P := SubquotientPresentation.quotient K ⊤ le_top
    refine Subrelation.wf (fun {A B} hAB => ?_) (InvImage.wf P.image (hsub _))
    obtain ⟨hKA, hAB, hlt⟩ := hAB
    refine ⟨P.image_lt_image hKA.le le_top hAB, ?_⟩
    rw [phase_subobject_cokernel_ofLE, phase_subobject_cokernel_ofLE,
      P.preimage_image hKA.le le_top, P.preimage_image (hKA.le.trans hAB.le) le_top]
    exact div_lt_div_of_pos_right hlt Real.pi_pos
  · -- Chains of quotients of `X` are chains of quotients of `X / ⊥`.
    let P := SubquotientPresentation.quotient ⊥ X bot_le
    refine Subrelation.wf (fun {A B} hAB => ?_) (InvImage.wf P.image (hquot _))
    obtain ⟨hBA, hAX, hlt⟩ := hAB
    refine ⟨P.image_lt_image bot_le hAX.le hBA, ?_⟩
    rw [phase_cokernel_arrow_cokernel_ofLE, phase_cokernel_arrow_cokernel_ofLE,
      P.preimage_image bot_le hAX.le, P.preimage_image bot_le (hBA.le.trans hAX.le)]
    exact div_lt_div_of_pos_right hlt Real.pi_pos

variable (Z : StabilityFunction C)

/-- An object which is Artinian and Noetherian has a Harder–Narasimhan filtration with respect to
every stability function. -/
theorem nonempty_hnFiltration_of_isArtinianObject_of_isNoetherianObject (E : C)
    [IsArtinianObject E] [IsNoetherianObject E] : Nonempty (Z.HNFiltration E) :=
  nonempty_hnFiltration_of_wellFounded Z (fun _ => Subrelation.wf (fun h => h.2.1) wellFounded_lt)
    (fun _ => Subrelation.wf (fun h => h.1) wellFounded_gt)

/-- If every object is Artinian and Noetherian, every stability function has the
Harder–Narasimhan property (Bridgeland, the remark after Proposition 2.4). -/
theorem hasHNProperty_of_isArtinianObject_of_isNoetherianObject [∀ E : C, IsArtinianObject E]
    [∀ E : C, IsNoetherianObject E] : Z.HasHNProperty :=
  ⟨fun E => Z.nonempty_hnFiltration_of_isArtinianObject_of_isNoetherianObject E⟩

end StabilityFunction

end CategoryTheory
