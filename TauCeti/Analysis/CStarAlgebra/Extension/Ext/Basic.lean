/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Extension.Busby.Sum
public import TauCeti.GroupTheory.Congruence.Submonoid

/-!
# The Ext monoid of C⋆-algebras

Let `A` and `J` be C⋆-algebras such that the multiplier algebra `𝓜(ℂ, J)` contains a complete pair
of isometries, for instance `J = B ⊗ K(H)` with `H` infinite-dimensional. Extensions of `A` by `J`
are given by their Busby invariants `A → 𝓜(ℂ, J) ⧸ J`, which are added along a complete pair. Up to
strong equivalence, that is conjugacy by unitary multipliers, this addition is commutative and
associative and does not depend on the pair, but in general it has no zero: the sum of a unital
Busby invariant and `0` is not unital.

Two extensions are *stably equivalent* if they become strongly equivalent after adding split
extensions to both. The stable classes form a commutative monoid `CStarExt A J`, whose zero is
the common class of all split extensions. It is contravariantly functorial in `A`. It need not be a
group: a class is invertible exactly when some sum with a representative splits.

## Main declarations

* `TauCeti.BusbyClass A J`: the commutative semigroup of strong equivalence classes, with
  `TauCeti.BusbyClass.lift`, `TauCeti.BusbyClass.mk_add_mk` and
  `TauCeti.BusbyClass.splitSubsemigroup`.
* `TauCeti.CStarExt A J`: the monoid of stable classes, with the class `TauCeti.CStarExt.mk τ` of a
  Busby invariant and the class `TauCeti.CStarExt.ofExtension` of an extension.
* `TauCeti.CStarExt.ofBusbyClass`: the quotient homomorphism `BusbyClass A J → CStarExt A J`, with
  `TauCeti.CStarExt.ofBusbyClass_eq_ofBusbyClass_iff`.
* `TauCeti.CStarExt.mk_eq_mk_iff`, `TauCeti.CStarExt.mk_eq_zero_iff`,
  `TauCeti.CStarExt.isAddUnit_mk_iff`: equality, vanishing and invertibility of classes in terms of
  Busby invariants.
* `TauCeti.CStarExt.mk_busbySum`: the class of a sum along any finite family of isometries with
  orthogonal ranges, complete or not, is the sum of the classes.
* `TauCeti.CStarExt.lift`: homomorphisms out of `CStarExt A J`.
* `TauCeti.CStarExt.comap`: the homomorphism `CStarExt A J → CStarExt A' J` given by pullback of
  extensions along `A' → A`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Definition 15.6.3.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti

variable (A A' A'' J : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra A']
  [NonUnitalCStarAlgebra A''] [NonUnitalCStarAlgebra J]

/-! ### Strong equivalence classes -/

/-- The strong equivalence classes of Busby invariants `A → 𝓜(ℂ, J) ⧸ J`. -/
def BusbyClass : Type _ :=
  Quotient (⟨BusbyStronglyEquivalent, equivalence_busbyStronglyEquivalent⟩ :
    Setoid (A →⋆ₙₐ[ℂ] CoronaAlgebra J))

namespace BusbyClass

variable {A J} {τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}

/-- The strong equivalence class of a Busby invariant. -/
def mk (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : BusbyClass A J :=
  Quotient.mk _ τ

theorem mk_surjective : Function.Surjective (mk : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → BusbyClass A J) :=
  Quotient.mk_surjective

@[elab_as_elim, induction_eliminator]
theorem ind {p : BusbyClass A J → Prop} (mk : ∀ τ, p (mk τ)) (x : BusbyClass A J) : p x :=
  Quotient.ind mk x

/-- Two Busby invariants have the same class exactly when they are strongly equivalent. -/
theorem mk_eq_mk_iff : mk τ = mk σ ↔ BusbyStronglyEquivalent τ σ :=
  Quotient.eq

/-- The function on strong equivalence classes defined by a function `F` on Busby invariants which
is constant on strong equivalence classes. -/
def lift {β : Sort*} (F : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → β)
    (hF : ∀ τ σ, BusbyStronglyEquivalent τ σ → F τ = F σ) : BusbyClass A J → β :=
  Quotient.lift F hF

@[simp]
theorem lift_mk {β : Sort*} (F : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → β)
    (hF : ∀ τ σ, BusbyStronglyEquivalent τ σ → F τ = F σ) (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    lift F hF (mk τ) = F τ :=
  (rfl)

section Add

variable [HasCompletePair 𝓜(ℂ, J)]

/-- Classes are added by summing representatives along a complete pair of isometries. By
`TauCeti.BusbyClass.mk_add_mk` every complete pair gives the same addition. -/
@[no_expose] instance : Add (BusbyClass A J) where
  add :=
    have hs := (exists_isCuntzFamily_fin_two 𝓜(ℂ, J)).choose_spec
    Quotient.map₂ (fun τ σ ↦ hs.busbySum ![τ, σ]) fun _ _ h _ _ h' ↦
      hs.busbyStronglyEquivalent_busbySum hs <| Fin.forall_fin_two.2 ⟨h, h'⟩

/-- The sum of two classes is the class of the sum along any complete pair. -/
theorem mk_add_mk {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsCuntzFamily s) (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    mk τ + mk σ = mk (hs.busbySum ![τ, σ]) :=
  have hs' := (exists_isCuntzFamily_fin_two 𝓜(ℂ, J)).choose_spec
  mk_eq_mk_iff.2 <| hs'.busbyStronglyEquivalent_busbySum hs fun _ ↦ .refl _

private theorem add_comm_aux (x y : BusbyClass A J) : x + y = y + x := by
  obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
  induction x with | mk τ
  induction y with | mk σ
  -- Swapping the two isometries gives another complete pair.
  rw [mk_add_mk hs, mk_add_mk (hs.comp_equiv (Equiv.swap 0 1)), ← hs.busbySum_comp_equiv _
    (Equiv.swap 0 1)]
  congr 2
  ext i : 1
  fin_cases i <;> simp

/-- The sum of three classes is the class of the sum along a Cuntz family with three members. -/
private theorem mk_add_mk_add_mk {t : Fin 3 → 𝓜(ℂ, J)} (ht : IsCuntzFamily t)
    (τ₀ τ₁ τ₂ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    mk τ₀ + (mk τ₁ + mk τ₂) = mk (ht.busbySum ![τ₀, τ₁, τ₂]) := by
  obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
  rw [mk_add_mk hs, mk_add_mk hs, mk_eq_mk_iff]
  have h := hs.busbySum_cons hs.toIsOrthogonalIsometryFamily ![τ₀, τ₁, τ₂]
  simp only [Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ] at h
  rw [← h]
  exact (hs.cons hs).busbyStronglyEquivalent_busbySum ht fun _ ↦ .refl _

@[no_expose] instance : AddCommSemigroup (BusbyClass A J) where
  add_comm := add_comm_aux
  add_assoc x y z := by
    obtain ⟨t, ht⟩ := exists_isCuntzFamily (Fin 3) 𝓜(ℂ, J)
    induction x with | mk τ₀
    induction y with | mk τ₁
    induction z with | mk τ₂
    -- Both sides are sums along Cuntz families with three members, up to a cyclic permutation.
    rw [add_comm_aux (mk τ₀ + mk τ₁), mk_add_mk_add_mk (ht.comp_equiv (finRotate 3).symm),
      mk_add_mk_add_mk ht, ← ht.busbySum_comp_equiv _ (finRotate 3).symm]
    congr 2
    ext i : 1
    fin_cases i <;> simp [finRotate_symm_apply]

variable (A J) in
/-- The classes of the split Busby invariants, a subsemigroup. -/
def splitSubsemigroup : AddSubsemigroup (BusbyClass A J) where
  carrier := mk '' {τ | BusbySplit τ}
  add_mem' := by
    rintro _ _ ⟨τ, hτ, rfl⟩ ⟨σ, hσ, rfl⟩
    obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
    exact mk_add_mk hs τ σ ▸
      ⟨_, hs.busbySplit_busbySum (Fin.forall_fin_two.2 ⟨hτ, hσ⟩), rfl⟩

@[simp]
theorem mk_mem_splitSubsemigroup_iff : mk τ ∈ splitSubsemigroup A J ↔ BusbySplit τ :=
  ⟨fun ⟨_, hσ, h⟩ ↦ (mk_eq_mk_iff.1 h).busbySplit hσ, fun h ↦ ⟨τ, h, rfl⟩⟩

instance : Nonempty (splitSubsemigroup A J) :=
  ⟨mk 0, mk_mem_splitSubsemigroup_iff.2 .zero⟩

end Add

end BusbyClass

/-! ### Stable equivalence classes -/

variable [HasCompletePair 𝓜(ℂ, J)]

/-- **The Ext monoid** of C⋆-algebras `A` and `J`: the strong equivalence classes of extensions of
`A` by `J`, that is of Busby invariants `A → 𝓜(ℂ, J) ⧸ J`, modulo addition of split extensions. -/
def CStarExt : Type _ :=
  (BusbyClass.splitSubsemigroup A J).quotientAddCon.Quotient

namespace CStarExt

/-- The addition is induced by the sum of Busby invariants, see `TauCeti.CStarExt.mk_add_mk`. The
zero is the class of the split Busby invariants. -/
@[no_expose] instance : AddCommMonoid (CStarExt A J) :=
  (BusbyClass.splitSubsemigroup A J).quotientAddConAddCommMonoid

variable {A A' A'' J} {τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J}

/-- The quotient homomorphism from strong equivalence classes to the Ext monoid. -/
def ofBusbyClass : BusbyClass A J →ₙ+ CStarExt A J where
  toFun x := (x : (BusbyClass.splitSubsemigroup A J).quotientAddCon.Quotient)
  map_add' _ _ := rfl

/-- The class in the Ext monoid of a Busby invariant. -/
def mk (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : CStarExt A J :=
  ofBusbyClass (.mk τ)

@[simp]
theorem ofBusbyClass_mk (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : ofBusbyClass (.mk τ) = mk τ :=
  (rfl)

theorem ofBusbyClass_surjective :
    Function.Surjective (ofBusbyClass : BusbyClass A J → CStarExt A J) :=
  fun x ↦ AddCon.induction_on x fun x ↦ ⟨x, rfl⟩

/-- The Ext monoid is the quotient by the split classes: two strong equivalence classes have the
same image if and only if they become equal after adding a split class to each. -/
theorem ofBusbyClass_eq_ofBusbyClass_iff {x y : BusbyClass A J} :
    ofBusbyClass x = ofBusbyClass y ↔ ∃ a ∈ BusbyClass.splitSubsemigroup A J,
      ∃ b ∈ BusbyClass.splitSubsemigroup A J, x + a = y + b :=
  (AddCon.eq _).trans AddSubsemigroup.quotientAddCon_rel_iff

/-- The class in the Ext monoid of an extension `0 → J → E → A → 0`, that is of its Busby
invariant. -/
def ofExtension {E : Type*} [NonUnitalCStarAlgebra E] (ι : J →⋆ₙₐ[ℂ] E) (π : E →⋆ₙₐ[ℂ] A)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    CStarExt A J :=
  mk (ι.busbyInvariant π hι hπ hex)

theorem ofExtension_eq_mk {E : Type*} [NonUnitalCStarAlgebra E] {ι : J →⋆ₙₐ[ℂ] E}
    {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) :
    ofExtension ι π hι hπ hex = mk (ι.busbyInvariant π hι hπ hex) :=
  (rfl)

theorem mk_surjective : Function.Surjective (mk : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → CStarExt A J) :=
  ofBusbyClass_surjective.comp BusbyClass.mk_surjective

@[elab_as_elim, induction_eliminator]
theorem ind {p : CStarExt A J → Prop} (mk : ∀ τ, p (mk τ)) (x : CStarExt A J) : p x :=
  let ⟨τ, h⟩ := mk_surjective x
  h ▸ mk τ

/-- Strongly equivalent Busby invariants have the same class in the Ext monoid. -/
theorem _root_.TauCeti.BusbyStronglyEquivalent.cstarExt_mk_eq (h : BusbyStronglyEquivalent τ σ) :
    mk τ = mk σ :=
  congrArg ofBusbyClass (BusbyClass.mk_eq_mk_iff.2 h)

/-- Split Busby invariants have class zero. -/
theorem _root_.TauCeti.BusbySplit.cstarExt_mk_eq_zero (hτ : BusbySplit τ) : mk τ = 0 := by
  obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
  refine AddSubsemigroup.coe_quotientAddCon_eq_zero_iff.2
    ⟨.mk τ, BusbyClass.mk_mem_splitSubsemigroup_iff.2 hτ, ?_⟩
  rw [BusbyClass.mk_add_mk hs, BusbyClass.mk_mem_splitSubsemigroup_iff]
  exact hs.busbySplit_busbySum (Fin.forall_fin_two.2 ⟨hτ, hτ⟩)

@[simp]
theorem mk_zero : mk (0 : A →⋆ₙₐ[ℂ] CoronaAlgebra J) = 0 :=
  BusbySplit.zero.cstarExt_mk_eq_zero

private theorem mk_add_mk_of_isCuntzFamily {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsCuntzFamily s)
    (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : mk τ + mk σ = mk (hs.busbySum ![τ, σ]) :=
  (map_add ofBusbyClass _ _).symm.trans (congrArg ofBusbyClass (BusbyClass.mk_add_mk hs τ σ))

/-- Conjugation by an isometry does not change the class. -/
private theorem mk_busbySum_singleton {v : 𝓜(ℂ, J)}
    (hv : IsOrthogonalIsometryFamily fun _ : Unit ↦ v) (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    mk (hv.busbySum fun _ ↦ τ) = mk τ := by
  obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
  have h := (hs.toIsOrthogonalIsometryFamily.busbyStronglyEquivalent_busbySum_busbySum_zero
    hv τ).cstarExt_mk_eq
  rw [← mk_add_mk_of_isCuntzFamily hs, ← mk_add_mk_of_isCuntzFamily hs, mk_zero, add_zero,
    add_zero] at h
  exact h.symm

/-- **Sums along families of any finite size**: the class of the sum of the `τ i` is the sum of
their classes. The range projections of the isometries need not add up to `1`. -/
@[simp]
theorem mk_busbySum {ι : Type*} [Fintype ι] {s : ι → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s)
    (τ : ι → A →⋆ₙₐ[ℂ] CoronaAlgebra J) : mk (hs.busbySum τ) = ∑ i, mk (τ i) := by
  -- There is one Cuntz family of each nonzero size for which this holds.
  have key (n : ℕ) : ∃ (t : Fin (n + 1) → 𝓜(ℂ, J)) (ht : IsCuntzFamily t),
      ∀ τ : Fin (n + 1) → A →⋆ₙₐ[ℂ] CoronaAlgebra J, mk (ht.busbySum τ) = ∑ i, mk (τ i) := by
    induction n with
    | zero =>
      obtain ⟨t, ht⟩ := exists_isCuntzFamily (Fin 1) 𝓜(ℂ, J)
      refine ⟨t, ht, fun τ ↦ ?_⟩
      have hv : IsOrthogonalIsometryFamily fun _ : Unit ↦ t 0 :=
        ht.comp_injective (Function.injective_of_subsingleton fun _ ↦ 0)
      rw [Fin.sum_univ_one, ← mk_busbySum_singleton hv (τ 0)]
      exact congrArg mk (NonUnitalStarAlgHom.ext fun a ↦ by
        simp [IsOrthogonalIsometryFamily.busbySum_apply])
    | succ n ih =>
      obtain ⟨p, hp⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨_, hp.cons ht, fun τ ↦ ?_⟩
      rw [hp.busbySum_cons ht.toIsOrthogonalIsometryFamily, ← mk_add_mk_of_isCuntzFamily hp, h,
        Fin.sum_univ_succ fun i ↦ mk (τ i)]
      simp only [Fin.tail_def]
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Fintype.sum_empty, ← mk_zero]
    exact congrArg mk (NonUnitalStarAlgHom.ext fun a ↦ by
      simp [IsOrthogonalIsometryFamily.busbySum_apply])
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    obtain ⟨t, ht, h⟩ := key n
    let e := (Fintype.equivFinOfCardEq hn).symm
    obtain ⟨v, hv, hs'⟩ := ht.exists_busbySum_eq_busbySum (A := A) (hs.comp_injective e.injective)
    rw [← hs.busbySum_comp_equiv τ e, hs', mk_busbySum_singleton, h, ← e.sum_comp]
    simp only [Function.comp_apply]

/-- The sum of two classes is the class of the sum along any pair of isometries with orthogonal
ranges. -/
theorem mk_add_mk {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s)
    (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) : mk τ + mk σ = mk (hs.busbySum ![τ, σ]) := by
  simp

/-- **Stable equivalence.** Two Busby invariants have the same class in the Ext monoid if and only
if their sums with suitable split Busby invariants are strongly equivalent. -/
theorem mk_eq_mk_iff {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s) :
    mk τ = mk σ ↔ ∃ ρ ρ' : A →⋆ₙₐ[ℂ] CoronaAlgebra J, BusbySplit ρ ∧ BusbySplit ρ' ∧
      BusbyStronglyEquivalent (hs.busbySum ![τ, ρ]) (hs.busbySum ![σ, ρ']) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
    have h := ofBusbyClass_eq_ofBusbyClass_iff.1 h
    simp only [BusbyClass.mk_surjective.exists, BusbyClass.mk_mem_splitSubsemigroup_iff,
      BusbyClass.mk_add_mk ht, BusbyClass.mk_eq_mk_iff] at h
    obtain ⟨ρ, hρ, ρ', hρ', h⟩ := h
    obtain ⟨v, hv, hs'⟩ := ht.exists_busbySum_eq_busbySum (A := A) hs
    exact ⟨ρ, ρ', hρ, hρ', by
      simpa only [hs'] using hv.busbyStronglyEquivalent_busbySum_congr fun _ ↦ h⟩
  · rintro ⟨ρ, ρ', hρ, hρ', h⟩
    simpa [hρ.cstarExt_mk_eq_zero, hρ'.cstarExt_mk_eq_zero] using h.cstarExt_mk_eq

/-- The class of a Busby invariant is zero if and only if its sum with some split Busby invariant is
split. -/
theorem mk_eq_zero_iff {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s) :
    mk τ = 0 ↔ ∃ ρ : A →⋆ₙₐ[ℂ] CoronaAlgebra J, BusbySplit ρ ∧
      BusbySplit (hs.busbySum ![τ, ρ]) := by
  constructor
  · intro h
    obtain ⟨ρ, ρ', hρ, hρ', h⟩ := (mk_eq_mk_iff hs).1 (h.trans mk_zero.symm)
    exact ⟨ρ, hρ, h.busbySplit_iff.2 <|
      hs.busbySplit_busbySum (Fin.forall_fin_two.2 ⟨.zero, hρ'⟩)⟩
  · rintro ⟨ρ, hρ, h⟩
    simpa [hρ.cstarExt_mk_eq_zero] using h.cstarExt_mk_eq_zero

/-- **A class is invertible** in the Ext monoid if and only if the sum of its representative with
some Busby invariant is split. -/
theorem isAddUnit_mk_iff {s : Fin 2 → 𝓜(ℂ, J)} (hs : IsOrthogonalIsometryFamily s) :
    IsAddUnit (mk τ) ↔ ∃ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J, BusbySplit (hs.busbySum ![τ, σ]) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
    have h := AddSubsemigroup.isAddUnit_coe_quotientAddCon_iff.1 h
    simp only [BusbyClass.mk_surjective.exists, BusbyClass.mk_add_mk ht,
      BusbyClass.mk_mem_splitSubsemigroup_iff] at h
    obtain ⟨σ, h⟩ := h
    obtain ⟨v, hv, hs'⟩ := ht.exists_busbySum_eq_busbySum (A := A) hs
    exact ⟨σ, by simpa only [hs'] using hv.busbySplit_busbySum fun _ ↦ h⟩
  · rintro ⟨σ, h⟩
    exact .of_add_eq_zero (mk σ) ((mk_add_mk hs τ σ).trans h.cstarExt_mk_eq_zero)

/-- Split extensions have class zero. -/
theorem ofExtension_eq_zero {E : Type*} [NonUnitalCStarAlgebra E] {ι : J →⋆ₙₐ[ℂ] E}
    {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) (h : ∃ s : A →⋆ₙₐ[ℂ] E, π.comp s = .id ℂ A) :
    ofExtension ι π hι hπ hex = 0 :=
  ((NonUnitalStarAlgHom.busbySplit_busbyInvariant_iff hι hπ hex).2 h).cstarExt_mk_eq_zero

/-! ### Homomorphisms out of the Ext monoid -/

/-- A map `F` on Busby invariants which is constant on strong equivalence classes, additive for sums
along complete pairs and zero on split Busby invariants defines a homomorphism on the Ext
monoid. -/
def lift {M : Type*} [AddCommMonoid M] (F : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → M)
    (hF : ∀ τ σ, BusbyStronglyEquivalent τ σ → F τ = F σ)
    (hadd : ∀ (s : Fin 2 → 𝓜(ℂ, J)) (hs : IsCuntzFamily s) (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J),
      F (hs.busbySum ![τ, σ]) = F τ + F σ)
    (hsplit : ∀ τ, BusbySplit τ → F τ = 0) : CStarExt A J →+ M :=
  let f : BusbyClass A J →ₙ+ M :=
    { toFun := BusbyClass.lift F hF
      map_add' x y := by
        obtain ⟨s, hs⟩ := exists_isCuntzFamily_fin_two 𝓜(ℂ, J)
        induction x with | mk τ
        induction y with | mk σ
        simpa only [BusbyClass.mk_add_mk hs, BusbyClass.lift_mk] using hadd s hs τ σ }
  (BusbyClass.splitSubsemigroup A J).quotientAddConLift f <| by
    rintro _ ⟨τ, hτ, rfl⟩
    exact (BusbyClass.lift_mk F hF τ).trans (hsplit τ hτ)

@[simp]
theorem lift_mk {M : Type*} [AddCommMonoid M] (F : (A →⋆ₙₐ[ℂ] CoronaAlgebra J) → M)
    (hF : ∀ τ σ, BusbyStronglyEquivalent τ σ → F τ = F σ)
    (hadd : ∀ (s : Fin 2 → 𝓜(ℂ, J)) (hs : IsCuntzFamily s) (τ σ : A →⋆ₙₐ[ℂ] CoronaAlgebra J),
      F (hs.busbySum ![τ, σ]) = F τ + F σ)
    (hsplit : ∀ τ, BusbySplit τ → F τ = 0) (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    lift F hF hadd hsplit (mk τ) = F τ :=
  (AddSubsemigroup.quotientAddConLift_coe _ _ (BusbyClass.mk τ)).trans (BusbyClass.lift_mk F hF τ)

/-- Homomorphisms on the Ext monoid that agree on the classes of Busby invariants are equal. -/
@[ext]
theorem hom_ext {M : Type*} [AddZeroClass M] {f g : CStarExt A J →+ M}
    (h : ∀ τ, f (mk τ) = g (mk τ)) : f = g :=
  AddSubsemigroup.quotientAddCon_hom_ext <| BusbyClass.mk_surjective.forall.2 h

/-! ### Functoriality in the quotient algebra -/

/-- The homomorphism `CStarExt A J → CStarExt A' J` induced by a star homomorphism `f : A' → A`. It
sends the class of an extension of `A` to the class of its pullback along `f`. -/
def comap (f : A' →⋆ₙₐ[ℂ] A) : CStarExt A J →+ CStarExt A' J :=
  lift (fun τ ↦ mk (τ.comp f)) (fun _ _ h ↦ (h.comp f).cstarExt_mk_eq)
    (fun s hs τ σ ↦ by simp [hs.busbySum_comp])
    fun _ h ↦ (h.comp f).cstarExt_mk_eq_zero

@[simp]
theorem comap_mk (f : A' →⋆ₙₐ[ℂ] A) (τ : A →⋆ₙₐ[ℂ] CoronaAlgebra J) :
    comap f (mk τ) = mk (τ.comp f) :=
  lift_mk ..

@[simp]
theorem comap_id : comap (.id ℂ A) = .id (CStarExt A J) :=
  hom_ext fun τ ↦ by simp

theorem comap_comp (f : A' →⋆ₙₐ[ℂ] A) (g : A'' →⋆ₙₐ[ℂ] A') :
    comap (f.comp g) = (comap g).comp (comap (J := J) f) :=
  hom_ext fun τ ↦ by simp [NonUnitalStarAlgHom.comp_assoc]

/-- The class of the pullback of an extension: for a morphism `(id, f, g)` of extensions of `A'` and
`A` by `J`, the class of the first is the image under `g` of the class of the second. -/
theorem comap_ofExtension {E E' : Type*} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra E']
    {ι : J →⋆ₙₐ[ℂ] E} {π : E →⋆ₙₐ[ℂ] A} (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) {ι' : J →⋆ₙₐ[ℂ] E'} {π' : E' →⋆ₙₐ[ℂ] A'}
    (hι' : Function.Injective ι') (hπ' : Function.Surjective π') (hex' : Function.Exact ι' π')
    {f : E' →⋆ₙₐ[ℂ] E} {g : A' →⋆ₙₐ[ℂ] A} (hf : f.comp ι' = ι) (hg : π.comp f = g.comp π') :
    comap g (ofExtension ι π hι hπ hex) = ofExtension ι' π' hι' hπ' hex' := by
  rw [ofExtension_eq_mk, ofExtension_eq_mk, comap_mk,
    NonUnitalStarAlgHom.busbyInvariant_comp_eq_of_comp_eq hι' hπ' hex' hι hπ hex hf hg]

end CStarExt

end TauCeti
