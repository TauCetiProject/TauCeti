/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.ZFC.HereditarilyLT
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
import TauCeti.ModelTheory.SetTheory.HereditarilyLT

/-!
# Elementary substructures of `H_θ`

For a transitive set `M` (equipped with the membership relation inherited from `ZFSet`), an
elementary substructure `X` of `M` contains every definable element of `M` whose parameters lie in
`X`. In particular:

* `X` contains `∅` whenever `∅ ∈ M`, is closed under `insert` whenever the result lies in `M`,
  contains every natural number belonging to `M`, and contains `ω` whenever `ω ∈ M`.
* For `M = H_θ = ZFSet.hereditarilyLT θ`, `X` includes `ω` whenever `ℵ₀ ≤ θ`, contains `ω`
  whenever `ℵ₀ < θ`, and contains every finite subset of `X` lying in `H_θ` (always when
  `ℵ₀ ≤ θ`); when `θ ≤ ℵ₀`, `X = ⊤`.
* If `x ∈ X` and every ordinal below `(card x).ord` belongs to `X`, then `x ⊆ X`. For infinite
  `θ` this follows by taking a surjection in `H_θ` from the least possible ordinal `(card x).ord`
  onto `x`; for finite `θ` it follows from `X = ⊤`. In particular, every countable member of `X`
  is a subset of `X`, and `(card x).ord.toZFSet ∈ X`.
* If every ordinal below `μ.ord` that lies in `H_θ` belongs to `X`, then the ordinals below
  `(Order.succ μ).ord` belonging to `X` form a lower set; in particular, the countable ordinals in
  `X` form a lower set. When `ℵ₁ < θ`, `ℵ₁.ord` itself belongs to `X`.
* By downward Löwenheim–Skolem (`FirstOrder.Language.exists_elementarySubstructure_card_le`),
  every subset `A` of a structure over a countable language lies in an elementary substructure of
  cardinality at most `max #A ℵ₀`.
* For a regular uncountable cardinal `κ ≤ θ` and any `a ∈ H_θ`, the ordinals `α < κ.ord` for which
  some elementary substructure `X` of `H_θ` contains `a`, has cardinality below `κ`, and satisfies
  `{β < κ.ord | β.toZFSet ∈ X} = Set.Iio α` include a closed unbounded subset of `Set.Iio κ.ord`.

## Main declarations

* `FirstOrder.Language.ElementarySubstructure.empty_mem`,
  `FirstOrder.Language.ElementarySubstructure.insert_mem`,
  `FirstOrder.Language.ElementarySubstructure.toZFSet_natCast_mem`,
  `FirstOrder.Language.ElementarySubstructure.omega_mem`,
  `FirstOrder.Language.ElementarySubstructure.omega_subset`,
  `FirstOrder.Language.ElementarySubstructure.omega_mem_image_val`,
  `FirstOrder.Language.ElementarySubstructure.mem_of_finite_of_mem`,
  `FirstOrder.Language.ElementarySubstructure.mem_image_val_of_finite`,
  `FirstOrder.Language.ElementarySubstructure.eq_top_of_le_aleph0`: basic closure properties.
* `FirstOrder.Language.ElementarySubstructure.toZFSet_ord_card_mem`,
  `FirstOrder.Language.ElementarySubstructure.subset_of_forall_toZFSet_mem`,
  `FirstOrder.Language.ElementarySubstructure.subset_of_countable`: cardinal-ordinal membership
  and downward closure of members of `X`.
* `FirstOrder.Language.ElementarySubstructure.isLowerSet_ordinals_lt_succ`,
  `FirstOrder.Language.ElementarySubstructure.isLowerSet_countable_ordinals`,
  `FirstOrder.Language.ElementarySubstructure.toZFSet_ord_aleph_one_mem`: ordinal initial segments
  and `ℵ₁.ord`.
* `ZFSet.exists_isClub_elementarySubstructure_hereditarilyLT`: a club of ordinals below `κ.ord`
  realized as initial segments `X ∩ κ.ord` by small elementary substructures `X ≺ H_θ`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapters 12 and 24
  (elementary substructures of `H(θ)`).
-/

public section

universe u

open FirstOrder Language Structure BoundedFormula Cardinal Order
open scoped Ordinal ZFSet

namespace FirstOrder.Language.ElementarySubstructure

variable {θ : Cardinal.{u}}

/-! ### Basic closure properties -/

/-- Every elementary substructure of a transitive set `M` contains `∅` (whenever `∅ ∈ M`). -/
theorem empty_mem {M : ZFSet.{u}} (X : Language.set.ElementarySubstructure M)
    (hM : M.IsTransitive) (h0 : (∅ : ZFSet.{u}) ∈ M) : (⟨∅, h0⟩ : M) ∈ X := by
  let φ : Language.set.BoundedFormula Empty 1 :=
    BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.emptyFormula
  have hφ (z : M) :
      φ.Realize (Subtype.val ∘ (Empty.elim : Empty → X))
        (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ↔ z.val = ∅ := by
    rw [Formula.boundedFormula_realize_relabel,
      show (Sum.elim (Subtype.val ∘ (Empty.elim : Empty → X))
          (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ∘ ![Sum.inr 0]) = ![z] from
        (FinVec.map_eq _ _).symm,
      hM.realize_emptyFormula]
    simp
  exact X.mem_of_unique_realize φ Empty.elim ![] ((hφ ⟨∅, h0⟩).2 rfl)
    fun z hz ↦ Subtype.ext ((hφ z).1 hz)

/-- Every elementary substructure of a transitive set `M` is closed under `insert` (for results
remaining in `M`). -/
theorem insert_mem {M : ZFSet.{u}} (X : Language.set.ElementarySubstructure M)
    (hM : M.IsTransitive) {a b : M} (ha : a ∈ X) (hb : b ∈ X)
    (hab : insert (a : ZFSet.{u}) (b : ZFSet.{u}) ∈ M) :
    (⟨insert (a : ZFSet.{u}) (b : ZFSet.{u}), hab⟩ : M) ∈ X := by
  let φ : Language.set.BoundedFormula (Fin 2) 1 :=
    ∀' (mem.boundedFormula₂ &1 &0 ⇔
      (&1 =' Term.var (Sum.inl 0) ⊔ mem.boundedFormula₂ &1 (Term.var (Sum.inl 1))))
  have hφ (z : M) : φ.Realize (Subtype.val ∘ (![⟨a, ha⟩, ⟨b, hb⟩] : Fin 2 → X))
      (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ↔ z.val = insert a.val b.val := by
    rw [show Subtype.val ∘ (![⟨a, ha⟩, ⟨b, hb⟩] : Fin 2 → X) = ![a, b] from
      (FinVec.map_eq _ _).symm]
    simp only [φ, realize_all, realize_iff, realize_sup, realize_rel₂, realize_bdEqual,
      ZFSet.relMap_mem_coe, Function.comp_apply, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Subtype.forall, Subtype.ext_iff]
    constructor
    · intro h
      ext t
      rw [ZFSet.mem_insert_iff]
      by_cases ht : t ∈ M
      · simpa [Fin.snoc] using h t ht
      · exact ⟨fun htz ↦ (ht (hM.mem_trans htz z.prop)).elim,
          fun ht' ↦ (ht (ht'.elim (· ▸ a.prop) (hM.mem_trans · b.prop))).elim⟩
    · intro hz t _
      simpa [Fin.snoc, ZFSet.mem_insert_iff] using
        (show t ∈ z.val ↔ t = a.val ∨ t ∈ b.val by rw [hz, ZFSet.mem_insert_iff])
  exact X.mem_of_unique_realize φ ![⟨a, ha⟩, ⟨b, hb⟩] ![] ((hφ ⟨_, hab⟩).2 rfl)
    fun z hz ↦ Subtype.ext ((hφ z).1 hz)

/-- Every natural number (as a von Neumann ordinal) belonging to a transitive set `M` belongs to
every elementary substructure of `M`. -/
theorem toZFSet_natCast_mem {M : ZFSet.{u}} (X : Language.set.ElementarySubstructure M)
    (hM : M.IsTransitive) (n : ℕ) (hn : (n : Ordinal.{u}).toZFSet ∈ M) :
    (⟨(n : Ordinal.{u}).toZFSet, hn⟩ : M) ∈ X := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, Ordinal.toZFSet_zero] using
      X.empty_mem hM (by simpa [Ordinal.toZFSet_zero] using hn)
  | succ n ih =>
    have hlt : (n : Ordinal.{u}).toZFSet ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_succ, Ordinal.toZFSet_mem_toZFSet_iff]
      exact Order.lt_succ _
    have hn' : (n : Ordinal.{u}).toZFSet ∈ M := hM.mem_trans hlt hn
    have hmem := X.insert_mem hM (ih hn') (ih hn')
      (by simpa [Nat.cast_succ, Ordinal.toZFSet_add_one] using hn)
    convert hmem using 1
    exact Subtype.ext (by simp [Nat.cast_succ, Ordinal.toZFSet_add_one])

/-- Whenever `ω` belongs to a transitive set `M`, every elementary substructure of `M` contains
`ω`. -/
theorem omega_mem {M : ZFSet.{u}} (X : Language.set.ElementarySubstructure M)
    (hM : M.IsTransitive) (hω : ZFSet.omega ∈ M) : (⟨ZFSet.omega, hω⟩ : M) ∈ X := by
  let φ : Language.set.BoundedFormula Empty 1 :=
    BoundedFormula.relabel (k := 0) ![Sum.inr 0] set.omegaFormula
  have hφ (z : M) :
      φ.Realize (Subtype.val ∘ (Empty.elim : Empty → X))
        (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ↔ z.val = ZFSet.omega := by
    rw [Formula.boundedFormula_realize_relabel,
      show (Sum.elim (Subtype.val ∘ (Empty.elim : Empty → X))
          (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ∘ ![Sum.inr 0]) = ![z] from
        (FinVec.map_eq _ _).symm,
      hM.realize_omegaFormula]
    simp
  exact X.mem_of_unique_realize φ Empty.elim ![] ((hφ ⟨ZFSet.omega, hω⟩).2 rfl)
    fun z hz ↦ Subtype.ext ((hφ z).1 hz)

/-- For an infinite cardinal `θ`, every elementary substructure of `H_θ` includes `ω`. -/
theorem omega_subset (X : Language.set.ElementarySubstructure (H_ θ)) (hθ : ℵ₀ ≤ θ) :
    (ZFSet.omega : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) := by
  intro x hx
  obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff.1 hx
  have hn : (n : Ordinal.{u}).toZFSet ∈ H_ θ :=
    ZFSet.toZFSet_mem_hereditarilyLT_iff.2
      ((Ordinal.natCast_lt_omega0 n).trans_le (Cardinal.omega0_le_ord.2 hθ))
  exact ⟨⟨_, hn⟩, X.toZFSet_natCast_mem (ZFSet.isTransitive_hereditarilyLT θ) n hn, rfl⟩

/-- For an uncountable cardinal `θ`, `ω` belongs to the image of every elementary substructure of
`H_θ`. -/
theorem omega_mem_image_val (X : Language.set.ElementarySubstructure (H_ θ)) (hθ : ℵ₀ < θ) :
    ZFSet.omega ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hω : ZFSet.omega ∈ H_ θ := by
    rw [← Ordinal.toZFSet_omega0, ZFSet.toZFSet_mem_hereditarilyLT_iff]
    exact Cardinal.omega0_lt_ord.2 hθ
  exact ⟨⟨ZFSet.omega, hω⟩, X.omega_mem (ZFSet.isTransitive_hereditarilyLT θ) hω, rfl⟩

/-- Every finite subset of an elementary substructure `X` of `H_θ` that belongs to `H_θ` is a
member of `X`. -/
theorem mem_of_finite_of_mem (X : Language.set.ElementarySubstructure (H_ θ)) {s : ZFSet.{u}}
    (hsH : s ∈ H_ θ) (hs : (s : Set ZFSet.{u}).Finite)
    (hsub : (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ))) :
    (⟨s, hsH⟩ : H_ θ) ∈ X :=
  ZFSet.induction_on_finite
    (p := fun s ↦ ∀ hsH : s ∈ H_ θ,
      (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) → (⟨s, hsH⟩ : H_ θ) ∈ X)
    hs (fun h0 _ ↦ X.empty_mem (ZFSet.isTransitive_hereditarilyLT θ) h0)
    (fun a t _ _ ih hmem hsub ↦ by
      obtain ⟨a', ha'X, ha'eq⟩ := hsub (ZFSet.mem_insert a t)
      have htH : t ∈ H_ θ :=
        ZFSet.mem_hereditarilyLT_of_subset (fun _ hz ↦ ZFSet.mem_insert_of_mem a hz) hmem
      have htX := ih htH fun _ hz ↦ hsub (ZFSet.mem_insert_of_mem a hz)
      have hres := X.insert_mem (ZFSet.isTransitive_hereditarilyLT θ) ha'X htX (ha'eq.symm ▸ hmem)
      exact (Subtype.ext (congrArg (insert · t) ha'eq) :
        (⟨insert a'.val t, _⟩ : H_ θ) = ⟨insert a t, hmem⟩) ▸ hres)
    hsH hsub

/-- For an infinite cardinal `θ`, every finite subset of an elementary substructure `X` of `H_θ`
belongs to the image of `X`. -/
theorem mem_image_val_of_finite (X : Language.set.ElementarySubstructure (H_ θ)) (hθ : ℵ₀ ≤ θ)
    {s : ZFSet.{u}} (hs : (s : Set ZFSet.{u}).Finite)
    (hsub : (s : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ))) :
    s ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hsH : s ∈ H_ θ :=
    ZFSet.mem_hereditarilyLT_of_subset_of_finite hθ
      (fun z hz ↦ by obtain ⟨a', -, rfl⟩ := hsub hz; exact a'.prop) hs
  exact ⟨⟨s, hsH⟩, X.mem_of_finite_of_mem hsH hs hsub, rfl⟩

/-- When `θ ≤ ℵ₀`, every elementary substructure of `H_θ` is the whole structure `H_θ`. -/
theorem eq_top_of_le_aleph0 (X : Language.set.ElementarySubstructure (H_ θ)) (hθ : θ ≤ ℵ₀) :
    X = ⊤ := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_top, iff_true]
  obtain ⟨y, hy⟩ := x
  induction y using ZFSet.inductionOn with
  | h y ih =>
    have hfin : (y : Set ZFSet.{u}).Finite :=
      ZFSet.finite_coe_iff_card_lt_aleph0.2 ((ZFSet.card_lt_of_mem_hereditarilyLT hy).trans_le hθ)
    refine X.mem_of_finite_of_mem hy hfin fun z hz ↦ ?_
    have hzH := (ZFSet.isTransitive_hereditarilyLT θ).mem_trans hz hy
    exact ⟨⟨z, hzH⟩, ih z hz hzH, rfl⟩

/-! ### Downward closure and ordinals -/

/-- Relabelling a `3`-variable formula `φ(a, b, c)` into a `BoundedFormula (Fin 1) 2` with
`a = &0`, `b = var (Sum.inl 0)`, `c = &1`. -/
private def relabel3 (φ : Language.set.Formula (Fin 3)) : Language.set.BoundedFormula (Fin 1) 2 :=
  BoundedFormula.relabel (k := 0) ![Sum.inr 0, Sum.inl 0, Sum.inr 1] φ

/-- Relabelling a `1`-variable formula `φ(a)` into a `BoundedFormula (Fin 1) 1` with `a = &0`. -/
private def relabel1 (φ : Language.set.Formula (Fin 1)) : Language.set.BoundedFormula (Fin 1) 1 :=
  BoundedFormula.relabel (k := 0) ![Sum.inr 0] φ

/-- The formula `∃ f, isSurjFuncFormula(w, x, f)` in parameter `x` and bound variable `w`. -/
private def hasSurjFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  (relabel3 set.isSurjFuncFormula).ex

/-- The formula `∃ f, isInjFuncFormula(w, y, f)` in parameter `y` and bound variable `w`. -/
private def hasInjFormula : Language.set.BoundedFormula (Fin 1) 1 :=
  (relabel3 set.isInjFuncFormula).ex

private theorem realize_relabel3_iff (φ : Language.set.Formula (Fin 3)) (x w f : H_ θ) :
    (relabel3 φ).Realize ![x] ![w, f] ↔ φ.Realize ![w, x, f] := by
  rw [relabel3, Formula.boundedFormula_realize_relabel]
  exact Iff.of_eq (congrArg φ.Realize (by funext i; fin_cases i <;> rfl))

private theorem realize_hasSurjFormula (x w : H_ θ) :
    hasSurjFormula.Realize ![x] ![w] ↔ ∃ f ∈ H_ θ, ZFSet.IsSurjFunc w.val x.val f := by
  simp [hasSurjFormula, realize_relabel3_iff,
    (ZFSet.isTransitive_hereditarilyLT θ).realize_isSurjFuncFormula]

private theorem realize_hasInjFormula (y w : H_ θ) :
    hasInjFormula.Realize ![y] ![w] ↔ ∃ f ∈ H_ θ, ZFSet.IsInjFunc w.val y.val f := by
  simp [hasInjFormula, realize_relabel3_iff,
    (ZFSet.isTransitive_hereditarilyLT θ).realize_isInjFuncFormula]

private theorem realize_relabel1_isOrdinal {x w : H_ θ} :
    (relabel1 set.isOrdinalFormula).Realize ![x] ![w] ↔ w.val.IsOrdinal := by
  have h : (relabel1 set.isOrdinalFormula).Realize ![x] ![w] ↔
      set.isOrdinalFormula.Realize ![w] := by
    rw [relabel1, Formula.boundedFormula_realize_relabel]
    exact Iff.of_eq (congrArg set.isOrdinalFormula.Realize (by funext i; fin_cases i; rfl))
  exact h.trans ((ZFSet.isTransitive_hereditarilyLT θ).realize_isOrdinalFormula ![w])

/-- A formula asserting that `z` is the least ordinal satisfying `ψ(p, z)` in `H_θ`. -/
private def isLeastOrdFormula (ψ : Language.set.BoundedFormula (Fin 1) 1) :
    Language.set.BoundedFormula (Fin 1) 1 :=
  relabel1 set.isOrdinalFormula ⊓ ψ ⊓ (∼(ψ.liftAt 1 0)).allMem &0

private theorem realize_isLeastOrdFormula {ψ : Language.set.BoundedFormula (Fin 1) 1}
    {P : H_ θ → H_ θ → Prop} (hψ : ∀ p w : H_ θ, ψ.Realize ![p] ![w] ↔ P p w) (p z : H_ θ) :
    (isLeastOrdFormula ψ).Realize ![p] ![z] ↔
      z.val.IsOrdinal ∧ P p z ∧ ∀ w : H_ θ, w.val ∈ z.val → ¬ P p w := by
  simp only [isLeastOrdFormula, realize_inf, realize_allMem, realize_not, ZFSet.relMap_mem_coe,
    realize_relabel1_isOrdinal, hψ, Matrix.cons_val_zero,
    BoundedFormula.realize_liftAt_one (Nat.zero_le 1), and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun w ↦
    imp_congr_right fun _ ↦ not_congr ?_
  have hidx : (Fin.snoc ![z] w ∘ fun i : Fin 1 ↦ if (i : ℕ) < 0 then Fin.castSucc i else i.succ) =
      ![w] := by
    funext i; fin_cases i; rfl
  rw [hidx]
  exact hψ p w

private theorem mem_of_isLeastOrd (X : Language.set.ElementarySubstructure (H_ θ))
    {ψ : Language.set.BoundedFormula (Fin 1) 1} {P : H_ θ → H_ θ → Prop}
    (hψ : ∀ p w : H_ θ, ψ.Realize ![p] ![w] ↔ P p w)
    {p : H_ θ} (hp : p ∈ X) {α : Ordinal.{u}} (hαH : α.toZFSet ∈ H_ θ)
    (hP : P p ⟨α.toZFSet, hαH⟩)
    (hmin : ∀ β < α, ∀ hβH : β.toZFSet ∈ H_ θ, ¬ P p ⟨β.toZFSet, hβH⟩) :
    (⟨α.toZFSet, hαH⟩ : H_ θ) ∈ X := by
  have hreal (z : H_ θ) : (isLeastOrdFormula ψ).Realize
      (Subtype.val ∘ (![⟨p, hp⟩] : Fin 1 → X))
      (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ↔
      z.val.IsOrdinal ∧ P p z ∧ ∀ w : H_ θ, w.val ∈ z.val → ¬ P p w := by
    have hv : Subtype.val ∘ (![⟨p, hp⟩] : Fin 1 → X) = ![p] := (FinVec.map_eq _ _).symm
    have hz : Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z = ![z] := by
      funext i; fin_cases i; rfl
    rw [hv, hz]
    exact realize_isLeastOrdFormula hψ p z
  refine X.mem_of_unique_realize (isLeastOrdFormula ψ) ![⟨p, hp⟩] ![] ?_ ?_
  · rw [hreal]
    refine ⟨ZFSet.isOrdinal_toZFSet α, hP, fun w hw ↦ ?_⟩
    obtain ⟨β, hβα, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hw
    exact fun hPw ↦ hmin β hβα (hβeq ▸ w.prop) (by convert hPw)
  · intro z hz
    rw [hreal] at hz
    rcases ZFSet.IsOrdinal.mem_trichotomous hz.1 (ZFSet.isOrdinal_toZFSet α) with hlt | heq | hgt
    · obtain ⟨β, hβα, hβeq⟩ := Ordinal.mem_toZFSet_iff.1 hlt
      exact (hmin β hβα (hβeq ▸ z.prop) (by convert hz.2.1)).elim
    · exact Subtype.ext heq
    · exact (hz.2.2 ⟨α.toZFSet, hαH⟩ hgt hP).elim

/-- Every elementary substructure `X` of `H_θ` containing `x` also contains the cardinal ordinal
`(card x).ord`. -/
theorem toZFSet_ord_card_mem (X : Language.set.ElementarySubstructure (H_ θ))
    {x : H_ θ} (hx : x ∈ X) :
    (⟨(ZFSet.card (x : ZFSet.{u})).ord.toZFSet,
      ZFSet.toZFSet_mem_hereditarilyLT_iff.2
        (ord_lt_ord.2 (ZFSet.card_lt_of_mem_hereditarilyLT x.prop))⟩ : H_ θ) ∈ X := by
  by_cases hθ : ℵ₀ ≤ θ
  · let α : Ordinal.{u} := (ZFSet.card (x : ZFSet.{u})).ord
    have hαH : α.toZFSet ∈ H_ θ :=
      ZFSet.toZFSet_mem_hereditarilyLT_iff.2
        (ord_lt_ord.2 (ZFSet.card_lt_of_mem_hereditarilyLT x.prop))
    obtain ⟨f₀, hf₀H, -, hf₀_surj⟩ :=
      (ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_iff hθ hαH x.prop).2
        (by rw [Ordinal.card_toZFSet, card_ord])
    refine mem_of_isLeastOrd X realize_hasSurjFormula hx hαH ⟨f₀, hf₀H, hf₀_surj⟩ ?_
    rintro β hβ _ ⟨f, -, hf⟩
    exact (lt_ord.1 hβ).not_ge (by simpa [Ordinal.card_toZFSet] using hf.card_le)
  · rw [X.eq_top_of_le_aleph0 (lt_of_not_ge hθ).le]
    exact mem_top _

/-- If `x` belongs to an elementary substructure `X` of `H_θ` and every ordinal below
`(card x).ord` belongs to `X`, then `x ⊆ X`. -/
theorem subset_of_forall_toZFSet_mem (X : Language.set.ElementarySubstructure (H_ θ))
    {x : H_ θ} (hx : x ∈ X)
    (hord : ∀ β < (ZFSet.card (x : ZFSet.{u})).ord, β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) := by
  have hT := ZFSet.isTransitive_hereditarilyLT θ
  by_cases hθ : ℵ₀ ≤ θ
  · let α : Ordinal.{u} := (ZFSet.card (x : ZFSet.{u})).ord
    have hαH : α.toZFSet ∈ H_ θ :=
      ZFSet.toZFSet_mem_hereditarilyLT_iff.2
        (ord_lt_ord.2 (ZFSet.card_lt_of_mem_hereditarilyLT x.prop))
    have hα_mem := X.toZFSet_ord_card_mem hx
    obtain ⟨f₀, hf₀H, -, hf₀_surj⟩ :=
      (ZFSet.exists_mem_hereditarilyLT_isInjFunc_and_isSurjFunc_iff hθ hαH x.prop).2
        (by rw [Ordinal.card_toZFSet, card_ord])
    have hv : Subtype.val ∘ (![⟨x, hx⟩] : Fin 1 → X) = ![x] := (FinVec.map_eq _ _).symm
    have hxs (g : H_ θ) : Fin.snoc (Subtype.val ∘ (![⟨⟨α.toZFSet, hαH⟩, hα_mem⟩] : Fin 1 → X)) g =
        ![⟨α.toZFSet, hαH⟩, g] := by funext i; fin_cases i <;> rfl
    have hex : ∃ f : H_ θ, (relabel3 set.isSurjFuncFormula).Realize
        (Subtype.val ∘ (![⟨x, hx⟩] : Fin 1 → X))
        (Fin.snoc (Subtype.val ∘ (![⟨⟨α.toZFSet, hαH⟩, hα_mem⟩] : Fin 1 → X)) f) := by
      refine ⟨⟨f₀, hf₀H⟩, ?_⟩
      rwa [hv, hxs, realize_relabel3_iff, hT.realize_isSurjFuncFormula]
    obtain ⟨f, hfX, hf⟩ :=
      X.exists_mem_realize (relabel3 set.isSurjFuncFormula) ![⟨x, hx⟩]
        ![⟨⟨α.toZFSet, hαH⟩, hα_mem⟩] hex
    have hf_surj : ZFSet.IsSurjFunc α.toZFSet x.val f.val := by
      rwa [hv, hxs, realize_relabel3_iff, hT.realize_isSurjFuncFormula] at hf
    intro y hy
    obtain ⟨a, haα, hay⟩ := hf_surj.exists_mem hy
    obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 haα
    obtain ⟨b, hbX, hbeq⟩ := hord β hβα
    let ψ : Language.set.BoundedFormula (Fin 2) 1 :=
      BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inr 0, Sum.inl 1] set.pairMemFormula
    have hψ (z : H_ θ) : ψ.Realize (Subtype.val ∘ (![⟨b, hbX⟩, ⟨f, hfX⟩] : Fin 2 → X))
        (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ↔ ZFSet.pair b.val z.val ∈ f.val := by
      rw [Formula.boundedFormula_realize_relabel,
        show (Sum.elim (Subtype.val ∘ (![⟨b, hbX⟩, ⟨f, hfX⟩] : Fin 2 → X))
            (Fin.snoc (Subtype.val ∘ (![] : Fin 0 → X)) z) ∘ ![Sum.inl 0, Sum.inr 0, Sum.inl 1]) =
          ![b, z, f] from (FinVec.map_eq _ _).symm,
        hT.realize_pairMemFormula]
      simp
    refine ⟨⟨y, hT.mem_trans hy x.prop⟩,
      X.mem_of_unique_realize ψ ![⟨b, hbX⟩, ⟨f, hfX⟩] ![]
        ((hψ ⟨y, hT.mem_trans hy x.prop⟩).2 (hbeq.symm ▸ hay))
        (fun z hz ↦ Subtype.ext (hf_surj.isFunc.eq_of_pair_mem (hbeq ▸ (hψ z).1 hz) hay)), rfl⟩
  · rw [X.eq_top_of_le_aleph0 (lt_of_not_ge hθ).le]
    exact fun y hy ↦ ⟨⟨y, hT.mem_trans hy x.prop⟩, mem_top _, rfl⟩

/-- Every countable member of an elementary substructure `X` of `H_θ` is included in `X`. -/
theorem subset_of_countable (X : Language.set.ElementarySubstructure (H_ θ)) {x : H_ θ} (hx : x ∈ X)
    (hxc : ((x : ZFSet.{u}) : Set ZFSet.{u}).Countable) :
    ((x : ZFSet.{u}) : Set ZFSet.{u}) ⊆ Subtype.val '' (X : Set (H_ θ)) :=
  X.subset_of_forall_toZFSet_mem hx fun β hβ ↦ by
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1
      (hβ.trans_le (Cardinal.ord_le_omega0.2 (ZFSet.countable_coe_iff_card_le_aleph0.1 hxc)))
    have hnH : (n : Ordinal.{u}).toZFSet ∈ H_ θ :=
      ZFSet.toZFSet_mem_hereditarilyLT_iff.2
        (hβ.trans (ord_lt_ord.2 (ZFSet.card_lt_of_mem_hereditarilyLT x.prop)))
    exact ⟨⟨_, hnH⟩, X.toZFSet_natCast_mem (ZFSet.isTransitive_hereditarilyLT θ) n hnH, rfl⟩

/-- If an elementary substructure `X` of `H_θ` contains every ordinal below `μ.ord` that lies in
`H_θ`, then the ordinals below `(Order.succ μ).ord` belonging to `X` form a lower set. -/
theorem isLowerSet_ordinals_lt_succ (X : Language.set.ElementarySubstructure (H_ θ))
    (μ : Cardinal.{u})
    (hμ : ∀ β < μ.ord, β.toZFSet ∈ H_ θ → β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    IsLowerSet {α : Ordinal.{u} |
      α < (Order.succ μ).ord ∧ α.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} := by
  rintro α₂ α₁ hle ⟨hα₂, hα₂X⟩
  refine ⟨hle.trans_lt hα₂, ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact hα₂X
  · obtain ⟨x, hxX, hxeq⟩ := hα₂X
    have hcard : ZFSet.card (x : ZFSet.{u}) ≤ μ := by
      rw [hxeq, Ordinal.card_toZFSet]
      exact Ordinal.card_le_iff.2 hα₂
    have hmem : α₁.toZFSet ∈ (x : ZFSet.{u}) :=
      hxeq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
    exact X.subset_of_forall_toZFSet_mem hxX
      (fun β hβ ↦ hμ β (hβ.trans_le (ord_le_ord.2 hcard))
        (ZFSet.toZFSet_mem_hereditarilyLT_iff.2
          (hβ.trans (ord_lt_ord.2 (ZFSet.card_lt_of_mem_hereditarilyLT x.prop))))) hmem

/-- The countable ordinals belonging to an elementary substructure `X` of `H_θ` form a lower
set. -/
theorem isLowerSet_countable_ordinals (X : Language.set.ElementarySubstructure (H_ θ)) :
    IsLowerSet {α : Ordinal.{u} |
      α < (ℵ₁ : Cardinal.{u}).ord ∧ α.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} := by
  rw [← Cardinal.succ_aleph0]
  refine X.isLowerSet_ordinals_lt_succ ℵ₀ fun β hβ hβH ↦ ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (ord_aleph0 ▸ hβ)
  exact ⟨⟨_, hβH⟩, X.toZFSet_natCast_mem (ZFSet.isTransitive_hereditarilyLT θ) n hβH, rfl⟩

/-- Whenever `ℵ₁ < θ`, every elementary substructure of `H_θ` contains `ℵ₁.ord`. -/
theorem toZFSet_ord_aleph_one_mem (X : Language.set.ElementarySubstructure (H_ θ))
    (hθ : (ℵ₁ : Cardinal.{u}) < θ) :
    (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ Subtype.val '' (X : Set (H_ θ)) := by
  have hθ0 : ℵ₀ < θ := Cardinal.aleph0_lt_aleph_one.trans hθ
  have hωH : ZFSet.omega ∈ H_ θ := by
    rw [← Ordinal.toZFSet_omega0, ZFSet.toZFSet_mem_hereditarilyLT_iff]
    exact Cardinal.omega0_lt_ord.2 hθ0
  have hωX := X.omega_mem (ZFSet.isTransitive_hereditarilyLT θ) hωH
  have h1H : (ℵ₁ : Cardinal.{u}).ord.toZFSet ∈ H_ θ :=
    ZFSet.toZFSet_mem_hereditarilyLT_iff.2 (ord_lt_ord.2 hθ)
  have hcard_ω : ZFSet.card ZFSet.omega = ℵ₀ := by
    rw [← Ordinal.toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]
  refine ⟨⟨_, h1H⟩, mem_of_isLeastOrd X
    (ψ := ∼hasInjFormula) (P := fun p w ↦ ¬ ∃ f ∈ H_ θ, ZFSet.IsInjFunc w.val p.val f)
    (fun p w ↦ by simp [realize_hasInjFormula]) hωX h1H ?_ ?_, rfl⟩
  · rw [ZFSet.exists_mem_hereditarilyLT_isInjFunc_iff hθ0.le h1H hωH,
      Ordinal.card_toZFSet, card_ord, hcard_ω]
    exact Cardinal.aleph0_lt_aleph_one.not_ge
  · intro β hβ hβH
    rw [not_not, ZFSet.exists_mem_hereditarilyLT_isInjFunc_iff hθ0.le hβH hωH,
      Ordinal.card_toZFSet, hcard_ω]
    exact Cardinal.lt_aleph_one_iff.1 (lt_ord.1 hβ)

end FirstOrder.Language.ElementarySubstructure

namespace ZFSet

variable {θ : Cardinal.{u}}

/-! ### A club of ordinals realized as initial segments by elementary substructures -/

/-- The supremum of the successors of ranks below `κ.ord` of elements of `X`. -/
private noncomputable def supOrdBelow (κ : Cardinal.{u})
    (X : Language.set.ElementarySubstructure (H_ θ)) : Ordinal.{u} :=
  ⨆ x : X, if rank (x.val : ZFSet.{u}) < κ.ord then Order.succ (rank (x.val : ZFSet.{u})) else 0

private theorem lt_supOrdBelow {κ : Cardinal.{u}}
    {X : Language.set.ElementarySubstructure (H_ θ)} {β : Ordinal.{u}}
    (hβ : β < κ.ord) (hβX : β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))) :
    β < supOrdBelow κ X := by
  obtain ⟨x, hxX, hxeq⟩ := hβX
  have hr : rank (x : ZFSet.{u}) = β := by rw [hxeq, Ordinal.rank_toZFSet]
  refine (Order.lt_succ β).trans_le ?_
  calc Order.succ β
      = (if rank (x : ZFSet.{u}) < κ.ord then Order.succ (rank (x : ZFSet.{u})) else 0) := by
        simp [hr, hβ]
    _ ≤ supOrdBelow κ X := le_ciSup Ordinal.bddAbove_of_small (⟨x, hxX⟩ : X)

private theorem supOrdBelow_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Language.set.ElementarySubstructure (H_ θ)}
    (hX : #X < Cardinal.lift.{u + 1} κ) : supOrdBelow κ X < κ.ord := by
  refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun x ↦ ?_
  · rw [← Ordinal.lift_cof, hκ.cof_ord, Cardinal.lift_id'.{u, u + 1}]
    exact hX
  · split_ifs with h
    · exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt h
    · exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).pos

private noncomputable def nextElementaryStep {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ)
    (X : Language.set.ElementarySubstructure (H_ θ)) (hX : #X < Cardinal.lift.{u + 1} κ)
    (ξ : Ordinal.{u}) (hξ : ξ < κ.ord) :
    {X' : Language.set.ElementarySubstructure (H_ θ) //
      X ≤ X' ∧ #X' < Cardinal.lift.{u + 1} κ ∧
      ∀ β < max (Order.succ (supOrdBelow κ X)) (Order.succ ξ),
        β.toZFSet ∈ Subtype.val '' (X' : Set (H_ θ))} := by
  let γ : Ordinal.{u} := max (Order.succ (supOrdBelow κ X)) (Order.succ ξ)
  have hγ_lt : γ < κ.ord :=
    max_lt ((Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt (supOrdBelow_lt hκ hX))
      ((Cardinal.isSuccLimit_ord hκ.aleph0_le).succ_lt hξ)
  let B : Set (H_ θ) := Subtype.val ⁻¹' (γ.toZFSet : Set ZFSet.{u})
  have hB_card : #B < Cardinal.lift.{u + 1} κ :=
    (Cardinal.mk_preimage_of_injective Subtype.val (γ.toZFSet : Set ZFSet.{u})
      Subtype.val_injective).trans_lt (by
        rw [SetLike.coe_sort_coe, cardinalMk_coe_sort, Ordinal.card_toZFSet]
        exact Cardinal.lift_lt.2 (lt_ord.1 hγ_lt))
  let A : Set (H_ θ) := (X : Set (H_ θ)) ∪ B
  have hA_card : #A < Cardinal.lift.{u + 1} κ :=
    (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (aleph0_le_lift.2 hκ.aleph0_le) hX hB_card)
  have hex := FirstOrder.Language.exists_elementarySubstructure_card_le (L := Language.set) A
  let X' := Classical.choose hex
  have hX' := Classical.choose_spec hex
  refine ⟨X', fun x hx ↦ hX'.1 (.inl hx), ?_, fun β hβ ↦ ?_⟩
  · exact hX'.2.trans_lt (max_lt hA_card (Cardinal.aleph0_lt_lift.2 hκ'))
  · have hβH : β.toZFSet ∈ H_ θ :=
      toZFSet_mem_hereditarilyLT_iff.2 (hβ.trans (hγ_lt.trans_le (ord_le_ord.2 hκθ)))
    exact ⟨⟨β.toZFSet, hβH⟩, hX'.1 (.inr (Ordinal.toZFSet_mem_toZFSet_iff.2 hβ)), rfl⟩

/-- The `Ordinal`-indexed chain of elementary substructures of `H_θ` built by iterating
`nextElementaryStep` and taking unions at limit ordinals. -/
private noncomputable def elemChain {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ)) :
    Ordinal.{u} → Language.set.ElementarySubstructure (H_ θ) := fun o ↦
  letI := Classical.propDecidable
  Ordinal.limitRecOn o X₀
    (fun ξ X ↦ if h : ξ < κ.ord ∧ #X < Cardinal.lift.{u + 1} κ then
        (nextElementaryStep hκ hκ' hκθ X h.2 ξ h.1).val
      else X)
    (fun o _ f ↦ if h : Nonempty (Set.Iio o) ∧
          Directed (· ≤ ·) (fun i : Set.Iio o ↦ f i.val i.property) then
        letI := h.1
        ElementarySubstructure.iSup (fun i : Set.Iio o ↦ f i.val i.property) h.2
      else ⊤)

private theorem elemChain_add_one {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ))
    {ξ : Ordinal.{u}} (hξ : ξ < κ.ord)
    (hcard : #(elemChain hκ hκ' hκθ X₀ ξ) < Cardinal.lift.{u + 1} κ) :
    elemChain hκ hκ' hκθ X₀ (ξ + 1) =
      (nextElementaryStep hκ hκ' hκθ (elemChain hκ hκ' hκθ X₀ ξ) hcard ξ hξ).val := by
  unfold elemChain
  rw [Ordinal.limitRecOn_add_one]
  exact dite_eq_left ⟨hξ, hcard⟩

private theorem elemChain_limit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) (X₀ : Language.set.ElementarySubstructure (H_ θ))
    {o : Ordinal.{u}} (hlim : Order.IsSuccLimit o)
    (hdir : Directed (· ≤ ·) (fun i : Set.Iio o ↦ elemChain hκ hκ' hκθ X₀ i.val)) :
    haveI : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
    elemChain hκ hκ' hκθ X₀ o =
      ElementarySubstructure.iSup (fun i : Set.Iio o ↦ elemChain hκ hκ' hκθ X₀ i.val) hdir := by
  have hne : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
  unfold elemChain
  rw [Ordinal.limitRecOn_limit o _ _ _ hlim]
  exact dite_eq_left ⟨hne, hdir⟩

private theorem directed_elemChain {o : Ordinal.{u}}
    (C : Ordinal.{u} → Language.set.ElementarySubstructure (H_ θ))
    (hmono : ∀ η < o, ∀ ξ < η, C ξ ≤ C η) :
    Directed (· ≤ ·) (fun i : Set.Iio o ↦ C i.val) :=
  (monotone_iff_forall_lt (f := fun i : Set.Iio o ↦ C i.val)
    |>.2 fun _ j hij ↦ hmono _ j.property _ hij).directed_le

private theorem elemChain_spec {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) {o : Ordinal.{u}} (ho : o < κ.ord) :
    a ∈ elemChain hκ hκ' hκθ X₀ o ∧ #(elemChain hκ hκ' hκθ X₀ o) < Cardinal.lift.{u + 1} κ ∧
      ∀ η < o, elemChain hκ hκ' hκθ X₀ η ≤ elemChain hκ hκ' hκθ X₀ o := by
  induction o using Ordinal.limitRecOn with
  | zero =>
    refine ⟨by simpa [elemChain] using ha₀, by simpa [elemChain] using hX₀,
      fun _ h ↦ (not_lt_bot h).elim⟩
  | add_one ξ ih =>
    have hξ : ξ < κ.ord := (Order.lt_succ ξ).trans ho
    obtain ⟨haξ, hcardξ, hmonoξ⟩ := ih hξ
    rw [elemChain_add_one hκ hκ' hκθ X₀ hξ hcardξ]
    have hprop := (nextElementaryStep hκ hκ' hκθ (elemChain hκ hκ' hκθ X₀ ξ) hcardξ ξ hξ).prop
    refine ⟨hprop.1 haξ, hprop.2.1, fun η hη ↦ ?_⟩
    rcases (Order.lt_succ_iff.1 hη).eq_or_lt with rfl | hlt
    · exact hprop.1
    · exact (hmonoξ η hlt).trans hprop.1
  | limit o hlim ih =>
    have : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
    have hdir := directed_elemChain (elemChain hκ hκ' hκθ X₀) fun η hη ↦ (ih η hη (hη.trans ho)).2.2
    rw [elemChain_limit hκ hκ' hκθ X₀ hlim hdir]
    refine ⟨(ElementarySubstructure.mem_iSup _ hdir).2
        ⟨⟨0, hlim.pos⟩, (ih 0 hlim.pos (hlim.pos.trans ho)).1⟩, ?_,
      fun η hη ↦ ElementarySubstructure.le_iSup _ hdir ⟨η, hη⟩⟩
    have hι : #(Set.Iio o) < Cardinal.lift.{u + 1} κ := by
      rw [Ordinal.cardinalMk_Iio]
      exact Cardinal.lift_lt.2 (lt_ord.1 ho)
    exact (ElementarySubstructure.mk_iSup_lt_iff_forall hdir hκ.lift hι).2
      fun i ↦ (ih i.val i.property (i.property.trans ho)).2.1

private theorem mem_elemChain_of_isSuccLimit {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) {o : Ordinal.{u}}
    (ho : o < κ.ord) (hlim : Order.IsSuccLimit o) {x : H_ θ}
    (hx : x ∈ elemChain hκ hκ' hκθ X₀ o) :
    ∃ η < o, x ∈ elemChain hκ hκ' hκθ X₀ η := by
  have : Nonempty (Set.Iio o) := ⟨⟨0, hlim.pos⟩⟩
  have hdir := directed_elemChain (elemChain hκ hκ' hκθ X₀) fun η hη ↦
    (elemChain_spec hκ hκ' hκθ ha₀ hX₀ (hη.trans ho)).2.2
  rw [elemChain_limit hκ hκ' hκθ X₀ hlim hdir] at hx
  obtain ⟨⟨η, hη⟩, hηx⟩ := (ElementarySubstructure.mem_iSup _ hdir).1 hx
  exact ⟨η, hη, hηx⟩

private theorem toZFSet_mem_elemChain_of_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ)
    (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) {η ξ β : Ordinal.{u}}
    (hηξ : η < ξ) (hξ : ξ < κ.ord)
    (hβ : β < max (Order.succ (supOrdBelow κ (elemChain hκ hκ' hκθ X₀ η))) (Order.succ η)) :
    β.toZFSet ∈ Subtype.val '' (elemChain hκ hκ' hκθ X₀ ξ : Set (H_ θ)) := by
  have hη : η < κ.ord := hηξ.trans hξ
  have hcardη := (elemChain_spec hκ hκ' hκθ ha₀ hX₀ hη).2.1
  have hstep := elemChain_add_one hκ hκ' hκθ X₀ hη hcardη
  obtain ⟨y, hy, hyeq⟩ :=
    (nextElementaryStep hκ hκ' hκθ (elemChain hκ hκ' hκθ X₀ η) hcardη η hη).prop.2.2 β hβ
  have hmono : elemChain hκ hκ' hκθ X₀ (η + 1) ≤ elemChain hκ hκ' hκθ X₀ ξ :=
    map_le_of_lt_imp_le_of_le ((elemChain_spec hκ hκ' hκθ ha₀ hX₀ hξ).2.2 _)
      (Order.succ_le_of_lt hηξ)
  exact ⟨y, hmono (hstep.symm ▸ hy), hyeq⟩

private theorem isNormal_supOrdBelow_elemChain {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ) {a : H_ θ} {X₀ : Language.set.ElementarySubstructure (H_ θ)}
    (ha₀ : a ∈ X₀) (hX₀ : #X₀ < Cardinal.lift.{u + 1} κ) :
    Order.IsNormal (fun ξ : Set.Iio κ.ord ↦
      (⟨supOrdBelow κ (elemChain hκ hκ' hκθ X₀ ξ.val),
        supOrdBelow_lt hκ (elemChain_spec hκ hκ' hκθ ha₀ hX₀ ξ.property).2.1⟩ :
          Set.Iio κ.ord)) := by
  rw [Order.isNormal_iff]
  refine ⟨fun η ξ hlt ↦ ?_, fun o ho b hb ↦ ?_⟩
  · have hcardη := (elemChain_spec hκ hκ' hκθ ha₀ hX₀ η.property).2.1
    exact lt_supOrdBelow (supOrdBelow_lt hκ hcardη)
      (toZFSet_mem_elemChain_of_lt hκ hκ' hκθ ha₀ hX₀ hlt ξ.property
        (lt_of_lt_of_le (Order.lt_succ _) (le_max_left _ _)))
  · have : Nonempty (elemChain hκ hκ' hκθ X₀ o.val) :=
      ⟨⟨a, (elemChain_spec hκ hκ' hκθ ha₀ hX₀ o.property).1⟩⟩
    refine Subtype.mk_le_mk.2 (ciSup_le fun x ↦ ?_)
    obtain ⟨η, hηo, hηx⟩ :=
      mem_elemChain_of_isSuccLimit hκ hκ' hκθ ha₀ hX₀ o.property (ho.subtypeVal (.Iio _)) x.prop
    exact (le_ciSup Ordinal.bddAbove_of_small (⟨x.val, hηx⟩ : elemChain hκ hκ' hκθ X₀ η)).trans
      (Subtype.mk_le_mk.1 (hb ⟨η, hηo.trans o.property⟩ hηo))

/-- For a regular uncountable cardinal `κ ≤ θ` and `a ∈ H_θ`, the ordinals `α < κ.ord` realized
as `{β < κ.ord | β.toZFSet ∈ X}` for some elementary substructure `X` of `H_θ` containing `a` and
of cardinality below `κ` include a closed unbounded subset of `Set.Iio κ.ord`. -/
theorem exists_isClub_elementarySubstructure_hereditarilyLT {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hκ' : ℵ₀ < κ) (hκθ : κ ≤ θ) (a : H_ θ) :
    ∃ C : Set (Set.Iio κ.ord), IsClub C ∧ ∀ α ∈ C,
      ∃ X : Language.set.ElementarySubstructure (H_ θ),
        a ∈ X ∧ #X < Cardinal.lift.{u + 1} κ ∧
        {β : Ordinal.{u} | β < κ.ord ∧ β.toZFSet ∈ Subtype.val '' (X : Set (H_ θ))} =
          Set.Iio α.val := by
  have h0_ex :=
    FirstOrder.Language.exists_elementarySubstructure_card_le (L := Language.set) ({a} : Set (H_ θ))
  let X₀ : Language.set.ElementarySubstructure (H_ θ) := Classical.choose h0_ex
  have hX₀ := Classical.choose_spec h0_ex
  have ha₀ : a ∈ X₀ := hX₀.1 (Set.mem_singleton a)
  have hω_lt : (ℵ₀ : Cardinal.{u + 1}) < Cardinal.lift.{u + 1} κ :=
    Cardinal.aleph0_lt_lift.2 hκ'
  have h1_lt : (1 : Cardinal.{u + 1}) < Cardinal.lift.{u + 1} κ :=
    Cardinal.one_lt_aleph0.trans hω_lt
  have hX₀_card : #X₀ < Cardinal.lift.{u + 1} κ :=
    hX₀.2.trans_lt (max_lt (by rwa [mk_singleton]) hω_lt)
  let chain := elemChain hκ hκ' hκθ X₀
  let f : Set.Iio κ.ord → Set.Iio κ.ord := fun ξ ↦
    ⟨supOrdBelow κ (chain ξ.val),
      supOrdBelow_lt hκ (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card ξ.property).2.1⟩
  have hf_normal : Order.IsNormal f := isNormal_supOrdBelow_elemChain hκ hκ' hκθ ha₀ hX₀_card
  have hcof : Order.cof (Set.Iio κ.ord) ≠ (ℵ₀ : Cardinal.{u + 1}) := by
    rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, hκ.cof_ord, ← Cardinal.lift_aleph0.{u + 1, u}]
    exact (Cardinal.lift_lt.2 hκ').ne'
  refine ⟨f.fixedPoints, hf_normal.isClub_fixedPoints hcof, fun α hα ↦ ?_⟩
  refine ⟨chain α.val, (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card α.property).1,
    (elemChain_spec hκ hκ' hκθ ha₀ hX₀_card α.property).2.1, ?_⟩
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  exact ⟨fun ⟨hβκ, hβX⟩ ↦ (lt_supOrdBelow hβκ hβX).trans_eq (congrArg Subtype.val hα),
    fun hβα ↦ ⟨hβα.trans α.property,
      toZFSet_mem_elemChain_of_lt hκ hκ' hκθ ha₀ hX₀_card hβα α.property
        (lt_of_lt_of_le (Order.lt_succ β) (le_max_right _ _))⟩⟩

end ZFSet
