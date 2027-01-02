/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CharacterFrame.Ampleness
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The ample refinement of a character frame

Given a character frame `F` whose active lattices all have finite index in `ℤ^T`, its *index pair*
(`CharacterFrame.indexPair`) records the maximum index of an active lattice together with the
number of distinct active sets attaining it (taking `(0, 0)` when `X` is empty).

This file proves:

* `CharacterFrame.exists_ray_indexPair_lt`: if every active lattice has finite index and at least
  one is proper, then some ray strictly lowers the index pair (ordered lexicographically) along
  every subdivision.
* `CharacterFrame.exists_ample_refinement`: over any set of points `X`, with values in a linearly
  ordered `ℚ`-vector space `Γ`, every anchored frame `F₀` with bounds and finitely many axes
  admits, for every finite set of comparisons `D ⊆ ℤ^J`, a refinement `F` with bounds that refines
  the comparisons of `D` over `F₀` and has an ample degree.
-/

public section

namespace TauCeti

namespace CharacterFrame

variable {X J T Γ : Type*}

section IndexPair

variable [Fintype J] [Fintype T] [AddCommGroup Γ]

/-- The finite set of active sets occurring at points of `X`. -/
noncomputable def activeSets (F : CharacterFrame X J T Γ) (v : X → J → Γ) :
    Finset (Finset (J ⊕ T)) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ x : X, ∀ i, i ∈ S ↔ F.IsActive v x i

lemma mem_activeSets_iff (F : CharacterFrame X J T Γ) (v : X → J → Γ) (S : Finset (J ⊕ T)) :
    S ∈ F.activeSets v ↔ ∃ x : X, ∀ i, i ∈ S ↔ F.IsActive v x i := by
  classical
  simp [activeSets]

/-- The largest index of an active lattice of `F` (`0` if `X` is empty). -/
noncomputable def maxIndex [DecidableEq T] (F : CharacterFrame X J T Γ) (v : X → J → Γ) : ℕ :=
  (F.activeSets v).sup fun S ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index

/-- The number of distinct active sets attaining `maxIndex F v` (`0` if `X` is empty). -/
noncomputable def countMaxIndex [DecidableEq T] (F : CharacterFrame X J T Γ) (v : X → J → Γ) :
    ℕ := by
  classical
  exact ((F.activeSets v).filter fun S : Finset (J ⊕ T) ↦
    (F.activeLatticeAt (S : Set (J ⊕ T))).index = F.maxIndex v).card

/-- The *index pair* `(maxIndex, countMaxIndex)` of a character frame. -/
noncomputable def indexPair [DecidableEq T] (F : CharacterFrame X J T Γ) (v : X → J → Γ) :
    ℕ × ℕ :=
  (F.maxIndex v, F.countMaxIndex v)

lemma indexPair_def [DecidableEq T] (F : CharacterFrame X J T Γ) (v : X → J → Γ) :
    F.indexPair v = (F.maxIndex v, F.countMaxIndex v) := (rfl)

omit [Fintype J] in
private lemma activeLattice_eq_activeLatticeAt [DecidableEq T] (F : CharacterFrame X J T Γ)
    (v : X → J → Γ) {x : X} {S : Finset (J ⊕ T)} (hS : ∀ i, i ∈ S ↔ F.IsActive v x i) :
    F.activeLattice v x = F.activeLatticeAt (S : Set (J ⊕ T)) := by
  rw [activeLattice_def]
  congr 1; ext i; exact (hS i).symm

/-- A nontrivial finite abelian group admits a surjective homomorphism onto `ZMod q` for some
`q > 1`. -/
private lemma exists_surjective_zmod_of_nontrivial (G : Type*) [AddCommGroup G] [Finite G]
    [Nontrivial G] : ∃ (q : ℕ), 1 < q ∧ ∃ φ : G →+ ZMod q, Function.Surjective φ := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton (DFinsupp fun i : ι ↦ ZMod (n i)) := ⟨fun a b ↦ by
      apply DFinsupp.ext; intro i; exact (h.false i).elim⟩
    exact not_subsingleton G e.subsingleton
  obtain ⟨i₀⟩ := hne
  refine ⟨n i₀, hn i₀, (DirectSum.component ℤ ι (fun i ↦ ZMod (n i)) i₀).toAddMonoidHom.comp
    e.toAddMonoidHom, ?_⟩
  intro z
  refine ⟨e.symm (DirectSum.of (fun i ↦ ZMod (n i)) i₀ z), ?_⟩
  change DirectSum.component ℤ ι (fun i ↦ ZMod (n i)) i₀
    (e (e.symm (DirectSum.of (fun i ↦ ZMod (n i)) i₀ z))) = z
  rw [e.apply_symm_apply, ← DirectSum.lof_eq_of ℤ, DirectSum.component.of, dite_eq_left rfl]

private lemma height_sum_eq_zero_of_not_isActive_none [DecidableEq T]
    {F' : CharacterFrame X J (Option T) Γ} {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    {ray : Ray T} (hsub : F'.IsSubdivision F v ray) {y : X}
    (hinact : ¬ F'.IsActive v y (.inr none)) {coeff : J ⊕ T → ℤ}
    (hsupp : ∀ i, ¬ F.IsActive v y i → coeff i = 0) :
    ray.height (∑ i, coeff i • F'.char (i.map id some)) = 0 := by
  obtain ⟨_, hh_eq, _, _, hnone_of, _⟩ := (isSubdivision_iff F' F v ray).1 hsub
  simp only [map_sum, map_zsmul, hh_eq, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : F.IsActive v y i
  · have hrem0 : ray.remainder F i = 0 := by
      by_contra hne
      exact hinact (hnone_of y ⟨i, hi, lt_of_le_of_ne (ray.remainder_nonneg F i) (Ne.symm hne)⟩)
    simp [hrem0]
  · simp [hsupp i hi]

omit [Fintype J] in
/-- If `c'|_T ∈ L_y` and `|height c'| < q`, then `c' ∈ L'_y`, and `height c' = 0` unless `∗` is
active at `y`. -/
private lemma mem_activeLattice_of_height_lt [DecidableEq T] [Finite J]
    {F' : CharacterFrame X J (Option T) Γ}
    {F : CharacterFrame X J T Γ} {v : X → J → Γ} {ray : Ray T}
    (hsub : F'.IsSubdivision F v ray) {y : X} {c' : Option T → ℤ}
    (hproj : (fun t ↦ c' (some t)) ∈ F.activeLattice v y)
    (hh : |ray.height c'| < (ray.q : ℤ)) :
    c' ∈ F'.activeLattice v y ∧ (¬ F'.IsActive v y (.inr none) → ray.height c' = 0) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨hdeg, _, hstay, _, _, _⟩ := (isSubdivision_iff F' F v ray).1 hsub
  let Sy : Finset (J ⊕ T) := Finset.univ.filter fun i ↦ F.IsActive v y i
  obtain ⟨coeff, hsupp, hsum⟩ := (F.mem_activeLatticeAt_finset_iff Sy _).1
    ((F.activeLattice_eq_activeLatticeAt v (x := y) (S := Sy) (by simp [Sy])) ▸ hproj)
  let ℓ : Option T → ℤ := ∑ i, coeff i • F'.char (i.map id some)
  have hℓ_mem : ℓ ∈ F'.activeLattice v y := sum_mem fun i _ ↦ by
    by_cases hi : i ∈ Sy
    · exact zsmul_mem (F'.mem_activeLattice_of_isActive v (hstay y i (Finset.mem_filter.1 hi).2)) _
    · simp [hsupp i hi]
  have hc'_eq : c' = ℓ + ((c' - ℓ) none) • Pi.single none 1 := by
    funext t'
    cases t' with
    | some t =>
      have h1 := congrFun hsum t
      have hℓt : ℓ (some t) = ∑ i, coeff i * F.char i t := by
        simp only [ℓ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [hdeg, Pi.single_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Option.some_ne_none t), mul_zero, add_zero, hℓt, h1]
    | none => simp
  have hnu_zero : ¬ F'.IsActive v y (.inr none) → (c' - ℓ) none = 0 := fun hinact ↦ by
    have hℓ_h := height_sum_eq_zero_of_not_isActive_none hsub hinact fun i hi ↦
      hsupp i (by simpa [Sy] using hi)
    have hc'_h : ray.height c' = -(ray.q : ℤ) * (c' - ℓ) none := by
      conv_lhs => rw [hc'_eq]
      rw [map_add, hℓ_h, zero_add, map_zsmul, Ray.height_single_none, smul_eq_mul]; ring
    rw [hc'_h, abs_mul, abs_neg, abs_of_pos ray.q_int_pos] at hh
    by_contra hne; have := Int.one_le_abs hne; nlinarith [ray.q_int_pos]
  refine ⟨?_, fun hinact ↦ ?_⟩
  · by_cases hact : F'.IsActive v y (.inr none)
    · rw [hc'_eq, ← char_inr F' none]
      exact add_mem hℓ_mem (zsmul_mem (F'.mem_activeLattice_of_isActive v hact) _)
    · rw [hc'_eq, hnu_zero hact, zero_smul, add_zero]; exact hℓ_mem
  · rw [hc'_eq, hnu_zero hinact, zero_smul, add_zero]
    exact height_sum_eq_zero_of_not_isActive_none hsub hinact fun i hi ↦
      hsupp i (by simpa [Sy] using hi)

omit [Fintype J] in
private lemma exists_height_rep [DecidableEq T]
    {F' : CharacterFrame X J (Option T) Γ} {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    {ray : Ray T} (hsub : F'.IsSubdivision F v ray) {y : X} {b : J ⊕ T}
    (hb_pos : 0 < ray.remainder F b) (hb_act : F'.IsActive v y (b.map id some))
    (α : (Option T → ℤ) ⧸ F'.activeLattice v y) :
    ∃ c' : Option T → ℤ, QuotientAddGroup.mk c' = α ∧
      0 ≤ ray.height c' ∧ ray.height c' < ray.remainder F b := by
  have hh_eq := ((isSubdivision_iff F' F v ray).1 hsub).2.1 b
  induction α using QuotientAddGroup.induction_on with
  | H a' =>
    let m : ℤ := ray.height a' / ray.remainder F b
    let c' : Option T → ℤ := a' - m • F'.char (b.map id some)
    refine ⟨c', ?_, ?_, ?_⟩
    · rw [QuotientAddGroup.eq]
      have : -c' + a' = m • F'.char (b.map id some) := by dsimp only [c']; abel
      rw [this]; exact zsmul_mem (F'.mem_activeLattice_of_isActive v hb_act) _
    · simp only [c', map_sub, map_zsmul, hh_eq, smul_eq_mul]
      have := Int.mul_ediv_add_emod (ray.height a') (ray.remainder F b)
      have := Int.emod_nonneg (ray.height a') hb_pos.ne'; linarith
    · simp only [c', map_sub, map_zsmul, hh_eq, smul_eq_mul]
      have := Int.mul_ediv_add_emod (ray.height a') (ray.remainder F b)
      have := Int.emod_lt_of_pos (ray.height a') hb_pos; linarith

omit [Fintype J] in
/-- Along a subdivision with `r t < q` for all `t`, every active lattice index does not grow, and
equality forces `∗` to be active. -/
private lemma index_le_and_active_of_eq [DecidableEq T] [Finite J]
    {F' : CharacterFrame X J (Option T) Γ}
    {F : CharacterFrame X J T Γ} {v : X → J → Γ} {ray : Ray T}
    (hsub : F'.IsSubdivision F v ray) (hr_lt : ∀ t, ray.r t < (ray.q : ℤ))
    (y : X) (hfin : (F.activeLattice v y).index ≠ 0) :
    (F'.activeLattice v y).index ≤ (F.activeLattice v y).index ∧
      ((F'.activeLattice v y).index = (F.activeLattice v y).index →
        F'.IsActive v y (.inr none)) := by
  have : (F.activeLattice v y).FiniteIndex := ⟨hfin⟩
  have : Finite ((T → ℤ) ⧸ F.activeLattice v y) := AddSubgroup.finite_quotient_of_finiteIndex
  obtain ⟨_, hh_eq, _, hex_act, _, _⟩ := (isSubdivision_iff F' F v ray).1 hsub
  obtain ⟨b, hb_pos, hb_act⟩ := hex_act y
  have hh_lt : ray.remainder F b < (ray.q : ℤ) := ray.remainder_lt_of_r_lt F hr_lt b
  let rep (α : (Option T → ℤ) ⧸ F'.activeLattice v y) : Option T → ℤ :=
    (exists_height_rep hsub hb_pos hb_act α).choose
  have hrep_spec (α) := (exists_height_rep hsub hb_pos hb_act α).choose_spec
  let φ : ((Option T → ℤ) ⧸ F'.activeLattice v y) → ((T → ℤ) ⧸ F.activeLattice v y) :=
    fun α ↦ QuotientAddGroup.mk fun t ↦ rep α (some t)
  have hφ_inj : Function.Injective φ := fun α₁ α₂ heq ↦ by
    have hproj : (fun t ↦ (rep α₂ - rep α₁) (some t)) ∈ F.activeLattice v y := by
      have := QuotientAddGroup.eq.1 heq
      have hsub_eq : -(fun t ↦ rep α₁ (some t)) + (fun t ↦ rep α₂ (some t)) =
          fun t ↦ (rep α₂ - rep α₁) (some t) := by ext t; simp [sub_eq_add_neg, add_comm]
      rwa [hsub_eq] at this
    have habs : |ray.height (rep α₂ - rep α₁)| < (ray.q : ℤ) := by
      rw [map_sub, abs_lt]
      have h1 : 0 ≤ ray.height (rep α₁) ∧ ray.height (rep α₁) < ray.remainder F b :=
        (hrep_spec α₁).2
      have h2 : 0 ≤ ray.height (rep α₂) ∧ ray.height (rep α₂) < ray.remainder F b :=
        (hrep_spec α₂).2
      constructor <;> omega
    have hmem := (mem_activeLattice_of_height_lt hsub hproj habs).1
    rw [← (hrep_spec α₁).1, ← (hrep_spec α₂).1]
    exact QuotientAddGroup.eq.2 (by simpa [sub_eq_add_neg, add_comm] using hmem)
  let : Fintype ((T → ℤ) ⧸ F.activeLattice v y) := Fintype.ofFinite _
  let : Fintype ((Option T → ℤ) ⧸ F'.activeLattice v y) := Fintype.ofInjective φ hφ_inj
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  refine ⟨by simpa only [AddSubgroup.index, Nat.card_eq_fintype_card] using hcard_le,
    fun hcard_eq ↦ ?_⟩
  have hbij := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, by
    simpa only [AddSubgroup.index, Nat.card_eq_fintype_card] using hcard_eq⟩
  obtain ⟨α, hα⟩ := hbij.2 (QuotientAddGroup.mk fun t ↦ F'.char (b.map id some) (some t))
  have hproj : (fun t ↦ (F'.char (b.map id some) - rep α) (some t)) ∈ F.activeLattice v y := by
    have := QuotientAddGroup.eq.1 hα
    have hsub_eq : -(fun t ↦ rep α (some t)) + (fun t ↦ F'.char (b.map id some) (some t)) =
        fun t ↦ (F'.char (b.map id some) - rep α) (some t) := by
      ext t; simp [sub_eq_add_neg, add_comm]
    rwa [hsub_eq] at this
  have hh_pos : 0 < ray.height (F'.char (b.map id some) - rep α) := by
    rw [map_sub, hh_eq b]; have := (hrep_spec α).2.2; linarith
  have habs : |ray.height (F'.char (b.map id some) - rep α)| < (ray.q : ℤ) := by
    rw [abs_of_pos hh_pos, map_sub, hh_eq b]; have := (hrep_spec α).2.1; linarith
  by_contra hinact
  exact hh_pos.ne' ((mem_activeLattice_of_height_lt hsub hproj habs).2 hinact)

omit [Fintype J] in
private lemma exists_ray_vanishing_on_proper [DecidableEq T] {F : CharacterFrame X J T Γ}
    {v : X → J → Γ} {x₀ : X} (hfin : (F.activeLattice v x₀).index ≠ 0)
    (hne_top : F.activeLattice v x₀ ≠ ⊤) :
    ∃ ray : Ray T, (∀ t, ray.r t < (ray.q : ℤ)) ∧
      ∀ i : J ⊕ T, F.IsActive v x₀ i → ray.remainder F i = 0 := by
  have : (F.activeLattice v x₀).FiniteIndex := ⟨hfin⟩
  have : Finite ((T → ℤ) ⧸ F.activeLattice v x₀) := AddSubgroup.finite_quotient_of_finiteIndex
  have : Nontrivial ((T → ℤ) ⧸ F.activeLattice v x₀) := QuotientAddGroup.nontrivial_iff.2 hne_top
  obtain ⟨q, hq_gt, ψ, hψ_surj⟩ :=
    exists_surjective_zmod_of_nontrivial ((T → ℤ) ⧸ F.activeLattice v x₀)
  have : NeZero q := ⟨by omega⟩
  let φ : (T → ℤ) →+ ZMod q := ψ.comp (QuotientAddGroup.mk' (F.activeLattice v x₀))
  let r : T → ℤ := fun t ↦ ((φ (Pi.single t 1)).val : ℤ)
  have hφ_eq : ∀ a : T → ℤ, φ a = ((∑ t, a t * r t : ℤ) : ZMod q) := fun a ↦ by
    have ha : a = ∑ t : T, a t • (Pi.single t 1 : T → ℤ) := by ext t; simp [Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_zsmul, zsmul_eq_mul, Int.cast_mul]; simp [r]
  have hr_ne_zero : r ≠ 0 := fun h0 ↦ by
    obtain ⟨a, ha⟩ := hψ_surj 1
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      have h1 : φ a = 1 := ha
      rw [hφ_eq, h0] at h1
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Int.cast_zero] at h1
      have : Fact (1 < q) := ⟨hq_gt⟩
      exact zero_ne_one h1
  let ray : Ray T := ⟨r, fun _ ↦ Int.natCast_nonneg _, hr_ne_zero, q, by omega⟩
  have hr_lt : ∀ t, ray.r t < (ray.q : ℤ) := fun t ↦ Int.ofNat_lt.2 (ZMod.val_lt _)
  refine ⟨ray, hr_lt, fun i hi ↦ ?_⟩
  have hφ0 : φ (F.char i) = 0 := by
    change ψ (QuotientAddGroup.mk (F.char i)) = 0
    rw [(QuotientAddGroup.eq_zero_iff (F.char i)).2 (F.mem_activeLattice_of_isActive v hi),
      map_zero]
  rw [hφ_eq] at hφ0
  have hdvd : (q : ℤ) ∣ ∑ t, F.char i t * r t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hφ0
  cases i with
  | inl j => rw [Ray.remainder_inl]; rw [char_inl] at hdvd; exact Int.emod_eq_zero_of_dvd hdvd
  | inr t =>
    simp only [char_inr, Pi.single_apply, ite_mul, one_mul, zero_mul] at hdvd
    rw [Finset.sum_eq_single t (fun s _ hst ↦ ite_eq_right hst)
      (fun ht ↦ (ht (Finset.mem_univ t)).elim), ite_eq_left rfl] at hdvd
    rw [Ray.remainder_inr]
    exact Int.eq_zero_of_dvd_of_nonneg_of_lt (ray.r_nonneg t) (hr_lt t) hdvd

omit [Fintype J] in
private lemma activeSet_eq_lift_of_isActive_none [DecidableEq T] [DecidableEq J]
    {F' : CharacterFrame X J (Option T) Γ} {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    {ray : Ray T} (hsub : F'.IsSubdivision F v ray) {y : X}
    (hnone : F'.IsActive v y (.inr none)) {S' : Finset (J ⊕ Option T)} {Sy : Finset (J ⊕ T)}
    (hy : ∀ i, i ∈ S' ↔ F'.IsActive v y i) (hSy : ∀ i, i ∈ Sy ↔ F.IsActive v y i) :
    S' = insert (.inr none) (Sy.image (Sum.map id some)) := by
  obtain ⟨_, _, hstay, _, _, hback⟩ := (isSubdivision_iff F' F v ray).1 hsub
  ext i'
  simp only [Finset.mem_insert, Finset.mem_image, hy, hSy]
  cases i' with
  | inl j =>
    simp only [Sum.inl_ne_inr, false_or]
    refine ⟨fun hj ↦ ⟨.inl j, hback y hnone (.inl j) hj, rfl⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    cases i with
    | inl j' =>
      simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at heq
      exact heq ▸ hstay y (.inl j') hi
    | inr s => simp only [Sum.map_inr, reduceCtorEq] at heq
  | inr t' =>
    cases t' with
    | none => simp only [true_or, iff_true]; exact hnone
    | some t =>
      simp only [Sum.inr.injEq, Option.some_ne_none, false_or]
      refine ⟨fun ht ↦ ⟨.inr t, hback y hnone (.inr t) ht, rfl⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
      cases i with
      | inl j => simp only [Sum.map_inl, reduceCtorEq] at heq
      | inr s =>
        simp only [Sum.map_inr, Sum.inr.injEq, Option.some.injEq] at heq
        exact heq ▸ hstay y (.inr s) hi

private lemma exists_max_activeSet_of_proper [DecidableEq T] {F : CharacterFrame X J T Γ}
    {v : X → J → Γ} (hfin : ∀ x, (F.activeLattice v x).index ≠ 0)
    (hproper : ∃ x, F.activeLattice v x ≠ ⊤) :
    ∃ (S₀ : Finset (J ⊕ T)) (x₀ : X), S₀ ∈ F.activeSets v ∧
      (F.activeLatticeAt (S₀ : Set (J ⊕ T))).index = F.maxIndex v ∧
      (∀ i, i ∈ S₀ ↔ F.IsActive v x₀ i) ∧ F.activeLattice v x₀ ≠ ⊤ := by
  classical
  obtain ⟨x_prop, hx_prop⟩ := hproper
  have hne : (F.activeSets v).Nonempty :=
    ⟨Finset.univ.filter fun i ↦ F.IsActive v x_prop i,
      (F.mem_activeSets_iff v _).2 ⟨x_prop, by simp⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_mem_eq_sup _ hne
    (fun S ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index)
  obtain ⟨x₀, hx₀⟩ := (F.mem_activeSets_iff v S₀).1 hS₀_mem
  refine ⟨S₀, x₀, hS₀_mem, hS₀_max.symm, hx₀, fun htop ↦ ?_⟩
  let Sprop : Finset (J ⊕ T) := Finset.univ.filter fun i ↦ F.IsActive v x_prop i
  have hx_le : (F.activeLattice v x_prop).index ≤ F.maxIndex v := by
    rw [F.activeLattice_eq_activeLatticeAt v (x := x_prop) (S := Sprop) (by simp [Sprop])]
    exact Finset.le_sup (f := fun S : Finset (J ⊕ T) ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index)
      ((F.mem_activeSets_iff v Sprop).2 ⟨x_prop, by simp [Sprop]⟩)
  have hM1 : F.maxIndex v = 1 := by
    change (F.activeSets v).sup (fun S ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index) = 1
    rw [hS₀_max, ← F.activeLattice_eq_activeLatticeAt v hx₀, htop, AddSubgroup.index_top]
  have := Nat.pos_of_ne_zero (hfin x_prop)
  exact hx_prop (AddSubgroup.index_eq_one.1 (by omega))

/-- If every active lattice of `F` has finite index and at least one is proper, then some ray
strictly lowers `indexPair` (ordered lexicographically) along every subdivision. -/
theorem exists_ray_indexPair_lt [DecidableEq T] {F : CharacterFrame X J T Γ} {v : X → J → Γ}
    (hfin : ∀ x, (F.activeLattice v x).index ≠ 0)
    (hproper : ∃ x, F.activeLattice v x ≠ ⊤) :
    ∃ ray : Ray T, ∀ F' : CharacterFrame X J (Option T) Γ, F'.IsSubdivision F v ray →
      toLex (F'.indexPair v) < toLex (F.indexPair v) := by
  classical
  obtain ⟨S₀, x₀, hS₀_mem, hS₀_eq, hx₀, hne_top⟩ := exists_max_activeSet_of_proper hfin hproper
  obtain ⟨ray, hr_lt, hrem0⟩ := exists_ray_vanishing_on_proper (hfin x₀) hne_top
  refine ⟨ray, fun F' hsub ↦ ?_⟩
  obtain ⟨_, _, _, hex_act, _, hback⟩ := (isSubdivision_iff F' F v ray).1 hsub
  have hmax_le : F'.maxIndex v ≤ F.maxIndex v := Finset.sup_le fun S' hS' ↦ by
    obtain ⟨y, hy⟩ := (F'.mem_activeSets_iff v S').1 hS'
    let Sy : Finset (J ⊕ T) := Finset.univ.filter fun i ↦ F.IsActive v y i
    rw [← F'.activeLattice_eq_activeLatticeAt v hy]
    refine (index_le_and_active_of_eq hsub hr_lt y (hfin y)).1.trans ?_
    rw [F.activeLattice_eq_activeLatticeAt v (x := y) (S := Sy) (by simp [Sy])]
    exact Finset.le_sup (f := fun S : Finset (J ⊕ T) ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index)
      ((F.mem_activeSets_iff v Sy).2 ⟨y, by simp [Sy]⟩)
  rw [indexPair_def, indexPair_def, Prod.Lex.lt_iff]
  rcases hmax_le.lt_or_eq with hlt | heq_max
  · exact Or.inl hlt
  · refine Or.inr ⟨heq_max, ?_⟩
    let maxF' : Finset (Finset (J ⊕ Option T)) := (F'.activeSets v).filter fun S' : Finset _ ↦
      (F'.activeLatticeAt (S' : Set (J ⊕ Option T))).index = F'.maxIndex v
    let maxF : Finset (Finset (J ⊕ T)) := (F.activeSets v).filter fun S : Finset _ ↦
      (F.activeLatticeAt (S : Set (J ⊕ T))).index = F.maxIndex v
    let liftSet (S : Finset (J ⊕ T)) : Finset (J ⊕ Option T) :=
      insert (.inr none) (S.image (Sum.map id some))
    have hsub_img : maxF' ⊆ (maxF.erase S₀).image liftSet := fun S' hS' ↦ by
      rcases Finset.mem_filter.1 hS' with ⟨hS'_occ, hS'_idx⟩
      obtain ⟨y, hy⟩ := (F'.mem_activeSets_iff v S').1 hS'_occ
      let Sy : Finset (J ⊕ T) := Finset.univ.filter fun i ↦ F.IsActive v y i
      have hSy_occ : Sy ∈ F.activeSets v := (F.mem_activeSets_iff v Sy).2 ⟨y, by simp [Sy]⟩
      have hidx_eq : (F'.activeLattice v y).index = (F.activeLattice v y).index := by
        have h1 : (F'.activeLattice v y).index = F.maxIndex v := by
          rw [F'.activeLattice_eq_activeLatticeAt v hy, hS'_idx, heq_max]
        have h2 : (F.activeLattice v y).index ≤ F.maxIndex v := by
          rw [F.activeLattice_eq_activeLatticeAt v (x := y) (S := Sy) (by simp [Sy])]
          exact Finset.le_sup
            (f := fun S : Finset (J ⊕ T) ↦ (F.activeLatticeAt (S : Set (J ⊕ T))).index) hSy_occ
        have h3 := (index_le_and_active_of_eq hsub hr_lt y (hfin y)).1
        omega
      have hnone := (index_le_and_active_of_eq hsub hr_lt y (hfin y)).2 hidx_eq
      have hSy_ne : Sy ≠ S₀ := fun hEq ↦ by
        obtain ⟨b, hb_pos, hb_act⟩ := hex_act y
        exact hb_pos.ne' (hrem0 b ((hx₀ b).1 (hEq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ b,
          hback y hnone b hb_act⟩)))
      have hSy_max : Sy ∈ maxF := Finset.mem_filter.2 ⟨hSy_occ, by
        rw [← F.activeLattice_eq_activeLatticeAt v (x := y) (S := Sy) (by simp [Sy]), ← hidx_eq,
          F'.activeLattice_eq_activeLatticeAt v hy, hS'_idx, heq_max]⟩
      exact Finset.mem_image.2 ⟨Sy, Finset.mem_erase.2 ⟨hSy_ne, hSy_max⟩,
        (activeSet_eq_lift_of_isActive_none hsub hnone hy (by simp [Sy])).symm⟩
    exact lt_of_le_of_lt ((Finset.card_le_card hsub_img).trans Finset.card_image_le)
      (Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨hS₀_mem, hS₀_eq⟩))

end IndexPair

section AmpleRefinement

universe w

private lemma exists_ample_refinement_comparisons [Fintype J] [DecidableEq J]
    {T : Type w} [Fintype T] [DecidableEq T]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
    (F₀ : CharacterFrame X J T Γ) (v : X → J → Γ) (hb : F₀.HasBounds v) (ha : F₀.IsAnchored v)
    (D : Finset (J → ℤ)) :
    ∃ (T' : Type w) (_ : Fintype T') (_ : DecidableEq T') (F : CharacterFrame X J T' Γ),
      F.HasBounds v ∧ F.Refines F₀ ∧ (∀ x j, F.weight x j = F₀.weight x j) ∧
        F.RefinesComparisons F₀ v D ∧ F.IsAmple v := by
  induction D using Finset.induction with
  | empty =>
    exact ⟨T, inferInstance, inferInstance, F₀, hb, .refl F₀, fun _ _ ↦ rfl,
      by simp, ha.isAmple⟩
  | @insert d D _ ih =>
    classical
    let P (n : ℕ) : Prop :=
      ∃ (T' : Type w) (_ : Fintype T') (_ : DecidableEq T') (F : CharacterFrame X J T' Γ),
        F.HasBounds v ∧ F.Refines F₀ ∧ (∀ x j, F.weight x j = F₀.weight x j) ∧
          F.RefinesComparisons F₀ v D ∧ F.IsAmple v ∧ F.conflictCount d = n
    have hex : ∃ n, P n := by
      obtain ⟨T', _, _, F, hF⟩ := ih
      exact ⟨F.conflictCount d, T', inferInstance, inferInstance, F,
        hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2, rfl⟩
    obtain ⟨T', _, _, F, hFb, hFr, hFw, hFc, hFa, hFn⟩ := Nat.find_spec hex
    refine ⟨T', inferInstance, inferInstance, F, hFb, hFr, hFw, ?_, hFa⟩
    rw [Finset.coe_insert]
    refine RefinesComparisons.insert ?_ hFc
    rw [refinesComparisons_iff]
    intro x c hc hadm hwt t ht
    rw [Set.mem_singleton_iff] at hc
    subst hc
    by_contra hneg
    push Not at hneg
    have hwt' : 0 ≤ ∑ j, c j • F.weight x j := by simpa only [hFw] using hwt
    obtain ⟨ray, hq, hdrop⟩ := exists_ray_conflictCount_lt hFb hwt' ht hneg
    let F' := F.subdivide v ray
    have hsub := F.subdivide_isSubdivision hFb ray
    have hlt : F'.conflictCount c < Nat.find hex := by
      have := hdrop F' hsub
      simpa only [hFn] using this
    refine Nat.find_min hex hlt ⟨Option T', inferInstance, inferInstance, F',
      F.subdivide_hasBounds hFb ray, (F.subdivide_refines hFb ray).trans hFr,
      fun y j ↦ (F.subdivide_weight_eq_of_q_eq_one v hq y j).trans (hFw y j),
      hsub.refinesComparisons hFb hFr hFc, hsub.isAmple hFa, rfl⟩

/-- **The ample refinement theorem**: over any set of points `X`, with values in a linearly ordered
`ℚ`-vector space `Γ`, let `F₀` be an anchored character frame with finitely many axes and bounds,
and let `D ⊆ ℤ^J` be finite. Then there exists a character frame `F` with bounds that refines `F₀`,
refines the comparisons of `D` over `F₀`, and has an ample degree. -/
theorem exists_ample_refinement [Fintype J] [DecidableEq J]
    {T : Type w} [Fintype T] [DecidableEq T]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
    (F₀ : CharacterFrame X J T Γ) (v : X → J → Γ) (hb : F₀.HasBounds v) (ha : F₀.IsAnchored v)
    (D : Finset (J → ℤ)) :
    ∃ (T' : Type w) (_ : Fintype T') (_ : DecidableEq T') (F : CharacterFrame X J T' Γ),
      F.HasBounds v ∧ F.Refines F₀ ∧ F.RefinesComparisons F₀ v D ∧ F.HasAmpleDegree v := by
  classical
  let P (p : ℕ × ℕ) : Prop :=
    ∃ (T' : Type w) (_ : Fintype T') (_ : DecidableEq T') (F : CharacterFrame X J T' Γ),
      F.HasBounds v ∧ F.Refines F₀ ∧ F.RefinesComparisons F₀ v D ∧ F.IsAmple v ∧
        F.indexPair v = p
  have hexM : ∃ m : ℕ, ∃ c : ℕ, P (m, c) := by
    obtain ⟨T', _, _, F, hFb, hFr, _, hFc, hFa⟩ :=
      exists_ample_refinement_comparisons F₀ v hb ha D
    exact ⟨F.maxIndex v, F.countMaxIndex v, T', inferInstance, inferInstance, F,
      hFb, hFr, hFc, hFa, rfl⟩
  let m₀ := Nat.find hexM
  have hexC : ∃ c : ℕ, P (m₀, c) := Nat.find_spec hexM
  let c₀ := Nat.find hexC
  obtain ⟨T', _, _, F, hFb, hFr, hFc, hFa, hFp⟩ := Nat.find_spec hexC
  refine ⟨T', inferInstance, inferInstance, F, hFb, hFr, hFc, hFa.hasAmpleDegree ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨ray, hdrop⟩ := exists_ray_indexPair_lt hFa.index_activeLattice_ne_zero hnot
  let F' := F.subdivide v ray
  have hsub := F.subdivide_isSubdivision hFb ray
  have hlt : toLex (F'.indexPair v) < toLex (m₀, c₀) := hFp ▸ hdrop F' hsub
  have hP' : P (F'.indexPair v) := ⟨Option T', inferInstance, inferInstance, F',
    F.subdivide_hasBounds hFb ray, (F.subdivide_refines hFb ray).trans hFr,
    hsub.refinesComparisons hFb hFr hFc, hsub.isAmple hFa, rfl⟩
  rcases Prod.Lex.lt_iff.1 hlt with hm_lt | ⟨hm_eq, hc_lt⟩
  · exact Nat.find_min hexM hm_lt ⟨F'.countMaxIndex v, hP'⟩
  · exact Nat.find_min hexC hc_lt (show P (m₀, F'.countMaxIndex v) by
      change F'.maxIndex v = m₀ at hm_eq
      rwa [← hm_eq])

end AmpleRefinement

end CharacterFrame

end TauCeti
