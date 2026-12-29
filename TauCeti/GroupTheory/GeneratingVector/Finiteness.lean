/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.GeneratingVector.Signature
public import TauCeti.GroupTheory.GeneratingVector.Hurwitz

/-!
# Finiteness in a given genus up to isomorphism

This file proves the varying-group finiteness statement of §4.6 of the
GroupActionsOnRiemannSurfaces roadmap: for a fixed genus `g`, there are only finitely many
isomorphism classes of tuples `(G, σ, v)` with `G` a finite group, `σ` a hyperbolic signature,
`v : GenVector G σ`, and `σ.genusOfOrder |G| = g`.

It complements the fixed-group finiteness statement (only finitely many signatures and generating
vectors for a fixed finite `G` and `g`): here `G` may vary.  The proof embeds every finite group
`G` of order `n` into `Equiv.Perm (Fin n)` by Cayley's regular representation, so a representative
is a subgroup `H ≤ Equiv.Perm (Fin n)` with a generating vector.  The order `n` is bounded by
Hurwitz's bound `n ≤ 84 (g - 1)` (main's signature-level theorem
`Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one`), the signature is bounded by
`h ≤ g`, `r ≤ 4g` and `m_j ≤ n`, and `GenVector H σ` is finite because `H` is finite.

The declarations in this file are deliberately self-contained: they do not import or restate the
public fixed-group results of the separate §4.6 fixed-group development
(`finite_realizedSignatures`, `finite_realizedData`), and all auxiliary bounds are private.
-/

public section

open TauCeti

namespace TauCeti

namespace GenVector

variable {G : Type*} [Group G] [Finite G]

/-! ### Auxiliary numerical bounds (private, self-contained) -/

private theorem h_le_genus_aux {σ : Signature} {n : ℕ} (hn : 0 < n) (hσ : σ.IsHyperbolic) :
    (σ.h : ℚ) ≤ σ.genusOfOrder n := by
  rw [Signature.genusOfOrder_def]
  by_cases h0 : σ.h = 0
  · rw [h0]
    simp only [Nat.cast_zero]
    have hmu : 0 < σ.mu := (Signature.isHyperbolic_iff σ).mp hσ
    positivity
  · by_cases h1 : σ.h = 1
    · rw [h1]
      have hmu : 0 < σ.mu := (Signature.isHyperbolic_iff σ).mp hσ
      have hnq : (0 : ℚ) < n := by exact_mod_cast hn
      nlinarith [mul_pos hnq hmu]
    · have h2 : 2 ≤ σ.h := by omega
      have hhq : (2 : ℚ) ≤ (σ.h : ℚ) := by exact_mod_cast h2
      have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
      have hmu_pos : 0 < σ.mu := (Signature.isHyperbolic_iff σ).mp hσ
      have hle' : 2 * (σ.h : ℚ) - 2 ≤ σ.mu := by
        have h := σ.le_mu
        have hr : (0 : ℚ) ≤ (σ.r : ℚ) / 2 := by positivity
        linarith
      have hnmu : σ.mu ≤ (n : ℚ) * σ.mu := by nlinarith [hmu_pos, hn1]
      nlinarith [hle', hnmu, hhq]

private theorem r_le_genus_sub_aux {σ : Signature} {n : ℕ} (hn : 0 < n) :
    (σ.r : ℚ) ≤ 4 * (σ.genusOfOrder n - 1) / n - 4 * (σ.h : ℚ) + 4 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hle := σ.le_mu
  have hg := σ.two_mul_genusOfOrder_sub_two n
  field_simp [hnq.ne']
  nlinarith [hle, hg]

private theorem m_le_card_aux {σ : Signature} (v : GenVector G σ) (j : Fin σ.r) :
    σ.m j ≤ Nat.card G :=
  Nat.le_of_dvd Nat.card_pos (v.m_dvd_natCard j)

private theorem h_le_of_genus {σ : Signature} (hσ : σ.IsHyperbolic) {n g : ℕ}
    (hn : 0 < n) (hg : σ.genusOfOrder n = g) (_hg2 : 2 ≤ g) : σ.h ≤ g := by
  have h := h_le_genus_aux hn hσ
  rw [hg] at h
  exact_mod_cast h

private theorem r_le_four_mul_of_genus {σ : Signature} {n g : ℕ}
    (hn : 0 < n) (hg : σ.genusOfOrder n = g) (hg2 : 2 ≤ g) : σ.r ≤ 4 * g := by
  have h := r_le_genus_sub_aux (σ := σ) hn
  rw [hg] at h
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hgq : (2 : ℚ) ≤ g := by exact_mod_cast hg2
  have hg0 : (0 : ℚ) ≤ (g : ℚ) - 1 := by linarith
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hdiv : 4 * ((g : ℚ) - 1) / (n : ℚ) ≤ 4 * ((g : ℚ) - 1) := by
    rw [div_le_iff₀ hnq]
    nlinarith [hgq, hn1, hg0]
  have h4 : (σ.r : ℚ) ≤ 4 * (g : ℚ) := by nlinarith
  exact_mod_cast h4

private theorem two_le_genus {σ : Signature} (hσ : σ.IsHyperbolic) {n g : ℕ}
    (hn : 0 < n) (hg : σ.genusOfOrder n = g) : 2 ≤ g := by
  have hgt : (1 : ℚ) < (g : ℚ) := by
    rw [← hg, Signature.genusOfOrder_def]
    have hmu : 0 < σ.mu := (Signature.isHyperbolic_iff σ).mp hσ
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have : 0 < (n : ℚ) * σ.mu := mul_pos hnq hmu
    nlinarith
  have hgn : 1 < g := by exact_mod_cast hgt
  omega

private theorem card_le_eighty_four {σ : Signature} (hσ : σ.IsHyperbolic) {n g : ℕ}
    (_hn : 0 < n) (hg : σ.genusOfOrder n = g) : n ≤ 84 * (g + 1) := by
  have h := Signature.natCast_le_eighty_four_mul_genusOfOrder_sub_one hσ n
  rw [hg] at h
  have hq : (n : ℚ) ≤ 84 * ((g : ℚ) + 1) := by
    nlinarith
  exact_mod_cast hq

/-! ### Finite sets of bounded signatures -/

/-- The finite alphabet of admissible periods `2, …, n`. -/
private abbrev BoundedPeriodAlphabet (n : ℕ) : Type :=
  {x : Fin (n + 1) // 2 ≤ x.val}

/-- All signatures with `h ≤ g`, at most `R` periods, and periods at most `n`. -/
private noncomputable def boundedSigFinset (g R n : ℕ) : Finset Signature := by
  classical
  exact (Finset.range (g + 1)).biUnion fun h =>
    (Finset.range (R + 1)).biUnion fun r =>
      (Finset.univ : Finset (Fin r → BoundedPeriodAlphabet n)).image fun f =>
        Signature.ofList h (List.ofFn fun j => (f j).val.val) (by
          intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          exact (f j).property)

private theorem mem_boundedSigFinset {g R n : ℕ} {σ : Signature}
    (h : σ.h ≤ g ∧ σ.r ≤ R ∧ ∀ j, σ.m j ≤ n) : σ ∈ boundedSigFinset g R n := by
  classical
  simp only [boundedSigFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  refine ⟨σ.h, Nat.lt_succ_of_le h.1, σ.r, Nat.lt_succ_of_le h.2.1, ?_⟩
  refine ⟨fun j => ⟨⟨σ.m j, Nat.lt_succ_of_le (h.2.2 j)⟩, σ.two_le j⟩, ?_⟩
  simpa only [Signature.periods_def] using (Signature.ofList_periods (σ := σ))

private theorem finite_bounded_signatures (g R n : ℕ) :
    Finite {σ : Signature // σ.h ≤ g ∧ σ.r ≤ R ∧ ∀ j, σ.m j ≤ n} := by
  classical
  have : Finite ↑(boundedSigFinset g R n) :=
    (boundedSigFinset g R n).finite_toSet.to_subtype
  let val : ↑(boundedSigFinset g R n) → Signature := Subtype.val
  refine Finite.of_injective
    (fun σ : {σ : Signature // σ.h ≤ g ∧ σ.r ≤ R ∧ ∀ j, σ.m j ≤ n} =>
      (⟨σ.val, mem_boundedSigFinset σ.property⟩ : ↑(boundedSigFinset g R n))) ?_
  intro a b h
  exact Subtype.ext (congrArg val h)

/-! ### Subgroups and generating vectors are finite -/

omit [Group G] in
private instance finite_subgroup {α : Type*} [Group α] [Finite α] : Finite (Subgroup α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype (Set α) := inferInstance
  refine Finite.of_injective (fun H : Subgroup α => (H : Set α)) ?_
  intro H K h
  refine Subgroup.ext fun x => ?_
  have := congrArg (fun s : Set α => x ∈ s) h
  simpa using this

private instance finite_subgroup_type {α : Type*} [Group α] [Finite α]
    (H : Subgroup α) : Finite H :=
  Finite.of_injective (fun x : H => (x : α)) Subtype.val_injective

/-! ### Representatives -/

/-- Bounded hyperbolic signatures of genus `g` for an order-`n` group: `h ≤ g`, `r ≤ 4g` and
`m_j ≤ n`. -/
public abbrev BoundedSignature (g n : ℕ) : Type :=
  {σ : Signature // σ.IsHyperbolic ∧ σ.genusOfOrder n = g ∧ σ.h ≤ g ∧ σ.r ≤ 4 * g ∧
    ∀ j : Fin σ.r, σ.m j ≤ n}

private theorem finite_bounded_signature (g n : ℕ) : Finite (BoundedSignature g n) := by
  classical
  have : Finite {σ : Signature // σ.h ≤ g ∧ σ.r ≤ 4 * g ∧ ∀ j : Fin σ.r, σ.m j ≤ n} :=
    finite_bounded_signatures g (4 * g) n
  refine Finite.of_injective
    (fun σ : BoundedSignature g n =>
      (⟨σ.val, σ.property.2.2.1, σ.property.2.2.2.1, σ.property.2.2.2.2⟩ :
        {σ : Signature // σ.h ≤ g ∧ σ.r ≤ 4 * g ∧ ∀ j : Fin σ.r, σ.m j ≤ n})) ?_
  intro a b h
  let val : {σ : Signature // σ.h ≤ g ∧ σ.r ≤ 4 * g ∧ ∀ j : Fin σ.r, σ.m j ≤ n} → Signature :=
    Subtype.val
  exact Subtype.ext (congrArg val h)

/-- A representative of a realized datum in genus `g`: a finite order `n ≤ 84 (g + 1)`, a
subgroup `H ≤ Equiv.Perm (Fin n)`, a bounded hyperbolic signature of genus `g`, and a generating
vector of `H`. -/
public abbrev Representative (g : ℕ) : Type :=
  Σ n : Fin (84 * (g + 1) + 1), Σ H : Subgroup (Equiv.Perm (Fin n)),
    Σ σ : BoundedSignature g n, GenVector H σ.val

private theorem finite_representative (g : ℕ) : Finite (Representative g) := by
  classical
  have : ∀ n : Fin (84 * (g + 1) + 1), Finite (BoundedSignature g n) :=
    fun n => finite_bounded_signature g n
  have : ∀ n : Fin (84 * (g + 1) + 1), Finite (Equiv.Perm (Fin n)) :=
    fun n => Finite.of_fintype _
  have : ∀ n : Fin (84 * (g + 1) + 1), Finite (Subgroup (Equiv.Perm (Fin n))) :=
    fun n => (inferInstance : Finite (Subgroup (Equiv.Perm (Fin n))))
  have : ∀ (n : Fin (84 * (g + 1) + 1)) (H : Subgroup (Equiv.Perm (Fin n))), Finite H :=
    fun n H => (inferInstance : Finite H)
  infer_instance
/-- **Finiteness of representatives in genus `g`.**  There are finitely many representative data
`(n, H, σ, v)` with `n ≤ 84 (g + 1)`, `H ≤ Perm (Fin n)`, `σ` a bounded hyperbolic signature of
genus `g`, and `v : GenVector H σ`. -/
public theorem finite_representatives (g : ℕ) : Finite (Representative g) :=
  finite_representative g

/-- **Every realized datum has a representative.**  For a finite group `G`, a hyperbolic signature
`σ`, a generating vector `v : GenVector G σ`, and `g = genusOfOrder σ |G|`, there is a
representative `p : Representative g` with `G ≃* p.H` and `p.σ = σ`. -/
public theorem exists_representative {G : Type*} [Group G] [Finite G] {σ : Signature}
    (v : GenVector G σ) (hσ : σ.IsHyperbolic) {g : ℕ}
    (hg : σ.genusOfOrder (Nat.card G) = g) :
    ∃ p : Representative g, Nonempty (G ≃* p.2.1) ∧ p.2.2.1.val = σ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let n : ℕ := Nat.card G
  have hnpos : 0 < n := Nat.card_pos
  let e : G ≃ Fin n :=
    (Fintype.equivFin G).trans (Equiv.cast (by
      have hn : n = Fintype.card G := by
        change Nat.card G = Fintype.card G
        exact Nat.card_eq_fintype_card
      rw [hn]))
  let ρ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g => Equiv.ofBijective (fun x : Fin n => e (g * e.symm x)) (by
        refine ⟨fun x y h => ?_, fun y => ?_⟩
        · exact e.symm.injective (mul_left_cancel (e.injective h))
        · exact ⟨e (g⁻¹ * e.symm y), by simp⟩)
      map_one' := by ext x; simp
      map_mul' := by
        intro g h
        ext x
        rw [Equiv.Perm.mul_apply]
        simp [Equiv.ofBijective, mul_assoc] }
  have hρinj : Function.Injective ρ := by
    intro a b h
    have h1 : e (a * e.symm (e 1)) = e (b * e.symm (e 1)) := by
      have := congrArg (fun p : Equiv.Perm (Fin n) => p (e 1)) h
      simpa [ρ, Equiv.ofBijective] using this
    have h2 := e.injective h1
    exact mul_right_cancel h2
  let H : Subgroup (Equiv.Perm (Fin n)) := ρ.range
  have hrange_inj : Function.Injective (MonoidHom.rangeRestrict ρ) := by
    intro a b h
    exact hρinj (congrArg Subtype.val h)
  have hrange_surj : Function.Surjective (MonoidHom.rangeRestrict ρ) := by
    intro x
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp x.property
    exact ⟨a, Subtype.ext ha⟩
  let eH : G ≃* H :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict ρ) ⟨hrange_inj, hrange_surj⟩
  let σb : BoundedSignature g n :=
    ⟨σ, hσ, hg, h_le_of_genus hσ hnpos hg (two_le_genus hσ hnpos hg),
      r_le_four_mul_of_genus hnpos hg (two_le_genus hσ hnpos hg),
      fun j => m_le_card_aux v j⟩
  let v' : GenVector H σ := v.map eH
  let p : Representative g :=
    ⟨⟨n, Nat.lt_succ_of_le (card_le_eighty_four hσ hnpos hg)⟩, H, σb, v'⟩
  exact ⟨p, ⟨eH⟩, rfl⟩

end GenVector

end TauCeti
