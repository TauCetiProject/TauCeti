/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Analysis.Calculus.Hadamard.Hyperplane
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Smooth expansion over coordinate faces

Given independent real linear coordinates `ℓ`, call the subspace where all coordinates
outside `t` vanish the face indexed by `t`. Fix any continuous linear projection `π t`
onto each face. The projections need not commute. A smooth function admits an expansion
as a sum of the squarefree monomials in the coordinates, with the coefficient of each
monomial depending only on the projection to its face.

On a face, subtract the terms already determined on its proper subfaces. The remainder
vanishes on each coordinate hyperplane of the face, so Hadamard division gives a smooth
coefficient. Continuity suffices for uniqueness, even when comparing expansions only on
one face.
-/

public section

open Finset
open scoped ContDiff

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ℓ : ι → E →L[ℝ] ℝ}
  {π : Finset ι → E →L[ℝ] E} {f : E → F}

-- Extend the expansion from the proper subfaces of one face.
private theorem ContDiff.exists_face_term [DecidableEq ι] (hf : ContDiff ℝ ∞ f)
    {t : Finset ι} {p : E →L[ℝ] E} (hp : ∀ x, ∀ i ∉ t, ℓ i (p x) = 0)
    (hfix : ∀ x, (∀ i ∉ t, ℓ i x = 0) → p x = x)
    (hsep : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∃ x, ℓ i (p x) = 0 ∧ ℓ j (p x) ≠ 0)
    {q : Finset ι → E → F} (hq : ∀ u ⊂ t, ContDiff ℝ ∞ (q u))
    (he : ∀ i ∈ t, ∀ x, (∀ j ∉ t.erase i, ℓ j x = 0) →
      f x = ∑ v ∈ (t.erase i).powerset, (∏ i ∈ v, ℓ i x) • q v x) :
    ∃ r : E → F, ContDiff ℝ ∞ r ∧ (∀ x, r (p x) = r x) ∧
      ∀ x, (∀ i ∉ t, ℓ i x = 0) →
        f x = (∑ u ∈ t.ssubsets, (∏ i ∈ u, ℓ i x) • q u x) + (∏ i ∈ t, ℓ i x) • r x := by
  let g := fun x ↦ f x - ∑ u ∈ t.ssubsets, (∏ i ∈ u, ℓ i x) • q u x
  have hg : ContDiff ℝ ∞ g := hf.sub <| ContDiff.sum fun u hu ↦
    (contDiff_prod fun i _ ↦ (ℓ i).contDiff).smul (hq u (mem_ssubsets.mp hu))
  have hz (i) (hi : i ∈ t) (x : E) (hx : ℓ i (p x) = 0) : g (p x) = 0 := by
    have hy : ∀ j ∉ t.erase i, ℓ j (p x) = 0 := by
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hx
      exact hp x j fun h ↦ hj (mem_erase.mpr ⟨hji, h⟩)
    have hs : (t.erase i).powerset ⊆ t.ssubsets := fun _ hu ↦
      mem_ssubsets.mpr (Finset.ssubset_of_subset_of_ssubset (mem_powerset.mp hu) (erase_ssubset hi))
    refine sub_eq_zero.mpr ((he i hi _ hy).trans (sum_subset hs ?_))
    intro u hu hu'
    have hiu : i ∈ u := by
      by_contra h
      exact hu' (mem_powerset.mpr (subset_erase.mpr ⟨(mem_ssubsets.mp hu).1, h⟩))
    rw [prod_eq_zero hiu hx, zero_smul]
  obtain ⟨r, hr, heq⟩ := (hg.comp p.contDiff).exists_contDiff_eq_prod_smul_of_eq_zero_on_ker
    (s := t) (ℓ := fun i ↦ (ℓ i).comp p) hsep (fun i hi x hx _ ↦ hz i hi x hx)
  refine ⟨r ∘ p, hr.comp p.contDiff, fun x ↦ congrArg r (hfix _ (hp x)), fun x hx ↦ ?_⟩
  have h := heq x
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, hfix x hx] at h ⊢
  exact sub_eq_iff_eq_add'.mp h

/-- If two expansions agree on a face, they have the same coefficients on every subface.
For uniqueness it suffices that the coordinates not identically zero after projection
are exactly those indexing that subface. -/
theorem TauCeti.eq_of_sum_prod_smul_eq_on_face {t : Finset ι}
    (hπ : ∀ u ⊆ t, ∀ i, (ℓ i).comp (π u) = 0 ↔ i ∉ u)
    {q r : Finset ι → E → F}
    (hq : ∀ u ⊆ t, Continuous (q u) ∧ ∀ x, q u (π u x) = q u x)
    (hr : ∀ u ⊆ t, Continuous (r u) ∧ ∀ x, r u (π u x) = r u x)
    (he : ∀ x, (∀ i ∉ t, ℓ i x = 0) →
      ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • q u x =
        ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • r u x) :
    ∀ u ⊆ t, q u = r u := by
  classical
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro hu
    let L := fun i : ↥u ↦ (ℓ i).comp (π u)
    have hd : Dense {x | ∀ i, L i x ≠ 0} :=
      ContinuousLinearMap.dense_setOf_forall_apply_ne_zero fun i h ↦
        (hπ u hu i).mp h i.property
    refine Continuous.ext_on hd (hq u hu).1 (hr u hu).1 fun x hx ↦ ?_
    have hz (i) (hi : i ∉ u) : ℓ i (π u x) = 0 :=
      DFunLike.congr_fun ((hπ u hu i).mpr hi) x
    have h := he (π u x) fun i hi ↦ hz i (mt (@hu i) hi)
    rw [← add_sum_erase _ _ (mem_powerset.mpr hu),
      ← add_sum_erase _ (fun v ↦ _ • r v _) (mem_powerset.mpr hu)] at h
    -- All other terms either belong to proper subfaces or have a vanishing factor.
    have heq : ∑ v ∈ t.powerset.erase u, (∏ i ∈ v, ℓ i (π u x)) • q v (π u x) =
        ∑ v ∈ t.powerset.erase u, (∏ i ∈ v, ℓ i (π u x)) • r v (π u x) := by
      refine sum_congr rfl fun v hv ↦ ?_
      by_cases hvu : v ⊆ u
      · rw [ih v (Finset.ssubset_iff_subset_ne.mpr ⟨hvu, ne_of_mem_erase hv⟩) (hvu.trans hu)]
      obtain ⟨i, hi, hiu⟩ := not_subset.mp hvu
      rw [prod_eq_zero hi (hz i hiu), zero_smul, zero_smul]
    rw [heq, add_left_inj, (hq u hu).2, (hr u hu).2] at h
    exact MulAction.injective₀ (prod_ne_zero_iff.mpr fun i hi ↦ hx ⟨i, hi⟩) h

/-- Expansion of a smooth function over the faces of a system of independent coordinates.
The two conditions say that projection kills precisely the omitted coordinates and
fixes every point on the face. The common kernel may be nontrivial. -/
theorem ContDiff.existsUnique_sum_prod_smul_of_projection [Fintype ι] (hf : ContDiff ℝ ∞ f)
    (hπ : ∀ t i, (ℓ i).comp (π t) = 0 ↔ i ∉ t)
    (hfix : ∀ t x, (∀ i ∉ t, ℓ i x = 0) → π t x = x) :
    ∃! q : Finset ι → E → F, (∀ t, ContDiff ℝ ∞ (q t)) ∧ (∀ t x, q t (π t x) = q t x) ∧
      ∀ x, f x = ∑ t : Finset ι, (∏ i ∈ t, ℓ i x) • q t x := by
  classical
  have hz (t) (x : E) (i) (hi : i ∉ t) : ℓ i (π t x) = 0 :=
    DFunLike.congr_fun ((hπ t i).mpr hi) x
  -- Solve simultaneously on all faces with fewer than n free coordinates.
  suffices ∀ n : ℕ, ∃ q : Finset ι → E → F, ∀ t : Finset ι, #t < n →
      ContDiff ℝ ∞ (q t) ∧ (∀ x, q t (π t x) = q t x) ∧
        ∀ x, (∀ i ∉ t, ℓ i x = 0) → f x = ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • q u x by
    obtain ⟨q, hq⟩ := this (Fintype.card ι + 1)
    have h t := hq t (Nat.lt_succ_of_le (card_le_univ t))
    have he (x : E) : f x = ∑ t : Finset ι, (∏ i ∈ t, ℓ i x) • q t x := by
      simpa only [powerset_univ] using (h univ).2.2 x (by simp)
    refine ⟨q, ⟨fun t ↦ (h t).1, fun t ↦ (h t).2.1, he⟩, fun r hr ↦ ?_⟩
    funext t
    refine TauCeti.eq_of_sum_prod_smul_eq_on_face (fun u _ ↦ hπ u)
      (fun u _ ↦ ⟨(hr.1 u).continuous, hr.2.1 u⟩)
      (fun u _ ↦ ⟨(h u).1.continuous, (h u).2.1⟩) ?_ t (subset_univ t)
    intro x _
    rw [powerset_univ, ← he, hr.2.2]
  intro n
  induction n with
  | zero => exact ⟨0, fun t ht ↦ (Nat.not_lt_zero _ ht).elim⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    have hsep (t : Finset ι) (i) (_ : i ∈ t) (j) (hj : j ∈ t) (hij : i ≠ j) :
        ∃ x, ℓ i (π t x) = 0 ∧ ℓ j (π t x) ≠ 0 := by
      -- The singleton face supplies an axis inside every face containing j.
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp (mt (hπ {j} j).mp (by simp))
      have hsub : ({j} : Finset ι) ⊆ t := singleton_subset_iff.mpr hj
      refine ⟨π {j} x, ?_⟩
      rw [hfix t _ (fun k hk ↦ hz _ x k (mt (@hsub k) hk))]
      exact ⟨hz _ x i (by simpa using hij), hx⟩
    choose! r hr using fun t (ht : #t = n) ↦
      hf.exists_face_term (hz t) (hfix t) (hsep t) (q := q)
        (fun u hu ↦ (hq u (ht ▸ card_lt_card hu)).1)
        (fun i hi ↦ (hq _ (ht ▸ card_lt_card (erase_ssubset hi))).2.2)
    let q' := fun t ↦ if #t = n then r t else q t
    have he (t) (ht : #t < n) : q' t = q t := ite_eq_right ht.ne
    refine ⟨q', fun t ht ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · rw [he t h]
      refine ⟨(hq t h).1, (hq t h).2.1, fun x hx ↦ ((hq t h).2.2 x hx).trans ?_⟩
      exact sum_congr rfl fun u hu ↦ by rw [he u ((card_le_card (mem_powerset.mp hu)).trans_lt h)]
    have hqt : q' t = r t := ite_eq_left h
    rw [hqt]
    refine ⟨(hr t h).1, (hr t h).2.1, fun x hx ↦ ((hr t h).2.2 x hx).trans ?_⟩
    rw [← sum_erase_add _ _ (mem_powerset_self t), hqt]
    exact congrArg (· + _) (sum_congr rfl fun u hu ↦ by
      rw [he u (h ▸ card_lt_card (mem_ssubsets.mp hu))])
