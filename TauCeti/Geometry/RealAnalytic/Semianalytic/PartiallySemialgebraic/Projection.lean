/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic

/-!
# Projections of partially semialgebraic sets

A set `s ⊆ E × (ι → ℝ)` is partially semialgebraic when, over a neighbourhood `U` of every base
point, it is a finite Boolean combination of sign conditions on functions `(u, x) ↦ ∑ₘ aₘ(u) xᵐ`
that are polynomial in the fibre coordinates `x`, with coefficients `aₘ` analytic on `U`
(`TauCeti.IsPartiallySemialgebraic`). This file proves that the class is closed under projection
along finitely many fibre coordinates, and that projecting away all fibre coordinates gives a
semianalytic subset of the base.

The proof separates the coefficients from the polynomials. Replacing every coefficient `aₘ` by a
new variable turns a presentation into a semialgebraic set `S`, and the original set is recovered
as the set of points `(u, x)` such that `(a(u), x) ∈ S`. The projection of `S` along the forgotten
coordinates is semialgebraic by the Tarski–Seidenberg theorem, and substituting the same analytic
coefficients `a(u)` into it describes the projection of the original set. So a single
semialgebraic set, chosen once for the whole neighbourhood, describes the projection there; no
choice is made base point by base point.

## Main results

* `TauCeti.IsAnalyticCoeffBooleanCombination.exists_eq_setOf_sumElim_mem`: a Boolean combination
  of analytic-coefficient polynomial sign conditions is a semialgebraic set with finitely many
  analytic functions of the base substituted for some of its coordinates.
* `TauCeti.IsAnalyticCoeffBooleanCombination.image_prodMap_comp_inl`: the projection forgetting
  finitely many fibre coordinates of a Boolean combination of analytic-coefficient polynomial sign
  conditions on `U` is again one.
* `TauCeti.PartiallySemialgebraicAt.image_prodMap_comp_inl` and
  `TauCeti.IsPartiallySemialgebraic.image_prodMap_comp_inl`: projections of partially
  semialgebraic sets along finitely many fibre coordinates are partially semialgebraic.
* `TauCeti.PartiallySemialgebraicAt.semianalyticAt_image_fst` and
  `TauCeti.IsPartiallySemialgebraic.isSemianalytic_image_fst`: the projection to the base of a
  partially semialgebraic set with finitely many fibre coordinates is semianalytic.

## References

S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di Pisa
(3) 18 (1964), 449–474, §1, for partially semialgebraic sets and their projections.
-/

public section

open MvPolynomial Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι κ : Type*}

/-- **Separating the coefficients.** A Boolean combination `t` of analytic-coefficient polynomial
sign conditions on `U` is the set of points `(u, x)` such that `(c u, x)` lies in a semialgebraic
set `S`, for finitely many functions `c · j` analytic on `U`. The values `c u j` are coefficients of
the polynomials of a sign-condition presentation of `t`. -/
theorem IsAnalyticCoeffBooleanCombination.exists_eq_setOf_sumElim_mem {U : Set E}
    {t : Set (E × (ι → ℝ))} (ht : IsAnalyticCoeffBooleanCombination U t) :
    ∃ (N : ℕ) (c : E → Fin N → ℝ), (∀ j, AnalyticOnNhd ℝ (c · j) U) ∧
      ∃ S : Set (Fin N ⊕ ι → ℝ), IsSemialgebraic S ∧
        t = {p | Sum.elim (c p.1) p.2 ∈ S} := by
  classical
  obtain ⟨m, f, hf, Φ, rfl⟩ := ht.exists_eq_setOf_sign
  have hf' := fun i => isAnalyticCoeffPolynomialOn_def.1 (hf i)
  choose P hP hfP using hf'
  -- The polynomial `P i` with each coefficient `(P i).coeff d` replaced by the variable
  -- `Sum.inl (i, d)`.
  let Q : Fin m → MvPolynomial (Fin m × (ι →₀ ℕ) ⊕ ι) ℝ := fun i =>
    ∑ d ∈ (P i).support, X (Sum.inl (i, d)) * rename Sum.inr (monomial d 1)
  have hQ (p : E × (ι → ℝ)) (i : Fin m) :
      f i p = eval (Sum.elim (fun a => (P a.1).coeff a.2 p.1) p.2) (Q i) := by
    simp [Q, hfP, eval₂_eq, eval_rename, eval_monomial, Finsupp.prod]
  -- Only finitely many of the coefficient variables `Sum.inl (i, d)` matter.
  obtain ⟨N, a, S, hS, hSa⟩ := (isSemialgebraic_setOf_sign_eval Q Φ).exists_sumElim_mem_iff
  refine ⟨N, fun u j => (P (a j).1).coeff (a j).2 u, fun j => hP (a j).1 (a j).2, S, hS, ?_⟩
  ext p
  simp only [mem_ofPred_eq, hQ]
  exact hSa _ p.2

/-- Forgetting the coordinates `h p` of the set of points `p` with `(c (g p), h p) ∈ S`, where
`p ↦ (g p, h p)` is surjective, leaves the set of points `q` with `c q ∈ (· ∘ Sum.inl) '' S`. -/
private theorem image_setOf_sumElim_mem {P Q A : Type*} {g : P → Q} {h : P → κ → ℝ}
    (hgh : ∀ q z, ∃ p, g p = q ∧ h p = z) (c : Q → A → ℝ) (S : Set (A ⊕ κ → ℝ)) :
    g '' {p | Sum.elim (c (g p)) (h p) ∈ S} = c ⁻¹' ((fun z => z ∘ Sum.inl) '' S) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp, Sum.elim_comp_inl _ _⟩
  · rintro ⟨z, hz, hzc⟩
    obtain ⟨p, rfl, hp⟩ := hgh q (z ∘ Sum.inr)
    refine ⟨p, ?_, rfl⟩
    rwa [mem_ofPred_eq, hp, ← hzc, Sum.elim_comp_inl_inr]

/-- **Projection along the fibre.** If `t ⊆ E × (ι ⊕ κ → ℝ)` is a Boolean combination of
analytic-coefficient polynomial sign conditions on `U`, then so is its projection to
`E × (ι → ℝ)` forgetting the finitely many fibre coordinates `κ`. -/
theorem IsAnalyticCoeffBooleanCombination.image_prodMap_comp_inl [Finite κ] {U : Set E}
    {t : Set (E × (ι ⊕ κ → ℝ))} (ht : IsAnalyticCoeffBooleanCombination U t) :
    IsAnalyticCoeffBooleanCombination U (Prod.map id (fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) '' t) := by
  obtain ⟨m, c, hc, S, hS, rfl⟩ := ht.exists_eq_setOf_sumElim_mem
  -- Regroup the coordinates `A ⊕ (ι ⊕ κ)` of `S` as `(A ⊕ ι) ⊕ κ`, and forget `κ`.
  have hS' := (hS.preimage_comp (Equiv.sumAssoc _ ι κ).symm).image_comp_inl
  have h : {p : E × (ι ⊕ κ → ℝ) | Sum.elim (c p.1) p.2 ∈ S} =
      {p | Sum.elim (Sum.elim (c p.1) (p.2 ∘ Sum.inl)) (p.2 ∘ Sum.inr) ∈
        (fun z => z ∘ (Equiv.sumAssoc _ ι κ).symm) ⁻¹' S} := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage]
    congr! 1
    ext (a | i | k) <;> simp
  have h' := image_setOf_sumElim_mem (g := Prod.map id fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl)
    (h := fun p => p.2 ∘ Sum.inr) (fun q z => ⟨(q.1, Sum.elim q.2 z), by simp⟩)
    (fun q => Sum.elim (c q.1) q.2) ((fun z => z ∘ (Equiv.sumAssoc _ ι κ).symm) ⁻¹' S)
  simp only [Prod.map_fst, Prod.map_snd, id_eq] at h'
  rw [h, h']
  exact hS'.isAnalyticCoeffBooleanCombination_preimage_sumElim hc

/-- **Projection along the fibre.** If `s ⊆ E × (ι ⊕ κ → ℝ)` is partially semialgebraic over `u`,
then so is its projection to `E × (ι → ℝ)` forgetting the finitely many fibre coordinates `κ`. -/
theorem PartiallySemialgebraicAt.image_prodMap_comp_inl [Finite κ] {s : Set (E × (ι ⊕ κ → ℝ))}
    {u : E} (hs : PartiallySemialgebraicAt s u) :
    PartiallySemialgebraicAt (Prod.map id (fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) '' s) u := by
  obtain ⟨U, hU, t, ht, hst⟩ := partiallySemialgebraicAt_def.1 hs
  refine partiallySemialgebraicAt_def.2 ⟨U, hU, _, ht.image_prodMap_comp_inl, ?_⟩
  -- The projection does not move base points, so it commutes with restricting to `U`.
  have h (r : Set (E × (ι ⊕ κ → ℝ))) :
      Prod.map id (fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) '' r ∩ Prod.fst ⁻¹' U =
        Prod.map id (fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) '' (r ∩ Prod.fst ⁻¹' U) :=
    (image_inter_preimage _ _ _).symm
  rw [h, h, hst]

/-- **Projection along the fibre.** The projection of a partially semialgebraic set
`s ⊆ E × (ι ⊕ κ → ℝ)` to `E × (ι → ℝ)`, forgetting the finitely many fibre coordinates `κ`, is
partially semialgebraic. -/
theorem IsPartiallySemialgebraic.image_prodMap_comp_inl [Finite κ] {s : Set (E × (ι ⊕ κ → ℝ))}
    (hs : IsPartiallySemialgebraic s) :
    IsPartiallySemialgebraic (Prod.map id (fun x : ι ⊕ κ → ℝ => x ∘ Sum.inl) '' s) :=
  isPartiallySemialgebraic_iff.2 fun u => (hs.partiallySemialgebraicAt u).image_prodMap_comp_inl

/-- **Projection to the base.** If `s ⊆ E × (κ → ℝ)`, with finitely many fibre coordinates, is
partially semialgebraic over `u`, then its projection `Prod.fst '' s` to the base is semianalytic
at `u`. -/
theorem PartiallySemialgebraicAt.semianalyticAt_image_fst [Finite κ] {s : Set (E × (κ → ℝ))}
    {u : E} (hs : PartiallySemialgebraicAt s u) : SemianalyticAt (Prod.fst '' s) u := by
  obtain ⟨U, hU, t, ht, hst⟩ := partiallySemialgebraicAt_def.1 hs
  obtain ⟨m, c, hc, S, hS, rfl⟩ := ht.exists_eq_setOf_sumElim_mem
  refine semianalyticAt_def.2
    ⟨U, hU, _, hS.image_comp_inl.isAnalyticBooleanCombination_preimage hc, ?_⟩
  have h := image_setOf_sumElim_mem (g := (Prod.fst : E × (κ → ℝ) → E)) (h := Prod.snd)
    (fun q z => ⟨(q, z), rfl, rfl⟩) c S
  rw [← h, ← image_inter_preimage, hst, image_inter_preimage]

/-- **Projection to the base.** The projection `Prod.fst '' s` to the base of a partially
semialgebraic set `s ⊆ E × (κ → ℝ)`, with finitely many fibre coordinates, is semianalytic. -/
theorem IsPartiallySemialgebraic.isSemianalytic_image_fst [Finite κ] {s : Set (E × (κ → ℝ))}
    (hs : IsPartiallySemialgebraic s) : IsSemianalytic (Prod.fst '' s) :=
  isSemianalytic_iff.2 fun u => (hs.partiallySemialgebraicAt u).semianalyticAt_image_fst

end TauCeti
