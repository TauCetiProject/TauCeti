/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# Attaching a long continuation cylinder to an end of the pair of pants

Let `(K, J)` be Floer data on the pair of pants `Σ = ℂ ∖ {0, 1}` that are cylindrical at the end
`q`: in the positive end coordinates `(s, t)` of `q` (`TauCeti.Floer.positiveEndCoord`) they are
`G'(t, x) dt` and `J_q(t, x)` for `s ≥ T₀`. Let `(H, J')` be a homotopy of Floer data on the
cylinder `ℝ × ℝ/ℤ`, constant in `s` for `|s| ≥ S`, that starts at `(G', J_q)`. For large `R` the
data on `Σ` that are `(K, J)` below the height `R` on the end `q`, and `(H, J')` translated by `2R`
above it, are smooth. Between the heights `T₀` and `2R - S` they are `(G' dt, J_q)`, a neck whose
length tends to infinity with `R`. The product on Floer homology defined with these data is compared
with the composition of the product for `(K, J)` and the continuation map of `(H, J')`.

The long-neck datum `TauCeti.Floer.pairOfPantsContinuationPerturbation` of the pair-of-pants product
with a continuation neck at one end is the special case in which `K` is the pair-of-pants
perturbation and the homotopy is `TauCeti.Floer.continuationHomotopy`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_update_eq_endConcatPerturbation`).

## Main definitions

* `TauCeti.Floer.endConcat`: the family on `Σ` that is `D₁` below the height `R` on the end `q` and
  the translate by `2R` of the family `D₂` on the cylinder above it.
* `TauCeti.Floer.endConcatPerturbation`: the same for a perturbation one-form on `Σ` and a one-form
  `D(s, t, x) dt` on the cylinder.

## Main results

* `TauCeti.Floer.endConcat_of_le_sub`, `TauCeti.Floer.endConcat_positiveEndChart_add`,
  `TauCeti.Floer.endConcatPerturbation_of_le_sub`,
  `TauCeti.Floer.endConcatPerturbation_eq_smul_endAngularForm`: if the data fit together, each of
  the two descriptions holds on the whole neck.
* `TauCeti.Floer.endConcat_positiveEndChart_of_le`,
  `TauCeti.Floer.endConcatPerturbation_eq_smul_endAngularForm_of_le`: the concatenated data are
  cylindrical on every end, with the end data of the homotopy at `q`.
* `TauCeti.Floer.endConcat_stationary`,
  `TauCeti.Floer.endConcatPerturbation_positiveEndHamiltonian`: attaching the stationary cylinder of
  the end datum changes nothing.
* `TauCeti.Floer.pairOfPantsContinuationPerturbation_update_eq_endConcatPerturbation`: the
  pair-of-pants perturbation with a continuation neck at the height `2R` of one end is a
  concatenation.
* `TauCeti.Floer.contDiffOn_uncurry_endConcat`,
  `TauCeti.Floer.contDiffOn_toContinuousLinearMap_endConcat`,
  `TauCeti.Floer.contDiffOn_uncurry_endConcatPerturbation`: the concatenation of smooth data is
  smooth.
* `TauCeti.Floer.perturbationPullback_endConcatPerturbation_stdComplexLineReal` and
  `TauCeti.Floer.perturbationPullback_endConcatPerturbation_stdComplexLineImag`: in the end chart
  translated by `2R`, above the height `T₀` of the end, the perturbation is `D dt`.
* `TauCeti.SymplecticForm.hamiltonianCurvature_endConcatPerturbation_of_lt_sub` and
  `TauCeti.SymplecticForm.det_mul_hamiltonianCurvature_endConcatPerturbation`: its curvature is
  that of `K` below the height `2R - S`, and `∂_s D` in the translated end chart above the height
  `T₀` of the end.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of cylinders to the ends of a surface.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
-/

public section

open Filter Function Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti

namespace Floer

section Defs

variable {X Y : Type*}

/-- **The concatenation at an end.** For a family `D₁` on the pair of pants and a family `D₂` on
the cylinder, `endConcat q D₁ D₂ R` is `D₁` at the points whose positive end coordinates `(s, t)` on
the end `q` have `s < R`, and `D₂(s - 2R, t)` at the others. So `D₂` is centred at the height `2R`,
and the two families are cut at the height `R`, in the middle of the neck. -/
noncomputable def endConcat (q : Puncture) (D₁ D₂ : ℝ × ℝ → X) (R : ℝ) (z : ℝ × ℝ) : X :=
  open scoped Classical in
  if (positiveEndCoord q z).1 < R then D₁ z else D₂ (positiveEndCoord q z - (2 * R, 0))

/-- **The concatenation of a perturbation with a cylinder at an end.** For a perturbation one-form
`K` on the pair of pants and a family `D` of functions on the cylinder,
`endConcatPerturbation q K D R` is `K` at the points whose positive end coordinates `(s, t)` on the
end `q` have `s < R`, and `D(s - 2R, t) dt` at the others. The factor `endSign` compares the angular
coordinate `t` of the positive end chart with the angular form `TauCeti.Floer.endAngularForm`. -/
noncomputable def endConcatPerturbation (q : Puncture) (K : ℂ → X → ℂ →L[ℝ] ℝ)
    (D : ℝ × ℝ → X → ℝ) (R : ℝ) (w : ℂ) (x : X) : ℂ →L[ℝ] ℝ :=
  open scoped Classical in
  if q.endSign * (q.endCoord w).re < R then K w x else
    (q.endSign * D (positiveEndCoord q (Complex.equivRealProdCLM w) - (2 * R, 0)) x) •
      q.endAngularForm w

variable {q : Puncture} {D₁ D₂ : ℝ × ℝ → X} {D : ℝ → X} {T₀ R S : ℝ} {z : ℝ × ℝ}

/-- Below the height `R` the concatenation is the family on the pair of pants. -/
theorem endConcat_of_lt (hz : (positiveEndCoord q z).1 < R) : endConcat q D₁ D₂ R z = D₁ z :=
  ite_eq_left hz

/-- Above the height `R` the concatenation is the translate of the family on the cylinder. -/
theorem endConcat_of_le (hz : R ≤ (positiveEndCoord q z).1) :
    endConcat q D₁ D₂ R z = D₂ (positiveEndCoord q z - (2 * R, 0)) :=
  ite_eq_right hz.not_gt

/-- A property of all values of `D₁` on a set and of all values of `D₂` holds for the values of the
concatenation on that set. -/
theorem endConcat_induction {P : X → Prop} {A : Set (ℝ × ℝ)} (h₁ : ∀ z ∈ A, P (D₁ z))
    (h₂ : ∀ z, P (D₂ z)) (q : Puncture) (R : ℝ) (hz : z ∈ A) : P (endConcat q D₁ D₂ R z) := by
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · exact endConcat_of_lt (D₂ := D₂) h ▸ h₁ z hz
  · exact endConcat_of_le (D₁ := D₁) h ▸ h₂ _

/-- Applying a function to the values commutes with concatenation. -/
theorem apply_endConcat (g : X → Y) (q : Puncture) (D₁ D₂ : ℝ × ℝ → X) (R : ℝ) (z : ℝ × ℝ) :
    g (endConcat q D₁ D₂ R z) = endConcat q (fun z ↦ g (D₁ z)) (fun z ↦ g (D₂ z)) R z := by
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · rw [endConcat_of_lt h, endConcat_of_lt h]
  · rw [endConcat_of_le h, endConcat_of_le h]

/-- If `D₁` is the end datum `D` beyond the height `T₀` and `D₂` starts at `D`, the concatenation is
`D₁` up to the height `2R - S`. -/
theorem endConcat_of_le_sub (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hR : max T₀ 0 < R)
    (hz : (positiveEndCoord q z).1 ≤ 2 * R - S) : endConcat q D₁ D₂ R z = D₁ z := by
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · exact endConcat_of_lt h
  · obtain ⟨hT, h0⟩ := max_lt_iff.1 (hR.trans_le h)
    rw [endConcat_of_le h, h₂ _ (by simp only [Prod.fst_sub]; linarith), Prod.snd_sub, sub_zero,
      ← h₁ _ hT.le, positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord h0]

/-- **Attaching a stationary cylinder changes nothing.** If `D₁` is the end datum `D` beyond the
height `T₀` of the end `q`, its concatenation with the cylinder of this end datum is `D₁`. -/
theorem endConcat_stationary (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (hR : max T₀ 0 < R) : endConcat q D₁ (fun ζ ↦ D ζ.2) R = D₁ :=
  funext fun z ↦ endConcat_of_le_sub (S := 2 * R - (positiveEndCoord q z).1) h₁ (fun _ _ ↦ rfl) hR
    (by linarith)

/-- The concatenation of two constant families with the same value is constant. -/
@[simp]
theorem endConcat_const (q : Puncture) (c : X) (R : ℝ) :
    endConcat q (fun _ ↦ c) (fun _ ↦ c) R = fun _ ↦ c :=
  funext fun _ ↦ ite_self c

/-- If `D₁` is the end datum `D` beyond the height `T₀` and `D₂` starts at `D`, the concatenation is
the translate of `D₂` beyond every height `T ≥ T₀` with `T > 0`. -/
theorem endConcat_eq_comp_positiveEndCoord
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hS : S ≤ R)
    (hz : max T₀ 0 < (positiveEndCoord q z).1) :
    endConcat q D₁ D₂ R z = D₂ (positiveEndCoord q z - (2 * R, 0)) := by
  rcases lt_or_ge (positiveEndCoord q z).1 R with h | h
  · obtain ⟨hT, h0⟩ := max_lt_iff.1 hz
    rw [endConcat_of_lt h, h₂ _ (by simp only [Prod.fst_sub]; linarith), Prod.snd_sub, sub_zero,
      ← h₁ _ hT.le, positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord h0]
  · exact endConcat_of_le h

/-- A family of period one in `t` on the cylinder, translated by `2R` and read in the positive end
coordinates, is the family itself in the positive end chart translated by `2R`. -/
private theorem apply_positiveEndCoord_positiveEndChart_add_sub
    (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t)) (ζ : ℝ × ℝ) :
    D₂ (positiveEndCoord q (positiveEndChart q (ζ + (2 * R, 0))) - (2 * R, 0)) = D₂ ζ := by
  have h := congrFun (comp_positiveEndCoord_positiveEndChart
    (ξ := fun ζ ↦ D₂ (ζ - (2 * R, 0))) (fun s t ↦ by simpa using hper (s - 2 * R) t) q)
    (ζ + (2 * R, 0))
  simpa using h

/-- **The concatenation in the translated end chart.** In the positive end chart of `q`, translated
by `2R`, the concatenation is the family `D₂` on the cylinder, at the heights `s` with
`s + 2R > max T₀ 0`. -/
theorem endConcat_positiveEndChart_add
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t))
    (hS : S ≤ R) {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1 + 2 * R) :
    endConcat q D₁ D₂ R (positiveEndChart q (ζ + (2 * R, 0))) = D₂ ζ := by
  rw [endConcat_eq_comp_positiveEndCoord h₁ h₂ hS (by simpa using hζ),
    apply_positiveEndCoord_positiveEndChart_add_sub hper]

/-- The concatenation at the end `q` does not change a family on the other ends. -/
theorem endConcat_positiveEndChart_of_ne {r : Puncture} (hr : r ≠ q) (hR : 0 < R) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) :
    endConcat q D₁ D₂ R (positiveEndChart r ζ) = D₁ (positiveEndChart r ζ) :=
  endConcat_of_lt ((positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr hζ).2.trans_lt hR)

/-- **The ends of the concatenation.** Let `D₁` be `D_r(t)` beyond the height `T₀` on every end
`r`, and let `D₂`, of period one in `t`, be `D'_q(t)` for `s ≥ S`. If `D'_r = D_r` on the other
ends, the concatenation is `D'_r(t)` beyond the height `max T₀ (2R + S)` on every end `r`. -/
theorem endConcat_positiveEndChart_of_le {D D' : Puncture → ℝ → X}
    (h₁ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart r ζ) = D r ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → D₂ ζ = D' q ζ.2) (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t))
    (hD : ∀ r ≠ q, D' r = D r) (hR : 0 < R) (hS : -R ≤ S) (r : Puncture) {ζ : ℝ × ℝ}
    (hζ : max T₀ (2 * R + S) ≤ ζ.1) :
    endConcat q D₁ D₂ R (positiveEndChart r ζ) = D' r ζ.2 := by
  obtain ⟨hT, hζ⟩ := max_le_iff.1 hζ
  obtain rfl | hr := eq_or_ne r q
  · have hζR : ζ = (ζ - (2 * R, 0)) + (2 * R, 0) := by simp
    rw [endConcat_of_le (by rw [fst_positiveEndCoord_positiveEndChart]; linarith), hζR,
      apply_positiveEndCoord_positiveEndChart_add_sub hper, ← hζR,
      h₂ _ (by simp only [Prod.fst_sub]; linarith), Prod.snd_sub, sub_zero]
  · rw [endConcat_positiveEndChart_of_ne hr hR (by linarith), h₁ r ζ hT, hD r hr]

variable {K : ℂ → X → ℂ →L[ℝ] ℝ} {E : ℝ × ℝ → X → ℝ} {G H : Puncture → ℝ → X → ℝ} {w : ℂ}

/-- Below the height `R` the concatenation is the perturbation on the pair of pants. -/
theorem endConcatPerturbation_of_lt (hw : q.endSign * (q.endCoord w).re < R) :
    endConcatPerturbation q K E R w = K w :=
  funext fun _ ↦ ite_eq_left hw

/-- Above the height `R` the concatenation is the translate of the one-form on the cylinder. -/
theorem endConcatPerturbation_of_le (hw : R ≤ q.endSign * (q.endCoord w).re) (x : X) :
    endConcatPerturbation q K E R w x =
      (q.endSign * E (positiveEndCoord q (Complex.equivRealProdCLM w) - (2 * R, 0)) x) •
        q.endAngularForm w :=
  ite_eq_right hw.not_gt

/-- The longitudinal positive end coordinate of `w`, shifted by `a`, is `±Re(endCoord w) - a`. -/
private theorem fst_positiveEndCoord_sub (w : ℂ) (a : ℝ) :
    (positiveEndCoord q (Complex.equivRealProdCLM w) - (a, 0)).1 =
      q.endSign * (q.endCoord w).re - a := by
  simp only [Prod.fst_sub, fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]

/-- The end Hamiltonian of `H_q`, read at the positive end coordinates of `w` shifted in `s` and
multiplied by the sign of the end, is `H_q` at the angular coordinate of `w`. -/
private theorem endSign_mul_positiveEndHamiltonian_positiveEndCoord_sub (w : ℂ) (a : ℝ) (x : X) :
    q.endSign * positiveEndHamiltonian G q
        (positiveEndCoord q (Complex.equivRealProdCLM w) - (a, 0)).2 x =
      G q (q.endCoord w).im x := by
  rw [positiveEndHamiltonian_apply, Prod.snd_sub, sub_zero, snd_positiveEndCoord,
    ContinuousLinearEquiv.symm_apply_apply, endSign_mul_endSign_mul, endSign_mul_endSign_mul]

/-- On the heights where `K` is the end datum `G_q(t) dt` and the one-form on the cylinder has not
left the datum at which it starts, the two one-forms that are concatenated agree. -/
private theorem smul_endAngularForm_eq (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2)
    (hT : T₀ ≤ q.endSign * (q.endCoord w).re) (hw : q.endSign * (q.endCoord w).re ≤ 2 * R - S)
    (x : X) :
    (q.endSign * E (positiveEndCoord q (Complex.equivRealProdCLM w) - (2 * R, 0)) x) •
      q.endAngularForm w = K w x := by
  rw [hE _ (by rw [fst_positiveEndCoord_sub]; linarith), hK w x hT,
    endSign_mul_positiveEndHamiltonian_positiveEndCoord_sub]

/-- If `K` is the end datum `G_q(t) dt` beyond the height `T₀` and the one-form on the cylinder
starts at this datum, the concatenation is `K` up to the height `2R - S`. -/
theorem endConcatPerturbation_of_le_sub (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2) (hR : T₀ ≤ R)
    (hw : q.endSign * (q.endCoord w).re ≤ 2 * R - S) :
    endConcatPerturbation q K E R w = K w := by
  rcases lt_or_ge (q.endSign * (q.endCoord w).re) R with h | h
  · exact endConcatPerturbation_of_lt h
  · funext x
    rw [endConcatPerturbation_of_le h, smul_endAngularForm_eq hK hE (hR.trans h) hw]

/-- If `K` is the end datum `G_q(t) dt` beyond the height `T₀` and the one-form on the cylinder
starts at this datum, the concatenation is the translate of the one-form on the cylinder beyond the
height `T₀`. -/
theorem endConcatPerturbation_eq_smul_endAngularForm
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2) (hS : S ≤ R)
    (hw : T₀ ≤ q.endSign * (q.endCoord w).re) (x : X) :
    endConcatPerturbation q K E R w x =
      (q.endSign * E (positiveEndCoord q (Complex.equivRealProdCLM w) - (2 * R, 0)) x) •
        q.endAngularForm w := by
  rcases lt_or_ge (q.endSign * (q.endCoord w).re) R with h | h
  · rw [endConcatPerturbation_of_lt h, smul_endAngularForm_eq hK hE hw (by linarith)]
  · exact endConcatPerturbation_of_le h x

/-- **Attaching a stationary cylinder changes nothing.** If `K` is the end datum `G_q(t) dt` beyond
the height `T₀ ≤ R`, its concatenation with the cylinder of this end datum is `K`. -/
theorem endConcatPerturbation_positiveEndHamiltonian
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w) (hR : T₀ ≤ R) :
    endConcatPerturbation q K (fun ζ ↦ positiveEndHamiltonian G q ζ.2) R = K :=
  funext fun w ↦ endConcatPerturbation_of_le_sub (S := 2 * R - q.endSign * (q.endCoord w).re) hK
    (fun _ _ ↦ rfl) hR (by linarith)

/-- **The ends of the concatenation.** Let `K` be `G_r(t) dt` beyond the height `T₀` on every end
`r`, and let the one-form on the cylinder be the end datum of `H_q` for `s ≥ S`. If `H_r = G_r` on
the other ends, the concatenation is `H_r(t) dt` beyond the height `max T₀ (2R + S)` on every end
`r`. -/
theorem endConcatPerturbation_eq_smul_endAngularForm_of_le
    (hK : ∀ r w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = G r (r.endCoord w).im x • r.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → E ζ = positiveEndHamiltonian H q ζ.2) (hGH : ∀ r ≠ q, H r = G r)
    (hR : 0 < R) (hS : -R ≤ S) (r : Puncture) {w : ℂ} (x : X)
    (hw : max T₀ (2 * R + S) ≤ r.endSign * (r.endCoord w).re) :
    endConcatPerturbation q K E R w x = H r (r.endCoord w).im x • r.endAngularForm w := by
  obtain ⟨hT, hw⟩ := max_le_iff.1 hw
  obtain rfl | hr := eq_or_ne r q
  · rw [endConcatPerturbation_of_le (by linarith),
      hE _ (by rw [fst_positiveEndCoord_sub]; linarith),
      endSign_mul_positiveEndHamiltonian_positiveEndCoord_sub]
  · have h := endSign_mul_re_endCoord_nonpos hr (w := w) (by linarith)
    rw [endConcatPerturbation_of_lt (h.trans_lt hR), hK r w x hT, hGH r hr]

/-- **The pair-of-pants perturbation with a continuation neck is a concatenation.** If `G` and `H`
agree on the ends other than `q` and `2 ≤ R`, the pair-of-pants perturbation with a continuation
neck at the height `2R` of the end `q` is the concatenation at `q` of the pair-of-pants
perturbation of `G` with the continuation homotopy from `G'_q` to `H'_q`, the end Hamiltonians read
in the positive end chart. -/
theorem pairOfPantsContinuationPerturbation_update_eq_endConcatPerturbation
    (hGH : ∀ p ≠ q, G p = H p) (L : Puncture → ℝ) (hR : 2 ≤ R) :
    pairOfPantsContinuationPerturbation G H (update L q (2 * R)) =
      endConcatPerturbation q (pairOfPantsPerturbation G)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) R := by
  funext w x
  rcases lt_or_ge (q.endSign * (q.endCoord w).re) R with h | h
  · rw [endConcatPerturbation_of_lt h,
      pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_ne_eq_of_le hGH
        (by rw [update_self]; linarith)]
  · have hs := endSign_mul_endSign_mul (q := q) (1 : ℝ)
    rw [endConcatPerturbation_of_le h,
      pairOfPantsContinuationPerturbation_eq_smul_endAngularForm_of_two_le (by linarith),
      update_self, continuationHomotopy_def, continuationHomotopy_def]
    simp only [Prod.fst_sub, Prod.snd_sub, fst_positiveEndCoord, snd_positiveEndCoord,
      ContinuousLinearEquiv.symm_apply_apply, sub_zero, positiveEndHamiltonian_apply,
      endSign_mul_endSign_mul]
    congr 1
    linear_combination (-(G q (q.endCoord w).im x) - Real.smoothTransition
      (q.endSign * (q.endCoord w).re - 2 * R) * (H q (q.endCoord w).im x -
        G q (q.endCoord w).im x)) * hs

section Pullback

variable (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2)
    (hper : ∀ s t, E (s, t + 1) = E (s, t)) (hS : S ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1 + 2 * R)
include hK hE hper hS hζ

/-- **The concatenated perturbation in the translated end chart** is the one-form `E(s, t, x) dt` on
the cylinder, at the heights `s` with `s + 2R ≥ T₀`. -/
theorem perturbationPullback_endConcatPerturbation (v : ℝ × ℝ) (x : X) :
    perturbationPullback (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x Complex.I)
        v ζ x = E ζ x * v.2 := by
  rw [perturbationPullback_comp_add_right, perturbationPullback_positiveEndChart_of_eq_smul
    (c := fun x ↦ q.endSign * E ζ x) fun x ↦ ?_, endSign_mul_endSign_mul]
  rw [endConcatPerturbation_eq_smul_endAngularForm hK hE hS (by simpa using hζ),
    ContinuousLinearEquiv.apply_symm_apply, apply_positiveEndCoord_positiveEndChart_add_sub hper]

/-- The `ds` component of the concatenated perturbation vanishes in the translated end chart, at the
heights `s` with `s + 2R ≥ T₀`. -/
theorem perturbationPullback_endConcatPerturbation_stdComplexLineReal :
    perturbationPullback (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal ζ = fun _ ↦ 0 := by
  funext x
  rw [perturbationPullback_endConcatPerturbation hK hE hper hS hζ, stdComplexLineReal_eq, mul_zero]

/-- The `dt` component of the concatenated perturbation in the translated end chart is the family
`E` on the cylinder, at the heights `s` with `s + 2R ≥ T₀`. -/
theorem perturbationPullback_endConcatPerturbation_stdComplexLineImag :
    perturbationPullback (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag ζ = E ζ := by
  funext x
  rw [perturbationPullback_endConcatPerturbation hK hE hper hS hζ, stdComplexLineImag_eq, mul_one]

end Pullback

end Defs

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {q : Puncture} {T₀ R S : ℝ} {n : WithTop ℕ∞}

/-- A smooth family on the cylinder, of period one in `t`, translated and read in the positive end
coordinates, is smooth on the pair of pants. -/
private theorem contDiffAt_uncurry_comp_positiveEndCoord_sub {D : ℝ × ℝ → E → F}
    (hD : ContDiff ℝ n (uncurry D)) (hper : ∀ s t, D (s, t + 1) = D (s, t)) (R : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (x : E) :
    ContDiffAt ℝ n (uncurry fun z ↦ D (positiveEndCoord q z - (2 * R, 0))) (z, x) :=
  contDiffAt_uncurry_comp_positiveEndCoord q (F := fun ζ ↦ D (ζ - (2 * R, 0)))
    (hD.comp (f := fun p : (ℝ × ℝ) × E ↦ (p.1 - (2 * R, 0), p.2)) (by fun_prop))
    (fun p ↦ by
      rw [show p + (0, 1) - (2 * R, 0) = (p.1 - 2 * R, p.2 + 1) by ext <;> simp, hper]
      congr 1
      ext <;> simp)
    (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) x

/-- **Smoothness by gluing over the neck.** A function which is `g₁` where the height on the end
`q` is below `b`, and `g₂` where it is above `a < b`, is `Cⁿ` on the pair of pants if `g₁` is, and
if `g₂` is `Cⁿ` at every point of the pair of pants. -/
private theorem contDiffOn_of_eq_of_eq {f g₁ g₂ : (ℝ × ℝ) × E → F} {a b : ℝ} (hab : a < b)
    (h₁ : ∀ p : (ℝ × ℝ) × E, (positiveEndCoord q p.1).1 < b → f p = g₁ p)
    (h₂ : ∀ p : (ℝ × ℝ) × E, a < (positiveEndCoord q p.1).1 → f p = g₂ p)
    (hg₁ : ContDiffOn ℝ n g₁ (thricePuncturedSphereReal ×ˢ univ))
    (hg₂ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContDiffAt ℝ n g₂ (z, x)) :
    ContDiffOn ℝ n f (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  have hcont : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ (positiveEndCoord q p.1).1) (z, x) :=
    (contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 0)).continuousAt.comp (x := (z, x))
      continuousAt_fst
  -- The open sets of heights below `b` and above `a` cover the pair of pants.
  rcases lt_or_ge (positiveEndCoord q z).1 b with h | h
  · refine ((hg₁.contDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
      ⟨hz, mem_univ x⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcont.eventually_lt_const h] with p hp
    exact h₁ p hp
  · refine ((hg₂ z hz x).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcont.eventually_const_lt (hab.trans_le h)] with p hp
    exact h₂ p hp

/-- **The concatenation at an end is smooth.** Let `D₁` be `Cⁿ` on the pair of pants and `D₂`
`Cⁿ` on the cylinder, of period one in `t`, jointly with the point of `E`. If `D₁` is the end datum
`D` beyond the height `T₀` of the end `q`, and `D₂` is `D` for `s ≤ -S`, then their concatenation is
`Cⁿ` for `R` larger than `T₀` and `0`, and at least `S`. -/
theorem contDiffOn_uncurry_endConcat {D₁ D₂ : ℝ × ℝ → E → F} {D : ℝ → E → F}
    (hD₁ : ContDiffOn ℝ n (uncurry D₁) (thricePuncturedSphereReal ×ˢ univ))
    (hD₂ : ContDiff ℝ n (uncurry D₂)) (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t))
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hR : max T₀ 0 < R) (hS : S ≤ R) :
    ContDiffOn ℝ n (uncurry (endConcat q D₁ D₂ R)) (thricePuncturedSphereReal ×ˢ univ) :=
  -- The open sets `s < 2R - S` and `s > max T₀ 0` cover the pair of pants.
  contDiffOn_of_eq_of_eq (q := q) (a := max T₀ 0) (b := 2 * R - S) (by linarith)
    (fun p hp ↦ congrFun (endConcat_of_le_sub h₁ h₂ hR hp.le) p.2)
    (fun p hp ↦ congrFun (endConcat_eq_comp_positiveEndCoord h₁ h₂ hS hp) p.2) hD₁
    fun z hz x ↦ contDiffAt_uncurry_comp_positiveEndCoord_sub hD₂ hper R hz x

/-- **The concatenation of smooth almost complex structures is smooth**, under the hypotheses of
`TauCeti.Floer.contDiffOn_uncurry_endConcat`. -/
theorem contDiffOn_toContinuousLinearMap_endConcat [FiniteDimensional ℝ E]
    {J Jc : ℝ × ℝ → E → AlmostComplexStructure E} {Je : ℝ → E → AlmostComplexStructure E}
    (hJ : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × E ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ContDiff ℝ n fun p : (ℝ × ℝ) × E ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → Jc ζ = Je ζ.2) (hR : max T₀ 0 < R) (hS : S ≤ R) :
    ContDiffOn ℝ n (fun p : (ℝ × ℝ) × E ↦
      (endConcat q J Jc R p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ) := by
  convert contDiffOn_uncurry_endConcat (q := q)
    (D₁ := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (D₂ := fun z y ↦ (Jc z y).toLinearMap.toContinuousLinearMap)
    (D := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJ hJc
    (fun s t ↦ by rw [hper]) (fun ζ hζ ↦ by rw [h₁ ζ hζ]) (fun ζ hζ ↦ by rw [h₂ ζ hζ]) hR hS
    using 1
  funext ⟨z, y⟩
  rw [uncurry_apply_pair, ← apply_endConcat
    (fun (j : E → AlmostComplexStructure E) y ↦ (j y).toLinearMap.toContinuousLinearMap)]

/-- **The concatenation of smooth perturbations is smooth.** Let the component of `K` in the
direction `v` be `Cⁿ` on the pair of pants and `D` be `Cⁿ` on the cylinder, of period one in `t`,
jointly with the point of `E`. If `K` is `G_q(t) dt` beyond the height `T₀` of the end `q`, and `D`
is the end datum of `G_q` for `s ≤ -S`, then the component of the concatenated perturbation in the
direction `v` is `Cⁿ` for `R` larger than `T₀` and at least `S`. -/
theorem contDiffOn_uncurry_endConcatPerturbation {K : ℂ → E → ℂ →L[ℝ] ℝ} {D : ℝ × ℝ → E → ℝ}
    {G : Puncture → ℝ → E → ℝ} {v : ℂ}
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ))
    (hDs : ContDiff ℝ n (uncurry D)) (hper : ∀ s t, D (s, t + 1) = D (s, t))
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hD : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2) (hR : T₀ < R)
    (hS : S ≤ R) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := by
  refine contDiffOn_of_eq_of_eq (q := q) (a := T₀) (b := 2 * R - S) (by linarith)
    (g₂ := fun p ↦ q.endSign * D (positiveEndCoord q p.1 - (2 * R, 0)) p.2 *
      q.endAngularForm (Complex.equivRealProdCLM.symm p.1) v)
    (fun p hp ↦ congrArg (· v) (congrFun (endConcatPerturbation_of_le_sub hK hD hR.le
      (by rw [← fst_positiveEndCoord]; exact hp.le)) p.2))
    (fun p hp ↦ ?_) hKs fun z hz x ↦ ((contDiffAt_const (c := q.endSign)).mul
      (contDiffAt_uncurry_comp_positiveEndCoord_sub (q := q) hDs hper R hz x)).mul
      (((q.contDiffAt_endAngularForm (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz)
        q)).comp (z, x) (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z, x)
          contDiffAt_fst)).clm_apply contDiffAt_const)
  simp only [uncurry, endConcatPerturbation_eq_smul_endAngularForm hK hD hS
    (by rw [← fst_positiveEndCoord]; exact hp.le), ContinuousLinearEquiv.apply_symm_apply,
    smul_apply, smul_eq_mul]

end Smooth

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q : Puncture} {K : ℂ → V → ℂ →L[ℝ] ℝ} {D : ℝ × ℝ → V → ℝ} {G : Puncture → ℝ → V → ℝ}
  {T₀ R S : ℝ}

/-- Below the height `2R - S` the curvature of the concatenated perturbation is that of the
perturbation `K` on the pair of pants. -/
theorem hamiltonianCurvature_endConcatPerturbation_of_lt_sub (ω : SymplecticForm V)
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hD : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2) (hR : T₀ ≤ R) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hzR : (positiveEndCoord q z).1 < 2 * R - S) :
    ω.hamiltonianCurvature
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I) z =
      ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z := by
  have h : ∀ᶠ w in 𝓝 z, endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm w) =
      K (Complex.equivRealProdCLM.symm w) := by
    filter_upwards [(contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 0)).continuousAt
      |>.eventually_lt_const hzR] with w hw
    exact endConcatPerturbation_of_le_sub hK hD hR (by rw [← fst_positiveEndCoord]; exact hw.le)
  exact ω.hamiltonianCurvature_congr_of_eventuallyEq (h.mono fun w hw ↦ by simp only [hw])
    (h.mono fun w hw ↦ by simp only [hw])

/-- **The curvature of the concatenated perturbation on the cylinder.** In the positive end chart
translated by `2R`, at the heights `s` with `s + 2R > T₀`, the curvature of the concatenated
perturbation, multiplied by the Jacobian determinant of the chart, is `∂_s D`. -/
theorem det_mul_hamiltonianCurvature_endConcatPerturbation (ω : SymplecticForm V)
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hD : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
    (hper : ∀ s t, D (s, t + 1) = D (s, t)) (hS : S ≤ R) {ζ : ℝ × ℝ}
    (hζ : T₀ < ζ.1 + 2 * R) (x : V)
    (hKd : ∀ v, DifferentiableAt ℝ
      (fun z ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v)
      (positiveEndChart q (ζ + (2 * R, 0)))) :
    (fderiv ℝ (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) ζ).det * ω.hamiltonianCurvature
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
        (positiveEndChart q (ζ + (2 * R, 0))) x =
      fderiv ℝ (fun ζ ↦ D ζ x) ζ stdComplexLineReal := by
  have hev : ∀ᶠ ξ : ℝ × ℝ in 𝓝 ζ, T₀ < ξ.1 + 2 * R :=
    (show Continuous fun ξ : ℝ × ℝ ↦ ξ.1 + 2 * R by fun_prop).continuousAt.eventually_const_lt hζ
  rw [← ω.hamiltonianCurvature_perturbationPullback
    (φ := fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
    (((contDiff_positiveEndChart q 2).comp (contDiff_id.add contDiff_const)).contDiffAt)
    (hKd 1) (hKd Complex.I), ω.hamiltonianCurvature_congr_of_eventuallyEq
      (hev.mono fun ξ hξ ↦ perturbationPullback_endConcatPerturbation_stdComplexLineReal hK hD hper
        hS hξ.le)
      (hev.mono fun ξ hξ ↦ perturbationPullback_endConcatPerturbation_stdComplexLineImag hK hD hper
        hS hξ.le), hamiltonianCurvature_zero_left]

end SymplecticForm

end TauCeti
