/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# Attaching a long continuation cylinder to an end of the pair of pants

Let `(K, J)` be Floer data on the pair of pants `S = ℂ ∖ {0, 1}` that are cylindrical at the end
`q`: in the positive end coordinates `(s, t)` of `q` (`TauCeti.Floer.positiveEndCoord`) they are
`G'(t, x) dt` and `J_q(t, x)` for `s ≥ T₀`. Let `(H, J')` be a homotopy of Floer data on the
cylinder `ℝ × ℝ/ℤ`, constant in `s` for `|s| ≥ S`, that starts at `(G', J_q)`. For large `R` the
data on `S` that are `(K, J)` below the height `R` on the end `q`, and `(H, J')` translated by `2R`
above it, are smooth. Between the heights `T₀` and `2R - S` they are `(G' dt, J_q)`, a neck whose
length tends to infinity with `R`. The product on Floer homology defined with these data is compared
with the composition of the product for `(K, J)` and the continuation map of `(H, J')`.

## Main definitions

* `TauCeti.Floer.endConcat`: the family on `S` that is `D₁` below the height `R` on the end `q` and
  the translate by `2R` of the family `D₂` on the cylinder above it.
* `TauCeti.Floer.endConcatPerturbation`: the same for a perturbation one-form on `S` and a one-form
  `D(s, t, x) dt` on the cylinder.

## Main results

* `TauCeti.Floer.endConcat_of_le_sub`, `TauCeti.Floer.endConcat_positiveEndChart_add`,
  `TauCeti.Floer.endConcatPerturbation_of_le_sub`,
  `TauCeti.Floer.endConcatPerturbation_eq_smul_endAngularForm`: if the data fit together, each of
  the two descriptions holds on the whole neck.
* `TauCeti.Floer.contDiffOn_uncurry_endConcat`,
  `TauCeti.Floer.contDiffOn_toContinuousLinearMap_endConcat`,
  `TauCeti.Floer.contDiffOn_uncurry_endConcatPerturbation`: the concatenation of smooth data is
  smooth.
* `TauCeti.Floer.perturbationPullback_endConcatPerturbation_stdComplexLineReal` and
  `TauCeti.Floer.perturbationPullback_endConcatPerturbation_stdComplexLineImag`: in the end chart
  translated by `2R` the perturbation is `D dt`.
* `TauCeti.SymplecticForm.hamiltonianCurvature_endConcatPerturbation_of_lt_sub` and
  `TauCeti.SymplecticForm.det_mul_hamiltonianCurvature_endConcatPerturbation`: its curvature is
  that of `K` below the height `2R - S`, and `∂_s D` in the translated end chart.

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

/-- **The concatenation in the translated end chart.** In the positive end chart of `q`, translated
by `2R`, the concatenation is the family `D₂` on the cylinder. -/
theorem endConcat_positiveEndChart_add
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t))
    (hS : S ≤ R) {ζ : ℝ × ℝ} (hζ : max T₀ 0 < ζ.1 + 2 * R) :
    endConcat q D₁ D₂ R (positiveEndChart q (ζ + (2 * R, 0))) = D₂ ζ := by
  rw [endConcat_eq_comp_positiveEndCoord h₁ h₂ hS (by simpa using hζ)]
  have h := congrFun (comp_positiveEndCoord_positiveEndChart
    (ξ := fun ζ ↦ D₂ (ζ - (2 * R, 0))) (fun s t ↦ by simpa using hper (s - 2 * R) t) q)
    (ζ + (2 * R, 0))
  simpa using h

/-- The concatenation at the end `q` does not change a family on the other ends. -/
theorem endConcat_positiveEndChart_of_ne {r : Puncture} (hr : r ≠ q) (hR : 0 < R) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) :
    endConcat q D₁ D₂ R (positiveEndChart r ζ) = D₁ (positiveEndChart r ζ) :=
  endConcat_of_lt ((positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr hζ).2.trans_lt hR)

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

/-- On the heights where `K` is the end datum `G_q(t) dt` and the one-form on the cylinder has not
left the datum at which it starts, the two one-forms that are concatenated agree. -/
private theorem smul_endAngularForm_eq (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2)
    (hT : T₀ ≤ q.endSign * (q.endCoord w).re) (hw : q.endSign * (q.endCoord w).re ≤ 2 * R - S)
    (x : X) :
    (q.endSign * E (positiveEndCoord q (Complex.equivRealProdCLM w) - (2 * R, 0)) x) •
      q.endAngularForm w = K w x := by
  rw [hE _ (by simp only [Prod.fst_sub, fst_positiveEndCoord,
      ContinuousLinearEquiv.symm_apply_apply]; linarith), hK w x hT, positiveEndHamiltonian_apply,
    Prod.snd_sub, sub_zero, snd_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply,
    endSign_mul_endSign_mul, endSign_mul_endSign_mul]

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

/-- If a family of period one in `t` on the cylinder ends at the end datum of `H_q`, then the
Hamiltonian `H_q` has period one. -/
theorem periodic_of_forall_eq_positiveEndHamiltonian (hper : ∀ s t, E (s, t + 1) = E (s, t))
    (hE : ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → E ζ = positiveEndHamiltonian H q ζ.2) : Periodic (H q) 1 :=
  positiveEndHamiltonian_positiveEndHamiltonian H q ▸
    periodic_positiveEndHamiltonian (H := positiveEndHamiltonian H) fun t ↦ by
      rw [← hE (S, t + 1) le_rfl, hper, hE _ le_rfl]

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
  · rw [endConcatPerturbation_of_le (by linarith), hE _ (by simp only [Prod.fst_sub,
        fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]; linarith),
      positiveEndHamiltonian_apply, Prod.snd_sub, sub_zero, snd_positiveEndCoord,
      ContinuousLinearEquiv.symm_apply_apply, endSign_mul_endSign_mul, endSign_mul_endSign_mul]
  · have h := endSign_mul_re_endCoord_nonpos hr (w := w) (by linarith)
    rw [endConcatPerturbation_of_lt (h.trans_lt hR), hK r w x hT, hGH r hr]

/-- **The pullback of an angular one-form along an end chart.** If the one-form `K` on the pair of
pants is `c(x) dt` at the point `φ'_q(ζ)` of the end `q`, where `φ'_q` is the positive end chart,
then its pullback along `φ'_q` at `ζ` sends `v` to `±c(x) v₂`, for the sign of the end. -/
theorem perturbationPullback_positiveEndChart_of_eq_smul {c : X → ℝ} {ζ : ℝ × ℝ}
    (hK : ∀ x, K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x =
      c x • q.endAngularForm (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)))
    (v : ℝ × ℝ) (x : X) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ζ x =
      q.endSign * c x * v.2 := by
  -- The angular form itself is the perturbation of the constant Hamiltonian `1`.
  have h := perturbationPullback_positiveEndChart_of_le (T₀ := ζ.1) (q := q)
    (K := fun w (_ : X) ↦ q.endAngularForm w) (H := fun _ _ _ ↦ 1) (fun _ _ _ ↦ (one_smul _ _).symm)
    (fun _ ↦ rfl) le_rfl v x
  rw [perturbationPullback_apply, positiveEndHamiltonian_apply] at h
  rw [perturbationPullback_apply]
  simp only [hK, smul_apply, smul_eq_mul]
  linear_combination c x * h

section Pullback

variable (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hE : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → E ζ = positiveEndHamiltonian G q ζ.2)
    (hper : ∀ s t, E (s, t + 1) = E (s, t)) (hS : S ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1 + 2 * R)
include hK hE hper hS hζ

/-- **The concatenated perturbation in the translated end chart** is the one-form `E(s, t, x) dt` on
the cylinder. -/
theorem perturbationPullback_endConcatPerturbation (v : ℝ × ℝ) (x : X) :
    perturbationPullback (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x Complex.I)
        v ζ x = E ζ x * v.2 := by
  have h := congrFun (comp_positiveEndCoord_positiveEndChart
    (ξ := fun ζ ↦ E (ζ - (2 * R, 0))) (fun s t ↦ by simpa using hper (s - 2 * R) t) q)
    (ζ + (2 * R, 0))
  simp only [comp_apply, add_sub_cancel_right] at h
  rw [perturbationPullback_comp_add_right, perturbationPullback_positiveEndChart_of_eq_smul
    (c := fun x ↦ q.endSign * E ζ x) fun x ↦ ?_, endSign_mul_endSign_mul]
  rw [endConcatPerturbation_eq_smul_endAngularForm hK hE hS (by simpa using hζ),
    ContinuousLinearEquiv.apply_symm_apply, h]

/-- The `ds` component of the concatenated perturbation vanishes in the translated end chart. -/
theorem perturbationPullback_endConcatPerturbation_stdComplexLineReal :
    perturbationPullback (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K E R (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal ζ = fun _ ↦ 0 := by
  funext x
  rw [perturbationPullback_endConcatPerturbation hK hE hper hS hζ, stdComplexLineReal_eq, mul_zero]

/-- The `dt` component of the concatenated perturbation in the translated end chart is the family
`E` on the cylinder. -/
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

/-- **The concatenation at an end is smooth.** Let `D₁` be `Cⁿ` on the pair of pants and `D₂`
`Cⁿ` on the cylinder, of period one in `t`, jointly with the point of `E`. If `D₁` is the end datum
`D` beyond the height `T₀` of the end `q`, and `D₂` is `D` for `s ≤ -S`, then their concatenation is
`Cⁿ` for `R` larger than `T₀`, `0` and `S`. -/
theorem contDiffOn_uncurry_endConcat {D₁ D₂ : ℝ × ℝ → E → F} {D : ℝ → E → F}
    (hD₁ : ContDiffOn ℝ n (uncurry D₁) (thricePuncturedSphereReal ×ˢ univ))
    (hD₂ : ContDiff ℝ n (uncurry D₂)) (hper : ∀ s t, D₂ (s, t + 1) = D₂ (s, t))
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → D₁ (positiveEndChart q ζ) = D ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D₂ ζ = D ζ.2) (hR : max T₀ 0 < R) (hS : S < R) :
    ContDiffOn ℝ n (uncurry (endConcat q D₁ D₂ R)) (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  have hcont : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ (positiveEndCoord q p.1).1) (z, x) :=
    (contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 0)).continuousAt.comp (x := (z, x))
      continuousAt_fst
  -- The open sets `s < 2R - S` and `s > max T₀ 0` cover the pair of pants.
  rcases lt_or_ge (positiveEndCoord q z).1 (2 * R - S) with h | h
  · refine ((hD₁.contDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
      ⟨hz, mem_univ x⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcont.eventually_lt_const h] with p hp
    exact congrFun (endConcat_of_le_sub h₁ h₂ hR hp.le) p.2
  · refine ((contDiffAt_uncurry_comp_positiveEndCoord_sub (q := q) hD₂ hper R hz
      x).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcont.eventually_const_lt (show max T₀ 0 < _ by linarith)] with p hp
    exact congrFun (endConcat_eq_comp_positiveEndCoord h₁ h₂ hS.le hp) p.2

/-- **The concatenation of smooth almost complex structures is smooth**, under the hypotheses of
`TauCeti.Floer.contDiffOn_uncurry_endConcat`. -/
theorem contDiffOn_toContinuousLinearMap_endConcat [FiniteDimensional ℝ E]
    {J Jc : ℝ × ℝ → E → AlmostComplexStructure E} {Je : ℝ → E → AlmostComplexStructure E}
    (hJ : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × E ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ContDiff ℝ n fun p : (ℝ × ℝ) × E ↦ (Jc p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hper : ∀ s t, Jc (s, t + 1) = Jc (s, t))
    (h₁ : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    (h₂ : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → Jc ζ = Je ζ.2) (hR : max T₀ 0 < R) (hS : S < R) :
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
direction `v` is `Cⁿ` for `R` larger than `T₀` and `S`. -/
theorem contDiffOn_uncurry_endConcatPerturbation {K : ℂ → E → ℂ →L[ℝ] ℝ} {D : ℝ × ℝ → E → ℝ}
    {G : Puncture → ℝ → E → ℝ} {v : ℂ}
    (hKs : ContDiffOn ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ))
    (hDs : ContDiff ℝ n (uncurry D)) (hper : ∀ s t, D (s, t + 1) = D (s, t))
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hD : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2) (hR : T₀ < R)
    (hS : S < R) :
    ContDiffOn ℝ n
      (uncurry fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, x⟩ ⟨hz, -⟩
  have hcont : ContinuousAt (fun p : (ℝ × ℝ) × E ↦ (positiveEndCoord q p.1).1) (z, x) :=
    (contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 0)).continuousAt.comp (x := (z, x))
      continuousAt_fst
  rcases lt_or_ge (positiveEndCoord q z).1 (2 * R - S) with h | h
  · refine ((hKs.contDiffAt ((isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds
      ⟨hz, mem_univ x⟩)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hcont.eventually_lt_const h] with p hp
    exact congrArg (· v) (congrFun (endConcatPerturbation_of_le_sub hK hD hR.le
      (by rw [← fst_positiveEndCoord]; exact hp.le)) p.2)
  · have hform : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × E ↦
        q.endAngularForm (Complex.equivRealProdCLM.symm p.1) v) (z, x) :=
      ((q.contDiffAt_endAngularForm (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)).comp
        (z, x) (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z, x)
          contDiffAt_fst)).clm_apply contDiffAt_const
    refine (((contDiffAt_const (c := q.endSign)).mul
      (contDiffAt_uncurry_comp_positiveEndCoord_sub (q := q) hDs hper R hz x)).mul
        hform).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hcont.eventually_const_lt (show T₀ < _ by linarith)] with p hp
    rw [uncurry_apply_pair, endConcatPerturbation_eq_smul_endAngularForm hK hD hS.le
      (by rw [← fst_positiveEndCoord]; exact hp.le), ContinuousLinearEquiv.apply_symm_apply]
    rfl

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
translated by `2R` the curvature of the concatenated perturbation, multiplied by the Jacobian
determinant of the chart, is `∂_s D`. -/
theorem det_mul_hamiltonianCurvature_endConcatPerturbation (ω : SymplecticForm V)
    (hKd : ∀ z ∈ thricePuncturedSphereReal, ∀ x v, DifferentiableAt ℝ
      (fun z ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x v) z)
    (hK : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = G q (q.endCoord w).im x • q.endAngularForm w)
    (hD : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -S → D ζ = positiveEndHamiltonian G q ζ.2)
    (hper : ∀ s t, D (s, t + 1) = D (s, t)) (hS : S ≤ R) {ζ : ℝ × ℝ}
    (hζ : max T₀ 0 < ζ.1 + 2 * R) (x : V) :
    (fderiv ℝ (fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0))) ζ).det * ω.hamiltonianCurvature
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ endConcatPerturbation q K D R (Complex.equivRealProdCLM.symm z) x Complex.I)
        (positiveEndChart q (ζ + (2 * R, 0))) x =
      fderiv ℝ (fun ζ ↦ D ζ x) ζ stdComplexLineReal := by
  obtain ⟨hT, h0⟩ := max_lt_iff.1 hζ
  have hmem : positiveEndChart q (ζ + (2 * R, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simpa using h0)
  have hev : ∀ᶠ ξ : ℝ × ℝ in 𝓝 ζ, T₀ < ξ.1 + 2 * R :=
    (show Continuous fun ξ : ℝ × ℝ ↦ ξ.1 + 2 * R by fun_prop).continuousAt.eventually_const_lt hT
  rw [← ω.hamiltonianCurvature_perturbationPullback
    (φ := fun ζ ↦ positiveEndChart q (ζ + (2 * R, 0)))
    (((contDiff_positiveEndChart q 2).comp (contDiff_id.add contDiff_const)).contDiffAt)
    (hKd _ hmem x 1) (hKd _ hmem x Complex.I), ω.hamiltonianCurvature_congr_of_eventuallyEq
      (hev.mono fun ξ hξ ↦ perturbationPullback_endConcatPerturbation_stdComplexLineReal hK hD hper
        hS hξ.le)
      (hev.mono fun ξ hξ ↦ perturbationPullback_endConcatPerturbation_stdComplexLineImag hK hD hper
        hS hξ.le), hamiltonianCurvature_zero_left]

end SymplecticForm

end TauCeti
