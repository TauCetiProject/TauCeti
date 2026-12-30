/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Gluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm

/-!
# Concatenation of homotopies of Floer data

Let `D₁` and `D₂` be families over the cylinder, with coordinates `(s, t)`, such as homotopies of
Hamiltonians or of almost complex structures, where `D₁` ends at the data `D` at which `D₂` begins:
`D₁(s, t) = D_t` for `s ≥ S` and `D₂(s, t) = D_t` for `s ≤ -S`. Their *concatenation* with parameter
`R` (`TauCeti.Floer.concatHomotopy`) is

`(D₁ #_R D₂)(s, t) = D₁(s + R, t)` for `s < 0`, and `D₂(s - R, t)` for `s ≥ 0`,

that is, the glued coefficient `TauCeti.gluedCoeff` of the two families in the variable `s`.

For `R > |S|` both formulas give `D_t` on the neck `|s| ≤ R - S`, so the first holds for
`s ≤ R - S` and the second for `s ≥ -(R - S)`
(`TauCeti.Floer.concatHomotopy_of_le_sub`, `TauCeti.Floer.concatHomotopy_of_neg_sub_le`). Hence the
concatenation is as smooth as `D₁` and `D₂` (`TauCeti.Floer.contDiff_uncurry_concatHomotopy`). If
`D₁` consists of Floer data that are cylindrical near the ends, from `(J₋, H₋)` to `(J, H)`, and
`D₂` of such data from `(J, H)` to `(J₊, H₊)`, both with radius `S`, then the concatenation is
cylindrical near the ends, from `(J₋, H₋)` to `(J₊, H₊)`, with radius `R + S`
(`TauCeti.Floer.IsCylindricalNearEnds.concat`).

The concatenation is used in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Composition` to compare, for large
`R`, its continuation map with the composition of the continuation maps of `D₁` and `D₂`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the composition of continuation maps.
-/

public section

open Filter Function Set Topology

namespace TauCeti.Floer

section Defs

variable {X Y : Type*}

/-- **The concatenation of two homotopies** `D₁` and `D₂` with parameter `R`: the family on the
cylinder equal to `D₁(s + R, t)` for `s < 0` and to `D₂(s - R, t)` for `s ≥ 0`. It is meant for `D₁`
constant in `s` for `s ≥ S` and `D₂` constant in `s`, with the same values, for `s ≤ -S`, and for
`R > S`; the definition does not require this. It is the glued coefficient
`TauCeti.gluedCoeff` of `D₁` and `D₂` in the variable `s`. -/
noncomputable def concatHomotopy (D₁ D₂ : ℝ × ℝ → X) (R : ℝ) : ℝ × ℝ → X :=
  uncurry (gluedCoeff (curry D₁) (curry D₂) R)

variable {D₁ D₂ : ℝ × ℝ → X} {D : ℝ → X} {R S : ℝ} {z : ℝ × ℝ}

/-- For `s < 0` the concatenation is the first homotopy, translated. -/
theorem concatHomotopy_of_neg (hz : z.1 < 0) :
    concatHomotopy D₁ D₂ R z = D₁ (z + (R, 0)) :=
  uncurry_gluedCoeff_of_neg D₁ D₂ R hz

/-- For `s ≥ 0` the concatenation is the second homotopy, translated. -/
theorem concatHomotopy_of_nonneg (hz : 0 ≤ z.1) :
    concatHomotopy D₁ D₂ R z = D₂ (z - (R, 0)) := by
  rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  exact uncurry_gluedCoeff_of_nonneg D₁ D₂ R hz

/-- The concatenation of a constant family with itself is that family. -/
@[simp]
theorem concatHomotopy_const (c : X) (R : ℝ) :
    concatHomotopy (fun _ ↦ c) (fun _ ↦ c) R = fun _ ↦ c :=
  funext fun z ↦ by
    rcases lt_or_ge z.1 0 with hz | hz
    · exact concatHomotopy_of_neg hz
    · exact concatHomotopy_of_nonneg hz

/-- A property of all values of both homotopies holds for the values of the concatenation. -/
theorem concatHomotopy_induction {P : X → Prop} (h₁ : ∀ z, P (D₁ z)) (h₂ : ∀ z, P (D₂ z))
    (R : ℝ) (z : ℝ × ℝ) : P (concatHomotopy D₁ D₂ R z) := by
  rcases lt_or_ge z.1 0 with hz | hz
  · exact concatHomotopy_of_neg (D₂ := D₂) hz ▸ h₁ _
  · exact concatHomotopy_of_nonneg (D₁ := D₁) hz ▸ h₂ _

/-- Applying a function to the values commutes with concatenation. -/
theorem apply_concatHomotopy (g : X → Y) (D₁ D₂ : ℝ × ℝ → X) (R : ℝ) (z : ℝ × ℝ) :
    g (concatHomotopy D₁ D₂ R z) = concatHomotopy (fun z ↦ g (D₁ z)) (fun z ↦ g (D₂ z)) R z := by
  rcases lt_or_ge z.1 0 with hz | hz
  · rw [concatHomotopy_of_neg hz, concatHomotopy_of_neg hz]
  · rw [concatHomotopy_of_nonneg hz, concatHomotopy_of_nonneg hz]

/-- The concatenation of homotopies of period one in `t` has period one in `t`. -/
theorem concatHomotopy_add_one (h₁ : ∀ s t, D₁ (s, t + 1) = D₁ (s, t))
    (h₂ : ∀ s t, D₂ (s, t + 1) = D₂ (s, t)) (s t : ℝ) :
    concatHomotopy D₁ D₂ R (s, t + 1) = concatHomotopy D₁ D₂ R (s, t) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [concatHomotopy_of_neg hs, concatHomotopy_of_neg hs]
    simpa using h₁ (s + R) t
  · rw [concatHomotopy_of_nonneg hs, concatHomotopy_of_nonneg hs]
    simpa using h₂ (s - R) t

/-- If `D₁` ends at the data at which `D₂` begins, the concatenation is the translate of `D₁` up to
`s = R - S`. -/
theorem concatHomotopy_of_le_sub (h₁ : ∀ z : ℝ × ℝ, S ≤ z.1 → D₁ z = D z.2)
    (h₂ : ∀ z : ℝ × ℝ, z.1 ≤ -S → D₂ z = D z.2) (hz : z.1 ≤ R - S) :
    concatHomotopy D₁ D₂ R z = D₁ (z + (R, 0)) := by
  rcases lt_or_ge z.1 0 with h | h
  · exact concatHomotopy_of_neg h
  · rw [concatHomotopy_of_nonneg h, h₁ _ (by simp only [Prod.fst_add]; linarith),
      h₂ _ (by simp only [Prod.fst_sub]; linarith)]
    simp

/-- If `D₁` ends at the data at which `D₂` begins, the concatenation is the translate of `D₂` from
`s = -(R - S)` on. -/
theorem concatHomotopy_of_neg_sub_le (h₁ : ∀ z : ℝ × ℝ, S ≤ z.1 → D₁ z = D z.2)
    (h₂ : ∀ z : ℝ × ℝ, z.1 ≤ -S → D₂ z = D z.2) (hz : -(R - S) ≤ z.1) :
    concatHomotopy D₁ D₂ R z = D₂ (z - (R, 0)) := by
  rcases lt_or_ge z.1 0 with h | h
  · rw [concatHomotopy_of_neg h, h₁ _ (by simp only [Prod.fst_add]; linarith),
      h₂ _ (by simp only [Prod.fst_sub]; linarith)]
    simp
  · exact concatHomotopy_of_nonneg h

/-- If `D₁` ends at the data at which `D₂` begins, the values of the concatenation with parameter
`R > S` are the values of `D₁` and those of `D₂`. -/
theorem range_concatHomotopy (h₁ : ∀ z : ℝ × ℝ, S ≤ z.1 → D₁ z = D z.2)
    (h₂ : ∀ z : ℝ × ℝ, z.1 ≤ -S → D₂ z = D z.2) (hR : S < R) :
    range (concatHomotopy D₁ D₂ R) = range D₁ ∪ range D₂ := by
  refine Subset.antisymm (range_subset_iff.2 (concatHomotopy_induction
    (fun z ↦ .inl (mem_range_self z)) (fun z ↦ .inr (mem_range_self z)) R))
    (union_subset (range_subset_iff.2 fun z ↦ ?_) (range_subset_iff.2 fun z ↦ ?_))
  · -- A value of `D₁` at `s ≥ R` is also its value at `s = S`.
    rcases lt_or_ge z.1 R with hz | hz
    · exact ⟨z - (R, 0), by rw [concatHomotopy_of_neg (by simpa using hz), sub_add_cancel]⟩
    · refine ⟨(S - R, z.2), ?_⟩
      rw [concatHomotopy_of_neg (by simpa using hR), h₁ _ (by simp), h₁ z (hR.le.trans hz)]
      simp
  · rcases le_or_gt (-R) z.1 with hz | hz
    · exact ⟨z + (R, 0), by
        rw [concatHomotopy_of_nonneg (by simp only [Prod.fst_add]; linarith), add_sub_cancel_right]⟩
    · refine ⟨(R - S, z.2), ?_⟩
      rw [concatHomotopy_of_nonneg (by simpa using hR.le), h₂ _ (by simp), h₂ z (by linarith)]
      simp

end Defs

section Smooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {D₁ D₂ : ℝ × ℝ → E → F} {D : ℝ → E → F} {R S : ℝ}

/-- **The concatenation of smooth homotopies is smooth.** If `D₁` and `D₂` are `Cⁿ` jointly in the
point of the cylinder and the point of `E`, and `D₁` for `s ≥ S` and `D₂` for `s ≤ -S` are the same
family, constant in `s`, then their concatenation is `Cⁿ` for `R > S`. -/
theorem contDiff_uncurry_concatHomotopy {n : WithTop ℕ∞} (h₁ : ContDiff ℝ n (uncurry D₁))
    (h₂ : ContDiff ℝ n (uncurry D₂)) (hD₁ : ∀ z : ℝ × ℝ, S ≤ z.1 → D₁ z = D z.2)
    (hD₂ : ∀ z : ℝ × ℝ, z.1 ≤ -S → D₂ z = D z.2) (hR : S < R) :
    ContDiff ℝ n (uncurry (concatHomotopy D₁ D₂ R)) := by
  refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
  have hfst : Continuous fun p : (ℝ × ℝ) × E ↦ p.1.1 := by fun_prop
  -- The half-spaces `s < R - S` and `s > -(R - S)` cover the cylinder.
  rcases lt_or_ge p.1.1 (R - S) with hp | hp
  · refine (h₁.comp (g := uncurry D₁) (f := fun p : (ℝ × ℝ) × E ↦ (p.1 + (R, 0), p.2))
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hfst.continuousAt.eventually_lt_const hp] with q hq
    simp only [uncurry, comp_apply, concatHomotopy_of_le_sub hD₁ hD₂ hq.le]
  · refine (h₂.comp (g := uncurry D₂) (f := fun p : (ℝ × ℝ) × E ↦ (p.1 - (R, 0), p.2))
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hfst.continuousAt.eventually_const_lt
      (show -(R - S) < p.1.1 by linarith)] with q hq
    simp only [uncurry, comp_apply, concatHomotopy_of_neg_sub_le hD₁ hD₂ hq.le]

end Smooth

section Cylindrical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × ℝ → V → ℝ}
  {Jm J Jp : ℝ → V → AlmostComplexStructure V} {Hm H Hp : ℝ → V → ℝ} {R S : ℝ}
  {u₁ u₂ : ℝ × ℝ → V}

/-- The concatenation of `Cⁿ` homotopies of almost complex structures that are cylindrical near the
ends with radius `S`, the first ending at the data `J` at which the second begins, is `Cⁿ` for
`R > S`. -/
theorem IsCylindricalNearEnds.contDiff_concatHomotopy_almostComplex {n : WithTop ℕ∞}
    (hcyl₁ : IsCylindricalNearEnds J₁ Ks₁ Kt₁ Jm J Hm H S u₁)
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S u₂)
    (hJ₁ : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hR : S < R) :
    ContDiff ℝ n fun p : (ℝ × ℝ) × V ↦
      (concatHomotopy J₁ J₂ R p.1 p.2).toLinearMap.toContinuousLinearMap := by
  have h := contDiff_uncurry_concatHomotopy
    (D₁ := fun z y ↦ (J₁ z y).toLinearMap.toContinuousLinearMap)
    (D₂ := fun z y ↦ (J₂ z y).toLinearMap.toContinuousLinearMap)
    (D := fun t y ↦ (J t y).toLinearMap.toContinuousLinearMap) hJ₁ hJ₂
    (fun z hz ↦ by rw [hcyl₁.almostComplex_eq_of_le z hz])
    (fun z hz ↦ by rw [hcyl₂.almostComplex_eq_of_le_neg z hz]) hR
  convert h using 1
  funext ⟨z, y⟩
  rw [uncurry_apply_pair, ← apply_concatHomotopy
    (fun (j : V → AlmostComplexStructure V) y ↦ (j y).toLinearMap.toContinuousLinearMap)]

/-- The concatenation of the `Cⁿ` `dt` parts of Floer data that are cylindrical near the ends with
radius `S`, the first ending at the Hamiltonian `H` at which the second begins, is `Cⁿ` for
`R > S`. -/
theorem IsCylindricalNearEnds.contDiff_concatHomotopy_hamiltonianT {n : WithTop ℕ∞}
    (hcyl₁ : IsCylindricalNearEnds J₁ Ks₁ Kt₁ Jm J Hm H S u₁)
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S u₂)
    (hKt₁ : ContDiff ℝ n (uncurry Kt₁)) (hKt₂ : ContDiff ℝ n (uncurry Kt₂)) (hR : S < R) :
    ContDiff ℝ n (uncurry (concatHomotopy Kt₁ Kt₂ R)) :=
  contDiff_uncurry_concatHomotopy hKt₁ hKt₂ hcyl₁.hamiltonianT_eq_of_le
    hcyl₂.hamiltonianT_eq_of_le_neg hR

/-- **The concatenation of cylindrical Floer data is cylindrical.** Let `(J₁, K_s¹, K_t¹)` be Floer
data cylindrical near the ends, from `(J₋, H₋)` to `(J, H)`, and `(J₂, K_s², K_t²)` Floer data
cylindrical near the ends, from `(J, H)` to `(J₊, H₊)`, both with radius `S` and with `C¹` almost
complex structures and `C²` Hamiltonians. For `R > |S|` their concatenation is cylindrical near the
ends along every map, from `(J₋, H₋)` to `(J₊, H₊)`, with radius `R + S`. -/
theorem IsCylindricalNearEnds.concat
    (hcyl₁ : IsCylindricalNearEnds J₁ Ks₁ Kt₁ Jm J Hm H S u₁)
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S u₂)
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂)) (hR : |S| < R)
    (u : ℝ × ℝ → V) :
    IsCylindricalNearEnds (concatHomotopy J₁ J₂ R) (concatHomotopy Ks₁ Ks₂ R)
      (concatHomotopy Kt₁ Kt₂ R) Jm Jp Hm Hp (R + S) u := by
  obtain ⟨hRS, hSR⟩ := abs_lt.1 hR
  -- At the ends the concatenation is one of the two homotopies, evaluated beyond its radius.
  have hneg {z : ℝ × ℝ} (hz : z.1 ≤ -(R + S)) : z.1 < 0 ∧ (z + (R, 0)).1 ≤ -S :=
    ⟨by linarith, by simp only [Prod.fst_add]; linarith⟩
  have hpos {z : ℝ × ℝ} (hz : R + S ≤ z.1) : 0 ≤ z.1 ∧ S ≤ (z - (R, 0)).1 :=
    ⟨by linarith, by simp only [Prod.fst_sub]; linarith⟩
  refine
    { almostComplex_eq_of_le_neg := fun z hz ↦ ?_
      almostComplex_eq_of_le := fun z hz ↦ ?_
      hamiltonianS_eq_zero := fun z hz ↦ ?_
      hamiltonianT_eq_of_le_neg := fun z hz ↦ ?_
      hamiltonianT_eq_of_le := fun z hz ↦ ?_
      contDiffAt_almostComplex := fun _ ↦
        (hcyl₁.contDiff_concatHomotopy_almostComplex hcyl₂ hJ₁ hJ₂ hSR).contDiffAt
      contDiffAt_hamiltonianS := fun _ ↦ (contDiff_uncurry_concatHomotopy (D := fun _ ↦ 0) hKs₁ hKs₂
        (fun z hz ↦ hcyl₁.hamiltonianS_eq_zero z fun h ↦ h.2.not_ge hz)
        (fun z hz ↦ hcyl₂.hamiltonianS_eq_zero z fun h ↦ h.1.not_ge hz) hSR).contDiffAt
      contDiffAt_hamiltonianT := fun _ ↦
        (hcyl₁.contDiff_concatHomotopy_hamiltonianT hcyl₂ hKt₁ hKt₂ hSR).contDiffAt }
  · rw [concatHomotopy_of_neg (hneg hz).1, hcyl₁.almostComplex_eq_of_le_neg _ (hneg hz).2]
    simp
  · rw [concatHomotopy_of_nonneg (hpos hz).1, hcyl₂.almostComplex_eq_of_le _ (hpos hz).2]
    simp
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · rw [concatHomotopy_of_neg (hneg hz).1,
        hcyl₁.hamiltonianS_eq_zero _ fun h ↦ h.1.not_ge (hneg hz).2]
    · rw [concatHomotopy_of_nonneg (hpos hz).1,
        hcyl₂.hamiltonianS_eq_zero _ fun h ↦ h.2.not_ge (hpos hz).2]
  · rw [concatHomotopy_of_neg (hneg hz).1, hcyl₁.hamiltonianT_eq_of_le_neg _ (hneg hz).2]
    simp
  · rw [concatHomotopy_of_nonneg (hpos hz).1, hcyl₂.hamiltonianT_eq_of_le _ (hpos hz).2]
    simp

end Cylindrical

end TauCeti.Floer
