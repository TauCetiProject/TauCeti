/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The Floer cylinders breaking off along the necks of the comparison family in a closed manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`. Its one-parameter family of Floer data is
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R`, with the almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For `R ≥ 2`
there are necks of length `R - 1` along the three ends, and as `R → ∞` the sphere breaks into the
pair of pants and three PSS planes. The limits on these pieces in a closed manifold are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed`,
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.LimitOrbit` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane`. Between them lie the
levels carried by the necks, which this file treats.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`). At the
points `(s', t)` with `2 ≤ s' ≤ R + 1` the comparison datum is the cylindrical datum
`H'_q(t) dt` of the end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`, and the
comparison structure is the end structure `J_q(±t)`: in the coordinates `z = (s, t)` of the PSS
plane piece, `s' = s + R + 3`, these are the points with `-1 - R ≤ s ≤ -2`, where the plane data
are cylindrical
(`TauCeti.SmoothTwoForm.Compatible.negativePlane_data_eq_cylindrical_of_le_neg_two`).

* **The necks are Floer bands.** Read a solution `u` at a height `ρ` along the neck,
  `w(z) = u(φ'_q(z + (ρ, 0)))`. Then `w` solves the Floer equation of `H'_q(t) dt` and `J_q(±t)`
  on the band `2 - ρ ≤ s ≤ R + 1 - ρ` (in the namespace `TauCeti.SmoothTwoForm.Compatible`,
  `isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison_neck`), and its
  energy over the rectangle `[2 - ρ, R + 1 - ρ] × [0, 1)` is at most the bound
  `A + 2 (B₀ + B₁ + B_∞)` of the energy identity of the family, for solutions of symplectic area at
  most `A` and `|H_q| ≤ B_q`
  (`isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`). The energy of `w` over the band is that of the PSS plane
  piece over the corresponding translated band, which is at most its energy over the whole
  half-strip `[-1 - R, ∞) × [0, 1)`, the energy density being nonnegative there.
* **The necks break off Floer cylinders.** For solutions `uₖ` with `2 ≤ Rₖ`, read at heights
  `ρₖ → ∞` with `Rₖ - ρₖ → ∞`, the bands exhaust the cylinder. The theorem on long necks
  (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`) then
  gives a subsequence converging off the translates `Z + (0, n)` of a finite set `Z` of
  bubbling points to a `C¹` Floer cylinder of `H'_q(t) dt` and `J_q(±t)` of energy at most
  `A + 2 (B₀ + B₁ + B_∞)`. When the orbits of `H'_q` are nondegenerate, it runs from an orbit `x₋`
  at `s → -∞` to an orbit `x₊` at `s → ∞`
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_cappedComparison_neck`
  in the same namespace).

The limit may be stationary, when no energy is caught at the chosen heights. Matching `x₋` and
`x₊` with the end orbits of the pair-of-pants limit and of the PSS plane limit, and consecutive
levels with each other, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Matching`. Choosing the heights
so that no energy is lost between the levels, and the bubbles at the points of `Z`, are not treated
here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- **The necks of the comparison family solve the cylindrical Floer equation.** Let `J₀` be
`ω`-compatible, let `J_q(t)` be `ω`-tame end structures, of period one for the end `q`, and let
`H_q` be period-one `C¹` Hamiltonians. Let `u` be a differentiable map of the plane chart
`ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation of the comparison family
for a parameter `R ≥ 2`. Read it on the end `q` at a height `ρ` of its positive end chart,
`w(z) = u(φ'_q(z + (ρ, 0)))`. Then on the band `2 - ρ ≤ s ≤ R + 1 - ρ`, the neck, `w` solves the
Floer equation `∂ₛw + J_q(±t)(w) (∂ₜw - X_{H'_q(t)}(w)) = 0` of the end Hamiltonian
`H'_q = positiveEndHamiltonian H q`: there the PSS plane data of the end are cylindrical. -/
theorem
    Compatible.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison_neck
    (h₀ : ω.Compatible J₀) {hJ : ∀ q t, ω.Tames (J q t)} {q : Puncture} (hJp : Periodic (J q) 1)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {R ρ : ℝ} (hR : 2 ≤ R)
    {u : ℝ × ℝ → M} (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (z : ℝ × ℝ) (hz : z.1 ∈ Icc (2 - ρ) (R + 1 - ρ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (ρ, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2)
        (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap := by
  -- The point `z + (ρ, 0)` is the translate by `(R + 3, 0)` of the point `y = z + d`,
  -- `d = (ρ - (R + 3), 0)`, of the PSS plane piece of the end `q`, on the part `s ≤ -2` of its end.
  set d : ℝ × ℝ := (ρ - (R + 3), 0)
  have hd (w : ℝ × ℝ) : w + d + (R + 3, 0) = w + (ρ, 0) := by
    simp only [d, add_assoc, Prod.mk_add_mk, sub_add_cancel, add_zero]
  have hy₁ : -2 ≤ (z + d).1 + (R - 1) := by
    simp only [d, Prod.fst_add]; linarith [hz.1]
  have hy₂ : (z + d).1 ≤ -2 := by
    simp only [d, Prod.fst_add]; linarith [hz.2]
  have hy₃ : (z + d).2 = z.2 := by simp only [d, Prod.snd_add, add_zero]
  -- There the plane piece `y ↦ u(φ'_q(y + (R + 3, 0)))` solves the plane equation, whose data are
  -- the cylindrical data.
  have hplane := ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison
    h₀ hJp hH hHs hR hy₁ (u := u) (hu _) (hfl _)
  obtain ⟨hKs, hKt, hJy⟩ := h₀.negativePlane_data_eq_cylindrical_of_le_neg_two (fun _ ↦ hJ q _)
    (periodic_comp_endSign_mul (q := q) hJp) (periodic_positiveEndHamiltonian (hH q)) hy₂
  rw [hJy, ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ positiveEndHamiltonian H q w.2) _ hKs hKt, hy₃] at hplane
  -- Translating by `d` gives the equation of `w` at `z`.
  have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ positiveEndHamiltonian H q w.2)
    (u := fun w ↦ u (positiveEndChart q (w + (R + 3, 0)))) (z := z) (c := d) rfl (by simp [d])
    hplane
  rwa [hd z, show (fun w ↦ u (positiveEndChart q (w + d + (R + 3, 0)))) =
    fun w ↦ u (positiveEndChart q (w + (ρ, 0))) from funext fun w ↦ by rw [hd]] at h

namespace IsNondegenerate

omit [I.Boundaryless] [CompactSpace M] in
/-- **The end of a negative PSS plane solution is a Floer band.** Let `ω` be a nondegenerate
two-form on a manifold `M`, let `J₀` be `ω`-compatible, and let `Hq` and `Jq(t)` be a period-one
Hamiltonian and period-one `ω`-tame structures. Let `g` solve, on the half-cylinder `s ≥ a` of the
end coordinates of the end at `∞`, the Floer equation of the negative PSS plane datum of `Hq` for
the negative plane structure of `Jq`, with integrable energy density over the half-strip
`[a, ∞) × [0, 1)` and energy at most `E₀` there. Then for every `c` the translate
`w(z) = g(z + (c, 0))` solves on the band `a - c ≤ s ≤ -2 - c` the Floer equation
`∂ₛw + Jq(t)(w) (∂ₜw - X_{Hq(t)}(w)) = 0` of the cylindrical datum `Hq(t) dt`, and its energy
density for these data is integrable over the rectangle `[a - c, -2 - c] × [0, 1)`, with energy at
most `E₀` there: on `s ≤ -2` the plane data are cylindrical, and the energy density is nonnegative
on the half-strip. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_negative_endComponent
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1) {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    {g : ℝ × ℝ → M} {a c E₀ : ℝ}
    (hfl : ∀ z : ℝ × ℝ, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.negativePlaneAlmostComplex Jq hJq
        (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt (g z))
      (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) g z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
      (PSSPlane.negative.endComponent Hq Complex.I) g) (Ici a ×ˢ Ico 0 1))
    (hE : ∫ z in Ici a ×ˢ Ico 0 1, ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
      (PSSPlane.negative.endComponent Hq Complex.I) g z ≤ E₀) :
    (∀ z : ℝ × ℝ, z.1 ∈ Icc (a - c) (-2 - c) →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((Jq z.2).almostComplexStructureAt (g (z + (c, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hq z.2) (fun z ↦ g (z + (c, 0)))
          z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hq z.2) (fun z ↦ g (z + (c, 0))))
      (Icc (a - c) (-2 - c) ×ˢ Ico 0 1) ∧
    ∫ z in Icc (a - c) (-2 - c) ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hq z.2) (fun z ↦ g (z + (c, 0))) z ≤ E₀ := by
  -- On `s ≤ -2` the plane data are the cylindrical data, and so are the energy densities.
  have hdata (y : ℝ × ℝ) (hy : y.1 ≤ -2) :=
    h₀.negativePlane_data_eq_cylindrical_of_le_neg_two hJq hJqp hHq hy
  have hden (y : ℝ × ℝ) (hy : y.1 ≤ -2) :
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hq z.2) g y =
        ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) g y :=
    ω.floerEnergyDensity_congr_perturbation g (hdata y hy).1.symm (hdata y hy).2.1.symm
  -- On the band `a ≤ s ≤ -2`, `g` solves the cylindrical equation, with energy at most `E₀` over
  -- the rectangle `N`.
  set N : Set (ℝ × ℝ) := Icc a (-2) ×ˢ Ico 0 1 with hN
  have hNm : MeasurableSet N := measurableSet_Icc.prod measurableSet_Ico
  have hNsub : N ⊆ Ici a ×ˢ Ico 0 1 := prod_mono Icc_subset_Ici_self subset_rfl
  have hflN (y : ℝ × ℝ) (hy : y ∈ {y : ℝ × ℝ | y.1 ∈ Icc a (-2)}) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((Jq y.2).almostComplexStructureAt (g y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ Hq z.2) g y).toLinearMap := by
    have h := hfl y hy.1
    rwa [(hdata y hy.2).2.2, ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0)
      (Kt' := fun z ↦ Hq z.2) _ (hdata y hy.2).1 (hdata y hy.2).2.1] at h
  have hintN : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hq z.2) g) N :=
    (hint.mono_set hNsub).congr_fun (fun y hy ↦ (hden y hy.1.2).symm) hNm
  have hEN : ∫ y in N, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ Hq z.2) g y ≤ E₀ := by
    rw [setIntegral_congr_fun hNm fun y hy ↦ hden y hy.1.2]
    refine (setIntegral_mono_set hint (ae_restrict_of_forall_mem
      (measurableSet_Ici.prod measurableSet_Ico) fun y hy ↦ ?_)
      (ae_of_all _ fun _ hy ↦ hNsub hy)).trans hE
    exact floerEnergyDensity_nonneg hω
      (h₀.isNondegenerate.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex _ _ _) _) (hfl y hy.1)
  -- The translation by `(c, 0)` carries the band `[a - c, -2 - c] × [0, 1)` onto `N`.
  have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' N = Icc (a - c) (-2 - c) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp only [hN, mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  obtain ⟨hw, hwint, hwE⟩ :=
    ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
      (J := fun t ↦ (Jq t).almostComplexStructureAt) (c := c) hflN hintN hEN
  rw [hpre] at hwint hwE
  refine ⟨fun z hz ↦ hw z ?_, hwint, hwE⟩
  simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add, mem_Icc]
  constructor <;> linarith [hz.1, hz.2]

omit [I.Boundaryless] [CompactSpace M] in
/-- **The necks of the comparison family are Floer bands.** Let `ω` be a nondegenerate two-form on
a manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be `ω`-tame end structures, of period one
for the end `q`, and let `H_q` be period-one `C¹` Hamiltonians with `|H_q| ≤ B_q`. Let `u` be a
`C¹` map of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer
equation of the comparison family for a parameter `R ≥ 2`, with integrable symplectic area density
and area `∫ u^* ω ≤ A`. Read it on the end `q` at a height `ρ` of its positive end chart,
`w(z) = u(φ'_q(z + (ρ, 0)))`. Then on the band `2 - ρ ≤ s ≤ R + 1 - ρ`, the neck, `w` solves the
Floer equation `∂ₛw + J_q(±t)(w) (∂ₜw - X_{H'_q(t)}(w)) = 0` of the end Hamiltonian
`H'_q = positiveEndHamiltonian H q`, and its energy density for these data is integrable over the
rectangle `[2 - ρ, R + 1 - ρ] × [0, 1)`, with energy at most `A + 2 (B₀ + B₁ + B_∞)` there. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R ρ A : ℝ} (hR : 2 ≤ R) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z : ℝ × ℝ, z.1 ∈ Icc (2 - ρ) (R + 1 - ρ) →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (ρ, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2)
          (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2)
      (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))) (Icc (2 - ρ) (R + 1 - ρ) ×ˢ Ico 0 1) ∧
    ∫ z in Icc (2 - ρ) (R + 1 - ρ) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian H q z.2) (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z ≤
      A + 2 * ∑ q, B q := by
  -- The PSS plane piece `g(y) = u(φ'_q(y + (R + 3, 0)))` solves the plane equation on the
  -- half-cylinder `s ≥ -1 - R`, with energy at most `A + 2 (B₀ + B₁ + B_∞)` there.
  obtain ⟨hflg, hintg, hEg⟩ :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
      hω h₀ hJ q hJp hH hHs hB hR hu hfl hA harea
  -- The map read at height `ρ` is the translate of `g` by `c = ρ - (R + 3)`, whose band
  -- `[-1 - R - c, -2 - c]` is `[2 - ρ, R + 1 - ρ]`.
  have h := isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_negative_endComponent hω
    h₀ (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (q := q) hJp)
    (periodic_positiveEndHamiltonian (hH q)) (c := ρ - (R + 3)) hflg hintg hEg
  have hz (z : ℝ × ℝ) : z + (ρ - (R + 3), 0) + (R + 3, 0) = z + (ρ, 0) := by
    simp only [add_assoc, Prod.mk_add_mk, add_zero, sub_add_cancel]
  have hw : (fun z ↦ u (positiveEndChart q (z + (ρ - (R + 3), 0) + (R + 3, 0)))) =
      fun z ↦ u (positiveEndChart q (z + (ρ, 0))) := funext fun z ↦ by rw [hz]
  have hlo : -1 - R - (ρ - (R + 3)) = 2 - ρ := by ring
  have hhi : -2 - (ρ - (R + 3)) = R + 1 - ρ := by ring
  rw [hlo, hhi, hw] at h
  exact ⟨h₀.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison_neck hJp
    hH hHs hR (hu.mdifferentiable one_ne_zero) hfl, h.2⟩

/-- **Floer cylinders break off along the necks of the comparison family in a closed manifold.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let
`J_q(t)` be `ω`-tame end structures, and let `H_q` be period-one `C¹` Hamiltonians with
`|H_q| ≤ B_q`. Fix an end `q`, whose end structures `J_q(t)` have period one and are `C³` on
`ℝ × M` and whose Hamiltonian `H_q` is `C⁴`, such that all `1`-periodic orbits of the end
Hamiltonian `H'_q = positiveEndHamiltonian H q` are nondegenerate. Let `e : M → F` be a `C¹`
injective map with injective differential into a finite-dimensional normed space, such as a Whitney
embedding. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth maps of the
plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation of the
comparison family for parameters `Rₖ ≥ 2`, with integrable symplectic area density and area
`∫ u^* ω ≤ A`, and read them along the neck of the end `q` at heights `ρₖ` of its positive end
chart, `wₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))`, with `ρₖ → ∞` and `Rₖ - ρₖ → ∞`. Then there are a
subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ A + 2 (B₀ + B₁ + B_∞)`
and a map `v` of period one in `t` such that, writing `G` for the complement of the translates
`Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves there the Floer equation of `H'_q(t) dt` and `J_q(±t)`;
* along `φ` the `wₖ` converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most
  `A + 2 (B₀ + B₁ + B_∞)`;
* there are `1`-periodic orbits `x₋` and `x₊` of `H'_q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_cappedComparison_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃R ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, Tendsto ρ atTop atTop →
      Tendsto (fun k ↦ R k - ρ k) atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (ρ (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((J q (q.endSign * y.2)).almostComplexStructureAt (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian H q z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian H q z.2) v y ≤ A + 2 * ∑ q, B q ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The end structures `t ↦ J_q(±t)` are `C³`, of period one, and read `C³` in the charts of `M`.
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
    contMDiff_toEndomorphism_endSign_mul q hJs
  have hJqp := periodic_comp_endSign_mul (q := q) hJp
  have hJt (α : M) : ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun t ↦ (J q (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJqs.contMDiffAt) α
  -- Uniform tameness on the period window `[0, 1]`, which periodicity spreads to every `t`.
  obtain ⟨c, hc, hJc⟩ :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt_of_periodic hJqs one_pos
      hJqp (fun _ ↦ hJ q _) isCompact_univ he
  -- The theorem on long necks for the end data `H'_q(t) dt` and `J_q(±t)`.
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical
      (contMDiff_uncurry_positiveEndHamiltonian hHqs) (periodic_positiveEndHamiltonian (hH q))
      hJt (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp t)) he
      he_inj hde hc (fun t x ↦ hJc t x (mem_univ x)) hnd
  refine ⟨δ, hδ, fun R ρ u A hρ hRρ hR2 hu hfl hA harea ↦ ?_⟩
  -- Each solution, read at the height `ρₖ`, is a Floer band over `[2 - ρₖ, Rₖ + 1 - ρₖ]`.
  have hband (k : ℕ) :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck hω h₀ hJ q hJp hH
      hHs hB (ρ := ρ k) (hR2 k) ((hu k).of_le (by norm_num)) (hfl k) (hA k)
      (harea k)
  exact hneck (σ := fun k ↦ 2 - ρ k) (τ := fun k ↦ R k + 1 - ρ k)
    (u := fun k z ↦ u k (positiveEndChart q (z + (ρ k, 0))))
    (by simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_atBot_add_const_left _ 2 (tendsto_neg_atTop_atBot.comp hρ))
    (by simpa only [add_sub_right_comm] using tendsto_atTop_add_const_right _ 1 hRρ)
    (fun k ↦ (hu k).comp
      ((contDiff_positiveEndChart q (⊤ : ℕ∞)).comp (contDiff_id.add contDiff_const)).contMDiff)
    (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
    (fun k ↦ (hband k).1) (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2)

end IsNondegenerate

end TauCeti.SmoothTwoForm
