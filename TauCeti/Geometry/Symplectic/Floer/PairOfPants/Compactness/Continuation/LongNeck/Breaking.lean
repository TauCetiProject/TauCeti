/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Floer cylinders of the inner data break off at the long-neck end of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. The limits on the pair of pants and on the translated necks are
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`, which leaves
out the parts of the ends between them, where Floer cylinders of the inner Hamiltonians may break
off.
This file treats those parts.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`). At the points
`(s, t)` with `2 ≤ s ≤ L_q`, past the collar and before the neck, the datum of the family is the
pair-of-pants datum of `G`, which is the cylindrical datum `G'_q(t) dt` of the inner end Hamiltonian
`G'_q = TauCeti.Floer.positiveEndHamiltonian G q`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_two_le_of_le`),
and the structure of the family is the inner end structure `J₁ q (±t)`
(`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex_positiveEndChart_of_le`).
Neither needs a condition on the neck positions of the other two ends.

* **The inner parts of the ends are Floer bands.** Read a solution `u` at a height `ρ` along the
  end, `w(z) = u(φ'_q(z + (ρ, 0)))`. Then `w` solves the Floer equation of `G'_q(t) dt` and
  `J₁ q (±t)` on the band `2 - ρ ≤ s ≤ L_q - ρ`, and its energy over the rectangle
  `[2 - ρ, L_q - ρ] × [0, 1)` is at most the bound `A + ∑ q, (B_q + Δ_q)` of the energy identity of
  the family
  (`isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band` in the
  namespace `TauCeti.SmoothTwoForm.Compatible`). The energy of `w` over the open band is the
  energy of `u` over its image in `S`
  (`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen`),
  where the energy densities for the family and for the pair of pants of `G` agree.
* **The inner parts of the ends break off Floer cylinders.** For solutions `uₖ` read at heights
  `ρₖ → ∞` with `Lₖ q - ρₖ → ∞`, the bands exhaust the cylinder, and the theorem on long necks
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical` in the
  namespace `TauCeti.SmoothTwoForm.IsNondegenerate`) gives a subsequence converging off the
  translates `Z + (0, n)` of a finite set `Z` of bubbling points to a `C¹` Floer cylinder of
  `G'_q(t) dt` and `J₁ q (±t)` of energy at most `A + ∑ q, (B_q + Δ_q)`. When the orbits of `G'_q`
  are nondegenerate it runs between two of them
  (`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_band`
  in the namespace `TauCeti.SmoothTwoForm.Compatible`). The theorem on long necks is stated for maps
  smooth on the whole cylinder, while the readings are smooth only where `s + ρₖ > 0`; it is applied
  to the readings with `s` truncated from below by `TauCeti.smoothLowerTruncation`, which agree
  with them near every band.

The limit may be stationary, when no energy is caught at the chosen heights. Matching its end
orbits with the end orbits of the pair-of-pants limit and of the continuation cylinders on the
necks, choosing the heights so that no energy is lost between the levels, and the bubbles at the
points of `Z` are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation`: between the
  collar and the neck, the reading of a solution solves the Floer equation of the inner end data.
* `setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_pantsContinuation_le`: its energy over
  the open band `(2 - ρ, L_q - ρ) × (0, 1)` is at most `A + ∑ q, (B_q + Δ_q)`.
* `isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band`: the reading is a
  Floer band of the inner data over `[2 - ρ, L_q - ρ]`.
* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_band`:
  readings at heights `ρₖ → ∞` with `Lₖ q - ρₖ → ∞` break off a Floer cylinder of the inner data.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {M : Type*} {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/-- **Between the collar and the neck the datum is the pair-of-pants datum of `G`.** At a point
`w` of the end `r` whose signed longitudinal coordinate `σ_r` satisfies `2 ≤ σ_r ≤ L_r`, the
perturbation with continuation necks is the pair-of-pants perturbation of the inner Hamiltonians
`G`: both are `G_r(t_r) dt_r` there. No condition on the other neck positions is needed. -/
theorem pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_two_le_of_le
    {r : Puncture} {w : ℂ} (hw : 2 ≤ r.endSign * (r.endCoord w).re)
    (hwL : r.endSign * (r.endCoord w).re ≤ L r) (x : M) :
    pairOfPantsContinuationPerturbation G H L w x = pairOfPantsPerturbation G w x := by
  rw [pairOfPantsPerturbation_eq_smul_endAngularForm hw, pairOfPantsContinuationPerturbation_def,
    Finset.sum_eq_single r, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    continuationHomotopy_of_nonpos (by dsimp only; linarith)]
  · intro s _ hs
    have hs' := endSign_mul_re_endCoord_nonpos hs.symm (w := w) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_smul]
  · simp


/-- In real coordinates, read in the positive end chart `φ'_q` of the end `q` at a point `ζ` with
`2 ≤ ζ.1 ≤ L_q`, the components of the datum with continuation necks are those of the
pair-of-pants datum of the inner Hamiltonians. -/
theorem pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_le {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (hζL : ζ.1 ≤ L q) (v : ℂ) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L
        (equivRealProdCLM.symm (positiveEndChart q ζ)) x v) =
      fun x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm (positiveEndChart q ζ)) x v := by
  have hre : q.endSign * (q.endCoord (equivRealProdCLM.symm (positiveEndChart q ζ))).re = ζ.1 := by
    rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]
  exact funext fun x ↦ by
    rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_two_le_of_le
      (by rw [hre]; exact hζ) (by rw [hre]; exact hζL) x]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **Between the collar and the neck the structure is the inner end structure.** Read in the
positive end chart `φ'_q` of the end `q`, at a point `ζ` with `2 ≤ ζ.1 ≤ L_q`, the structure of the
continuation family is the inner end structure `J₁ q (±t)`, for `J₁ q` of period one. -/
theorem pairOfPantsContinuationAlmostComplex_positiveEndChart_of_le (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) {q : Puncture}
    (hJ₁p : Periodic (J₁ q) 1) {L : Puncture → ℝ} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (hζL : ζ.1 ≤ L q)
    (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal) :
    h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = J₁ q (q.endSign * ζ.2) := by
  obtain ⟨s, t⟩ := ζ
  set z : ℂ := equivRealProdCLM.symm (q.endSign * s, q.endSign * t) with hz
  have hw : equivRealProdCLM.symm (positiveEndChart q (s, t)) = q.cylindricalEndLift z := by
    rw [positiveEndChart_mk, equivRealProdCLM_symm_endChart]
  have hre : q.endSign * (q.endCoord (equivRealProdCLM.symm (positiveEndChart q (s, t)))).re = s :=
    by rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]
  obtain ⟨k, hk⟩ := q.exists_endCoord_cylindricalEndLift z
  have him : (q.endCoord (equivRealProdCLM.symm (positiveEndChart q (s, t)))).im =
      q.endSign * t + k := by
    rw [hw, hk]
    simp [hz, Complex.equivRealProdCLM_symm_apply]
  rw [h₀.pairOfPantsContinuationAlmostComplex_eq_continuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
    (by dsimp only; rw [hre]; exact hζ)]
  dsimp only
  rw [hre, him, continuationAlmostComplex_of_nonpos h₀ _ _ _ _ (by dsimp only; linarith)]
  simpa using hJ₁p.int_mul k (q.endSign * t)

variable {G H : Puncture → ℝ → M → ℝ}

/-- **Between the collar and the neck the ends of the continuation family solve the Floer equation
of the inner end data.** Let `J₁ q` have period one and let `G_q` be a period-one inner Hamiltonian,
differentiable in the target point. Let `u` solve the Floer equation of the continuation family for
the neck positions `L` at the point `φ'_q(z + (ρ, 0))` of the end `q`, with `2 ≤ z.1 + ρ ≤ L_q`.
Then the reading `w(z) = u(φ'_q(z + (ρ, 0)))` solves at `z` the Floer equation
`∂ₛw + J₁ q (±t)(w) (∂ₜw - X_{G'_q(t)}(w)) = 0` of the inner end Hamiltonian
`G'_q = positiveEndHamiltonian G q`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) {q : Puncture}
    (hJ₁p : Periodic (J₁ q) 1) (hG : Periodic (G q) 1)
    (hGd : ∀ t, MDifferentiable I 𝓘(ℝ) (G q t)) {L : Puncture → ℝ} {u : ℝ × ℝ → M} (ρ : ℝ)
    {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + ρ) (hL : z.1 + ρ ≤ L q)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (ρ, 0))))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L ⟨equivRealProdCLM.symm
        (positiveEndChart q (z + (ρ, 0))), positiveEndChart_mem_thricePuncturedSphereReal
          (by simp only [Prod.fst_add]; linarith)⟩).almostComplexStructureAt
        (u (positiveEndChart q (z + (ρ, 0)))))
      (σ.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q (z + (ρ, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J₁ q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (ρ, 0)))))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian G q z.2)
        (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap := by
  have h2' : 2 ≤ (z + ((ρ, 0) : ℝ × ℝ)).1 := by simpa using h2
  have hL' : (z + ((ρ, 0) : ℝ × ℝ)).1 ≤ L q := by simpa using hL
  rw [h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart_of_le J₁ J₂ hJ₁ hJ₂ hJ₁p h2' hL',
    Prod.snd_add, add_zero, σ.perturbedMFDeriv_congr_perturbation u
      (Ks' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_le h2' hL' 1)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_le h2' hL'
        Complex.I)] at hfl
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := pairOfPantsPerturbation G) (T₀ := 2)
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) hG hGd ρ h2 hu hfl

/-- **The energy of the ends of the continuation family between the collar and the neck.** Let
`σ` be a two-form on a manifold `M` compatible with `J₀`, let the inner and outer end structures
`J₁ q t`, `J₂ q t` be tamed by `σ`, and let `G_q`, `H_q` be period-one `C¹` Hamiltonians with
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`. Let `u` be a `C¹` solution on `S` of the
continuation family for the neck positions `L`, with converging end loops, integrable symplectic
area density and topological energy at most `A`. Then the energy of its reading
`w(z) = u(φ'_q(z + (ρ, 0)))` on the end `q`, for the inner end datum `G'_q(t) dt`, over the open
band `(2 - ρ, L_q - ρ) × (0, 1)` is at most `A + ∑ q, (B_q + Δ_q)`. -/
theorem setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_pantsContinuation_le
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} (q : Puncture)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : Puncture → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) (ρ : ℝ) :
    ∫⁻ z in Ioo (2 - ρ) (L q - ρ) ×ˢ Ioo 0 1, ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian G q z.2) (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z) ≤
        ENNReal.ofReal (A + ∑ q, (B q + Δ q)) := by
  have hω := h₀.isNondegenerate
  -- The energy over the open band is the energy of `u`, for the pair-of-pants datum of `G`, over
  -- the image `Ω` of the band in `S`.
  set Ω : Set (ℝ × ℝ) :=
    (fun z ↦ positiveEndChart q (z + (ρ, 0))) '' (Ioo (2 - ρ) (L q - ρ) ×ˢ Ioo 0 1)
  have hΩo : IsOpen Ω := (isOpenMap_positiveEndChart q).comp
    (Homeomorph.addRight ((ρ, 0) : ℝ × ℝ)).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hband (z : ℝ × ℝ) (hz : z ∈ Ioo (2 - ρ) (L q - ρ) ×ˢ Ioo (0 : ℝ) 1) :
      2 < (z + ((ρ, 0) : ℝ × ℝ)).1 ∧ (z + ((ρ, 0) : ℝ × ℝ)).1 < L q := by
    simp only [Prod.fst_add]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := by
    rintro _ ⟨z, hz, rfl⟩
    exact positiveEndChart_mem_thricePuncturedSphereReal (by linarith [(hband z hz).1])
  have hlin := SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq_of_isOpen
    (ω := σ) (K := pairOfPantsPerturbation G) (T₀ := 2) q
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hG q)
    (fun t ↦ (hGs q).curry_right.mdifferentiable (by norm_num)) isOpen_thricePuncturedSphereReal
    (hu.mdifferentiableOn (by norm_num)) le_rfl
    (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (by linarith)) ρ
    (isOpen_Ioo.prod isOpen_Ioo).measurableSet (t₀ := 0)
    (fun z hz ↦ ⟨(hband z hz).1, by simpa using hz.2⟩)
  -- On `Ω` the energy densities for the family and for the pair of pants of `G` agree.
  have hden (y : ℝ × ℝ) (hy : y ∈ Ω) :
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u y =
      σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
          (equivRealProdCLM.symm z) x Complex.I) u y := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact (σ.floerEnergyDensity_congr_perturbation u
      (Ks' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_le
        (hband z hz).1.le (hband z hz).2.le 1)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_le
        (hband z hz).1.le (hband z hz).2.le Complex.I)).symm
  -- The energy identity of the family bounds the energy over `Ω`.
  rw [hlin, setLIntegral_congr_fun hΩo.measurableSet fun y hy ↦ by rw [hden y hy],
    ← ofReal_integral_eq_lintegral_ofReal
      ((h₀.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation J₁ J₂ hJ₁ hJ₂ hG hH
        hGs hHs hHB hu hx harea hfl).mono_set hΩS)
      ((ae_restrict_iff' hΩo.measurableSet).2 (ae_of_all _ fun y hy ↦ floerEnergyDensity_nonneg hω
        (hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
        (hfl y (hΩS hy))))]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂ hG hH
      hGs hHs hGB hHB hΔ hu hx harea hfl htop hΩS)

variable [I.Boundaryless]

/-- **Between the pair of pants and the necks, the ends of the continuation family are Floer
bands of the inner data.** Let `σ` be a two-form on a manifold `M` compatible with `J₀`, let the
inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, with `J₁ q` of period one for
the end `q`, and let `G_q`, `H_q` be period-one `C¹` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Let `u` be a `C¹` solution on `S` of the continuation family for the neck
positions `L`, with converging end loops, integrable symplectic area density and topological energy
at most `A`. Read it on the end `q` at a height `ρ` of its positive end chart,
`w(z) = u(φ'_q(z + (ρ, 0)))`. Then on the band `2 - ρ ≤ s ≤ L_q - ρ`, between the collar and the
neck, `w` solves the Floer equation `∂ₛw + J₁ q (±t)(w) (∂ₜw - X_{G'_q(t)}(w)) = 0` of the inner end
Hamiltonian `G'_q = positiveEndHamiltonian G q`, and its energy density for these data is
integrable over the rectangle `[2 - ρ, L_q - ρ] × [0, 1)`, with energy at most
`A + ∑ q, (B_q + Δ_q)` there. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : Puncture → ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) (ρ : ℝ) :
    (∀ z : ℝ × ℝ, z.1 ∈ Icc (2 - ρ) (L q - ρ) →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J₁ q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (ρ, 0)))))
        (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian G q z.2)
          (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap) ∧
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian G q z.2)
      (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))) (Icc (2 - ρ) (L q - ρ) ×ˢ Ico 0 1) ∧
    ∫ z in Icc (2 - ρ) (L q - ρ) ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian G q z.2) (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z ≤
      A + ∑ q, (B q + Δ q) := by
  have hω := h₀.isNondegenerate
  have hS (z : ℝ × ℝ) (hz : 2 - ρ ≤ z.1) :
      positiveEndChart q (z + (ρ, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only [Prod.fst_add]; linarith)
  -- The equation on the band.
  have hfl' (z : ℝ × ℝ) (hz : z.1 ∈ Icc (2 - ρ) (L q - ρ)) :=
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation h₀ J₁ J₂ hJ₁
      hJ₂ hJ₁p (hG q) (fun t ↦ (hGs q).curry_right.mdifferentiable (by norm_num)) ρ
      (by linarith [hz.1]) (by linarith [hz.2])
      ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds (hS z hz.1))).mdifferentiableAt
        (by norm_num)) (hfl _ _)
  -- The energy bound of the family is nonnegative, since energy densities of solutions are.
  have hE0 : 0 ≤ A + ∑ q, (B q + Δ q) :=
    (setIntegral_nonneg isOpen_thricePuncturedSphereReal.measurableSet fun y hy ↦
      floerEnergyDensity_nonneg hω
        (hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
        (hfl y hy)).trans
      (setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂ hG hH
        hGs hHs hGB hHB hΔ hu hx harea hfl htop subset_rfl)
  -- On the open band the energy density of the reading is continuous and nonnegative, and its
  -- integral is bounded.
  set S' : Set (ℝ × ℝ) := Ioo (2 - ρ) (L q - ρ) ×ˢ Ioo 0 1
  have hS'o : IsOpen S' := isOpen_Ioo.prod isOpen_Ioo
  have hcont := σ.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hS'o
    (hu.comp ((contDiff_positiveEndChart q 1).comp
      (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦ hS z hz.1.1.le)
    (fun α ↦ ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 0) (K := fun _ _ ↦ 0)
      contMDiff_const α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl)))
    (fun α ↦ ((hω.contDiffOn_hamiltonianVectorFieldInChartAt_snd (n := 0)
      (contMDiff_uncurry_positiveEndHamiltonian (hGs q)) α).continuousOn.mono
        (prod_mono (subset_univ _) subset_rfl)))
  obtain ⟨hint, hEb⟩ := integrableOn_and_setIntegral_le_of_nonneg_of_setLIntegral_ofReal_le
    (hcont.aestronglyMeasurable hS'o.measurableSet)
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ₁ q _) _)
      (hfl' z ⟨hz.1.1.le, hz.1.2.le⟩)) subset_rfl hE0
    (setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_pantsContinuation_le h₀ q hG hH hGs
      hHs hGB hHB hΔ hu hfl hx harea htop ρ)
  -- The closed rectangle differs from the open band by a null set.
  have hae : Icc (2 - ρ) (L q - ρ) ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] S' :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Ico.symm
  exact ⟨hfl', hint.congr_set_ae hae, (setIntegral_congr_set hae).trans_le hEb⟩

variable [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

omit [I.Boundaryless] in
/-- The end structures `J_q(±t)` of an end `q`, for structures `J_q(t)` of period one, tamed by `σ`
and `C³` on `ℝ × M`, are `C³` read in the charts of the closed manifold `M`, have period one, and
are uniformly tame through a `C¹` map `e : M → F`. -/
private theorem contDiffOn_and_periodic_and_exists_pos_mul_norm_le_endSign_mul
    (hω : σ.IsNondegenerate) (q : Puncture) {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJqp : Periodic Jq 1) (hJqt : ∀ t, σ.Tames (Jq t))
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    (∀ α, ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun t ↦ (Jq (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target)) ∧
    Periodic (fun t ↦ (Jq (q.endSign * t)).almostComplexStructureAt) 1 ∧
    ∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v ((Jq (q.endSign * t)).almostComplexStructureAt x v) := by
  have hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq (q.endSign * p.1)).toEndomorphism p.2)) :=
    hJqs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJ (α : M) : ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun t ↦ (Jq (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJs.contMDiffAt) α
  have hJper : Periodic (fun t ↦ (Jq (q.endSign * t)).almostComplexStructureAt) 1 := fun t ↦
    congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
      (periodic_comp_endSign_mul (q := q) hJqp t)
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ x _ ↦ hω.tames_iff.1 (hJqt _) x) he
  exact ⟨hJ, hJper, c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩

omit [FiniteDimensional ℝ E] [IsManifold I ⊤ M] [I.Boundaryless] [CompactSpace M] in
/-- A reading `z ↦ u(φ'_q(z + (ρ, 0)))` of a map smooth on `S` is smooth only where `s + ρ > 0`.
Truncating `s` from below by `TauCeti.smoothLowerTruncation` gives a map smooth on the whole
cylinder, of period one in `t`, which agrees with the reading near every point with
`s ≥ 2 - ρ`. -/
private theorem exists_contMDiff_eventuallyEq_comp_positiveEndChart_add {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal) (q : Puncture)
    (ρ : ℝ) :
    ∃ w : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ s t, w (s, t + 1) = w (s, t)) ∧
      ∀ z : ℝ × ℝ, 2 - ρ ≤ z.1 → w =ᶠ[𝓝 z] fun z ↦ u (positiveEndChart q (z + (ρ, 0))) := by
  have hab : 1 - ρ < 3 / 2 - ρ := by linarith
  refine ⟨fun z ↦ u (positiveEndChart q ((smoothLowerTruncation (1 - ρ) (3 / 2 - ρ) z.1, z.2) +
    (ρ, 0))), hu.comp_contMDiff (((contDiff_positiveEndChart q (⊤ : ℕ∞)).comp
      ((((contDiff_smoothLowerTruncation _ _).comp contDiff_fst).prodMk contDiff_snd).add
        contDiff_const)).contMDiff) fun z ↦ positiveEndChart_mem_thricePuncturedSphereReal ?_,
    fun s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one],
    fun z hz ↦ Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
      (show 3 / 2 - ρ < z.1 by linarith)) fun y hy ↦ ?_⟩
  · have := le_smoothLowerTruncation hab.le z.1
    simp only [Prod.fst_add]
    linarith
  · simp only [mem_ofPred_eq, smoothLowerTruncation_of_right_le hab (le_of_lt hy)]

/-- **Floer cylinders of the inner Hamiltonians break off at the long-neck end of the continuation
family.** Let `σ` be a two-form on a closed manifold `M` compatible with `J₀`, let the inner and
outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`, and let `G_q`, `H_q` be period-one `C¹`
Hamiltonians with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`. Fix an end `q` whose inner end
structures `J₁ q t` have period one and are `C³` on `ℝ × M` and whose inner Hamiltonian `G_q` is
`C⁴`, such that all `1`-periodic orbits of the inner end Hamiltonian
`G'_q = positiveEndHamiltonian G q` are nondegenerate. Let `e : M → F` be a `C¹` injective map with
injective differential into a finite-dimensional normed space, such as a Whitney embedding. There is
a threshold `δ > 0` with the following property. Let `uₖ` be smooth solutions on `S` of the
continuation family for neck positions `Lₖ`, with converging end loops, integrable symplectic area
density and topological energy at most `A`, and read them on the end `q` at heights `ρₖ` of its
positive end chart, `wₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))`, with `ρₖ → ∞` and `Lₖ q - ρₖ → ∞`. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v` of period one in `t` such that, writing `G` for the
complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves there the Floer equation of `G'_q(t) dt` and `J₁ q (±t)`;
* along `φ` the `wₖ` converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most
  `A + ∑ q, (B_q + Δ_q)`;
* the loops `t ↦ v(s, t)` converge to a `1`-periodic orbit of `G'_q` as `s → -∞` and to one as
  `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_band
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ₁ : ∀ q t, σ.Tames (J₁ q t))
    (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (q : Puncture) (hJ₁p : Periodic (J₁ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, Tendsto ρ atTop atTop →
      Tendsto (fun k ↦ L k q - ρ k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (ρ (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((J₁ q (q.endSign * y.2)).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian G q z.2) v
              y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian G q z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian G q z.2) v y ≤ A + ∑ q, (B q + Δ q) ∧
        (∃ γ ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γ) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (γ t))) ∧
        ∃ γ ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (γ t)) := by
  have hω := h₀.isNondegenerate
  -- The theorem on long necks for the inner end data `G'_q(t) dt` and `J₁ q (±t)`.
  obtain ⟨hJt, hJper, c, hc, hJc⟩ :=
    contDiffOn_and_periodic_and_exists_pos_mul_norm_le_endSign_mul hω q hJ₁p (hJ₁ q) hJ₁s he
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical
      (contMDiff_uncurry_positiveEndHamiltonian hGqs) (periodic_positiveEndHamiltonian (hG q))
      hJt hJper he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun L ρ u x A hρ hLρ hu hfl hx harea htop ↦ ?_⟩
  -- The readings are Floer bands of the inner data over `[2 - ρₖ, Lₖ q - ρₖ]`, but smooth only
  -- where `s + ρₖ > 0`; the theorem on long necks applies to smooth modifications `w'ₖ` which
  -- agree with them near the bands.
  choose w' hw'C hw'per hev using fun k ↦
    exists_contMDiff_eventuallyEq_comp_positiveEndChart_add (hu k) q (ρ k)
  have hband (k : ℕ) :=
    isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band h₀ q hJ₁p hG hH
      hGs hHs hGB hHB hΔ ((hu k).of_le (by norm_num)) (hfl k) (hx k) (harea k) (htop k) (ρ k)
  have hR (k : ℕ) : MeasurableSet (Icc (2 - ρ k) (L k q - ρ k) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Ico
  have hden (k : ℕ) : EqOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian G q z.2) (w' k)) (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian G q z.2) fun z ↦ u k (positiveEndChart q (z + (ρ k, 0))))
      (Icc (2 - ρ k) (L k q - ρ k) ×ˢ Ico (0 : ℝ) 1) := fun z hz ↦
    σ.floerEnergyDensity_congr_of_eventuallyEq _ _ (hev k z hz.1.1)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC, hvper, hconv, hvfl, hvint, hvE, hxm, hxp⟩ :=
    hneck (σ := fun k ↦ 2 - ρ k) (τ := fun k ↦ L k q - ρ k) (u := w')
      (by simpa only [sub_eq_add_neg, Function.comp_def] using
        tendsto_atBot_add_const_left _ 2 (tendsto_neg_atTop_atBot.comp hρ))
      hLρ hw'C hw'per
      (fun k z hz ↦ σ.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hev k z hz.1)
        ((hband k).1 z hz))
      (fun k ↦ (hband k).2.1.congr_fun (fun z hz ↦ (hden k hz).symm) (hR k))
      (fun k ↦ (setIntegral_congr_fun (hR k) (hden k)).trans_le (hband k).2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, hvC, hvper, ?_, hvfl, hvint, hvE, hxm, hxp⟩
  -- The modifications agree with the readings beyond `2 - ρₖ`, and `ρₖ → ∞`, so near every point
  -- they eventually agree, and the convergence passes to the readings.
  have hρφ : Tendsto (fun n ↦ 2 - ρ (φ n)) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atBot_add_const_left _ 2
      (tendsto_neg_atTop_atBot.comp (hρ.comp hφ.tendsto_atTop))
  intro U hU y hy
  obtain ⟨t, ht, hevt⟩ := hconv U hU y hy
  refine ⟨t ∩ {z | y.1 - 1 < z.1}, inter_mem ht (mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (by simp))), ?_⟩
  filter_upwards [hevt, hρφ.eventually (eventually_le_atBot (y.1 - 1))] with n hn hnρ z hz
  simpa only [comp_apply, (hev (φ n) z (hnρ.trans hz.2.le)).eq_of_nhds] using hn z hz.1

end TauCeti.SmoothTwoForm.Compatible
