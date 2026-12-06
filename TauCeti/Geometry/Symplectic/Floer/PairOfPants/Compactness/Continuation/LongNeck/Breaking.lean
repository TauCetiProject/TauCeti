/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Floer cylinders breaking off along the ends at the long-neck end of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. In a closed manifold the limit on the pair of pants, with its
orbits at the ends, is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit`, and
the translated solutions converge on compact windows of the necks
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`). Energy may
also escape along the ends, on either side of the necks, where Floer cylinders of `G_q` or of
`H_q` break off. This file finds them.

Read the end `q` in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`), in which its
signed longitudinal coordinate is the first coordinate `s`. Between the collar and the neck,
`2 ≤ s ≤ L_q`, the datum is the pair-of-pants datum of `G`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_pos_of_le`,
which already holds for `0 < s ≤ L_q`) and the structure is the inner end structure `J₁ q (±t)`
(`pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_innerEndStructure` in the namespace
`TauCeti.SmoothTwoForm.Compatible`, read off from
`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex_eq_innerEndStructure`),
whatever the neck positions of the other ends; beyond the neck, `s ≥ max 2 (L_q + 1)`, the datum
is the pair-of-pants datum of `H`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le`) and the
structure is the outer end structure `J₂ q (±t)`
(`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex_positiveEndChart`).

* **The bands are Floer bands.** On such a band, read a solution `u` at a height `ρ`,
  `w(z) = u(φ'_q(z + (ρ, 0)))`. Then `w` solves the Floer equation of the cylindrical datum
  `H'_q(t) dt` of the positive end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian G q`
  (respectively `H q`), by
  `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add`, and its
  energy over the band is the energy of `u` over the image of the band, by the change of variables
  `TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image`. The energy identity of the family
  bounds this by `A + ∑ q, (B_q + Δ_q)`, for solutions of topological energy at most `A` with
  `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, whatever the neck positions.
* **The bands break off Floer cylinders.** When the readings are taken at heights `ρₖ` whose
  distances to both ends of the bands tend to infinity, the theorem on long necks (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`,
  `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`) applies.
  It asks for maps smooth on the whole cylinder, while the readings leave `S` below the height
  `s = -ρₖ`; the smooth lower truncation (`TauCeti.smoothLowerTruncation`) of the height makes them
  smooth without changing them above the height `2`, and so near every point once `k` is large.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_pantsContinuation`: between the
  collar and the neck, the reading of a solution solves the Floer equation of the inner end data.
* `setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_pantsContinuation_le`: its energy over
  the open band `(2 - ρ, L_q - ρ) × (0, 1)` is at most `A + ∑ q, (B_q + Δ_q)`.
* `isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band`: the reading is a
  Floer band of the inner data over `[2 - ρ, L_q - ρ]`.
* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_inner`:
  for heights `ρₖ → ∞` with `Lₖ q - ρₖ → ∞`, a subsequence of the readings converges locally
  uniformly after applying a `C¹` embedding `e : M → F` into a normed space (in `C⁰`, not in
  `C¹`), off the translates `Z + (0, n)` of a finite set `Z` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`,
  to a `C¹` Floer cylinder of `G'_q(t) dt` and `J₁ q (±t)` which runs between two orbits of `G'_q`.
* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_outer`:
  the same for heights `ρₖ → ∞` with `ρₖ - Lₖ q → ∞`, with a `C¹` Floer cylinder of
  `H'_q(t) dt` and `J₂ q (±t)` running between two orbits of `H'_q`.

The limit may be stationary, when no energy is caught at the chosen heights. Matching its orbits
with the end orbits of the pair-of-pants limit and of the continuation cylinders on the necks,
choosing the heights so that no energy is lost between the levels, and the bubbles at the points of
`Z` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 10.9 (gluing and the limits of glued domains).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {M : Type*} {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

/-- In real coordinates, read in the positive end chart `φ'_q` of the end `q` at a point `ζ` with
`0 < ζ.1 ≤ L_q`, the components of the datum with continuation necks are those of the
pair-of-pants datum of the inner Hamiltonians. -/
theorem pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_pos_of_le
    {q : Puncture} {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (hζL : ζ.1 ≤ L q) (v : ℂ) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L
        (equivRealProdCLM.symm (positiveEndChart q ζ)) x v) =
      fun x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm (positiveEndChart q ζ)) x v := by
  have hre : q.endSign * (q.endCoord (equivRealProdCLM.symm (positiveEndChart q ζ))).re = ζ.1 := by
    rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]
  exact funext fun x ↦ by
    rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_pos_of_le
      (by rw [hre]; exact hζ) (by rw [hre]; exact hζL) x]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- On a band `[a, b]` of heights of the end `q`, with `2 ≤ a`, the reading `z ↦ φ'_q(z + (ρ, 0))`
at the height `ρ` maps the band `a - ρ ≤ s ≤ b - ρ` back onto `[a, b]`, inside `S`. -/
private theorem mem_Icc_and_positiveEndChart_add_mem {q : Puncture} {ρ a b : ℝ} (ha : 2 ≤ a)
    {z : ℝ × ℝ} (hz : z.1 ∈ Icc (a - ρ) (b - ρ)) :
    (z + (ρ, 0)).1 ∈ Icc a b ∧ positiveEndChart q (z + (ρ, 0)) ∈ thricePuncturedSphereReal := by
  rw [Prod.fst_add]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩,
    positiveEndChart_mem_thricePuncturedSphereReal (by rw [Prod.fst_add]; linarith [hz.1])⟩

/-- **The Floer equation on a band of an end of the continuation family.** Let `u` be a `C¹`
solution on `S` of the Floer equation of the continuation family at the neck positions `L`, for the
structures of the family. Let `[a, b]` with `2 ≤ a` be a band of heights of the end `q` on which, in
the positive end chart `φ'_q`, the datum of the family is the pair-of-pants datum of period-one `C¹`
Hamiltonians `Hb` and the structure is the end structure `Jb(±t)`. Then the reading
`w(z) = u(φ'_q(z + (ρ, 0)))` solves on the band `a - ρ ≤ s ≤ b - ρ` the Floer equation of the
cylindrical datum `H'_q(t) dt` of `H'_q = positiveEndHamiltonian Hb q` and the structures
`Jb(±t)`. -/
private theorem isComplexLinearMap_comp_positiveEndChart_add_pantsContinuation
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} {q : Puncture}
    {Hb : Puncture → ℝ → M → ℝ} (hHb : Periodic (Hb q) 1)
    (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q)))
    {Jb : ℝ → SmoothAlmostComplexStructure I M} {L : Puncture → ℝ} {ρ a b : ℝ} (ha : 2 ≤ a)
    (hK : ∀ ζ : ℝ × ℝ, ζ.1 ∈ Icc a b → ∀ y,
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y)
    (hJ : ∀ (ζ : ℝ × ℝ) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal), ζ.1 ∈ Icc a b →
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = Jb (q.endSign * ζ.2))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {z : ℝ × ℝ} (hz : z.1 ∈ Icc (a - ρ) (b - ρ)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((Jb (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (ρ, 0)))))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2)
        (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z).toLinearMap := by
  obtain ⟨hband, hS⟩ := mem_Icc_and_positiveEndChart_add_mem (q := q) ha hz
  -- At the point `φ'_q(z + (ρ, 0))` the equation of the family is that of the pair of pants of
  -- `Hb`, for the structure `Jb(±t)`; beyond the height `2` that datum is `Hb q (t) dt`.
  have h := hfl _ hS
  rw [hJ _ hS hband, σ.perturbedMFDeriv_congr_perturbation u
    (Ks' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
    (funext fun y ↦ by simp only [hK _ hband y]) (funext fun y ↦ by simp only [hK _ hband y])] at h
  have h' := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (fun w y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hHb
    (fun t ↦ (hHbs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero) ρ
    (z := z) (by linarith [hz.1])
    ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).mdifferentiableAt
      one_ne_zero) h
  simpa only [Prod.snd_add, add_zero] using h'

omit [FiniteDimensional ℝ E] in
/-- On a band `[a, b]` of heights of the end `q`, with `2 ≤ a`, where the datum of the continuation
family is the pair-of-pants datum of `Hb`, its pullback along the reading
`z ↦ φ'_q(z + (ρ, 0))` is the cylindrical datum `H'_q(t) dt`: the energy densities of the reading
for the two data agree on the band `a - ρ ≤ s ≤ b - ρ`. -/
private theorem floerEnergyDensity_comp_positiveEndChart_add_eq_perturbationPullback
    (σ : SmoothTwoForm I M) {q : Puncture} {Hb : Puncture → ℝ → M → ℝ} (hHb : Periodic (Hb q) 1)
    {L : Puncture → ℝ} {ρ a b : ℝ} (ha : 2 ≤ a)
    (hK : ∀ ζ : ℝ × ℝ, ζ.1 ∈ Icc a b → ∀ y,
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y)
    (u : ℝ × ℝ → M) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (a - ρ) (b - ρ)) :
    σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2)
        (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) w =
      σ.floerEnergyDensity
        (perturbationPullback (fun z ↦ positiveEndChart q (z + (ρ, 0)))
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal)
        (perturbationPullback (fun z ↦ positiveEndChart q (z + (ρ, 0)))
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag)
        (u ∘ fun z ↦ positiveEndChart q (z + (ρ, 0))) w := by
  have hζ := (mem_Icc_and_positiveEndChart_add_mem (q := q) ha hw).1
  have h2 : 2 ≤ (w + (ρ, 0)).1 := ha.trans hζ.1
  have hKH : ∀ w y, 2 ≤ q.endSign * (q.endCoord w).re →
      pairOfPantsPerturbation Hb w y = Hb q (q.endCoord w).im y • q.endAngularForm w :=
    fun w y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y
  -- The pullback at `w + (ρ, 0)` only sees the datum at `φ'_q(w + (ρ, 0))`.
  have hpp (v : ℝ × ℝ) (y : M) :
      perturbationPullback (positiveEndChart q)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) v (w + (ρ, 0)) y =
        perturbationPullback (positiveEndChart q)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v
          (w + (ρ, 0)) y := by
    simp only [perturbationPullback_apply, hK _ hζ y]
  refine σ.floerEnergyDensity_congr_perturbation _ (funext fun y ↦ ?_) (funext fun y ↦ ?_)
  · rw [perturbationPullback_comp_add_right, hpp,
      perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH h2 y]
  · rw [perturbationPullback_comp_add_right, hpp,
      perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hHb h2 y, Prod.snd_add,
      add_zero]

/-- **The energy on a band of an end of the continuation family.** Let `u` be a `C¹` solution of the
continuation family at the neck positions `L`, for the structures of the family, with converging
end loops, integrable symplectic area density and topological energy at most `A`. Let `[a, b]` with
`2 ≤ a` be a band of heights of the end `q` on which, in the positive end chart `φ'_q`, the datum of
the family is the pair-of-pants datum of period-one `C¹` Hamiltonians `Hb`. Then the energy density
of the reading `w(z) = u(φ'_q(z + (ρ, 0)))` for the cylindrical datum `H'_q(t) dt` of
`H'_q = positiveEndHamiltonian Hb q` is integrable over `[a - ρ, b - ρ] × [0, 1)`, with integral at
most `A + ∑ q, (B_q + Δ_q)`. -/
private theorem integrableOn_and_setIntegral_le_comp_positiveEndChart_add_pantsContinuation
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
    (hHb : Periodic (Hb q) 1) (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q)))
    {L : Puncture → ℝ} {ρ a b : ℝ} (ha : 2 ≤ a)
    (hK : ∀ ζ : ℝ × ℝ, ζ.1 ∈ Icc a b → ∀ y,
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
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
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2)
      (fun z ↦ u (positiveEndChart q (z + (ρ, 0))))) (Icc (a - ρ) (b - ρ) ×ˢ Ico 0 1) ∧
    ∫ z in Icc (a - ρ) (b - ρ) ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun z ↦ positiveEndHamiltonian Hb q z.2) (fun z ↦ u (positiveEndChart q (z + (ρ, 0)))) z ≤
        A + ∑ q, (B q + Δ q) := by
  have hS (z : ℝ × ℝ) (hz : z.1 ∈ Icc (a - ρ) (b - ρ)) :=
    (mem_Icc_and_positiveEndChart_add_mem (q := q) ha hz).2
  refine ⟨h₀.isNondegenerate.integrableOn_floerEnergyDensity_comp_positiveEndChart_add hHbs hu
    (by linarith), ?_⟩
  -- Change variables along `z ↦ φ'_q(z + (ρ, 0))`: the energy over the band is the energy of `u`
  -- over its image, which the energy identity of the family bounds.
  have hR : MeasurableSet (Icc (a - ρ) (b - ρ) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Ico
  have himage := σ.integral_floerEnergyDensity_image hR
    (φ := fun z ↦ positiveEndChart q (z + (ρ, 0)))
    (Ks := fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsContinuationPerturbation G H L
      (equivRealProdCLM.symm z) x Complex.I) (u := u)
    ((injOn_positiveEndChart_add q ρ 0).mono (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun w _ ↦ (hasFDerivAt_positiveEndChart_add q (ρ, 0) w).differentiableAt)
    (fun w _ ↦ by
      rw [(hasFDerivAt_positiveEndChart_add q (ρ, 0) w).fderiv]
      exact (det_fderiv_positiveEndChart_pos q _).le)
    (fun w hw ↦ (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hS w hw.1))).mdifferentiableAt one_ne_zero)
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hS w hw.1) _ 1)
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hS w hw.1) _ Complex.I)
  rw [setIntegral_congr_fun hR fun w hw ↦
    floerEnergyDensity_comp_positiveEndChart_add_eq_perturbationPullback σ hHb ha hK u hw.1,
    ← himage]
  exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂
    hG hH hGs hHs hGB hHB hΔ hu hx harea hfl htop (by rintro _ ⟨w, hw, rfl⟩; exact hS w hw.1)


/-- **Between the collar and the neck the structure is the inner end structure.** Read in the
positive end chart `φ'_q` of the end `q`, at a point `ζ` with `2 ≤ ζ.1 ≤ L_q`, the structure of the
continuation family is the inner end structure `J₁ q (±t)`, for `J₁ q` of period one. -/
theorem pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_innerEndStructure
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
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
  rw [h₀.pairOfPantsContinuationAlmostComplex_eq_innerEndStructure J₁ J₂ hJ₁ hJ₂
    (by dsimp only; rw [hre]; exact hζ) (by dsimp only; rw [hre]; exact hζL)]
  dsimp only
  rw [hw, apply_im_endCoord_cylindricalEndLift hJ₁p]
  simp [hz, Complex.equivRealProdCLM_symm_apply]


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
  rw [h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_innerEndStructure J₁ J₂ hJ₁ hJ₂
      hJ₁p h2' hL',
    Prod.snd_add, add_zero, σ.perturbedMFDeriv_congr_perturbation u
      (Ks' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_pos_of_le
        (by linarith) hL' 1)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_pos_of_le
        (by linarith) hL' Complex.I)] at hfl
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
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_pos_of_le
        (by linarith [(hband z hz).1]) (hband z hz).2.le 1)
      (pairOfPantsContinuationPerturbation_components_positiveEndChart_eq_of_pos_of_le
        (by linarith [(hband z hz).1]) (hband z hz).2.le Complex.I)).symm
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

section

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

end

/-- A fixed height `c` lies at relative heights `c - ρₖ → -∞` below readings at heights
`ρₖ → ∞`. -/
private theorem tendsto_const_sub_atBot {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) (c : ℝ) :
    Tendsto (fun k ↦ c - ρ k) atTop atBot :=
  tendsto_atBot_add_const_left _ c (tendsto_neg_atTop_atBot.comp hρ)

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- **Bands of the ends of solutions of the continuation family break off Floer cylinders.** The
common form of the two theorems below: on bands `[aₖ, bₖ]` of heights of the end `q`, with
`3 ≤ aₖ`, on which the datum of the family is the pair-of-pants datum of `Hb` and the structure is
`Jb(±t)`, read at heights `ρₖ` with `aₖ - ρₖ → -∞` and `bₖ - ρₖ → ∞`. -/
private theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_pantsContinuation
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
    (hHb : Periodic (Hb q) 1) (hHbs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    {Jb : ℝ → SmoothAlmostComplexStructure I M} (hJb : ∀ t, σ.Tames (Jb t))
    (hJbp : Periodic Jb 1)
    (hJbs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jb p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃ρ a b : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto (fun k ↦ a k - ρ k) atTop atBot → Tendsto (fun k ↦ b k - ρ k) atTop atTop →
      (∀ k, 3 ≤ a k) →
      (∀ k (ζ : ℝ × ℝ), ζ.1 ∈ Icc (a k) (b k) → ∀ y,
        pairOfPantsContinuationPerturbation G H (L k)
            (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
          pairOfPantsPerturbation Hb (equivRealProdCLM.symm (positiveEndChart q ζ)) y) →
      (∀ k (ζ : ℝ × ℝ) (hζS : positiveEndChart q ζ ∈ thricePuncturedSphereReal),
        ζ.1 ∈ Icc (a k) (b k) → h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm (positiveEndChart q ζ), hζS⟩ = Jb (q.endSign * ζ.2)) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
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
            ((Jb (q.endSign * y.2)).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2) v
              y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian Hb q z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian Hb q z.2) v y ≤ A + ∑ q, (B q + Δ q) ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  have hω := h₀.isNondegenerate
  obtain ⟨hJt, c, hc, hJc⟩ :=
    hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q hJb hJbp hJbs he
  -- The theorem on long necks for the cylindrical data `H'_q(t) dt` and `Jb(±t)`.
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical
      (contMDiff_uncurry_positiveEndHamiltonian hHbs) (periodic_positiveEndHamiltonian hHb) hJt
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
        (periodic_comp_endSign_mul (q := q) hJbp t)) he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun L ρ a b u x A ha hb ha3 hK hJ hu hfl hx harea htop ↦ ?_⟩
  -- The readings, made smooth on the whole cylinder, are Floer bands of the cylindrical data on
  -- the bands `[aₖ - ρₖ, bₖ - ρₖ]`, with bounded energy.
  choose w hw hwper hev using fun k ↦
    exists_contMDiff_eventuallyEq_comp_positiveEndChart_add (q := q) (hu k) (ρ k)
  have h2 (k : ℕ) {z : ℝ × ℝ} (hz : z.1 ∈ Icc (a k - ρ k) (b k - ρ k)) : 2 < z.1 + ρ k := by
    linarith [hz.1, ha3 k]
  have ha2 (k : ℕ) : 2 ≤ a k := le_trans (by norm_num) (ha3 k)
  have hR (k : ℕ) : MeasurableSet (Icc (a k - ρ k) (b k - ρ k) ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Ico
  have hden (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Icc (a k - ρ k) (b k - ρ k) ×ˢ Ico (0 : ℝ) 1) :
      σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2) (w k) z =
        σ.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian Hb q z.2)
          (fun z ↦ u k (positiveEndChart q (z + (ρ k, 0)))) z :=
    σ.floerEnergyDensity_congr_of_eventuallyEq _ _ (hev k z (h2 k hz.1))
  have hE (k : ℕ) :=
    integrableOn_and_setIntegral_le_comp_positiveEndChart_add_pantsContinuation h₀ hG hH hGs hHs
      hGB hHB hΔ hHb (hHbs.of_le (by norm_num)) (ρ := ρ k) (ha2 k) (hK k)
      ((hu k).of_le (by norm_num)) (hfl k) (hx k) (harea k) (htop k)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hminus, hplus⟩ :=
    hneck (σ := fun k ↦ a k - ρ k) (τ := fun k ↦ b k - ρ k) (u := w) ha hb hw hwper
      (fun k z hz ↦ σ.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hev k z (h2 k hz))
        (isComplexLinearMap_comp_positiveEndChart_add_pantsContinuation h₀ hHb
          (hHbs.of_le (by norm_num)) (ha2 k) (hK k) (hJ k) ((hu k).of_le (by norm_num)) (hfl k)
          hz))
      (fun k ↦ (hE k).1.congr_fun (fun z hz ↦ (hden k z hz).symm) (hR k))
      (fun k ↦ (setIntegral_congr_fun (hR k) (hden k)).trans_le (hE k).2)
  -- Since `ρₖ → ∞`, the readings converge together with their smoothings.
  have hρ : Tendsto ρ atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_atTop_add_const_left _ 3 (tendsto_neg_atBot_atTop.comp ha))
    simp only [comp_apply]
    linarith [ha3 k]
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper,
    tendstoLocallyUniformlyOn_comp_positiveEndChart_add_of_eventuallyEq hρ hev hφ hconv, hvfl,
    hvint, hvE, hminus, hplus⟩

/-- **Floer cylinders of the inner Hamiltonians break off between the pair of pants and the necks
at the long-neck end of the continuation family.** Let `σ` be a two-form on a closed manifold `M`
compatible with a smooth almost complex structure `J₀`, let the inner and outer end structures
`J₁ q t`, `J₂ q t` be tamed by `σ`, and let `G_q`, `H_q` be period-one `C¹` Hamiltonians with
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`. Fix an end `q`, whose inner end structures `J₁ q t`
have period one and are jointly `C³` on `ℝ × M`, with `G_q` of class `C⁴`, such that
all `1`-periodic orbits of the end Hamiltonian `G'_q = positiveEndHamiltonian G q` are
nondegenerate. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, such as a Whitney embedding. There is a threshold `δ > 0` with the
following property. Let `uₖ` be smooth maps on `S` solving the Floer equation of the continuation
family at neck positions `Lₖ`, for the structures of the family, with converging end loops,
integrable symplectic area density and topological energy at most `A`, and read them along the end
`q` at heights `ρₖ` of its positive end chart, `wₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))`, with `ρₖ → ∞` and
`Lₖ q - ρₖ → ∞`. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` and a map `v` of period one in `t` such that, writing `U` for the
complement `{y | (y.1, Int.fract y.2) ∉ Z}` of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `U` and solves there the Floer equation of `G'_q(t) dt` and `J₁ q (±t)`;
* along `φ` the `wₖ` converge to `v` on `U`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most
  `A + ∑ q, (B_q + Δ_q)`;
* there are `1`-periodic orbits `x₋` and `x₊` of `G'_q` such that the loops `t ↦ v(s, t)` converge
  to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_inner
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1)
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
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto ρ atTop atTop → Tendsto (fun k ↦ L k q - ρ k) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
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
        (∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hbreak⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_pantsContinuation h₀
      (hJ₁ := hJ₁) (hJ₂ := hJ₂) hG hH hGs hHs hGB hHB hΔ (hG q) hGqs (fun t ↦ hJ₁ q t) hJ₁p hJ₁s
      he he_inj hde hnd
  refine ⟨δ, hδ, fun L ρ u x A hρ hLρ hu hfl hx harea htop ↦ ?_⟩
  -- Between the height `3` and the neck at `Lₖ q`, the datum is the pair-of-pants datum of `G` and
  -- the structure is the inner end structure.
  refine hbreak (L := L) (a := fun _ ↦ 3) (b := fun k ↦ L k q) (tendsto_const_sub_atBot hρ 3)
    hLρ (fun _ ↦ le_rfl) (fun k ζ hζ y ↦ ?_) (fun k ζ hζS hζ ↦ ?_) hu hfl hx harea htop
  · refine pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_pos_of_le (r := q) ?_
      ?_ y <;> rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart]
    exacts [by linarith [hζ.1], hζ.2]
  · exact h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_innerEndStructure J₁ J₂ hJ₁
      hJ₂ hJ₁p (by linarith [hζ.1]) hζ.2 hζS

/-- **Floer cylinders of the outer Hamiltonians break off beyond the necks of the continuation
family.** With the data and hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_inner`,
but with the outer end structure `J₂ q` jointly `C³` on `ℝ × M`, `H_q` of class `C⁴` and the
`1`-periodic orbits of `H'_q = positiveEndHamiltonian H q` nondegenerate, there is a threshold
`δ > 0` with the following property. Read solutions `uₖ` of the continuation family at neck
positions `Lₖ`, with converging end loops, integrable symplectic area density and topological
energy at most `A`, along the end `q` at heights `ρₖ` of its positive end chart with `ρₖ → ∞` and
`ρₖ - Lₖ q → ∞`, beyond the necks. Then a subsequence of the readings
`wₖ(z) = uₖ(φ'_q(z + (ρₖ, 0)))` converges, off the translates `Z + (0, n)` of a finite set `Z` of
the strip `ℝ × [0, 1)` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)`, and locally uniformly after applying
`e`, to a map `v` of period one in `t` which is `C¹` there and solves the Floer equation of
`H'_q(t) dt` and `J₂ q (±t)`, whose energy is at most `A + ∑ q, (B_q + Δ_q)`, and which runs from a
`1`-periodic orbit of `H'_q` at `s → -∞` to one at `s → ∞`. The neck positions need not tend to
infinity. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_outer
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃ρ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto ρ atTop atTop → Tendsto (fun k ↦ ρ k - L k q) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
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
            ((J₂ q (q.endSign * y.2)).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2) v
              y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian H q z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun z ↦ positiveEndHamiltonian H q z.2) v y ≤ A + ∑ q, (B q + Δ q) ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, hbreak⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_off_translates_pantsContinuation h₀
      (hJ₁ := hJ₁) (hJ₂ := hJ₂) hG hH hGs hHs hGB hHB hΔ (hH q) hHqs (fun t ↦ hJ₂ q t) hJ₂p hJ₂s
      he he_inj hde hnd
  refine ⟨δ, hδ, fun L ρ u x A hρ hρL hu hfl hx harea htop ↦ ?_⟩
  -- From the height `max 3 (Lₖ q + 1)` on, past the collar and the neck, the datum is the
  -- pair-of-pants datum of `H` and the structure is the outer end structure. The bands end at the
  -- heights `ρₖ + k`.
  have hlow : Tendsto (fun k ↦ max 3 (L k q + 1) - ρ k) atTop atBot := by
    simp only [← max_sub_sub_right]
    exact tendsto_sup_atBot _ (tendsto_const_sub_atBot hρ 3)
      ((tendsto_const_sub_atBot hρL 1).congr fun k ↦ by ring)
  refine hbreak (L := L) (a := fun k ↦ max 3 (L k q + 1)) (b := fun k ↦ ρ k + k) hlow
    (by simpa only [add_sub_cancel_left] using tendsto_natCast_atTop_atTop)
    (fun _ ↦ le_max_left _ _) (fun k ζ hζ y ↦ ?_) (fun k ζ hζS hζ ↦ ?_) hu hfl hx harea htop
  · have h1 := (le_max_left _ _).trans hζ.1
    have h2 := (le_max_right _ _).trans hζ.1
    refine pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le (r := q) ?_ ?_ y <;>
      rw [← fst_positiveEndCoord, fst_positiveEndCoord_positiveEndChart] <;> linarith
  · have h1 := (le_max_left _ _).trans hζ.1
    have h2 := (le_max_right _ _).trans hζ.1
    rw [h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (L k)
      (by linarith) hζS,
      continuationAlmostComplex_of_one_le h₀ _ _ _ _ (by dsimp only; linarith)]

end TauCeti.SmoothTwoForm.Compatible
