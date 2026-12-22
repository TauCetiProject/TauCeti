/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Tree
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Chains of levels on both sides of the necks of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks
at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁`, a
continuation cylinder at each neck, and Floer cylinders on either side of the necks: of the inner
data between the pair of pants and the neck, and of the outer data between the neck and the
asymptotic orbit of the end. Read the end `q` in its positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart`). The continuation cylinder at the neck is the limit of the
readings `z ↦ uₖ(φ'_q(z + (Lₖ q, 0)))` at the neck position
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`), and
a single Floer cylinder read at chosen heights on either side of the neck is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Breaking`. This
file finds the whole chains of them, with no energy lost between consecutive levels, and a bubble
tree at every bubbling point of every level, in the namespace
`TauCeti.SmoothTwoForm.Compatible`:

* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner`: for neck
  positions `Lₖ q → ∞`, the readings `uₖ ∘ φ'_q` on the bands `2 < s < Lₖ q`, between the collar
  and the neck, converge along a subsequence to a chain of Floer cylinders of the inner end data
  `G'_q(t) dt` and `J₁ q (±t)`, with sphere bubbles allowed: heights at which the energy
  concentrates, drifting apart and away from both ends of the bands, with no energy concentrating
  elsewhere on the bands away from them, and levels at these heights joined at one-periodic
  orbits. The chain starts at the end orbit of any limit of the solutions on the pair of pants,
  read far out along the end, and ends at the orbit at `s → -∞` of any limit of the readings at the
  neck position, such as the continuation cylinder; without levels these two orbits agree.
  Every bubbling point `z = (s, t)` of a level carries a mass, the energy that the translated
  readings lose at `z`, at least a constant `κ > 0` of the end data, with the energy of the level
  and all its masses together at most `A + ∑ q, (B_q + Δ_q)`, and a bubble tree of that mass
  (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J₁ q (±t)` frozen at `z`.
* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer`: for neck
  positions `Lₖ q ≥ 1`, the readings at the neck position on the half-cylinder `s ≥ 1`, beyond the
  neck, converge along a subsequence to a chain of Floer cylinders of the outer end data
  `H'_q(t) dt` and `J₂ q (±t)`, which starts at the orbit at `s → ∞` of any limit of these
  readings, such as the continuation cylinder, and ends at the common asymptotic orbit of the
  solutions along the end, with masses and bubble trees at the bubbling points of its levels for
  the structures `J₂ q (±t)`.
* `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck`: one
  subsequence carries both chains along the three necks, with their masses and trees, and so does
  every further subsequence, so that the chains survive the further extractions of Gromov–Floer
  compactness on the pieces.

The inner chain is the theorem on long necks with bubble trees
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) applied to the readings `uₖ ∘ φ'_q` on the open bands
`2 < s < Lₖ q`, which are Floer bands of the inner end data with energy at most
`A + ∑ q, (B_q + Δ_q)`, the energy identity bound of the family
(`isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band`). The top of
these bands is the neck position, so the limit read from the top of the bands is the limit of the
readings at the neck position. The outer chain is the theorem on half-cylinders with bubble trees
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`) applied to the
readings at the neck position. Beyond the height `1` they are Floer half-cylinders of the outer end
data; their energy over the half-cylinder is the limit of their energies over the bands
`1 ≤ s ≤ n`, each bounded by the energy identity of the family
(`integrableOn_and_setIntegral_le_comp_positiveEndChart_add_pantsContinuation`), and the energy
density of a Floer solution is nonnegative. Both theorems ask the end structures to be smooth
almost complex structures, which the end structures `J₁ q t`, `J₂ q t` of the family are. The
constants of each chain are chosen before the neck positions, the solutions and the energy bound
`A`, and do not depend on them.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1, on the bubble
  tree at a point where energy concentrates.
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M}

/-! ### Between the pair of pants and the necks -/

/-- **Between the collar and the neck, the end of a solution of the continuation family is a Floer
band.** Let `u` be a `C¹` solution on `S` of the continuation family at the neck positions `L`,
with converging end loops, integrable symplectic area density and topological energy at most `A`.
Read in the positive end chart `φ'_q`, it solves on the open band `2 < s < L_q` the Floer equation
of the inner end data `G'_q(t) dt` and `J₁ q (±t)`, with integrable energy density and energy at
most `A + ∑ q, (B_q + Δ_q)` over `(2, L_q) × [0, 1)`. This is the closed band of
`isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band` at the height `0`,
which differs from the open one by a null set. -/
private theorem floerBand_pantsContinuation_inner (h₀ : σ.Compatible J₀)
    {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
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
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    (∀ z ∈ Ioo 2 (L q) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J₁ q (q.endSign * z.2)).almostComplexStructureAt ((u ∘ positiveEndChart q) z))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap) ∧
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
      (u ∘ positiveEndChart q)) (Ioo 2 (L q) ×ˢ Ico 0 1) ∧
    ∫ z in Ioo 2 (L q) ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian G q w.2) (u ∘ positiveEndChart q) z ≤
        A + ∑ q, (B q + Δ q) := by
  have hband := isComplexLinearMap_and_integrableOn_and_setIntegral_le_pantsContinuation_band h₀ q
    hJ₁p hG hH hGs hHs hGB hHB hΔ hu hfl hx harea htop 0
  have h0 (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := by rw [Prod.mk_zero_zero, add_zero]
  have hu0 : (fun w ↦ u (positiveEndChart q (w + ((0 : ℝ), (0 : ℝ))))) = u ∘ positiveEndChart q :=
    funext fun w ↦ by rw [h0, comp_apply]
  rw [sub_zero, sub_zero, hu0] at hband
  -- The open band differs from the closed one by a null set.
  have hae : Ioo 2 (L q) ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Icc 2 (L q) ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc EventuallyEqSet.rfl
  refine ⟨fun z hz ↦ ?_, hband.2.1.congr_set_ae hae,
    (setIntegral_congr_set hae).le.trans hband.2.2⟩
  have h := hband.1 z ⟨hz.1.1.le, hz.1.2.le⟩
  rwa [h0 z] at h

/-! ### Beyond the necks -/

/-- **Beyond the neck, the end of a solution of the continuation family is a Floer half-cylinder.**
Let `u` be a `C¹` solution on `S` of the continuation family at the neck positions `L`, with
converging end loops, integrable symplectic area density and topological energy at most `A`, and
let `L_q ≥ 1`. Then the reading `w(z) = u(φ'_q(z + (L_q, 0)))` at the neck position solves on the
half-cylinder `s ≥ 1` the Floer equation of the outer end data `H'_q(t) dt` and `J₂ q (±t)`, with
integrable energy density and energy at most `A + ∑ q, (B_q + Δ_q)` over `[1, ∞) × [0, 1)`. The
energy identity of the family bounds the energy over every band `[1, n] × [0, 1)`
(`integrableOn_and_setIntegral_le_comp_positiveEndChart_add_pantsContinuation`), and the energy
density of a Floer solution is nonnegative, so the bound passes to the half-cylinder. -/
private theorem floerHalfCylinder_pantsContinuation_outer (h₀ : σ.Compatible J₀)
    {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)} (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : Puncture → ℝ} (hL : 1 ≤ L q)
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
    (∀ z : ℝ × ℝ, 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J₂ q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (L q, 0)))))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (L q, 0)))) z).toLinearMap) ∧
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (positiveEndChart q (z + (L q, 0))))) (Ici 1 ×ˢ Ico 0 1) ∧
    ∫ z in Ici 1 ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (fun z ↦ u (positiveEndChart q (z + (L q, 0)))) z ≤
        A + ∑ q, (B q + Δ q) := by
  have hω := h₀.isNondegenerate
  -- Beyond the neck the datum is the pair-of-pants datum of `H` and the structure is `J₂ q (±t)`.
  have hK (ζ : ℝ × ℝ) (hζ : L q + 1 ≤ ζ.1) (y : M) :
      pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm (positiveEndChart q ζ)) y =
        pairOfPantsPerturbation H (equivRealProdCLM.symm (positiveEndChart q ζ)) y :=
    pairOfPantsContinuationPerturbation_positiveEndChart_eq_pairOfPantsPerturbation_of_le
      (by linarith) hζ y
  have hfloer (z : ℝ × ℝ) (hz : 1 ≤ z.1) :=
    isComplexLinearMap_comp_positiveEndChart_add_pantsContinuation h₀ (q := q) (hH q) (hHs q)
      (B := Ici (L q + 1)) (fun s hs ↦ by linarith [mem_Ici.1 hs]) (fun ζ hζ y ↦ hK ζ hζ y)
      (fun ζ hζS hζ ↦ h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart_eq_outerEndStructure
        J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p (by linarith [mem_Ici.1 hζ]) hζ hζS) hu hfl (z := z) (ρ := L q)
      (by rw [mem_Ici]; linarith)
  -- The energy over the bands `[1, n] × [0, 1)`.
  have hband (n : ℕ) :=
    integrableOn_and_setIntegral_le_comp_positiveEndChart_add_pantsContinuation h₀ hG hH hGs hHs
      hGB hHB hΔ (hH q) (hHs q) (ρ := L q) (a := L q + 1) (b := L q + n) (by linarith)
      (fun ζ hζ y ↦ hK ζ hζ.1 y) hu hfl hx harea htop
  simp only [add_sub_cancel_left] at hband
  -- These bands exhaust the half-cylinder, on which the energy density is nonnegative.
  exact ⟨hfloer, integrableOn_Ici_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le
    measurableSet_Ico (fun z hz ↦
      floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ₂ q _) _) (hfloer z hz.1))
    (fun n ↦ (hband n).1) (Eventually.of_forall fun n ↦ (hband n).2)⟩

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A bubble tree for a smooth almost complex structure `J₀` agreeing at every tangent vector with
the smooth structure `J` is a bubble tree for `J`, since the two are equal. The long-neck and
half-cylinder tree theorems give their trees in this form. -/
private theorem exists_isBubbleTree_of_exists_apply_eq {Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J : SmoothAlmostComplexStructure I M} {u : ℕ → ℝ × ℝ → M} {z : ℝ × ℝ} {m : ℝ}
    (h : ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J.almostComplexStructureAt x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0) Kt J₀ e η u (fun _ ↦ 0) (fun _ ↦ 1) z m) :
    ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0) Kt J e η u (fun _ ↦ 0) (fun _ ↦ 1) z m := by
  obtain ⟨J₀, hJ, htree⟩ := h
  rwa [SmoothAlmostComplexStructure.ext (J := J) (K := J₀) fun x v ↦
    (J.almostComplexStructureAt_apply x v).symm.trans (hJ x v)]

/-- **Floer cylinders of the inner data break off in a chain between the pair of pants and the
neck of the continuation family.** Let `σ` be a two-form on a closed manifold `M` compatible with a
smooth almost complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be
tamed by `σ`, and let `G_q`, `H_q` be period-one `C¹` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and
`|H_q - G_q| ≤ Δ_q`. Fix an end `q`, whose inner end structures `J₁ q t` have period one and are
jointly `C³` on `ℝ × M`, with `G_q` of class `C⁴`, such that all `1`-periodic orbits of the inner
end Hamiltonian `G'_q = positiveEndHamiltonian G q` are nondegenerate. Let `e : M → F` be a `C¹`
injective map with injective differential into a finite-dimensional normed space, such as a
Whitney embedding. Then there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth maps on `S` solving the Floer equation of the continuation family at neck
positions `Lₖ` with `Lₖ q → ∞`, for the structures of the family, with converging end loops,
integrable symplectic area density and topological energy at most `A`, and write
`E₀ = A + ∑ q, (B_q + Δ_q)`. Then along a subsequence `φ` there are heights `τ i n`, `i < m`, on the
band `2 < s < L_(φ n) q` of the end `q` between the collar and the neck, such that:

* the heights drift apart, `τ j n - τ i n → ∞` for `i < j`, and move away from both ends of the
  band, `τ i n → ∞` and `L_(φ n) q - τ i n → ∞`, with `2 < τ i n` and `τ i n + ℓ < L_(φ n) q`;
* every window `(τ i n, τ i n + ℓ)` of `u_(φ n) ∘ φ'_q` carries energy at least `δ` for the datum
  `G'_q(t) dt`, and for some `D` every window `(s, s + ℓ)` with `2 + D ≤ s`, `s + D ≤ L_(φ n) q`
  and `s` more than `D` from every height carries energy less than `δ`;

and there are orbits `γ 0, …, γ m`, finite sets `Z i` of the strip `ℝ × [0, 1)` with
`#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that, when `m > 0`, every
`γ j` is a `1`-periodic orbit of `G'_q`, and, writing `U i` for the complement of the translates
`Z i + (0, n)` and `wᵢₙ(z) = u_(φ n)(φ'_q(z + (τ i n, 0)))` for the readings at the heights:

* `v i` is `C¹` on `U i` and solves there the Floer equation of `G'_q(t) dt` and `J₁ q (±t)`;
* the readings `wᵢₙ` converge to `v i` on `U i`, locally uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of `wᵢₙ` over
  `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wᵢₙ`, for the
  smooth structure `J₁ q (±t)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain runs from the pair-of-pants limit to the neck limit: along every further subsequence
  `χ`, let `e(u_(φ (χ n))(φ'_q(s, 0)))` converge to `e(g(φ'_q(s, 0)))` for all large `s`, with
  `e(g(φ'_q(s, 0))) → e(y(0))` as `s → ∞`, and let the readings at the neck position
  `e(u_(φ (χ n))(φ'_q((s, 0) + (L_(φ (χ n)) q, 0))))` converge to `e(w(s, 0))` for all `s` close
  enough to `-∞`, with `e(w(s, 0)) → e(y'(0))` as `s → -∞`, for `1`-periodic orbits `y` and `y'`
  of `G'_q`. Then, with levels, `γ 0 = y` and `γ m = y'`; without levels, `y = y'`.

A level may be stationary, the energy concentrating at its height having gone into the bubble trees
at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner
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
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto (fun k ↦ L k q) atTop atTop →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
        (∀ i, Tendsto (τ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ L (φ n) q - τ i n) atTop atTop) ∧
        (∀ i n, 2 < τ i n ∧ τ i n + ℓ < L (φ n) q) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ L (φ n) q → (∀ i, D < |s - τ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          (0 < m → ∀ j, γ j ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ A + ∑ q, (B q + Δ q) ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (τ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((J₁ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian G q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                A + ∑ q, (B q + Δ q) ∧
            (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
              (fun _ w ↦ positiveEndHamiltonian G q w.2) (J₁ q (q.endSign * z.2)) e η
              (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
              (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
            (∀ᶠ s in atBot, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (L (φ (χ n)) q, 0)))))
              atTop (𝓝 (e (w (s, 0))))) →
            ∀ ⦃y y' : ℝ → M⦄,
            y ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
            y' ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
            Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
            Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (y' 0))) →
            (0 < m → γ 0 = y ∧ γ (Fin.last m) = y') ∧ (m = 0 → y = y') := by
  have hω := h₀.isNondegenerate
  obtain ⟨hJt, -⟩ :=
    hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q (hJ₁ q) hJ₁p hJ₁s he
  -- The theorem on long necks with bubble trees for the inner end data `G'_q(t) dt` and
  -- `J₁ q (±t)`, which are smooth almost complex structures.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo
      (contMDiff_uncurry_positiveEndHamiltonian hGqs) (periodic_positiveEndHamiltonian (hG q)) hJt
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
        (periodic_comp_endSign_mul (q := q) hJ₁p t))
      (fun t ↦ ⟨J₁ q (q.endSign * t), (J₁ q (q.endSign * t)).almostComplexStructureAt_apply⟩)
      he he_inj hde (fun t x ↦ hω.tames_iff.1 (hJ₁ q _) x) hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  -- Each solution, read in the positive end chart, is a Floer band over `(2, Lₖ q)`.
  have hband (k : ℕ) := floerBand_pantsContinuation_inner h₀ q hJ₁p hG hH hGs hHs hGB hHB hΔ
    ((hu k).of_le (by norm_num)) (hfl k) (hx k) (harea k) (htop k)
  obtain ⟨φ, hφ, m, τ, hτ, htop', hbot, hab, hheavy, hlight, γ, Z, v, μ, hγ, hv, hmatch⟩ :=
    hlev (a := 2) (b := fun k ↦ L k q) (u := fun k ↦ u k ∘ positiveEndChart q) hL
      (fun k ↦ (hu k).comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn fun z hz ↦
        positiveEndChart_mem_thricePuncturedSphereReal (by linarith [hz.1.1]))
      (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun k ↦ (hband k).1) (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2)
  -- The top of the bands is the neck position.
  refine ⟨φ, hφ, m, τ, hτ, htop', hbot, hab, hheavy, hlight, γ, Z, v, μ, hγ, fun i ↦ ?_,
    fun χ hχ g w hg hw y y' hy hy' hgy hwy' ↦ hmatch hχ (g := fun z ↦ g (positiveEndChart q z))
      (g' := w) hg (hw.mono fun s hs ↦ ?_) hy hy' hgy hwy'⟩
  · -- The trees are found for a smooth structure agreeing everywhere with `J₁ q (±t)`.
    obtain ⟨hZ, hcard, hvC, hvper, hconv, hvfl, hint, hκμ, hmass, hE, htree, hends⟩ := hv i
    exact ⟨hZ, hcard, hvC, hvper, hconv, hvfl, hint, hκμ, hmass, hE,
      fun z hz ↦ exists_isBubbleTree_of_exists_apply_eq (htree z hz), hends⟩
  · simpa only [comp_apply, Prod.mk_add_mk, add_zero] using hs

/-- **Floer cylinders of the outer data break off in a chain beyond the neck of the continuation
family.** With the data and hypotheses of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner`, but with both
end structures `J₁ q`, `J₂ q` of period one, the outer one `J₂ q` jointly `C³` on `ℝ × M`, `H_q` of
class `C⁴` and the `1`-periodic orbits of the outer end Hamiltonian
`H'_q = positiveEndHamiltonian H q` nondegenerate, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the
following property.

Let `uₖ` be smooth maps on `S` solving the Floer equation of the continuation family at neck
positions `Lₖ` with `Lₖ q ≥ 1`, for the structures of the family, with converging end loops,
integrable symplectic area density and topological energy at most `A`, and write
`E₀ = A + ∑ q, (B_q + Δ_q)`. Let every `e(uₖ(φ'_q(s, 0)))` converge to `e(x₁(0))` as `s → ∞`, for a
`1`-periodic orbit `x₁` of `H'_q`. Read the solutions at the neck position,
`wₖ(z) = uₖ(φ'_q(z + (Lₖ q, 0)))`. Then along a subsequence `φ` there are heights `τ i n`, `i < m`,
on the half-cylinder `s > 1` beyond the neck, such that:

* the heights drift apart, `τ j n - τ i n → ∞` for `i < j`, and escape along the end, `τ i n → ∞`,
  all of them above `1`;
* every window `(τ i n, τ i n + ℓ)` of `w_(φ n)` carries energy at least `δ` for the datum
  `H'_q(t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ 1 + D` and `s` more than `D`
  from every height carries energy less than `δ`;

and there are `1`-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `H'_q`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that,
writing `U i` for the complement of the translates `Z i + (0, n)` and
`wᵢₙ(z) = u_(φ n)(φ'_q(z + (τ i n, 0) + (L_(φ n) q, 0)))` for the readings at the heights:

* `v i` is `C¹` on `U i` and solves there the Floer equation of `H'_q(t) dt` and `J₂ q (±t)`;
* the readings `wᵢₙ` converge to `v i` on `U i`, locally uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of `wᵢₙ` over
  `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along `wᵢₙ`, for the
  smooth structure `J₂ q (±t)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the neck limit: along every further subsequence `χ`, if the readings
  `e(w_(φ (χ n))(s, 0))` at the neck position converge to `e(g(s, 0))` for all large `s`, and
  `e(g(s, 0))` converges to `e(y(0))` as `s → ∞` for a `1`-periodic orbit `y` of `H'_q`, then
  `γ 0 = y`.

With no heights, `γ 0 = x₁`. A level may be stationary, the energy concentrating at its height
having gone into the bubble trees at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer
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
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, 1 ≤ L k q) →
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
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
        (∀ i, Tendsto (τ i) atTop atTop) ∧ (∀ i n, 1 < τ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2)
            (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z)) ∧
        (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - τ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2)
              (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ A + ∑ q, (B q + Δ q) ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦
                u (φ n) (positiveEndChart q (z + (τ i n, 0) + (L (φ n) q, 0))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((J₂ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0)))) y)
                atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                A + ∑ q, (B q + Δ q) ∧
            (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
              (fun _ w ↦ positiveEndHamiltonian H q w.2) (J₂ q (q.endSign * z.2)) e η
              (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
              (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (L (φ (χ n)) q, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  have hω := h₀.isNondegenerate
  obtain ⟨hJt, -⟩ :=
    hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q (hJ₂ q) hJ₂p hJ₂s he
  -- The theorem on half-cylinders with bubble trees for the outer end data `H'_q(t) dt` and
  -- `J₂ q (±t)`, which are smooth almost complex structures.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi
      (contMDiff_uncurry_positiveEndHamiltonian hHqs) (periodic_positiveEndHamiltonian (hH q)) hJt
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
        (periodic_comp_endSign_mul (q := q) hJ₂p t))
      (fun t ↦ ⟨J₂ q (q.endSign * t), (J₂ q (q.endSign * t)).almostComplexStructureAt_apply⟩)
      he he_inj hde (fun t x ↦ hω.tames_iff.1 (hJ₂ q _) x) hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun L u x A hL hu hfl hx harea htop x₁ hx₁ hux₁ ↦ ?_⟩
  -- Each solution, read at the neck position, is a Floer half-cylinder beyond the height `1`.
  have hhalf (k : ℕ) := floerHalfCylinder_pantsContinuation_outer h₀ q hJ₁p hJ₂p hG hH hGs hHs
    hGB hHB hΔ (hL k) ((hu k).of_le (by norm_num)) (hfl k) (hx k) (harea k) (htop k)
  -- Far out along the end, the readings at the neck position converge to the orbit `x₁`.
  have hlim (k : ℕ) : Tendsto (fun s ↦ e (u k (positiveEndChart q ((s, 0) + (L k q, 0))))) atTop
      (𝓝 (e (x₁ 0))) := by
    refine ((hux₁ k).comp (tendsto_atTop_add_const_right _ (L k q) tendsto_id)).congr fun s ↦ ?_
    simp only [comp_apply, id, Prod.mk_add_mk, add_zero]
  obtain ⟨φ, hφ, m, τ, hτ, htop', hab, hheavy, hlight, γ, Z, v, μ, hγm, hγ, hv, hmatch⟩ :=
    hlev (a := 0) (b := 1) (u := fun k z ↦ u k (positiveEndChart q (z + (L k q, 0))))
      one_pos (fun k ↦ (hu k).comp ((contDiff_positiveEndChart q _).comp
        (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦
          positiveEndChart_mem_thricePuncturedSphereReal (by
            simp only [Prod.fst_add]; linarith [mem_Ioi.1 hz.1, hL k]))
      (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
      (fun k ↦ (hhalf k).1) (fun k ↦ (hhalf k).2.1) (fun k ↦ (hhalf k).2.2) hx₁ hlim
  refine ⟨φ, hφ, m, τ, hτ, htop', hab, hheavy, hlight, γ, Z, v, μ, hγm, hγ, fun i ↦ ?_, hmatch⟩
  -- The trees are found for a smooth structure agreeing everywhere with `J₂ q (±t)`.
  obtain ⟨hZ, hcard, hvC, hvper, hconv, hvfl, hint, hκμ, hmass, hE, htree, hends⟩ := hv i
  exact ⟨hZ, hcard, hvC, hvper, hconv, hvfl, hint, hκμ, hmass, hE,
    fun z hz ↦ exists_isBubbleTree_of_exists_apply_eq (htree z hz), hends⟩

/-! ### Both sides of the three necks along one subsequence -/

/-- The chain of levels of the inner data between the pair of pants and the neck of the end `q`,
for the solutions `u` of the continuation family at the neck positions `L`, along the extraction
`φ`, with the constants `δ`, `ℓ`, `κ` and the energy bound `E₀`. Its body is the conclusion of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner` after the
extraction, with `L` and `u` read along `φ`, so a proof of that conclusion is a proof of this
predicate by unfolding the definition, and conversely. -/
private def IsInnerChain (σ : SmoothTwoForm I M) (G : Puncture → ℝ → M → ℝ)
    (J₁ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (e : M → F) (q : Puncture)
    (δ ℓ κ E₀ : ℝ) (L : ℕ → Puncture → ℝ) (u : ℕ → ℝ × ℝ → M) (φ : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
    (∀ i, Tendsto (τ i) atTop atTop) ∧
    (∀ i, Tendsto (fun n ↦ L (φ n) q - τ i n) atTop atTop) ∧
    (∀ i n, 2 < τ i n ∧ τ i n + ℓ < L (φ n) q) ∧
    (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
    (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ L (φ n) q → (∀ i, D < |s - τ i n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ n) ∘ positiveEndChart q) z) <
        ENNReal.ofReal δ) ∧
    ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
      (μ : Fin m → ℝ × ℝ → ℝ),
      (0 < m → ∀ j, γ j ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1) ∧
      (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (τ i n, 0)))) (e ∘ v i)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((J₁ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
              (v i) y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian G q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z i, κ ≤ μ i z) ∧
        (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
              (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) y) atTop
          (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
        (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
          (fun _ w ↦ positiveEndHamiltonian G q w.2) (J₁ q (q.endSign * z.2)) e η
          (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
          (μ i z)) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
          (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
        (∀ᶠ s in atBot, Tendsto
          (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (L (φ (χ n)) q, 0)))))
          atTop (𝓝 (e (w (s, 0))))) →
        ∀ ⦃y y' : ℝ → M⦄,
        y ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
        y' ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
        Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
        Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (y' 0))) →
        (0 < m → γ 0 = y ∧ γ (Fin.last m) = y') ∧ (m = 0 → y = y')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A chain of levels between the pair of pants and a neck persists along every further
subsequence `ψ`, with the heights `τ i (ψ n)`. -/
private theorem IsInnerChain.comp {J₁ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {q : Puncture} {δ ℓ κ E₀ : ℝ} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {φ : ℕ → ℕ}
    (h : IsInnerChain σ G J₁ e q δ ℓ κ E₀ L u φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsInnerChain σ G J₁ e q δ ℓ κ E₀ L u (φ ∘ ψ) := by
  obtain ⟨m, τ, hτ, htop, hbot, hab, hheavy, ⟨D, hlight⟩, γ, Z, v, μ, hγ, hlev, hmatch⟩ := h
  refine ⟨m, fun i n ↦ τ i (ψ n), fun i j hij ↦ (hτ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i ↦ (hbot i).comp hψ.tendsto_atTop,
    fun i n ↦ hab i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s hs hs' ↦ hlight (ψ n) s hs hs'⟩, γ, Z, v, μ, hγ, fun i ↦ ?_,
    fun χ hχ g w hg hw y y' hy hy' hgy hwy' ↦ hmatch (hψ.comp hχ) hg hw hy hy' hgy hwy'⟩
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hint, hκμ, hmass, hE, htree, hends⟩ := hlev i
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hvfl, hint, hκμ,
    fun z hz ↦ (hmass z hz).mono fun ε hε ↦ hε.comp hψ.tendsto_atTop, hE,
    fun z hz ↦ (htree z hz).imp fun η hη ↦ ⟨hη.1, hη.2.comp_strictMono hψ⟩, hends⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A chain of levels of the solutions reindexed by `ψ`, along the extraction `φ`, is a chain of
levels of the original solutions along `ψ ∘ φ`. The predicate reads `L` and `u` only at the indices
`φ n`, and `(fun k ↦ L (ψ k)) (φ n)` and `L ((ψ ∘ φ) n)` both reduce to `L (ψ (φ n))`, so the two
sides unfold to the same proposition. -/
private theorem isInnerChain_comp_iff {J₁ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {q : Puncture} {δ ℓ κ E₀ : ℝ} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {ψ φ : ℕ → ℕ} :
    IsInnerChain σ G J₁ e q δ ℓ κ E₀ (fun k ↦ L (ψ k)) (fun k ↦ u (ψ k)) φ ↔
      IsInnerChain σ G J₁ e q δ ℓ κ E₀ L u (ψ ∘ φ) :=
  Iff.rfl

/-- The chain of levels of the outer data beyond the neck of the end `q`, ending at the orbit
`x₁`, for the solutions `u` of the continuation family at the neck positions `L`, along the
extraction `φ`, with the constants `δ`, `ℓ`, `κ` and the energy bound `E₀`. Its body is the
conclusion of `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer`
after the extraction, with `L` and `u` read along `φ`, so a proof of that conclusion is a proof of
this predicate by unfolding the definition, and conversely. -/
private def IsOuterChain (σ : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ)
    (J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M) (e : M → F) (q : Puncture)
    (δ ℓ κ E₀ : ℝ) (L : ℕ → Puncture → ℝ) (u : ℕ → ℝ × ℝ → M) (x₁ : ℝ → M) (φ : ℕ → ℕ) :
    Prop :=
  ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
    (∀ i, Tendsto (τ i) atTop atTop) ∧ (∀ i n, 1 < τ i n) ∧
    (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z)) ∧
    (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - τ i n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) z) <
        ENNReal.ofReal δ) ∧
    ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
      (μ : Fin m → ℝ × ℝ → ℝ),
      γ (Fin.last m) = x₁ ∧
      (∀ j, γ j ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
      (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (τ i n, 0) + (L (φ n) q, 0))))
          (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((J₂ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
              (v i) y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z i, κ ≤ μ i z) ∧
        (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
              (fun w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0)))) y) atTop
          (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
        (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
          (fun _ w ↦ positiveEndHamiltonian H q w.2) (J₂ q (q.endSign * z.2)) e η
          (fun n w ↦ u (φ n) (positiveEndChart q (w + (τ i n, 0) + (L (φ n) q, 0))))
          (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto
          (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (L (φ (χ n)) q, 0)))))
          atTop (𝓝 (e (g (s, 0))))) →
        ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
        Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A chain of levels beyond a neck persists along every further subsequence `ψ`, with the
heights `τ i (ψ n)`. -/
private theorem IsOuterChain.comp {J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {q : Puncture} {δ ℓ κ E₀ : ℝ} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ : ℝ → M}
    {φ : ℕ → ℕ} (h : IsOuterChain σ H J₂ e q δ ℓ κ E₀ L u x₁ φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsOuterChain σ H J₂ e q δ ℓ κ E₀ L u x₁ (φ ∘ ψ) := by
  obtain ⟨m, τ, hτ, htop, hab, hheavy, ⟨D, hlight⟩, γ, Z, v, μ, hγm, hγ, hlev, hmatch⟩ := h
  refine ⟨m, fun i n ↦ τ i (ψ n), fun i j hij ↦ (hτ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i n ↦ hab i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s hs ↦ hlight (ψ n) s hs⟩, γ, Z, v, μ, hγm, hγ, fun i ↦ ?_,
    fun χ hχ g hg y hy hgy ↦ hmatch (hψ.comp hχ) hg hy hgy⟩
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hint, hκμ, hmass, hE, htree, hends⟩ := hlev i
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hvfl, hint, hκμ,
    fun z hz ↦ (hmass z hz).mono fun ε hε ↦ hε.comp hψ.tendsto_atTop, hE,
    fun z hz ↦ (htree z hz).imp fun η hη ↦ ⟨hη.1, hη.2.comp_strictMono hψ⟩, hends⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A chain of levels beyond a neck of the solutions reindexed by `ψ`, along the extraction `φ`, is
a chain of levels of the original solutions along `ψ ∘ φ`. The predicate reads `L` and `u` only at
the indices `φ n`, and `(fun k ↦ L (ψ k)) (φ n)` and `L ((ψ ∘ φ) n)` both reduce to
`L (ψ (φ n))`, so the two sides unfold to the same proposition. -/
private theorem isOuterChain_comp_iff {J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {q : Puncture} {δ ℓ κ E₀ : ℝ} {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ : ℝ → M}
    {ψ φ : ℕ → ℕ} :
    IsOuterChain σ H J₂ e q δ ℓ κ E₀ (fun k ↦ L (ψ k)) (fun k ↦ u (ψ k)) x₁ φ ↔
      IsOuterChain σ H J₂ e q δ ℓ κ E₀ L u x₁ (ψ ∘ φ) :=
  Iff.rfl

/-- The chains of levels with their bubble trees on both sides of the three necks of the
continuation family, along one subsequence and every further subsequence of it: the conclusion of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck`, stated
through the chain predicates `IsInnerChain` and `IsOuterChain`. -/
private theorem exists_pos_forall_exists_strictMono_forall_isInnerChain_and_isOuterChain
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hndG : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
    (hndH : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ δ' ℓ' κ' : Puncture → ℝ,
      (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q ∧ 0 < δ' q ∧ 0 < ℓ' q ∧ 0 < κ' q) ∧
      ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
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
      ∀ ⦃x₁ : Puncture → ℝ → M⦄,
      (∀ q, x₁ q ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ q,
        IsInnerChain σ G J₁ e q (δ q) (ℓ q) (κ q) (A + ∑ q, (B q + Δ q)) L u (φ ∘ ψ) ∧
        IsOuterChain σ H J₂ e q (δ' q) (ℓ' q) (κ' q) (A + ∑ q, (B q + Δ q)) L u (x₁ q)
          (φ ∘ ψ) := by
  -- The constants of each chain are chosen before the neck positions, the solutions and `A`.
  choose δ hδ ℓ hℓ κ hκ hin using fun q ↦
    exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner h₀ J₁ J₂
      hJ₁ hJ₂ q (hJ₁p q)
      (hJ₁s q) hG hH (fun r ↦ (hGs r).of_le (by norm_num)) (fun r ↦ (hHs r).of_le (by norm_num))
      (hGs q) hGB hHB hΔ he he_inj hde (hndG q)
  choose δ' hδ' ℓ' hℓ' κ' hκ' hout using fun q ↦
    exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer h₀ J₁ J₂
      hJ₁ hJ₂ q (hJ₁p q)
      (hJ₂p q) (hJ₂s q) hG hH (fun r ↦ (hGs r).of_le (by norm_num))
      (fun r ↦ (hHs r).of_le (by norm_num)) (hHs q) hGB hHB hΔ he he_inj hde (hndH q)
  refine ⟨δ, ℓ, κ, δ', ℓ', κ', fun q ↦ ⟨hδ q, hℓ q, hκ q, hδ' q, hℓ' q, hκ' q⟩,
    fun L u x A hL hu hfl hx harea htop x₁ hx₁ hux₁ ↦ ?_⟩
  -- From some index `N` on, every neck position is at least `1`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop 1)
  have hLN (q : Puncture) : Tendsto (fun k ↦ L (k + N) q) atTop atTop :=
    (hL q).comp (tendsto_add_atTop_nat N)
  -- Along every extraction of the solutions from `N` on, each end has a further extraction
  -- carrying the chains on both sides of its neck: first the inner chain, then the outer one.
  have hext (q : Puncture) (_ : q ∈ Finset.univ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        IsInnerChain σ G J₁ e q (δ q) (ℓ q) (κ q) (A + ∑ q, (B q + Δ q)) (fun k ↦ L (k + N))
          (fun k ↦ u (k + N)) (ψ ∘ ψ') ∧
        IsOuterChain σ H J₂ e q (δ' q) (ℓ' q) (κ' q) (A + ∑ q, (B q + Δ q)) (fun k ↦ L (k + N))
          (fun k ↦ u (k + N)) (x₁ q) (ψ ∘ ψ') := by
    obtain ⟨φ₁, hφ₁, hc₁⟩ := hin q (L := fun k ↦ L (ψ k + N)) (u := fun k ↦ u (ψ k + N))
      (x := fun k ↦ x (ψ k + N)) ((hLN q).comp hψ.tendsto_atTop) (fun _ ↦ hu _) (fun _ ↦ hfl _)
      (fun _ ↦ hx _) (fun _ ↦ harea _) fun _ ↦ htop _
    obtain ⟨φ₂, hφ₂, hc₂⟩ := hout q (L := fun k ↦ L (ψ (φ₁ k) + N))
      (u := fun k ↦ u (ψ (φ₁ k) + N)) (x := fun k ↦ x (ψ (φ₁ k) + N))
      (fun k ↦ hN _ (Nat.le_add_left N _) q) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hx _)
      (fun _ ↦ harea _) (fun _ ↦ htop _) (hx₁ q) fun _ ↦ hux₁ _ q
    -- `hc₁`, `hc₂` are the chain predicates by unfolding; undo the reindexings by `ψ`, `ψ ∘ φ₁`.
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, (isInnerChain_comp_iff (L := fun k ↦ L (k + N))
      (u := fun k ↦ u (k + N)) (ψ := ψ)).1 (IsInnerChain.comp hc₁ hφ₂), ?_⟩
    rw [← comp_assoc]
    exact (isOuterChain_comp_iff (L := fun k ↦ L (k + N)) (u := fun k ↦ u (k + N))
      (ψ := ψ ∘ φ₁)).1 hc₂
  -- One extraction serves both sides of the three necks, since every chain persists along further
  -- extractions.
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_mem_finset (P := fun q φ ↦
      IsInnerChain σ G J₁ e q (δ q) (ℓ q) (κ q) (A + ∑ q, (B q + Δ q)) (fun k ↦ L (k + N))
        (fun k ↦ u (k + N)) φ ∧
      IsOuterChain σ H J₂ e q (δ' q) (ℓ' q) (κ' q) (A + ∑ q, (B q + Δ q)) (fun k ↦ L (k + N))
        (fun k ↦ u (k + N)) (x₁ q) φ)
    hext fun q _ ψ ψ' hψ' h ↦ ⟨h.1.comp hψ', h.2.comp hψ'⟩
  refine ⟨(· + N) ∘ φ, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, fun ψ hψ q ↦ ?_⟩
  -- Undo the shift by `N`.
  obtain ⟨h₁, h₂⟩ := hP q (Finset.mem_univ q)
  exact ⟨(isInnerChain_comp_iff (L := L) (u := u) (ψ := (· + N))).1 (h₁.comp hψ),
    (isOuterChain_comp_iff (L := L) (u := u) (ψ := (· + N))).1 (h₂.comp hψ)⟩


/-- **Solutions of the continuation family converge to chains of levels on both sides of the three
necks at once.** Let `σ` be a two-form on a closed manifold `M` compatible with a smooth almost
complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be tamed by `σ`,
of period one and jointly `C³` on `ℝ × M`, and let `G_q`, `H_q` be period-one `C⁴` Hamiltonians with
`|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, such that at each end `q` all `1`-periodic orbits of
the end Hamiltonians `G'_q = positiveEndHamiltonian G q` and `H'_q = positiveEndHamiltonian H q`
are nondegenerate. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space. Then there are constants `δ q, ℓ q, κ q > 0` for the inner side
and `δ' q, ℓ' q, κ' q > 0` for the outer side of each neck, chosen before, and independent of, the
neck positions, the solutions and `A`, with the following property.

Let `uₖ` be smooth maps on `S` solving the Floer equation of the continuation family at neck
positions `Lₖ` with `Lₖ q → ∞` for every end `q`, for the structures of the family, with converging
end loops, integrable symplectic area density and topological energy at most `A`, and let every
`e(uₖ(φ'_q(s, 0)))` converge to `e(x₁ q 0)` as `s → ∞`, for `1`-periodic orbits `x₁ q` of `H'_q`.
Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every further subsequence `ψ`, at every
end `q`:

* the readings `u ∘ φ'_q` on the bands `2 < s < L q` converge to a chain of levels of the inner
  data, running from the pair-of-pants limit to the limit at the neck position, with the
  constants `δ q`, `ℓ q`, `κ q` and every property listed in
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_inner`, among
  them a mass at least `κ q` and a bubble tree for the structure `J₁ q (±t)` frozen at every
  bubbling point `(s, t)` of every level;
* the readings `z ↦ u(φ'_q(z + (L q, 0)))` at the neck position on the half-cylinder `s > 1`
  converge to a chain of levels of the outer data, running from the limit at the neck position to
  `x₁ q`, with the constants `δ' q`, `ℓ' q`, `κ' q` and every property listed in
  `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_pantsContinuation_outer`, among
  them a mass at least `κ' q` and a bubble tree for the structure `J₂ q (±t)` frozen at every
  bubbling point `(s, t)` of every level.

The energy of every level and all its masses together are at most `A + ∑ q, (B_q + Δ_q)`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_pantsContinuation_neck
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hndG : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
    (hndH : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ δ' ℓ' κ' : Puncture → ℝ,
      (∀ q, 0 < δ q ∧ 0 < ℓ q ∧ 0 < κ q ∧ 0 < δ' q ∧ 0 < ℓ' q ∧ 0 < κ' q) ∧
      ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ q, Tendsto (fun k ↦ L k q) atTop atTop) →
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
      ∀ ⦃x₁ : Puncture → ℝ → M⦄,
      (∀ q, x₁ q ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) →
      (∀ k q, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ q,
        (∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
          (∀ i, Tendsto (τ i) atTop atTop) ∧
          (∀ i, Tendsto (fun n ↦ L (φ (ψ n)) q - τ i n) atTop atTop) ∧
          (∀ i n, 2 < τ i n ∧ τ i n + ℓ q < L (φ (ψ n)) q) ∧
          (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ L (φ (ψ n)) q → (∀ i, D < |s - τ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian G q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            (0 < m → ∀ j, γ j ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1) ∧
            (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Z i).card * κ q ≤ A + ∑ q, (B q + Δ q) ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (τ i n, 0))))
                (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  ((J₁ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                  (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                    (v i) y).toLinearMap) ∧
              IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian G q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Z i, κ q ≤ μ i z) ∧
              (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian G q w.2)
                    (fun w ↦ u (φ (ψ n)) (positiveEndChart q (w + (τ i n, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian G q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                  A + ∑ q, (B q + Δ q) ∧
              (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
                (fun _ w ↦ positiveEndHamiltonian G q w.2) (J₁ q (q.endSign * z.2)) e η
                (fun n w ↦ u (φ (ψ n)) (positiveEndChart q (w + (τ i n, 0)))) (fun _ ↦ 0)
                (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
              (∀ᶠ s in atTop, Tendsto
                (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0)))) atTop
                (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
              (∀ᶠ s in atBot, Tendsto
                (fun n ↦ e (u (φ (ψ (χ n)))
                  (positiveEndChart q ((s, 0) + (L (φ (ψ (χ n))) q, 0)))))
                atTop (𝓝 (e (w (s, 0))))) →
              ∀ ⦃y y' : ℝ → M⦄,
              y ∈ periodicSolutions
                (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
              y' ∈ periodicSolutions
                (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1 →
              Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (y 0))) →
              Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (y' 0))) →
              (0 < m → γ 0 = y ∧ γ (Fin.last m) = y') ∧ (m = 0 → y = y')) ∧
        ∃ m : ℕ, ∃ τ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ τ j n - τ i n) atTop atTop) ∧
          (∀ i, Tendsto (τ i) atTop atTop) ∧ (∀ i n, 1 < τ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (τ i n) (τ i n + ℓ' q) ×ˢ Icc 0 1,
            ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2)
              (fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (L (φ (ψ n)) q, 0)))) z)) ∧
          (∃ D : ℝ, ∀ n s, 1 + D ≤ s → (∀ i, D < |s - τ i n|) →
            ∫⁻ z in Ioo s (s + ℓ' q) ×ˢ Icc 0 1,
              ENNReal.ofReal (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2)
                (fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (L (φ (ψ n)) q, 0)))) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
            (μ : Fin m → ℝ × ℝ → ℝ),
            γ (Fin.last m) = x₁ q ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Z i).card * κ' q ≤ A + ∑ q, (B q + Δ q) ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦
                  u (φ (ψ n)) (positiveEndChart q (z + (τ i n, 0) + (L (φ (ψ n)) q, 0))))
                (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                  ((J₂ q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                  (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (v i) y).toLinearMap) ∧
              IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
              (∀ z ∈ Z i, κ' q ≤ μ i z) ∧
              (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                  σ.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (fun w ↦ u (φ (ψ n))
                      (positiveEndChart q (w + (τ i n, 0) + (L (φ (ψ n)) q, 0)))) y) atTop
                (𝓝 (μ i z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity (fun _ _ ↦ 0)
                  (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
              (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                  A + ∑ q, (B q + Δ q) ∧
              (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree σ (fun _ _ _ ↦ 0)
                (fun _ w ↦ positiveEndHamiltonian H q w.2) (J₂ q (q.endSign * z.2)) e η
                (fun n w ↦ u (φ (ψ n))
                  (positiveEndChart q (w + (τ i n, 0) + (L (φ (ψ n)) q, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
              (∀ᶠ s in atTop, Tendsto
                (fun n ↦ e (u (φ (ψ (χ n)))
                  (positiveEndChart q ((s, 0) + (L (φ (ψ (χ n))) q, 0)))))
                atTop (𝓝 (e (g (s, 0))))) →
              ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions
                (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
              Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y :=
  exists_pos_forall_exists_strictMono_forall_isInnerChain_and_isOuterChain h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p
    hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ he he_inj hde hndG hndH

end TauCeti.SmoothTwoForm.Compatible
