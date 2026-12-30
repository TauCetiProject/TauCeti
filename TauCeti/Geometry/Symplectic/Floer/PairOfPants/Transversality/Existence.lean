/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence.SameEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Residual

/-!
# Existence of regular data for the pair-of-pants product

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}` let `K` be a perturbation which is
`H_q(t) dt` far out on every end `q`, and `J(z, x)` compatible almost complex structures which there
depend only on `t` and `x`. The matrix of the pair-of-pants product
(`TauCeti.SymplecticForm.pairOfPantsMatrix`) counts Floer pairs of pants in a compact set `B`, and
its entries are true counts if the data are *regular*: the linearized operator of every Floer pair
of pants in `B` is onto. This file proves that regular data exist, under the standing assumptions
of the product: smooth data, ends whose Hamiltonian vector fields are globally Lipschitz, and
nondegenerate one-periodic orbits in `B`.

* **Density.** Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for some
  `z₀ ∈ S`. Arbitrarily close to `0` in the `C^∞` topology there are functions `h` supported in `C`
  for which `(J, K + h ds)` is regular
  (`frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants`, in the
  namespace `TauCeti.SymplecticForm`). One `h` serves for solutions with all asymptotic orbits, all
  energies and all indices.
* **Existence.** For any nonempty open set `O ⊆ S` there is regular data `(J, K')` with the same
  ends, where `K' - K` is smooth with compact support in `O × F`
  (`exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants`).
* **Counts.** If the ends are regular as well, then for such a `K'` the Floer pairs of pants whose
  asymptotic orbits have degrees `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F` are finite in number
  (`exists_perturbation_forall_finite_image_domRestrict_floerPairsOfPantsWithEnds`).

The ends stay fixed because a function supported in a compact subset of `S × F` vanishes beyond some
height on every end
(`TauCeti.SymplecticForm.exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm`).

**The proof.** The generic regularity theorem for conformal Floer solutions
(`TauCeti.SymplecticForm.frequently_nhds_zero_forall_surjective_floerConformalW1pOperator`), an
application of the Sard–Smale theorem, treats the solutions at finite `W^{1,p}` distance from
countably many reference maps, for data with uniform bounds in the target.

* A Floer pair of pants in `B` converges along the ends to one-periodic orbits in `B`, of which
  there are finitely many. For each triple of orbits that occurs for some perturbation, one solution
  is the reference map. Any other solution with these orbits, for any of the perturbations, is at
  finite `W^{1,p}` distance from it, since both converge exponentially.
* The index of the linearized operator depends only on the orbits, so it is bounded for each
  reference map. This decides how smooth the Floer section has to be.
* The data are replaced by data that agree with them near `B` and are uniformly `C^n` in the target
  for every `n` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation`). This
  changes neither the solutions in `B` nor their linearized operators.
* The operator on `W^{1,p}`, `p > 2`, is onto if and only if the operator on `W^{1,2}` is.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Section 8.3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Distributions

namespace TauCeti.SymplecticForm

/-- **Perturbing over a compact part of the pair of pants keeps the ends.** Let `K` be `H_q(t) dt`
beyond the height `T₀` on every end `q` of the pair of pants `S = ℂ ∖ {0, 1}`, and let `C` be a
compact subset of `S × X`. Then there is a height `T₁ ≥ T₀` such that for every function `h` which
vanishes off `C`, the perturbation `K + h ds` is `H_q(t) dt` beyond `T₁` on every end `q`. -/
theorem exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm {X : Type*}
    [TopologicalSpace X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → X → ℝ} {T₀ : ℝ}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    {C : Set ((ℝ × ℝ) × X)} (hC : IsCompact C) (hCS : C ⊆ thricePuncturedSphereReal ×ˢ univ) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ h : (ℝ × ℝ) × X → ℝ, (∀ p ∉ C, h p = 0) →
      ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x =
          H q (q.endCoord w).im x • q.endAngularForm w := by
  have hbd (q : Puncture) : BddAbove ((fun z ↦ (positiveEndCoord q z).1) '' (Prod.fst '' C)) := by
    refine ((hC.image continuous_fst).image_of_continuousOn fun z hz ↦ ?_).bddAbove
    obtain ⟨p, hp, rfl⟩ := hz
    refine (continuousAt_fst_positiveEndCoord q fun h ↦ ?_).continuousWithinAt
    have := mem_thricePuncturedSphereReal_iff.1 (hCS hp).1
    cases q <;> simp_all
  choose M hM using hbd
  refine ⟨T₀ ⊔ (Finset.univ.sup' ⟨zero, Finset.mem_univ _⟩ M + 1), le_sup_left,
    fun h hh q w x hw ↦ ?_⟩
  have h0 : h (Complex.equivRealProdCLM w, x) = 0 := hh _ fun hmem ↦ by
    have h₁ := hM q (mem_image_of_mem _ (mem_image_of_mem Prod.fst hmem))
    have h₂ := Finset.le_sup' M (Finset.mem_univ q)
    simp only [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply] at h₁
    linarith [le_sup_right.trans hw]
  rw [hKH q w x (le_sup_left.trans hw), perturbationOfComponents_eq (L := 0) (by simpa using h0)
    (by simp), add_zero]

/-- Smooth functions supported in a compact subset of `S × V` perturb data on the pair of pants to
data that are still smooth, and `H_q(t) dt` beyond a common height on every end. -/
private theorem exists_forall_eq_smul_endAngularForm_and_contDiffOn {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
    {T₀ : ℝ}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    {C : Compacts ((ℝ × ℝ) × V)}
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (K' : ℂ → V → ℂ →L[ℝ] ℝ),
      (∀ w x, K' w x = K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) →
      (∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (thricePuncturedSphereReal ×ˢ univ) := by
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm hKH
    C.isCompact hCS
  refine ⟨T₁, hT, fun h K' hK' ↦ ⟨fun q w x hw ↦ (hK' w x).trans
    (hT₁ h (fun p hp ↦ h.zero_on_compl hp) q w x hw), ?_, ?_⟩⟩
  · exact (hKs.add h.contDiff.contDiffOn).congr fun p _ ↦ by simp [uncurry, hK']
  · exact hKt.congr fun p _ ↦ by simp [uncurry, hK']

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K K₁ K₂ : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ T₁ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F} {L : Puncture → ℝ≥0} {J' : ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : ℝ × ℝ → F → ℝ}
  {h h₂ : (ℝ × ℝ) × F → ℝ}

omit [FiniteDimensional ℂ F] in
/-- Smooth data on the pair of pants, extended by zero over the punctures, are smooth in the target
point over every point of the plane. -/
private theorem contDiff_slice_of_contDiffOn {k : ℝ × ℝ → F → ℝ}
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry k) (thricePuncturedSphereReal ×ˢ univ))
    (hk0 : ∀ z ∉ thricePuncturedSphereReal, k z = 0) (z : ℝ × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (k z) := by
  by_cases hz : z ∈ thricePuncturedSphereReal
  · exact contDiffOn_univ.1 (hk.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y _ ↦ ⟨hz, mem_univ y⟩)
  · rw [hk0 z hz]
    exact contDiff_const

/-- Floer data that agree near `B` with the data `(J, K + h ds)` have the same Floer operator along
maps into `B`, so Floer pairs of pants in `B` solve the Floer equation of either. -/
private theorem floerOperator_eq_zero_of_mem_floerPairsOfPants
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    (hs : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x 1 =
      K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
    (ht : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x Complex.I =
      K (Complex.equivRealProdCLM.symm z) x Complex.I)
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    ω.floerOperator J' (fun z y ↦ Ks' z y + h (z, y)) Kt' u z = 0 := by
  have hy := eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)
  rw [ω.floerOperator_congr_data_of_eventuallyEq u
    (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hy.self_of_nhds z hz).1 (hy.mono fun y h ↦ by simp only [hs, (h z hz).2.1])
    (hy.mono fun y h ↦ by simp only [ht, (h z hz).2.2]), floerOperator_eq_zero_iff]
  exact isComplexLinearMap_of_mem_floerPairsOfPants hu hz

/-- The Floer operator of the truncated data along a Floer pair of pants for `(J, K + h ds)` is
`X_h`, so it lies in every `Lᵖ` in the orthonormal frame. -/
private theorem memLp_inv_sqrt_smul_floerOperator_of_mem_floerPairsOfPants
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    (hs : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x 1 =
      K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
    (ht : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x Complex.I =
      K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKs' : ∀ z, Differentiable ℝ (Ks' z)) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hhS : tsupport h ⊆ thricePuncturedSphereReal ×ˢ univ)
    {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → F} (hw : w ∈ ω.floerPairsOfPants K₁ J H B E a)
    (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J' Ks' Kt' w z) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have h₁ : ContDiff ℝ 1 h := hh.of_le (mod_cast le_top)
  refine (memLp_inv_sqrt_smul_hamiltonianVectorField_comp ω isWeight_cylindricalWeight
    (δK := fun z y ↦ h (z, y)) h₁ hhc hhS (contDiffOn_one_of_mem_floerPairsOfPants hw).continuousOn
    p).neg.ae_eq ?_
  filter_upwards [ae_areaMeasure_mem isOpen_thricePuncturedSphereReal.measurableSet] with z hz
  have hd := ω.floerOperator_add_sub_floerOperator J' Ks' Kt' (fun z y ↦ h (z, y)) w z (hKs' z _)
    ((h₁.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _)
  rw [floerOperator_eq_zero_of_mem_floerPairsOfPants hag hs ht hw hz, zero_sub, neg_inj] at hd
  simp only [Pi.neg_apply, neg_neg, hd]

/-- The generic regularity theorem for conformal Floer solutions, applied to the truncated data on
the pair of pants: reference maps in a bounded set suffice, and the regularity of the conformal
Floer section comes from the uniform `C^n` bounds. -/
private theorem frequently_nhds_zero_forall_surjective_of_truncated
    {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    (hJ' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hKs' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks') (thricePuncturedSphereReal ×ˢ univ))
    (hKt' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt') (thricePuncturedSphereReal ×ˢ univ))
    (h0 : ∀ z ∉ thricePuncturedSphereReal, J' z = 0 ∧ Ks' z = 0 ∧ Kt' z = 0)
    (hJJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, J' z y ∘L J' z y = -ContinuousLinearMap.id ℝ F)
    {M : ℝ} (hM : ∀ z y, ‖J' z y‖ ≤ M)
    (hJu : ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ J')
    (hGu : ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ
      (ω.floerConformalZerothOrder cylindricalWeight J' Ks' Kt'))
    {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → F} (hB : IsCompact B)
    (hwB : ∀ i, MapsTo (w i) thricePuncturedSphereReal B)
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) thricePuncturedSphereReal)
    (hwd : ∀ i, ∃ C, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hwF : ∀ i, MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J' Ks' Kt' (w i) z) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) (n : ι → ℕ) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ (i : ι) (u : ℝ × ℝ → F),
      ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' (w i) u →
      (∃ z ∈ thricePuncturedSphereReal, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × F))) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u).IsFredholm →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u).index ≤ n i →
      Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u) := by
  set S := thricePuncturedSphereReal
  have hSo : IsOpen S := isOpen_thricePuncturedSphereReal
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hKs₀ := contDiff_slice_of_contDiffOn hKs' fun z hz ↦ (h0 z hz).2.1
  have hKt₀ := contDiff_slice_of_contDiffOn hKt' fun z hz ↦ (h0 z hz).2.2
  have hX {k : F → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
      Differentiable ℝ (ω.hamiltonianVectorField k) :=
    (ω.contDiff_hamiltonianVectorField (n := 1) (hk.of_le (hle 2))).differentiable one_ne_zero
  obtain ⟨hJd, ⟨K, hK⟩, hJ'u⟩ := ((hJu 1).isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ (h0 z hz).1
  obtain ⟨hGd, ⟨L, hL⟩, hG'u⟩ := ((hGu 1).isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ by
      ext1 y
      simp [floerConformalZerothOrder_def, floerZerothOrder_def, h0 z hz]
  -- The complement of the pair of pants is finite.
  have hwd' (i : ι) : ∃ C, ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hwd i
    obtain ⟨C', hC'⟩ := (finite_compl_thricePuncturedSphereReal.image
      fun z ↦ ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖).bddAbove
    refine ⟨C ⊔ C', fun z ↦ ?_⟩
    by_cases hz : z ∈ S
    · exact (hC z hz).trans le_sup_left
    · exact (hC' (mem_image_of_mem _ hz)).trans le_sup_right
  choose C' hC' using hwd'
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  have hρ := hasBoundedGeometry_cylindricalWeight
  exact frequently_nhds_zero_forall_surjective_floerConformalW1pOperator hρ
    isConnected_thricePuncturedSphereReal.isPreconnected hp hpt hCS (hJ'.of_le (hle 2)) hJJ
    (hKs'.of_le (hle 3)) (hKt'.of_le (hle 3))
    (fun i z hz ↦ ((hw i).contDiffAt (hSo.mem_nhds hz)).differentiableAt one_ne_zero) hC' hM hJd hK
    hJ'u hGd hL hG'u (fun z ↦ (hKs₀ z).differentiable (by simp)) (fun z ↦ hX (hKs₀ z))
    (fun z ↦ hX (hKt₀ z)) hwF fun i ↦
      contDiff_floerConformalSection_of_isUniformlyContDiffOn (fst_ae_eq_continuousValue hρ hp hpt)
        hSo.measurableSet (ae_areaMeasure_mem hSo.measurableSet) hρ.isWeight.aemeasurable
        (((hw i).continuousOn.aestronglyMeasurable hSo.measurableSet).mono_ac
          areaMeasure_absolutelyContinuous) (fun z hz ↦ hR _ (hwB i hz)) (fun z _ ↦ hC' i z)
        (fun z _ ↦ hM z) (hJu (n i + 1)) (hGu (n i + 1))

section Solutions

variable
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
  (hKH₁ : ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
    K₁ w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hKs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt₁ : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))

include hH hB hJeq hL hnd hJ hJc hKH₁ hKs₁ hKt₁

/-- The derivative of a Floer pair of pants in the orthonormal frame is bounded in the direction
`∂t`. -/
private theorem exists_forall_norm_inv_sqrt_smul_fderiv_apply_le {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) :
    ∃ C, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPairsOfPants hKH₁ hH hB
      (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ (hJc z hz x).tames) (hJeq r)) hJeq hL hnd hKs₁ hKt₁ hJ hu
  refine ⟨C, fun z hz ↦ (ContinuousLinearMap.le_opNorm
    ((√(cylindricalWeight z))⁻¹ • fderiv ℝ u z) (0, 1)).trans ?_⟩
  simpa using hC z hz

/-- A Floer pair of pants `u` for `(J, K + h ds)` is a conformal Floer solution of the truncated
data at finite `W^{1,p}` distance from a Floer pair of pants `w` for a second perturbation with the
same ends and the same asymptotic orbits. -/
private theorem isConformalFloerSolution_of_mem_floerPairsOfPants
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    (hs : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x 1 =
      K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
    (ht : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x Complex.I =
      K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hKH₂ : ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
      K₂ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs₂ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' : ℝ} {a a' : Puncture → ℝ} {u w : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) (hw : w ∈ ω.floerPairsOfPants K₂ J H B E' a')
    {y : Puncture → ℝ → F}
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight p J'
      (fun z y ↦ Ks' z y + h (z, y)) Kt' w u := by
  have hle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hu₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₁.of_le (by simp)) (hKt₁.of_le (by simp)) hJ
    hu).of_le hle
  have hw₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₂.of_le (by simp)) (hKt₂.of_le (by simp)) hJ
    hw).of_le hle
  have hj := memLp_orthonormalJet_sub_of_mem_floerPairsOfPants hKH₁ hKH₂ hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) hJeq hL hnd hKs₁ hKt₁ hKs₂ hKt₂ hJ hpt hu hw huy hwy
  exact
    { contDiffAt := fun z hz ↦ hu₂.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      exists_ae_eq_orthonormalJet := ⟨⟨_, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
        (hu₂.sub hw₂) hj⟩, hj.coeFn_toLp⟩
      exists_bound := exists_forall_norm_inv_sqrt_smul_fderiv_apply_le hH hB hJeq hL hnd hJ hJc hKH₁
        hKs₁ hKt₁ hu
      floerOperator_eq_zero := fun z hz ↦
        floerOperator_eq_zero_of_mem_floerPairsOfPants hag hs ht hu hz }

/-- Along the ends, a Floer pair of pants converges to one-periodic orbits in `B`. -/
private theorem exists_periodicOrbitsIn_tendstoUniformly_of_mem_floerPairsOfPants {E : ℝ}
    {a : Puncture → ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) :
    ∃ y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B, ∀ r,
      TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop := by
  choose y hyp hyd hyB hyu _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH₁ r) (hH r) hB
      (forall_apply_of_forall_positiveEndChart_eq ω.Tames
        (fun z hz x _ ↦ (hJc z hz x).tames) (hJeq r)) (hJeq r) (hL r) (hnd r) hKs₁ hKt₁ hJ hu).1
  exact ⟨fun r ↦ ⟨y r, mem_periodicOrbitsIn.2 ⟨hyp r, hyd r, hyB r⟩⟩, hyu⟩

/-- Surjectivity of the operator of the truncated data on `W^{1,p}` gives surjectivity of the
operator of `(J, K + h ds)` on `W^{1,2}`. -/
private theorem surjective_floerConformalSobolevOperator_of_truncated
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K (Complex.equivRealProdCLM.symm z) y Complex.I)
    (hs : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x 1 =
      K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
    (ht : ∀ z x, K₁ (Complex.equivRealProdCLM.symm z) x Complex.I =
      K (Complex.equivRealProdCLM.symm z) x Complex.I)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) {E : ℝ} {a : Puncture → ℝ}
    {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    {n : ℕ}
    (hn : (∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) -
        Module.finrank ℂ F : ℝ) ≤ n)
    (hsurj : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u).IsFredholm →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u).index ≤ n →
      Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J'
        (fun z y ↦ Ks' z y + h (z, y)) Kt' u)) :
    Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  have hcongr := ω.floerConformalW1pOperator_congr_data_of_eventuallyEq
    isOpen_thricePuncturedSphereReal.measurableSet cylindricalWeight p (u := u) (J' := J')
    (Ks' := fun z y ↦ Ks' z y + h (z, y)) (Kt' := Kt')
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I) fun z hz ↦
      (eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)).mono
        fun y h ↦ by simp only [hs, ht, h z hz, and_self]
  rw [hcongr] at hsurj
  obtain ⟨hf, hi⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants hω
    hKH₁ hH hHs hB hJeq hL hnd hKs₁ hKt₁ hJ hJc hu hy huy hp hpt
  have hf₂ := (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
    hKH₁ hH hHs hB hJeq hL hnd hKs₁ hKt₁ hJ hJc hu hy huy).1
  have hM := isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH₁ hH hB
    (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
      (fun z hz x _ ↦ (hJc z hz x).tames) (hJeq r)) hJeq hL hnd hKs₁ hKt₁ hJ hu
  have hsu := hsurj hf (by rw [← hi] at hn; exact_mod_cast hn)
  rw [floerConformalW1pOperator_def] at hsu
  rw [floerConformalSobolevOperator_def] at hf₂ ⊢
  exact (hM.surjective_iff_of_H1 hasBoundedGeometry_cylindricalWeight isHeight_cylindricalHeight hp
    hpt hf₂).1 hsu

end Solutions

section Existence

variable
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (thricePuncturedSphereReal ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))

include hω hKH hH hB hKs hKt hJ hJc

/-- **Regular data for pairs of pants exist arbitrarily close to given data.** Let `K` be a
perturbation on the pair of pants `S = ℂ ∖ {0, 1}` which is `H_q(t) dt` beyond the height `T₀` on
every end `q`, for one-periodic Hamiltonians `H_q` on a complex inner product space `F` with
`ω = Im ⟪·, ·⟫`, and let `J(z, x)` be almost complex structures compatible with `ω` which beyond
`T₀`, read in the positive end charts, are `J_r(t, x)`; both are smooth on `S × F`. Suppose that the
suspended Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, and that their
one-periodic orbits in the compact set `B` are nondegenerate.

Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀ ∈ S`. Then every
neighbourhood of `0` in the space of smooth functions supported in `C`, for the `C^∞` topology,
contains an `h` such that the data `(J, K + h ds)` are regular: for every Floer pair of pants `u` in
`B` for these data, of any energy, with any actions at the ends and of any index, the linearized
operator `D_u` on `W^{1,2}` is onto. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ thricePuncturedSphereReal)
    (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F))) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) J H B E a,
        Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x))
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_eq_smul_endAngularForm_and_contDiffOn hKH hKs hKt hCS
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hJr, ⟨M, hM⟩, hu⟩ :=
    ω.exists_pairOfPantsData_eventually_nhdsSet_eq_and_isUniformlyContDiffOn hKH hH
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
      (fun r ζ hζ ↦ by simp only [hJeq r ζ hζ]) hKs hKt hJ hB
  let Kh (h : 𝓓_{C}((ℝ × ℝ) × F, ℝ)) : ℂ → F → ℂ →L[ℝ] ℝ :=
    fun w x ↦ K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x
  have hs (h) (z x) : Kh h (Complex.equivRealProdCLM.symm z) x 1 =
      K (Complex.equivRealProdCLM.symm z) x 1 + h (z, x) := by simp [Kh]
  have ht (h) (z x) : Kh h (Complex.equivRealProdCLM.symm z) x Complex.I =
      K (Complex.equivRealProdCLM.symm z) x Complex.I := by simp [Kh]
  choose hKHh hKsh hKth using fun h ↦ hT₁ h (Kh h) fun _ _ ↦ rfl
  have hJeq₁ (r) (ζ : ℝ × ℝ) (hζ : T₁ ≤ ζ.1) := hJeq r ζ (hT.trans hζ)
  have hHs (r) := (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt).of_le
    (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  -- One reference map for each triple of orbits that is realised by some perturbation.
  let ι := {y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B // ∃ h E a, ∃ v ∈
    ω.floerPairsOfPants (Kh h) J H B E a, ∀ r, TendstoUniformly
      (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r).val atTop}
  have := fun r ↦ (ω.finite_periodicOrbitsIn (hL r) hB (hnd r)).to_subtype
  choose g E₀ a₀ w hw hwy using fun i : ι ↦ i.property
  have hy (y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B) (r t) :=
    (mem_periodicOrbitsIn.1 (y r).property).2.1 t
  refine (frequently_nhds_zero_forall_surjective_of_truncated hCS hJ' hKs' hKt' h0 (fun z hz y ↦ ?_)
    hM (fun n ↦ (hu n).1) (fun n ↦ (hu n).2) hB
    (fun i ↦ mapsTo_of_mem_floerPairsOfPants (hw i))
    (fun i ↦ contDiffOn_one_of_mem_floerPairsOfPants (hw i))
    (fun i ↦ exists_forall_norm_inv_sqrt_smul_fderiv_apply_le hH hB hJeq₁ hL hnd hJ hJc
      (hKHh (g i)) (hKsh _) (hKth _) (hw i)) (p := 4) (by norm_num) ENNReal.ofNat_ne_top
    (fun i ↦ memLp_inv_sqrt_smul_floerOperator_of_mem_floerPairsOfPants hag (hs (g i)) (ht _)
      (fun z ↦ (contDiff_slice_of_contDiffOn hKs' (fun z hz ↦ (h0 z hz).2.1) z).differentiable
        (by simp)) (g i).contDiff (g i).hasCompactSupport ((g i).tsupport_subset.trans hCS) (hw i)
      4) fun i ↦ ⌈∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hy i.val r t).continuousAt) -
        (Module.finrank ℂ F : ℝ)⌉₊).mono fun h hh E a u hu ↦ ?_
  · obtain ⟨y', hy'⟩ := hJr z hz (mem_range_self y)
    rw [← hy']
    exact (J z y').toContinuousLinearMap_mul_self
  · obtain ⟨y, hyu⟩ := exists_periodicOrbitsIn_tendstoUniformly_of_mem_floerPairsOfPants hH hB hJeq₁
      hL hnd hJ hJc (hKHh h) (hKsh h) (hKth h) hu
    let i : ι := ⟨y, h, E, a, u, hu, hyu⟩
    have := surjective_floerConformalSobolevOperator_of_truncated hH hB hJeq₁ hL hnd hJ hJc
      (hKHh h) (hKsh h) (hKth h) hω hHs hag (hs h) (ht h) (p := 4) (by norm_num)
      ENNReal.ofNat_ne_top hu (hy y) hyu (Nat.le_ceil _) (hh i u
        (isConformalFloerSolution_of_mem_floerPairsOfPants hH hB hJeq₁ hL hnd hJ hJc (hKHh h)
          (hKsh h) (hKth h) hag (hs h) (ht h) (hKHh _) (hKsh _) (hKth _) ENNReal.ofNat_ne_top hu
          (hw i) hyu (hwy i))
        ⟨z₀, hz₀, hC _ (mapsTo_of_mem_floerPairsOfPants hu hz₀)⟩)
    rwa [funext₂ (hs h), funext₂ (ht h)] at this

/-- **Regular pair-of-pants data exist.** Let the data `K`, `H_q`, `J`, `J_q` and `B` be as for the
pair-of-pants product: `K` is `H_q(t) dt` and `J(z, x)` is `J_q(t, x)` beyond the height `T₀` on
every end `q`, both are smooth on `S × F` for `S = ℂ ∖ {0, 1}`, `J` is compatible with
`ω = Im ⟪·, ·⟫`, the suspended Hamiltonian vector fields of the `H_q` are globally Lipschitz, and
the one-periodic orbits of the `H_q` in the compact set `B` are nondegenerate. Then for every
nonempty open set `O ⊆ S` there is a perturbation `K' = K + h ds`, for a smooth function `h` with
compact support in `O × F`, which satisfies the same assumptions, with the same `H_q` and a larger
height `T₁`, and for which the linearized operator on `W^{1,2}` of every Floer pair of pants in `B`
for `(J, K')` is onto. -/
theorem exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ (K' : ℂ → F → ℂ →L[ℝ] ℝ) (h : (ℝ × ℝ) × F → ℝ) (T₁ : ℝ),
      (∀ w x, K' w x = K w x + perturbationOfComponents (fun z x ↦ h (z, x)) 0 w x) ∧
      ContDiff ℝ (⊤ : ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ O ×ˢ univ ∧ T₀ ≤ T₁ ∧
      (∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (thricePuncturedSphereReal ×ˢ univ) ∧
      ∀ E a, ∀ u ∈ ω.floerPairsOfPants K' J H B E a,
        Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I) u) := by
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  obtain ⟨R, hR⟩ := hB.isBounded.subset_ball 0
  let C : Compacts ((ℝ × ℝ) × F) :=
    ⟨Metric.closedBall z₀ ε ×ˢ Metric.closedBall 0 R,
      (isCompact_closedBall z₀ ε).prod (isCompact_closedBall 0 R)⟩
  have hCO : (C : Set ((ℝ × ℝ) × F)) ⊆ O ×ˢ univ := prod_mono hεO (subset_univ _)
  have hCS := hCO.trans (prod_mono_left hOS)
  have hCi (y : F) (hy : y ∈ B) : (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)) := by
    rw [Compacts.coe_mk, interior_prod_eq]
    exact ⟨Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hε),
      Metric.ball_subset_interior_closedBall (hR hy)⟩
  have hHs (r) := (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt).of_le
    (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  obtain ⟨h, hh⟩ :=
    (frequently_nhds_zero_forall_surjective_floerConformalSobolevOperator_pairOfPants hω hKH hH hB
      hKs hKt hJ hJc (Je := fun r t ↦ Je r (r.endSign * t)) hJeq
      (fun r ↦ lipschitzWith_timeDependentHamiltonianSuspension_positiveEndHamiltonian (hL r))
      (fun r _ ↦
        isNondegenerateFixedPt_timeDependentHamiltonianFlow_positiveEndHamiltonian_of_forall_mem
          (hHs r) (hH r) (hL r) _ (hnd r)) hCS (hOS hz₀) hCi).exists
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_eq_smul_endAngularForm_and_contDiffOn hKH hKs hKt hCS
  obtain ⟨hKH', hKs', hKt'⟩ := hT₁ h _ fun _ _ ↦ rfl
  exact ⟨_, h, T₁, fun _ _ ↦ rfl, h.contDiff, h.hasCompactSupport, h.tsupport_subset.trans hCO, hT,
    hKH', hKs', hKt', fun E a u hu ↦ by simpa using hh E a u hu⟩

/-- **The entries of the pair-of-pants product are counts for a generic perturbation.** Let the data
be as in `exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants`, and
suppose that the ends are regular: the linearized operator of every nonstationary connecting
trajectory in `B` for `(H_q, J_q)` is surjective, for every end `q`. Then for every nonempty open
set `O ⊆ S` there is a perturbation `K'`, equal to `K` over the complement of a compact subset of
`O`, for which there are only finitely many Floer pairs of pants in `B` with inputs `x_0` and `x_1`
and output `x_∞` whenever `deg x_0 + deg x_1 = deg x_∞ + dim_ℂ F`. -/
theorem exists_perturbation_forall_finite_image_domRestrict_floerPairsOfPantsWithEnds
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r (r.endSign * ζ.2))
    (hL : ∀ q, LipschitzWith (L q) (ω.timeDependentHamiltonianSuspension (H q)))
    (hnd : ∀ q, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H q t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow (H q) (hL q) 0 1) (y 0))
    (hregC : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H r w.2) v))
    {hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOS : O ⊆ thricePuncturedSphereReal) :
    ∃ K' : ℂ → F → ℂ →L[ℝ] ℝ,
      (∃ C ⊆ O, IsCompact C ∧ ∀ z ∉ C, K' (Complex.equivRealProdCLM.symm z) =
        K (Complex.equivRealProdCLM.symm z)) ∧
      ∀ x : ∀ r, ω.periodicOrbitsIn (H r) B,
        floerDegree (hHs zero) (x zero) + floerDegree (hHs one) (x one) =
          floerDegree (hHs inf) (x inf) + Module.finrank ℂ F →
        (thricePuncturedSphereReal.domRestrict ''
          ω.floerPairsOfPantsWithEnds K' J positiveEndChart x).Finite := by
  obtain ⟨K', h, T₁, hK', -, hhc, hhO, hT, hKH', hKs', hKt', hreg⟩ :=
    exists_perturbation_forall_surjective_floerConformalSobolevOperator_pairOfPants hω hKH hH hB hKs
      hKt hJ hJc hJeq hL hnd hO hOne hOS
  refine ⟨K', ⟨Prod.fst '' tsupport h, ?_, hhc.isCompact.image continuous_fst, fun z hz ↦ ?_⟩,
    fun x hx ↦ finite_image_domRestrict_floerPairsOfPantsWithEnds (hHs := hHs) hω hKH' hH hB
      (fun r ζ hζ ↦ hJeq r ζ (hT.trans hζ)) hL hnd hKs' hKt' hJ hJc hreg hregC hx⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hhO hp).1
  · ext1 x
    have h0 : h (z, x) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hz ⟨_, h', rfl⟩
    rw [hK', perturbationOfComponents_eq (L := 0) (by simpa using h0) (by simp), add_zero]

end Existence

end TauCeti.SymplecticForm
