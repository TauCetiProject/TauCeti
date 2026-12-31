/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.ExtendedOperator
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence.SameEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation
import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Family

/-!
# Regular families of data on the pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `(K_p, J_p)` be a smooth family of data on the pair of pants
`S = ℂ ∖ {0, 1}`, for `p` in an open subset `O` of a finite-dimensional space `P`: perturbations
`K_p` and almost complex structures `J_p(z, x)` compatible with `ω`, with the same ends for all `p`.
The family is regular for a compact set `B ⊆ F` if at every pair of a parameter `p ∈ O` and a Floer
pair of pants `u` in `B` for the data at `p` the extended operator
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}_0(S) × P → L²(S)` is onto. This file proves that a family
becomes regular after an arbitrarily small perturbation, which may be required to vanish at
parameters where the data are already regular.

* **Density.** Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for some
  `z₀ ∈ S`, and let `χ` be a smooth function on `O` such that the data at every zero of `χ` are
  regular. Arbitrarily close to `0` in the `C^∞` topology there are functions `h` supported in `C`
  for which the family `(K_p + χ(p) h ds, J_p)` is regular
  (`frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator`, in the namespace
  `TauCeti.SymplecticForm`). One `h` serves for all parameters, all asymptotic orbits, all energies
  and all indices.
* **Ends.** The perturbed families are smooth, and have the same ends beyond a height that depends
  only on `C`
  (in the namespace `TauCeti.Floer`,
  `exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn`).

**The proof.** The generic regularity theorem for families of conformal Floer solutions
(`frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero`), an
application of the Sard–Smale theorem, treats the solutions at finite `W^{1,q}` distance from
countably many reference maps, for data with uniform bounds in the target which vary with the
parameter over a compact subset of `S` only.

* A Floer pair of pants in `B` converges along the ends to one-periodic orbits in `B`, of which
  there are finitely many. For each triple of orbits that occurs for some perturbation and some
  parameter, one solution is the reference map. Any other solution with these orbits, for any
  perturbation and any parameter, is at finite `W^{1,q}` distance from it, since both converge
  exponentially.
* The index of the linearized operator depends only on the orbits, so it is bounded for each
  reference map. This decides how smooth the Floer section has to be.
* The data are replaced by data that agree with them near `B`, and for which the almost complex
  structures and the zeroth-order term of the Floer operator in the orthonormal frame are uniformly
  `C^n` in the target for every `n`
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Transversality.Truncation`). This changes neither
  the solutions in `B` nor their extended operators.
* The extended operator on `W^{1,q}`, `q > 2`, is onto if and only if the operator on `W^{1,2}` is
  (`surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants`).

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on generic regularity by Hamiltonian perturbations.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1, Section 3.2 and Section 8.3.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of pairs of pants.
-/

public section

noncomputable section

open Filter Set Function Topology MeasureTheory TopologicalSpace
open TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold Distributions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace TauCeti.Floer

/-- **Compactly supported perturbations of a family of data keep its ends.** For `p ∈ O` let `K_p`
be a perturbation on the pair of pants which is `H_q(t) dt` beyond the height `T₀` on every end `q`,
smooth in all variables on `O × S × V`, let `C ⊆ S × V` be compact and let `χ` be a smooth function
on `O`. Then there is a height `T₁ ≥ T₀` such that for every smooth function `h` supported in `C`
the perturbations `K_p + χ(p) h ds` are again smooth on `O × S × V`, and `H_q(t) dt` beyond `T₁`. -/
theorem exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set P} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O) {C : Compacts ((ℝ × ℝ) × V)}
    (hCS : (C : Set ((ℝ × ℝ) × V)) ⊆ thricePuncturedSphereReal ×ˢ univ) :
    ∃ T₁, T₀ ≤ T₁ ∧ ∀ (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (K' : P → ℂ → V → ℂ →L[ℝ] ℝ),
      (∀ p w x, K' p w x =
        K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) →
      (∀ p ∈ O, ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
        K' p w x = H q (q.endCoord w).im x • q.endAngularForm w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x 1))
        ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (uncurry (uncurry fun p z x ↦ K' p (Complex.equivRealProdCLM.symm z) x Complex.I))
        ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) := by
  -- The height only depends on `C`: it is the one for the perturbation `0`.
  obtain ⟨T₁, hT, hT₁⟩ := exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm
    (X := V) (K := 0) (H := 0) (T₀ := T₀) (by simp) C.isCompact hCS
  refine ⟨T₁, hT, fun h K' hK' ↦ ⟨fun p hp q w x hw ↦ ?_, ?_, ?_⟩⟩
  · have h0 := hT₁ (fun y ↦ χ p * h y) (fun y hy ↦ by simp [h.zero_on_compl hy]) q w x hw
    simp only [Pi.zero_apply, zero_add, zero_smul] at h0
    rw [hK', h0, add_zero, hKH p hp q w x (hT.trans hw)]
  · refine (hKs.add ((hχ.comp contDiff_fst.fst.contDiffOn
      (fun r (hr : r ∈ (O ×ˢ thricePuncturedSphereReal) ×ˢ (univ : Set V)) ↦ hr.1.1)).mul
      (h.contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn)).congr fun r _ ↦ ?_
    simp [uncurry, hK']
  · exact hKt.congr fun r _ ↦ by simp [uncurry, hK']

end TauCeti.Floer

namespace TauCeti.SymplecticForm

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : Puncture → ℝ → F → ℝ} {T₀ T₁ : ℝ}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {L : Puncture → ℝ≥0}

/-- The generic regularity theorem for families of conformal Floer solutions, applied to truncated
data on the pair of pants: reference maps in a bounded set suffice, and the regularity of the
conformal Floer section of the data at one parameter comes from uniform `C^n` bounds. -/
private theorem frequently_nhds_zero_forall_surjective_of_truncated [FiniteDimensional ℝ P]
    {O : Set P} (hO : IsOpen O) {p₀ : P} (hp₀ : p₀ ∈ O) {χ : P → ℝ}
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O)
    {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    {J' : P → ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : P → ℝ × ℝ → F → ℝ}
    (hJ' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKs' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (h0 : ∀ z ∉ thricePuncturedSphereReal, J' p₀ z = 0 ∧ Ks' p₀ z = 0 ∧ Kt' p₀ z = 0)
    {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hZS : Z ⊆ thricePuncturedSphereReal)
    (heq : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, z ∉ Z →
      J' p z = J' p₀ z ∧ Ks' p z = Ks' p₀ z ∧ Kt' p z = Kt' p₀ z)
    (hJJ : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      J' p z y ∘L J' p z y = -ContinuousLinearMap.id ℝ F)
    {M : ℝ} (hM : ∀ z y, ‖J' p₀ z y‖ ≤ M)
    (hJu : ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ (J' p₀))
    (hGu : ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ
      (ω.floerConformalZerothOrder cylindricalWeight (J' p₀) (Ks' p₀) (Kt' p₀)))
    {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → F} (hB : IsCompact B)
    (hwB : ∀ i, MapsTo (w i) thricePuncturedSphereReal B)
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) thricePuncturedSphereReal)
    (hwd : ∀ i, ∃ C, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ C)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hrt : r ≠ ∞)
    (hwF : ∀ i, MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
      ω.floerOperator (J' p₀) (Ks' p₀) (Kt' p₀) (w i) z) r
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) (n : ι → ℕ) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ i, ∀ p ∈ O, χ p ≠ 0 → ∀ u : ℝ × ℝ → F,
      ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight r (J' p)
        (fun z y ↦ Ks' p z y + χ p * h (z, y)) (Kt' p) (w i) u →
      (∃ z ∈ thricePuncturedSphereReal, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × F))) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight r (J' p)
        (fun z y ↦ Ks' p z y + χ p * h (z, y)) (Kt' p) u).IsFredholm →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight r (J' p)
        (fun z y ↦ Ks' p z y + χ p * h (z, y)) (Kt' p) u).index + Module.finrank ℝ P ≤ n i →
      Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight r J'
        (fun p z y ↦ Ks' p z y + χ p * h (z, y)) Kt' u p) := by
  set S := thricePuncturedSphereReal
  have hSo : IsOpen S := isOpen_thricePuncturedSphereReal
  have hle (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨hJd, ⟨K, hK⟩, -⟩ := ((hJu 1).isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ (h0 z hz).1
  obtain ⟨hGd, ⟨L, hL⟩, -⟩ := ((hGu 1).isUniformlyC1On one_ne_zero)
    |>.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z hz ↦ by
      ext1 y
      simp [floerConformalZerothOrder_def, floerZerothOrder_def, h0 z hz]
  have hfam (m : ℕ) :
      IsCompactlyVaryingFloerFamily ω S cylindricalWeight Z O p₀ m J' Ks' Kt' :=
    { isOpen := hO
      base_mem := hp₀
      isCompact := hZ
      subset := hZS
      contDiffOn_structure := hJ'.of_le (mod_cast hle (m + 1))
      contDiffOn_ds := hKs'.of_le (mod_cast hle (m + 2))
      contDiffOn_dt := hKt'.of_le (mod_cast hle (m + 2))
      eq_base := heq
      exists_norm_le := ⟨M, hM⟩
      exists_lipschitzWith_structure := ⟨K, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hJd z y).differentiableAt) (hK z)⟩
      exists_lipschitzWith_zerothOrder := ⟨L, fun z ↦
        lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hGd z y).differentiableAt) (hL z)⟩ }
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
  exact frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero
    (m := fun i ↦ n i + 1) (fun i ↦ hfam _) (fun i ↦ Nat.le_add_left 1 _) (fun i ↦ Nat.le_succ _) hρ
    isConnected_thricePuncturedSphereReal.isPreconnected hr hrt hCS
    (fun i ↦ hχ.of_le (mod_cast hle (n i + 1 + 2))) hJJ
    (fun i z hz ↦ ((hw i).contDiffAt (hSo.mem_nhds hz)).differentiableAt one_ne_zero) hC' hwF
    fun i ↦
      contDiff_floerConformalSection_of_isUniformlyContDiffOn (fst_ae_eq_continuousValue hρ hr hrt)
        (ae_areaMeasure_mem hSo.measurableSet) hρ.isWeight.aemeasurable
        (((hw i).continuousOn.aestronglyMeasurable hSo.measurableSet).mono_ac
          areaMeasure_absolutelyContinuous) (fun z hz ↦ hR _ (hwB i hz)) (fun z _ ↦ hC' i z)
        (fun z _ ↦ hM z) (hJu (n i + 1)) (hGu (n i + 1))

/-- Let `w` solve the Floer equation of the perturbed data at some parameter `p`. If the data vary
over a compact set only, then the Floer operator of the unperturbed data at another parameter `p₀`
vanishes along `w` off a compact set, so it lies in every `Lᵖ` in the orthonormal frame. -/
private theorem memLp_inv_sqrt_smul_floerOperator_of_forall_floerOperator_eq_zero {O : Set P}
    {p₀ p : P} (hp₀ : p₀ ∈ O) (hp : p ∈ O) {C : Compacts ((ℝ × ℝ) × F)}
    (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
    {J' : P → ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : P → ℝ × ℝ → F → ℝ}
    (hJ' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKs' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt' : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt'))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z) (hZS : Z ⊆ thricePuncturedSphereReal)
    (heq : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, z ∉ Z →
      J' p z = J' p₀ z ∧ Ks' p z = Ks' p₀ z ∧ Kt' p z = Kt' p₀ z)
    {c : ℝ} {h : 𝓓_{C}((ℝ × ℝ) × F, ℝ)} {w : ℝ × ℝ → F}
    (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal)
    (hw0 : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (J' p) (fun z y ↦ Ks' p z y + c * h (z, y)) (Kt' p) w z = 0) (r : ℝ≥0∞) :
    MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator (J' p₀) (Ks' p₀) (Kt' p₀) w z) r
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) := by
  have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp₀
  refine ω.memLp_inv_sqrt_smul_floerOperator_of_eq_zero_of_notMem isWeight_cylindricalWeight
    (hZ.union (C.isCompact.image continuous_fst))
    (union_subset hZS (image_subset_iff.2 fun _ hz ↦ (hCS hz).1))
    (hJ'.comp_prodMap_prodMk_right hs).continuousOn
    ((hKs'.comp_prodMap_prodMk_right hs).of_le (mod_cast le_top))
    ((hKt'.comp_prodMap_prodMk_right hs).of_le (mod_cast le_top)) hw (fun z hz hzZ ↦ ?_) r
  obtain ⟨h₁, h₂, h₃⟩ := heq p hp z hz fun h ↦ hzZ (.inl h)
  rw [← hw0 z hz]
  refine ω.floerOperator_congr_data w h₁.symm (funext fun y ↦ ?_) h₃.symm
  rw [h.zero_on_compl fun hy ↦ hzZ (.inr ⟨_, hy, rfl⟩), ← h₂]
  simp

/-! ### Floer pairs of pants for one datum -/

section Solutions

variable {K₁ K₂ : ℂ → F → ℂ →L[ℝ] ℝ} {J J₂ : ℝ × ℝ → F → AlmostComplexStructure F}
  {J' : ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : ℝ × ℝ → F → ℝ}

/-- Floer data that agree near `B` with the data `(J, K₁)` have the same Floer operator along maps
into `B`, so Floer pairs of pants in `B` solve the Floer equation of either. -/
private theorem floerOperator_eq_zero_of_mem_floerPairsOfPants
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K₁ (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K₁ (Complex.equivRealProdCLM.symm z) y Complex.I)
    {E : ℝ} {a : Puncture → ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) : ω.floerOperator J' Ks' Kt' u z = 0 := by
  have hy := (eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)).mono
    fun y h ↦ h z hz
  rw [ω.floerOperator_congr_data_of_eventuallyEq u
    (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (Ks' := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦ K₁ (Complex.equivRealProdCLM.symm z) x Complex.I)
    hy.self_of_nhds.1 (hy.mono fun y h ↦ h.2.1) (hy.mono fun y h ↦ h.2.2),
    floerOperator_eq_zero_iff]
  exact isComplexLinearMap_of_mem_floerPairsOfPants hu hz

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

/-- Let `(J', Ks', Kt')` be data that agree with `(J, K₁)` near `B`. A Floer pair of pants `u` in
`B` for `(J, K₁)` is a conformal Floer solution of these data at finite `W^{1,p}` distance from a
Floer pair of pants `w` for a second datum `(J₂, K₂)` with the same ends and the same asymptotic
orbits. -/
private theorem isConformalFloerSolution_of_mem_floerPairsOfPants
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ z ∈ thricePuncturedSphereReal,
      J' z y = (J z y).toLinearMap.toContinuousLinearMap ∧
        Ks' z y = K₁ (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' z y = K₁ (Complex.equivRealProdCLM.symm z) y Complex.I)
    (hJeq₂ : ∀ r, ∀ ζ : ℝ × ℝ, T₁ ≤ ζ.1 → J₂ (positiveEndChart r ζ) = Je r ζ.2)
    (hJ₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc₂ : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J₂ z x))
    (hKH₂ : ∀ q w x, T₁ ≤ q.endSign * (q.endCoord w).re →
      K₂ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs₂ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞) {E E' : ℝ} {a a' : Puncture → ℝ} {u w : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPants K₁ J H B E a) (hw : w ∈ ω.floerPairsOfPants K₂ J₂ H B E' a')
    {y : Puncture → ℝ → F}
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight p J' Ks' Kt' w u := by
  have hle : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hu₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₁.of_le (by simp)) (hKt₁.of_le (by simp)) hJ
    hu).of_le hle
  have hw₂ := (contDiffOn_of_mem_floerPairsOfPants (hKs₂.of_le (by simp)) (hKt₂.of_le (by simp)) hJ₂
    hw).of_le hle
  have hj := memLp_orthonormalJet_sub_of_mem_floerPairsOfPants hKH₁ hKH₂ hH hB
    (fun z hz x _ ↦ (hJc z hz x).tames) (fun z hz x _ ↦ (hJc₂ z hz x).tames) hJeq hJeq₂ hL hnd hKs₁
    hKt₁ hKs₂ hKt₂ hJ hJ₂ hpt hu hw huy hwy
  exact
    { contDiffAt := fun z hz ↦ hu₂.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
      exists_ae_eq_orthonormalJet := ⟨⟨_, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
        (hu₂.sub hw₂) hj⟩, hj.coeFn_toLp⟩
      exists_bound := exists_forall_norm_inv_sqrt_smul_fderiv_apply_le hH hB hJeq hL hnd hJ hJc hKH₁
        hKs₁ hKt₁ hu
      floerOperator_eq_zero := fun z hz ↦ floerOperator_eq_zero_of_mem_floerPairsOfPants hag hu hz }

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

end Solutions

/-! ### Families of data -/

/-- **Countably many reference maps.** Let `U` be a set of maps on the pair of pants, each of
which converges along the ends to one-periodic orbits in `B`. Then countably many maps in `U`
realise all triples of asymptotic orbits of maps in `U`, and for each of these there is a natural
number that bounds the expected dimension `∑ r, CZ(y_r) - dim_ℂ F + d` of its triple. -/
private theorem exists_countable_subset_forall_tendstoUniformly (hB : IsCompact B)
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (d : ℕ) {U : Set (ℝ × ℝ → F)}
    (hU : ∀ u ∈ U, ∃ y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B, ∀ r,
      TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r).val atTop) :
    ∃ R ⊆ U, R.Countable ∧ ∃ n : (ℝ × ℝ → F) → ℕ, ∀ u ∈ U, ∃ w ∈ R, ∃ (y : Puncture → ℝ → F)
      (hy : ∀ r t, HasDerivAt (y r)
        (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t),
      (∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop) ∧
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) ∧
      (∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) -
        Module.finrank ℂ F + d : ℝ) ≤ n w := by
  have := fun r ↦ (ω.finite_periodicOrbitsIn (hL r) hB (hnd r)).to_subtype
  have hy (y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B) (r t) :=
    (mem_periodicOrbitsIn.1 (y r).property).2.1 t
  choose y hyu using fun u : U ↦ hU u u.property
  -- One map for each triple of orbits that is realised.
  refine ⟨range fun i : range y ↦ (i.property.choose : ℝ × ℝ → F),
    range_subset_iff.2 fun i ↦ i.property.choose.property, countable_range _, ?_⟩
  obtain ⟨N, hN⟩ := (finite_range fun y : ∀ r, ω.periodicOrbitsIn (positiveEndHamiltonian H r) B ↦
    ⌈∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hy y r t).continuousAt) -
        (Module.finrank ℂ F : ℝ) + d⌉₊).bddAbove
  refine ⟨fun _ ↦ N, fun u hu ↦ ?_⟩
  let i : range y := ⟨y ⟨u, hu⟩, mem_range_self _⟩
  have hi : y i.property.choose = y ⟨u, hu⟩ := i.property.choose_spec
  refine ⟨_, mem_range_self i, fun r ↦ (y ⟨u, hu⟩ r).val, hy _, hyu ⟨u, hu⟩, fun r ↦ ?_,
    (Nat.le_ceil _).trans (mod_cast hN (mem_range_self _))⟩
  rw [← hi]
  exact hyu i.property.choose r

section Families

variable {O : Set P} {K : P → ℂ → F → ℂ →L[ℝ] ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
include hω hO hKH hH hB hJeq hL hnd hKs hKt hJ hJc

/-- Let `(J'_p, Ks'_p, Kt'_p)` be data that agree near `B` with those of a family `(J_p, K_p)`. If
their extended operator on `W^{1,q}` at a Floer pair of pants `(p₀, u)` in `B` is onto, so is that
of `(J_p, K_p)` on `W^{1,2}`. For the former it may be assumed that the linearized operator is
Fredholm and that its index is the one given by the Conley–Zehnder indices. -/
private theorem surjective_floerPairOfPantsExtendedOperator_of_truncated
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J' : P → ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : P → ℝ × ℝ → F → ℝ}
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal,
      J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
        Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) {p₀ : P} (hp₀ : p₀ ∈ O) {E : ℝ}
    {a : Puncture → ℝ} {u : ℝ × ℝ → F} (hu : u ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a)
    {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    {n : ℕ}
    (hn : (∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) -
        Module.finrank ℂ F + Module.finrank ℝ P : ℝ) ≤ n)
    (hsurj : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q (J' p₀)
        (Ks' p₀) (Kt' p₀) u).IsFredholm →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q (J' p₀)
        (Ks' p₀) (Kt' p₀) u).index + Module.finrank ℝ P ≤ n →
      Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q J'
        Ks' Kt' u p₀)) :
    Surjective (ω.floerPairOfPantsExtendedOperator K J p₀ u) := by
  have hSm := isOpen_thricePuncturedSphereReal.measurableSet
  have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp₀
  have hKs₀ := hKs.comp_prodMap_prodMk_right hs
  have hKt₀ := hKt.comp_prodMap_prodMk_right hs
  have hJ₀ := hJ.comp_prodMap_prodMk_right hs
  -- Near the graph of `u` the two families of data agree.
  have hc (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ∀ᶠ y in 𝓝 (u z), ∀ p,
      J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
        Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I :=
    (eventually_nhdsSet_iff_forall.1 hag _ (mapsTo_of_mem_floerPairsOfPants hu hz)).mono
      fun y h p ↦ h p z hz
  rw [ω.floerConformalW1pOperator_congr_data_of_eventuallyEq hSm cylindricalWeight q
      fun z hz ↦ (hc z hz).mono fun y h ↦ h p₀,
    ω.floerConformalExtendedOperator_congr_data_of_eventuallyEq hSm
      fun z hz ↦ .of_forall fun p ↦ (hc z hz).mono fun y h ↦ h p] at hsurj
  obtain ⟨hf, hi⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants hω
    (hKH p₀ hp₀) hH hHs hB (hJeq p₀ hp₀) hL hnd hKs₀ hKt₀ hJ₀ (hJc p₀ hp₀) hu hy huy hq hqt
  have hf₂ := (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
    (hKH p₀ hp₀) hH hHs hB (hJeq p₀ hp₀) hL hnd hKs₀ hKt₀ hJ₀ (hJc p₀ hp₀) hu hy huy).1
  exact (surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants hO hp₀ hKH hH hB
    (fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames
      (fun z hz x _ ↦ (hJc p₀ hp₀ z hz x).tames) (hJeq p₀ hp₀ r)) hJeq hL hnd hKs hKt hJ hu hq hqt
    hf₂).1 (hsurj hf (by rw [← hi] at hn; exact_mod_cast hn))

/-- Let `(J'_p, Ks'_p, Kt'_p)` be data that agree near `B` with those of a family `(J_p, K_p)`, and
let `w` be a Floer pair of pants for a datum `(J_{p₂}, K₂)` with the same ends. A Floer pair of
pants `(p₁, u)` in `B` of the family with the same asymptotic orbits as `w` is regular if the
generic regularity theorem on `W^{1,q}` applies to it with the reference map `w`. -/
private theorem surjective_floerPairOfPantsExtendedOperator_of_isConformalFloerSolution_imp
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q)))
    {J' : P → ℝ × ℝ → F → F →L[ℝ] F} {Ks' Kt' : P → ℝ × ℝ → F → ℝ}
    (hag : ∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal,
      J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
        Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ∞) {p₁ p₂ : P} (hp₁ : p₁ ∈ O) (hp₂ : p₂ ∈ O)
    {K₂ : ℂ → F → ℂ →L[ℝ] ℝ}
    (hKH₂ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₂ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKs₂ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₂ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₂ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    {E E' : ℝ} {a a' : Puncture → ℝ} {u w : ℝ × ℝ → F}
    (hu : u ∈ ω.floerPairsOfPants (K p₁) (J p₁) H B E a)
    (hw : w ∈ ω.floerPairsOfPants K₂ (J p₂) H B E' a') {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (huy : ∀ r, TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t)) (y r) atTop)
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) {n : ℕ}
    (hn : (∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) -
        Module.finrank ℂ F + Module.finrank ℝ P : ℝ) ≤ n)
    (hsurj : ω.IsConformalFloerSolution thricePuncturedSphereReal cylindricalWeight q (J' p₁)
        (Ks' p₁) (Kt' p₁) w u →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q (J' p₁)
        (Ks' p₁) (Kt' p₁) u).IsFredholm →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q (J' p₁)
        (Ks' p₁) (Kt' p₁) u).index + Module.finrank ℝ P ≤ n →
      Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal cylindricalWeight q J'
        Ks' Kt' u p₁)) :
    Surjective (ω.floerPairOfPantsExtendedOperator K J p₁ u) := by
  have hs {p : P} (hp : p ∈ O) :
      MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp
  exact surjective_floerPairOfPantsExtendedOperator_of_truncated hω hO hKH hH hB hJeq hL hnd hKs hKt
    hJ hJc hHs hag hq hqt hp₁ hu hy huy hn <| hsurj <|
      isConformalFloerSolution_of_mem_floerPairsOfPants hH hB (hJeq p₁ hp₁) hL hnd
        (hJ.comp_prodMap_prodMk_right (hs hp₁)) (hJc p₁ hp₁) (hKH p₁ hp₁)
        (hKs.comp_prodMap_prodMk_right (hs hp₁)) (hKt.comp_prodMap_prodMk_right (hs hp₁))
        (hag.mono fun y h ↦ h p₁) (hJeq p₂ hp₂) (hJ.comp_prodMap_prodMk_right (hs hp₂))
        (hJc p₂ hp₂) hKH₂ hKs₂ hKt₂ hqt hu hw huy hwy

omit hω hO hL hnd hJc in
/-- The truncation of a family of data: the almost complex structures are again almost complex
structures, and the truncated data vary with the parameter only over the compact core of the pair of
pants. -/
private theorem exists_truncated_family :
    ∃ (J' : P → ℝ × ℝ → F → F →L[ℝ] F) (Ks' Kt' : P → ℝ × ℝ → F → ℝ),
      (ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry J')) ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks'))
          ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt'))
          ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ)) ∧
      (∀ p, ∀ z ∉ thricePuncturedSphereReal, J' p z = 0 ∧ Ks' p z = 0 ∧ Kt' p z = 0) ∧
      (∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal,
        J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
          Ks' p z y = K p (Complex.equivRealProdCLM.symm z) y 1 ∧
          Kt' p z y = K p (Complex.equivRealProdCLM.symm z) y Complex.I) ∧
      (∀ p₀ ∈ O, ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal,
        z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2) →
          J' p z = J' p₀ z ∧ Ks' p z = Ks' p₀ z ∧ Kt' p z = Kt' p₀ z) ∧
      (∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ y,
        J' p z y ∘L J' p z y = -ContinuousLinearMap.id ℝ F) ∧
      ∀ p ∈ O, (∃ C, ∀ z y, ‖J' p z y‖ ≤ C) ∧
        ∀ n, IsUniformlyContDiffOn n thricePuncturedSphereReal univ (J' p) ∧
          IsUniformlyContDiffOn n thricePuncturedSphereReal univ
            (ω.floerConformalZerothOrder cylindricalWeight (J' p) (Ks' p) (Kt' p)) := by
  obtain ⟨J', Ks', Kt', hJ', hKs', hKt', h0, hag, hJr, hJK, hu⟩ :=
    ω.exists_pairOfPantsFamily_eventually_nhdsSet_eq_and_isUniformlyContDiffOn hKH hH
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Je := fun r t y ↦ (Je r t y).toLinearMap.toContinuousLinearMap)
      (fun p hp r ζ hζ ↦ by simp only [hJeq p hp r ζ hζ]) hKs hKt hJ hB
  refine ⟨J', Ks', Kt', ⟨hJ', hKs', hKt'⟩, h0, hag, fun p₀ hp₀ p hp z hz hzT ↦ ?_,
    fun p _ z hz y ↦ ?_, hu⟩
  · obtain ⟨h₁, h₂⟩ := pairOfPantsFamily_eq_of_notMem_truncation hKH hJeq hp hp₀ hz hzT
    exact hJK p p₀ z (by simp only [h₁]) h₂
  · obtain ⟨y', hy'⟩ := hJr p z hz (mem_range_self y)
    simpa only [← hy', ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      (J p z y').toContinuousLinearMap_mul_self

variable [FiniteDimensional ℝ P] {χ : P → ℝ} (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ O)
  {C : Compacts ((ℝ × ℝ) × F)} (hCS : (C : Set ((ℝ × ℝ) × F)) ⊆ thricePuncturedSphereReal ×ˢ univ)
  {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ thricePuncturedSphereReal)
  (hC : ∀ y ∈ B, (z₀, y) ∈ interior (C : Set ((ℝ × ℝ) × F)))
include hχ hCS hz₀ hC

/-- The density of regular families at the parameters where the cutoff `χ` does not vanish. -/
private theorem frequently_nhds_zero_forall_surjective_of_ne_zero :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, χ p ≠ 0 → ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPairOfPantsExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  obtain rfl | ⟨p₀, hp₀⟩ := O.eq_empty_or_nonempty
  · simp
  obtain ⟨T₁, hT, hT₁⟩ :=
    exists_forall_add_perturbationOfComponents_eq_smul_endAngularForm_and_contDiffOn hKH hKs hKt
      hχ hCS
  obtain ⟨J', Ks', Kt', ⟨hJ', hKs', hKt'⟩, h0, hag, heq, hJJ, hu⟩ :=
    exists_truncated_family hKH hH hB hJeq hKs hKt hJ
  let Kh (h : 𝓓_{C}((ℝ × ℝ) × F, ℝ)) : P → ℂ → F → ℂ →L[ℝ] ℝ := fun p w x ↦
    K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x
  have hagh (h) : ∀ᶠ y in 𝓝ˢ B, ∀ p, ∀ z ∈ thricePuncturedSphereReal,
      J' p z y = (J p z y).toLinearMap.toContinuousLinearMap ∧
        Ks' p z y + χ p * h (z, y) = Kh h p (Complex.equivRealProdCLM.symm z) y 1 ∧
        Kt' p z y = Kh h p (Complex.equivRealProdCLM.symm z) y Complex.I :=
    hag.mono fun y hy p z hz ↦ by simpa [Kh] using hy p z hz
  choose hKHh hKsh hKth using fun h ↦ hT₁ h (Kh h) fun _ _ _ ↦ rfl
  have hJeq₁ (p) (hp : p ∈ O) (r) (ζ : ℝ × ℝ) (hζ : T₁ ≤ ζ.1) := hJeq p hp r ζ (hT.trans hζ)
  have hKs₁ (h) {p} (hp : p ∈ O) := (hKsh h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hKt₁ (h) {p} (hp : p ∈ O) := (hKth h).comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hJ₁ {p : P} (hp : p ∈ O) := hJ.comp_prodMap_prodMk_right fun _ ↦ mk_mem_prod hp
  have hHs (r) := (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKHh 0 p₀ hp₀ r) (hH r)
    (hKs₁ 0 hp₀) (hKt₁ 0 hp₀)).of_le (show (2 : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)
  -- One reference map for each triple of orbits that is realised for some perturbation.
  obtain ⟨R, hR, hRc, n, hn⟩ := exists_countable_subset_forall_tendstoUniformly hB hL hnd hHs
    (Module.finrank ℝ P)
    (U := {u | ∃ h, ∃ p ∈ O, ∃ E a, u ∈ ω.floerPairsOfPants (Kh h p) (J p) H B E a})
    (by
      rintro u ⟨h, p, hp, _, _, hu⟩
      exact exists_periodicOrbitsIn_tendstoUniformly_of_mem_floerPairsOfPants hH hB (hJeq₁ p hp) hL
        hnd (hJ₁ hp) (hJc p hp) (hKHh h p hp) (hKs₁ h hp) (hKt₁ h hp) hu)
  have := hRc.to_subtype
  choose g p' hp' E₀ a₀ hw using fun i : R ↦ hR i.property
  have hZ := isCompact_preimage_truncation (max T₀ 2)
  have hZS := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  refine (frequently_nhds_zero_forall_surjective_of_truncated hO hp₀ hχ hCS hJ' hKs' hKt' (h0 p₀)
    hZ hZS (heq p₀ hp₀) hJJ (hu p₀ hp₀).1.choose_spec (fun n ↦ ((hu p₀ hp₀).2 n).1)
    (fun n ↦ ((hu p₀ hp₀).2 n).2) hB (fun i ↦ mapsTo_of_mem_floerPairsOfPants (hw i))
    (fun i ↦ contDiffOn_one_of_mem_floerPairsOfPants (hw i))
    (fun i ↦ exists_forall_norm_inv_sqrt_smul_fderiv_apply_le hH hB (hJeq₁ _ (hp' i)) hL hnd
      (hJ₁ (hp' i)) (hJc _ (hp' i)) (hKHh _ _ (hp' i)) (hKs₁ _ (hp' i)) (hKt₁ _ (hp' i)) (hw i))
    (r := 4) (by norm_num) ENNReal.ofNat_ne_top
    (fun i ↦ memLp_inv_sqrt_smul_floerOperator_of_forall_floerOperator_eq_zero hp₀ (hp' i) hCS hJ'
      hKs' hKt' hZ hZS (heq p₀ hp₀) (contDiffOn_one_of_mem_floerPairsOfPants (hw i)) (fun z hz ↦
        floerOperator_eq_zero_of_mem_floerPairsOfPants ((hagh (g i)).mono fun y h ↦ h (p' i)) (hw i)
          hz) 4) fun i ↦ n i).mono fun h hh p hp hχp E a u hu ↦ ?_
  obtain ⟨w, hwR, y, hy, huy, hwy, hny⟩ := hn u ⟨h, p, hp, E, a, hu⟩
  exact surjective_floerPairOfPantsExtendedOperator_of_isConformalFloerSolution_imp hω hO (hKHh h)
    hH hB hJeq₁ hL hnd (hKsh h) (hKth h) hJ hJc hHs (hagh h) (q := 4) (by norm_num)
    ENNReal.ofNat_ne_top hp (hp' ⟨w, hwR⟩) (hKHh _ _ (hp' _)) (hKs₁ _ (hp' _)) (hKt₁ _ (hp' _)) hu
    (hw ⟨w, hwR⟩) hy huy hwy hny fun hsol ↦ hh ⟨w, hwR⟩ p hp hχp u hsol
      ⟨z₀, hz₀, hC _ (mapsTo_of_mem_floerPairsOfPants hu hz₀)⟩

/-- **Regular families of data on the pair of pants exist arbitrarily close to given families.** Let
`(K_p, J_p)` be a smooth family of data on the pair of pants `S = ℂ ∖ {0, 1}`, for `p` in an open
subset `O` of a finite-dimensional space `P`, with the same ends for all `p`: beyond the height `T₀`
the perturbation `K_p` is `H_q(t) dt` on every end `q`, for one-periodic Hamiltonians `H_q` on a
complex inner product space `F` with `ω = Im ⟪·, ·⟫`, and the almost complex structures `J_p(z, x)`,
which are compatible with `ω`, are `J_r(t, x)` in the positive end charts. Suppose that the
suspended Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, and that their
one-periodic orbits in the compact set `B` are nondegenerate.

Let `C ⊆ S × F` be a compact set whose interior contains `{z₀} × B` for a point `z₀ ∈ S`, and let
`χ` be a smooth function on `O`. Suppose that the data are regular at the parameters where `χ`
vanishes: there the linearized operator `D_u` on `W^{1,2}` of every Floer pair of pants `u` in `B`
is onto. Then every neighbourhood of `0` in the space of smooth functions supported in `C`, for the
`C^∞` topology, contains an `h` such that the family `(K_p + χ(p) h ds, J_p)` is regular: for every
`p ∈ O` and every Floer pair of pants `u` in `B` for the data at `p`, of any energy, with any
actions at the ends and of any index, the extended operator `(ξ, μ) ↦ D_{p,u} ξ + S μ` is onto. The
data at the zeros of `χ` are not changed. -/
theorem frequently_nhds_zero_forall_surjective_floerPairOfPantsExtendedOperator
    (hreg : ∀ p ∈ O, χ p = 0 → ∀ E a, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E a,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∃ᶠ h in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × F, ℝ)), ∀ p ∈ O, ∀ E a, ∀ u ∈ ω.floerPairsOfPants
      (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) (J p) H B E a,
        Surjective (ω.floerPairOfPantsExtendedOperator
          (fun p w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x)
          J p u) := by
  refine (frequently_nhds_zero_forall_surjective_of_ne_zero hω hO hKH hH hB hJeq hL hnd hKs hKt hJ
    hJc hχ hCS hz₀ hC).mono fun h hh p hp E a u hu ↦ ?_
  by_cases hχp : χ p = 0
  · have h0 : (fun w x ↦ K p w x + perturbationOfComponents (fun z x ↦ χ p * h (z, x)) 0 w x) =
        K p := by
      ext w x : 2
      rw [perturbationOfComponents_eq (L := 0) (by simp [hχp]) (by simp), add_zero]
    rw [floerPairOfPantsExtendedOperator_def]
    refine ω.surjective_floerConformalSobolevExtendedOperator_of_surjective ?_
    simp only [congrFun₂ h0]
    exact hreg p hp hχp E a u (by rwa [h0] at hu)
  · exact hh p hp hχp E a u hu

end Families

end TauCeti.SymplecticForm
