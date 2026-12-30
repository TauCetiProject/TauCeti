/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff

/-!
# The curvature of a perturbation with cylindrical ends

Let `K` be a perturbation on the pair of pants `S = ℂ ∖ {0, 1}` with values in the functions on a
manifold `M`, which is `C¹` on `S × M` and equals `H_q(t) dt` beyond some height `T₀` on each of the
three ends `q`, for period-one `C¹` Hamiltonians `H_q`. This covers the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation` of the `H_q` and its perturbations over a compact part of
`S`, such as those used to achieve transversality. Beyond the height `max T₀ 2`, `K` agrees with
the pair-of-pants perturbation, whose curvature vanishes there. So the curvature `R_K` is supported
over a compact part of `S`. Along a continuous map it is therefore integrable, and its integral is
bounded, uniformly over all maps `u : S → M` with values in a given compact set. Without a sign
condition on `K` this is what bounds the energy of the solutions of the Floer equation in terms of
their asymptotic orbits.

The module `TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore` bounds the curvature of
families of perturbations of the pair-of-pants perturbation which are supported where it vanishes.
Here `K` may differ from the pair-of-pants perturbation up to any height, also where both are
nonzero, and it need not be smooth at the punctures.

## Main results

* `TauCeti.Floer.eq_pairOfPantsPerturbation_of_notMem_truncation`: beyond `max T₀ 2`, `K` is the
  pair-of-pants perturbation of its end Hamiltonians.

In the namespace `TauCeti.SmoothTwoForm`:

* `hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm`: the curvature vanishes far out on the
  ends.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm`: the curvature is integrable over
  `S` along a continuous map.
* `exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm`: the uniform bound on
  the integrated curvature, over the maps with values in a compact set.
* `exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact`: the bound
  for a compact family of perturbations, uniform over the family.
* `tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm`: the integrated curvature
  converges along maps which converge almost everywhere on `S`, for convergent parameters of a
  family of perturbations.

The namespace `TauCeti.SymplecticForm` has the integrability and the uniform bounds for a symplectic
vector space, which are the case of a constant form. There the family of perturbations is defined
over an open subset of a vector space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Set Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology ENNReal

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ}

omit [TopologicalSpace M] in
/-- A perturbation which is `H_q(t) dt` beyond the height `T₀` on every end `q` agrees, at the
points of `S` off the truncation `S_R`, `R ≥ max T₀ 2`, with the pair-of-pants perturbation built
from the `H_q`. -/
theorem Floer.eq_pairOfPantsPerturbation_of_notMem_truncation
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w) {R : ℝ} (hR : max T₀ 2 ≤ R)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzR : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation R) :
    K (Complex.equivRealProdCLM.symm z) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) := by
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzR
  exact eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH q) (hR.trans hq.le)

namespace SmoothTwoForm

open Floer

variable [IsManifold I (⊤ : ℕ∞) M]

/-- **The curvature vanishes on the cylindrical parts of the ends.** The curvature of a
perturbation which is `H_q(t) dt` beyond the height `T₀` on every end `q` vanishes at the points of
`S` off the truncation at height `max T₀ 2`. -/
theorem hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm (ω : SmoothTwoForm I M)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) (x : M) :
    ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z x = 0 := by
  have hev : ∀ᶠ w in 𝓝 z, K (Complex.equivRealProdCLM.symm w) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm w) := by
    filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz,
      (isCompact_preimage_truncation (max T₀ 2)).isClosed.isOpen_compl.mem_nhds hzT] with w hw hwT
    exact eq_pairOfPantsPerturbation_of_notMem_truncation hKH le_rfl hw hwT
  obtain ⟨q, hq⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw]) (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw])]
  exact ω.hamiltonianCurvature_pairOfPantsPerturbation_eq_zero_of_two_lt hH hHs
    (mem_thricePuncturedSphereReal_iff.1 hz) ((le_max_right _ _).trans_lt hq) x

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- A family of perturbations which is `C¹` jointly in the parameter and a point of `S × M`, cut off
beyond the height `T` on every end, is `C¹` jointly in the parameter and a point of the whole plane
times `M`. -/
private theorem contMDiff_truncationCutoff_mul {E' G' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace G'] {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace N]
    [ChartedSpace G' N] {K : N → ℂ → M → ℂ →L[ℝ] ℝ}
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (N × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
        ((p, z), x)) (T : ℝ) (v : ℂ) :
    ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦
        truncationCutoff T r.1.2 * K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v) :=
  ContMDiffOn.contMDiff_smul_fst_of_tsupport_subset
    (ψ := fun y : N × (ℝ × ℝ) ↦ truncationCutoff T y.2)
    (g := fun r : (N × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
    (fun r hr ↦ (hK r.1.1 r.1.2 hr.1 r.2 v).contMDiffWithinAt)
    (isOpen_thricePuncturedSphereReal.preimage continuous_snd)
    ((contDiff_truncationCutoff T).contMDiff.comp contMDiff_snd).contMDiffOn
    fun _ h ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff
      (tsupport_comp_subset_preimage _ continuous_snd h)

/-- Over the truncation `S_T`, cutting a perturbation off beyond the height `T + 1` does not change
its curvature. -/
private theorem hamiltonianCurvature_truncationCutoff_mul (ω : SmoothTwoForm I M) {T : ℝ}
    {z : ℝ × ℝ} (hz : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation T) :
    ω.hamiltonianCurvature
        (fun z x ↦ truncationCutoff (T + 1) z * K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ truncationCutoff (T + 1) z * K (Complex.equivRealProdCLM.symm z) x Complex.I) z =
      ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z := by
  -- Near the points of `S_T` the cutoff is `1`.
  have hz' := mem_preimage_truncation_iff.1 hz
  have h1 := truncationCutoff_eventuallyEq_one_of_forall_lt hz'.1
    fun q ↦ (hz'.2 q).trans_lt (lt_add_one T)
  exact ω.hamiltonianCurvature_congr_of_eventuallyEq
    (h1.mono fun w hw ↦ funext fun x ↦ (congrArg (· * _) hw).trans (one_mul _))
    (h1.mono fun w hw ↦ funext fun x ↦ (congrArg (· * _) hw).trans (one_mul _))

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

/-- **The curvature is integrable over the pair of pants**, along a map which is continuous on `S`,
for a `C¹` perturbation which is `H_q(t) dt` beyond some height on every end `q`. -/
theorem integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {u : ℝ × ℝ → M}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal :=
  (((hω.continuousOn_hamiltonianCurvature_comp isOpen_thricePuncturedSphereReal
    (fun z hz x ↦ hK z hz x 1) (fun z hz x ↦ hK z hz x Complex.I) hu).mono
      (preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2))).integrableOn_compact
        (isCompact_preimage_truncation _)).of_forall_sdiff_eq_zero
    isOpen_thricePuncturedSphereReal.measurableSet fun z hz ↦
      ω.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm hKH hH hHs hz.1 hz.2 (u z)

/-- **The integrated curvature of a compact family is uniformly bounded.** Let `K_p` be
perturbations, with values in the functions on a manifold `M`, which are `C¹` jointly in a parameter
`p` and a point of `S × M`. Let `A` be a compact set of parameters and suppose that for `p ∈ A` the
perturbation `K_p` is `H_{p,q}(t) dt` beyond one height `T₀` on every end `q`. Let `Q` be a compact
subset of `M`. The integral over `S` of the curvature of `K_p` along a map `u : S → M` with values
in `Q` is bounded by a constant which depends neither on `p ∈ A` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
    (hω : ω.IsNondegenerate) {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace G'] {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N]
    [IsManifold I' 1 N] {K : N → ℂ → M → ℂ →L[ℝ] ℝ} {H : N → Puncture → ℝ → M → ℝ}
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (N × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
        ((p, z), x)) {A : Set N} (hA : IsCompact A)
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H p q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ p ∈ A, ∀ q, Periodic (H p q) 1)
    (hHs : ∀ p ∈ A, ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p q))) {Q : Set M}
    (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  -- Cut `K_p` off beyond the height `T + 1`, where `R_{K_p}` vanishes: this changes nothing over
  -- `S_T`.
  set T := max T₀ 2
  set χ := truncationCutoff (T + 1)
  have hcut (v : ℂ) : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (N × (ℝ × ℝ)) × M ↦
        χ r.1.2 * K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v) :=
    contMDiff_truncationCutoff_mul hK (T + 1) v
  have hoff (v : ℂ) (p : N) (z : ℝ × ℝ)
      (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (T + 1 + 1)) :
      (fun x ↦ χ z * K p (Complex.equivRealProdCLM.symm z) x v) = 0 := by
    funext x
    simp [χ, truncationCutoff_eq_zero_of_notMem hz]
  obtain ⟨C, hC, hbound⟩ := hω.exists_lintegral_enorm_hamiltonianCurvature_le_of_isCompact
    (Ks := fun p z x ↦ χ z * K p (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ χ z * K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hcut 1) (hcut Complex.I) hA (isCompact_preimage_truncation (T + 1 + 1)) hQ
    (fun p _ ↦ hoff 1 p) (fun p _ ↦ hoff Complex.I p)
  refine ⟨C, hC, fun p hp u hu ↦ ?_⟩
  rw [setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation (R := T) fun z hz q hq ↦
      ω.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm (hKH p hp) (hH p hp) (hHs p hp) hz
        (fun h ↦ hq.not_ge ((mem_preimage_truncation_iff.1 h).2 q)) (u z),
    ← ENNReal.ofReal_le_ofReal_iff hC, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans <| (setLIntegral_congr_fun
    (isCompact_preimage_truncation T).measurableSet fun z hz ↦ ?_).trans_le <|
      (setLIntegral_le_lintegral _ _).trans (hbound p hp u fun z hz ↦
        hu (preimage_truncation_subset_thricePuncturedSphereReal _ hz))
  rw [ω.hamiltonianCurvature_truncationCutoff_mul hz]

/-- **The integrated curvature is uniformly bounded.** Let `K` be a `C¹` perturbation, with values
in the functions on a manifold `M`, which is `H_q(t) dt` beyond some height on every end `q`, and
let `Q` be a compact subset of `M`. The integral over `S` of its curvature along a map `u : S → M`
with values in `Q` is bounded by a constant which does not depend on `u`. If `M` is compact, `Q` can
be all of `M`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
    (hω : ω.IsNondegenerate)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
        (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {Q : Set M}
    (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ × ℝ → M, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  obtain ⟨C, hC, h⟩ :=
    hω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
      (I' := 𝓘(ℝ)) (K := fun _ : ℝ ↦ K) (H := fun _ ↦ H)
      (fun p z hz x v ↦ (hK z hz x v).comp ((p, z), x)
        (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt)
      (isCompact_singleton (x := 0)) (fun _ _ ↦ hKH) (fun _ _ ↦ hH) (fun _ _ ↦ hHs) hQ
  exact ⟨C, hC, h 0 rfl⟩

/-- **The integrated curvature is continuous under pointwise convergence.** Let `K_p` be
perturbations, with values in the functions on a compact manifold `M`, which are `C¹` jointly in a
parameter `p` and a point of `S × M`, and suppose that for `p` in a set `A` the perturbation `K_p`
is `H_{p,q}(t) dt` beyond one height `T₀` on every end `q`. If parameters `p i ∈ A` converge to
`p₀ ∈ A`, and maps `u i`, continuous on `S`, converge to `v` at almost every point of `S`, then the
integrals over `S` of the curvature of `K_{p i}` along `u i` converge to the integral of the
curvature of `K_{p₀}` along `v`. In particular bubbling at finitely many points does not affect the
limit. -/
theorem tendsto_setIntegral_hamiltonianCurvature_of_eq_smul_endAngularForm [CompactSpace M]
    (hω : ω.IsNondegenerate) {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace G'] {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N]
    [IsManifold I' 1 N] {K : N → ℂ → M → ℂ →L[ℝ] ℝ} {H : N → Puncture → ℝ → M → ℝ}
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (N × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
        ((p, z), x)) {A : Set N}
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H p q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ p ∈ A, ∀ q, Periodic (H p q) 1)
    (hHs : ∀ p ∈ A, ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p q))) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {p : ι → N} {p₀ : N} (hpA : ∀ i, p i ∈ A)
    (hp₀ : p₀ ∈ A) (hp : Tendsto p l (𝓝 p₀)) {u : ι → ℝ × ℝ → M} {v : ℝ × ℝ → M}
    (hu : ∀ i, ContinuousOn (u i) thricePuncturedSphereReal)
    (huv : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      Tendsto (fun i ↦ u i z) l (𝓝 (v z))) :
    Tendsto (fun i ↦ ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p i) (Complex.equivRealProdCLM.symm z) x Complex.I) z (u i z)) l
      (𝓝 (∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) z (v z))) := by
  set T := max T₀ 2
  have hT := isCompact_preimage_truncation T
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal T
  have hint {p : N} (hp : p ∈ A) (w : ℝ × ℝ → M) :=
    setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation (R := T) fun z hz q hq ↦
      ω.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm (hKH p hp) (hH p hp) (hHs p hp) hz
        (fun h ↦ hq.not_ge ((mem_preimage_truncation_iff.1 h).2 q)) (w z)
  -- Over `S_T`, where all the curvature is, `R_{K_p}` is the curvature of `K_p` cut off beyond the
  -- height `T + 1`, which is jointly continuous, and so bounded over `S_T × M` for `p` near `p₀`.
  let f (r : (N × (ℝ × ℝ)) × M) : ℝ := ω.hamiltonianCurvature
    (fun z x ↦ truncationCutoff (T + 1) z * K r.1.1 (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ truncationCutoff (T + 1) z * K r.1.1 (Complex.equivRealProdCLM.symm z) x Complex.I)
    r.1.2 r.2
  have hf : Continuous f := (hω.contMDiff_hamiltonianCurvature_family (n := 0) (by simp)
    (Ks := fun p z x ↦ truncationCutoff (T + 1) z * K p (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦
      truncationCutoff (T + 1) z * K p (Complex.equivRealProdCLM.symm z) x Complex.I)
    (by simpa only [zero_add] using contMDiff_truncationCutoff_mul hK (T + 1) 1)
    (by simpa only [zero_add] using
      contMDiff_truncationCutoff_mul hK (T + 1) Complex.I)).continuous
  have hf' : Continuous fun r : N × ((ℝ × ℝ) × M) ↦ f ((r.1, r.2.1), r.2.2) := by fun_prop
  obtain ⟨C, hC⟩ := (hT.prod isCompact_univ).exists_bound_of_continuousOn
    (f := fun r : (ℝ × ℝ) × M ↦ f ((p₀, r.1), r.2)) (by fun_prop)
  have hbound : ∀ᶠ p' in 𝓝 p₀, ∀ r ∈ (Complex.equivRealProdCLM.symm ⁻¹' truncation T) ×ˢ univ,
      ‖f ((p', r.1), r.2)‖ < C + 1 :=
    (hT.prod isCompact_univ).eventually_forall_of_forall_eventually fun r hr ↦
      hf'.norm.continuousAt.eventually_lt continuousAt_const ((hC r hr).trans_lt (lt_add_one C))
  simp only [hint hp₀, hint (hpA _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C + 1) (.of_forall fun i ↦
    ((hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm (K := K (p i))
      (fun z hz x v ↦ (hK (p i) z hz x v).contMDiffAt_prod_prod_slice_right)
      (hKH _ (hpA i)) (hH _ (hpA i)) (hHs _ (hpA i)) (hu i)).mono_set hTS).aestronglyMeasurable)
    ((hp.eventually hbound).mono fun i hi ↦
      ae_restrict_of_forall_mem hT.measurableSet fun z hz ↦ ?_)
    (integrableOn_const hT.measure_lt_top.ne) ?_
  · rw [← ω.hamiltonianCurvature_truncationCutoff_mul hz]
    exact (hi (z, u i z) ⟨hz, mem_univ _⟩).le
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hTS huv,
      ae_restrict_mem hT.measurableSet] with z hz hzT
    simp only [← ω.hamiltonianCurvature_truncationCutoff_mul hzT]
    exact (hf.tendsto ((p₀, z), v z)).comp ((hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds hz)

end IsNondegenerate

end SmoothTwoForm

/-! ### Targets in a symplectic vector space -/

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}

/-- **The curvature is integrable over the pair of pants**, along a map to a symplectic vector space
which is continuous on `S`, for a `C¹` perturbation which is `H_q(t) dt` beyond some height on every
end `q`. -/
theorem integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {u : ℝ × ℝ → V}
    (hu : ContinuousOn u thricePuncturedSphereReal) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
      thricePuncturedSphereReal := by
  simpa only [hamiltonianCurvature_constSmooth] using (isNondegenerate_constSmooth ω)
    |>.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm
      (fun z hz x v ↦ contMDiffAt_prod_modelWithCornersSelf_iff.2 (hK z hz x v).contMDiffAt) hKH hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hu

/-- **The integrated curvature of a compact family is uniformly bounded.** Let `K_p` be
perturbations, for `p` in an open set `O` of a normed space `P`, with values in the functions on a
symplectic vector space `V`. Let them be `C¹` in `(p, z, x)` on `O × S × V`. Let `C ⊆ O` and `Q ⊆ V`
be compact, and suppose that for `p ∈ C` the perturbation `K_p` is `H_{p,q}(t) dt` beyond one height
`T₀` on every end `q`. The integral over `S` of the curvature of `K_p` along a map `u : S → V` with
values in `Q` is bounded by a constant which depends neither on `p ∈ C` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (ω : SymplecticForm V)
    {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : P → Puncture → ℝ → V → ℝ} {O C : Set P} (hO : IsOpen O)
    (hK : ∀ v : ℂ, ContDiffOn ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ K q.1.1 (Complex.equivRealProdCLM.symm q.1.2) q.2 v)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ)) (hC : IsCompact C) (hCO : C ⊆ O)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H p q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ p ∈ C, ∀ q, Periodic (H p q) 1)
    (hHs : ∀ p ∈ C, ∀ q, ContDiff ℝ 1 (uncurry (H p q))) {Q : Set V} (hQ : IsCompact Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ C, ∀ u : ℝ × ℝ → V, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ A := by
  -- The parameters are the points of the open submanifold `O` of `P`.
  let N : TopologicalSpace.Opens P := ⟨O, hO⟩
  have hCN : IsCompact ((↑) ⁻¹' C : Set N) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun p hp ↦ ⟨⟨p, hCO hp⟩, rfl⟩).2 hC
  obtain ⟨A, hA, h⟩ := (isNondegenerate_constSmooth ω)
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
      (I' := 𝓘(ℝ, P)) (K := fun p : N ↦ K p) (H := fun p : N ↦ H p)
      (fun p z hz x v ↦ ((hK v).contDiffAt (((hO.prod isOpen_thricePuncturedSphereReal).prod
        isOpen_univ).mem_nhds ⟨⟨p.property, hz⟩, mem_univ x⟩)).contMDiffAt.comp ((p, z), x)
          (((contMDiff_subtypeVal.comp contMDiff_fst.fst).prodMk_space
            contMDiff_fst.snd).prodMk_space contMDiff_snd).contMDiffAt)
      hCN (fun p hp ↦ hKH p hp) (fun p hp ↦ hH p hp)
      (fun p hp q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs p hp q).contMDiff) hQ
  refine ⟨A, hA, fun p hp u hu ↦ ?_⟩
  simpa only [hamiltonianCurvature_constSmooth] using h ⟨p, hCO hp⟩ hp u hu

/-- **The integrated curvature is uniformly bounded over a compact set.** Let `K` be a `C¹`
perturbation, with values in the functions on a symplectic vector space `V`, which is `H_q(t) dt`
beyond some height on every end `q`, and let `Q` be a compact subset of `V`. The integral over `S`
of its curvature along a map `u : S → V` with values in `Q` is bounded by a constant which does not
depend on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
    (ω : SymplecticForm V)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ x v,
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {Q : Set V} (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ × ℝ → V, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  simpa only [hamiltonianCurvature_constSmooth] using (isNondegenerate_constSmooth ω)
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ contMDiffAt_prod_modelWithCornersSelf_iff.2 (hK z hz x v).contMDiffAt) hKH hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hQ

end SymplecticForm

end TauCeti
