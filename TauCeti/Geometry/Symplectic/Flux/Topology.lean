/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.Kernel
import TauCeti.Geometry.Symplectic.Flux.Flow

/-!
# The endpoint flux is an open map

Let `σ` be a symplectic form on a compact Hausdorff boundaryless finite-dimensional manifold `M`,
let `G_σ = TauCeti.SmoothForm.isotopyStabilizer σ` be the group of final maps of the smooth
diffeotopies preserving `σ`, and let `Γ_σ ⊆ H¹_dR(M)` be the flux group
(`TauCeti.fluxGroup`). The endpoint flux `G_σ → H¹_dR(M) / Γ_σ` (`TauCeti.endpointFlux`) is a
surjective group homomorphism with kernel the Hamiltonian group `Ham(M, σ)`
(`TauCeti.endpointFlux_surjective`, `TauCeti.ker_endpointFlux`). This file compares it with the
topologies of the two groups: `G_σ` carries the subspace topology of the `C^∞` topology on the
diffeomorphisms of `M` (`Diffeomorph.weakWhitneyTopology`, selected by
`open scoped TauCeti.DiffeomorphWeakWhitney`), the finite-dimensional space `H¹_dR(M)` its
canonical topology, that of any Hausdorff topological vector space structure, and
`H¹_dR(M) / Γ_σ` the quotient topology. No assumption is made on `Γ_σ`, which need not be
discrete, and the quotient need not be Hausdorff.

**The endpoint flux is open** (`TauCeti.isOpenMap_endpointFlux`). Choose complete symplectic
vector fields `Y₁, …, Y_b` whose classes `[ι_(Y i) σ]` form a basis of `H¹_dR(M)`, which exist
because every class is the class of a symplectic vector field
(`TauCeti.SmoothTwoForm.IsNondegenerate.interiorClass_surjective`). For `c ∈ ℝ^b` let `ψ_c` be the
composite of the time-`c i` maps of the flows of the `Y i`. Each of these flows is a symplectic
isotopy, of flux `c i [ι_(Y i) σ]` (`TauCeti.Diffeotopy.flux_globalFlowDiffeotopy`), so for
`φ ∈ G_σ` the endpoint flux of `φ ∘ ψ_c` is the endpoint flux of `φ` plus the class of
`∑ i, c i [ι_(Y i) σ]`. The flows are jointly smooth in time and space, so `c ↦ ψ_c` is continuous
for the `C^∞` topology (`ContMDiff.continuous_diffeomorphWeakWhitney`), and composition is
continuous (`Diffeomorph.continuousMul`). Hence for a neighbourhood `U` of `φ` in `G_σ`, the maps
`φ ∘ ψ_c` with `c` near `0` stay in `U`, and their endpoint fluxes fill the image of a
neighbourhood of `0 ∈ ℝ^b` under the open map `c ↦ [flux(φ) + ∑ i, c i [ι_(Y i) σ]]`.

Consequently the isomorphism `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux
(`TauCeti.quotientHamiltonianGroupEquiv`) is an open map for the quotient topology of
`G_σ ⧸ Ham(M, σ)` (`TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`): its inverse is continuous.
Continuity of the endpoint flux itself, which would make this isomorphism a homeomorphism, is not
proved here.

## Main results

* `TauCeti.isOpenMap_endpointFlux`: the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is an open map.
* `TauCeti.isOpenMap_quotientHamiltonianGroupEquiv`: the flux isomorphism
  `G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` is an open map.

## References

* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3 (the flux homomorphism and its kernel).
* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux group and the flux homomorphism).
-/

public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold J ∞ M]
  {σ : closedForms J M 2}

/-- The final map of the flow of a complete symplectic vector field for duration `a`, as an element
of the isotopy stabilizer of `σ`. -/
private def flowFinal (hσ : SmoothForm.IsClosed σ.val)
    (X : SmoothTwoForm.symplecticVectorFields σ.val) (hc : IsCompleteVectorField X.val) (a : ℝ) :
    SmoothForm.isotopyStabilizer σ.val :=
  ⟨(globalFlowDiffeotopy le_top X.val.contMDiff hc a).final, SmoothForm.final_mem_isotopyStabilizer
    (Diffeotopy.timeSlice_globalFlowDiffeotopy_mem_diffeomorphStabilizer hσ X.property hc a)⟩

private theorem flowFinal_apply (hσ : SmoothForm.IsClosed σ.val)
    (X : SmoothTwoForm.symplecticVectorFields σ.val) (hc : IsCompleteVectorField X.val) (a : ℝ)
    (x : M) : (flowFinal hσ X hc a : M ≃ₘ⟮J, J⟯ M) x = maximalIntegralCurve X.val x a := by
  rw [flowFinal, Diffeotopy.final_apply, globalFlowDiffeotopy_apply, Set.Icc.coe_one, mul_one]

/-- The flow of a symplectic vector field for duration `0` is the identity. -/
private theorem flowFinal_zero (hσ : SmoothForm.IsClosed σ.val)
    (X : SmoothTwoForm.symplecticVectorFields σ.val) (hc : IsCompleteVectorField X.val) :
    flowFinal hσ X hc 0 = 1 :=
  Subtype.ext <| Diffeomorph.ext fun x ↦
    (flowFinal_apply hσ X hc 0 x).trans maximalIntegralCurve_zero

/-- The endpoint flux of the flow of a complete symplectic vector field `X` for duration `a` is the
class of `a [ι_X σ]`. -/
private theorem endpointFlux_flowFinal (hσ : SmoothForm.IsClosed σ.val)
    (X : SmoothTwoForm.symplecticVectorFields σ.val) (hc : IsCompleteVectorField X.val) (a : ℝ) :
    endpointFlux σ (flowFinal hσ X hc a) =
      Multiplicative.ofAdd ((a • SmoothTwoForm.interiorClass σ.val X :
        deRhamCohomology J M 1) : deRhamCohomology J M 1 ⧸ fluxGroup σ) := by
  rw [endpointFlux_apply _
    (Diffeotopy.timeSlice_globalFlowDiffeotopy_mem_diffeomorphStabilizer hσ X.property hc a) rfl,
    Diffeotopy.flux_globalFlowDiffeotopy σ X.property hc a]

variable [CompactSpace M]

/-- The flow of a complete symplectic vector field is a continuous path in the isotopy stabilizer,
for the `C^∞` topology: it is jointly smooth in time and space. -/
private theorem continuous_flowFinal (hσ : SmoothForm.IsClosed σ.val)
    (X : SmoothTwoForm.symplecticVectorFields σ.val) (hc : IsCompleteVectorField X.val) :
    Continuous (flowFinal hσ X hc) := by
  refine Continuous.subtype_mk (ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓘(ℝ, ℝ)) ?_) _
  have h := contMDiff_globalFlow_uncurry hc le_top X.val.contMDiff
  refine h.congr fun z ↦ ?_
  rw [globalFlow_apply]
  exact flowFinal_apply hσ X hc z.1 z.2

variable [TopologicalSpace (deRhamCohomology J M 1)]
  [IsTopologicalAddGroup (deRhamCohomology J M 1)] [ContinuousSMul ℝ (deRhamCohomology J M 1)]
  [T2Space (deRhamCohomology J M 1)]

/-- **The endpoint flux is an open map.** On a compact Hausdorff boundaryless finite-dimensional
manifold with a symplectic form `σ`, the endpoint flux `G_σ → H¹_dR(M) / Γ_σ` is open, for the
`C^∞` topology on the group `G_σ` of final maps of diffeotopies preserving `σ`, any Hausdorff
topological vector space structure on the finite-dimensional space `H¹_dR(M)`, and the quotient
topology on `H¹_dR(M) / Γ_σ`. -/
theorem isOpenMap_endpointFlux (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    IsOpenMap (endpointFlux σ) := by
  have hσc : SmoothForm.IsClosed σ.val :=
    (SmoothForm.isClosed_def _).2 ((mem_closedForms J σ.val).1 σ.property)
  -- Symplectic vector fields `Y i` whose classes form a basis `b` of `H¹_dR(M)`.
  let b := Module.finBasis ℝ (deRhamCohomology J M 1)
  choose Y hY using fun i ↦ hσ.interiorClass_surjective (b i)
  have hc (i) : IsCompleteVectorField (Y i).val :=
    isCompleteVectorField_of_compactSpace ((Y i).val.contMDiff.of_le (by simp))
  -- The composite `ψ c` of their flows for the durations `c i`.
  let ψ : (Fin (Module.finrank ℝ (deRhamCohomology J M 1)) → ℝ) →
      SmoothForm.isotopyStabilizer σ.val := fun c ↦
    ((List.finRange _).map fun i ↦ flowFinal hσc (Y i) (hc i) (c i)).prod
  have hψ : Continuous fun c ↦ (ψ c : M ≃ₘ⟮J, J⟯ M) := by
    simp only [ψ, SubmonoidClass.coe_list_prod, List.map_map, Function.comp_def]
    exact continuous_list_prod _ fun i _ ↦
      (continuous_subtypeVal.comp (continuous_flowFinal hσc (Y i) (hc i))).comp
        (continuous_apply i)
  have hψ₀ : ψ 0 = 1 := by
    simp only [ψ, Pi.zero_apply, flowFinal_zero, List.map_const', List.prod_replicate, one_pow]
  -- The endpoint flux of `ψ c` is the class of `∑ i, c i b i`.
  have hψflux (c) : endpointFlux σ (ψ c) =
      Multiplicative.ofAdd ((b.equivFun.symm c : deRhamCohomology J M 1) :
        deRhamCohomology J M 1 ⧸ fluxGroup σ) := by
    rw [map_list_prod, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn,
      Module.Basis.equivFun_symm_apply, QuotientAddGroup.mk_sum, ofAdd_sum]
    simp only [Function.comp_apply, endpointFlux_flowFinal, hY]
  -- The map `c ↦ [flux(φ) + ∑ i, c i b i]` is open.
  have hopen (e : deRhamCohomology J M 1 ⧸ fluxGroup σ) :
      IsOpenMap fun c ↦ Multiplicative.ofAdd
        (e + ((b.equivFun.symm c : deRhamCohomology J M 1) :
          deRhamCohomology J M 1 ⧸ fluxGroup σ)) :=
    isOpenMap_ofAdd.comp ((isOpenMap_add_left e).comp (QuotientAddGroup.isOpenMap_coe.comp
      b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.isOpenMap))
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨φ, hφU, rfl⟩
  -- The maps `φ * ψ c` lie in `U` for `c` in an open neighbourhood `W` of `0`.
  have hW : IsOpen ((fun c ↦ φ * ψ c) ⁻¹' U) := by
    refine hU.preimage (continuous_induced_rng.2 ?_)
    simp only [Function.comp_def, Subgroup.coe_mul]
    exact continuous_const.mul hψ
  have hflux (c) : endpointFlux σ (φ * ψ c) = Multiplicative.ofAdd
      (Multiplicative.toAdd (endpointFlux σ φ) + ((b.equivFun.symm c : deRhamCohomology J M 1) :
        deRhamCohomology J M 1 ⧸ fluxGroup σ)) := by
    rw [map_mul, hψflux, ofAdd_add, ofAdd_toAdd]
  refine mem_of_superset ((hopen (Multiplicative.toAdd (endpointFlux σ φ)) _ hW).mem_nhds
    ⟨0, by simpa [hψ₀] using hφU, by simp⟩) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨φ * ψ c, hc, hflux c⟩

/-- **The flux isomorphism is an open map.** On a compact Hausdorff boundaryless
finite-dimensional manifold with a symplectic form `σ`, the isomorphism
`G_σ ⧸ Ham(M, σ) ≃* H¹_dR(M) / Γ_σ` induced by the endpoint flux is open, for the quotient
topology induced from the `C^∞` topology on `G_σ`, any Hausdorff topological vector space structure
on `H¹_dR(M)`, and the quotient topology on `H¹_dR(M) / Γ_σ`. So its inverse is continuous. -/
theorem isOpenMap_quotientHamiltonianGroupEquiv (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    IsOpenMap (quotientHamiltonianGroupEquiv σ hσ) := by
  intro U hU
  have hcomp : (quotientHamiltonianGroupEquiv σ hσ) ∘ QuotientGroup.mk = endpointFlux σ :=
    funext (quotientHamiltonianGroupEquiv_mk σ hσ)
  rw [← Set.image_preimage_eq U QuotientGroup.mk_surjective, Set.image_image]
  simp only [← Function.comp_apply (f := quotientHamiltonianGroupEquiv σ hσ), hcomp]
  exact isOpenMap_endpointFlux hσ _ (hU.preimage QuotientGroup.continuous_mk)

end TauCeti
