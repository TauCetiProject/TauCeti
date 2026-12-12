/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Admissible.Basic

/-!
# The block almost complex structures of a symplectic suspension form a contractible space

Let `φ` be a diffeomorphism of a σ-compact finite-dimensional manifold `M` preserving a
nondegenerate two-form `σ`, let `Y_φ` be its smooth mapping torus, and let `X_φ = (ℝ / ℤ)_s × Y_φ`
carry `Ω = ds ∧ dt + σ_v`. The vertical bundle `V` of `X_φ`
(`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`) is a smooth vector bundle on which the
pulled back fiber form `ω_v` restricts to a smooth field of symplectic forms
(`TauCeti.SmoothMappingTorus.nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm`). Fix
`n ≤ ∞`.

**The vertical structures.** By the Cayley contraction of complex structures on symplectic vector
bundles (`TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_frameTopology`), the `C^n`
complex structures on `V` compatible with `ω_v` form a contractible space for the compact
derivative topology of `C^n` sections of `End(V)`, and so do those tamed by `ω_v` (in
`TauCeti.SmoothMappingTorus`,
`contractibleSpace_compatibleComplexStructures_suspensionVertical_frameTopology` and
`contractibleSpace_tameComplexStructures_suspensionVertical_frameTopology`).

**The block structures.** A complex structure `J` on `V` given by a `C^n` section has a block
`C^n` almost complex structure `J_X` on `X_φ`, acting as `J` on `V` and sending `∂_s` to the
suspension field `T` (`TauCeti.SmoothMappingTorus.blockContMDiffAlmostComplexStructure`). The
block structures of the `ω_v`-compatible `C^n` complex structures on `V` form the set
`TauCeti.SmoothMappingTorus.compatibleBlockStructures φ n hσn` of `C^n` almost complex structures
on `X_φ`. They are the `C^n` counterparts of the smooth block structures
`TauCeti.SmoothMappingTorus.blockAlmostComplexStructure`, which are the smooth almost complex
structures sending `∂_s` to `T` and preserving `V`
(`TauCeti.SmoothMappingTorus.eq_blockAlmostComplexStructure_iff`) and are `Ω`-compatible exactly
when their vertical part is `ω_v`-compatible
(`TauCeti.SmoothMappingTorus.compatible_suspensionForm_blockAlmostComplexStructure_iff`): the
analogues on `X_φ` of the admissible almost complex structures of Hutchings and Sullivan. Since
`J ↦ J_X` is a homeomorphism onto its image for the `C^n` topologies
(`TauCeti.SmoothMappingTorus.isEmbedding_blockOfCompatible_frameTopology`), the set of block
structures is contractible for the `C^n` topology on `C^n` almost complex structures on `X_φ`
(`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_frameTopology`). Every
smooth almost complex structure sending `∂_s` to `T`, preserving `V` and compatible with `Ω` is,
at every regularity `n`, one of these block structures
(`TauCeti.SmoothMappingTorus.toContMDiff_mem_compatibleBlockStructures`). So
choices of such structures can always be joined, and families of them deformed to a given one,
through block structures with `ω_v`-compatible vertical part, continuously in every `C^n` topology.

**Prescribed values.** The relative version holds on any set `C ⊆ X_φ`, such as a closed region
carrying prescribed data. A block section at `q` is determined by its vertical part at `q`
(`TauCeti.SmoothMappingTorus.blockSection_apply_inj`), and the Cayley contraction of `V`
centred at a compatible structure keeps the values where a structure agrees with the centre
(`TauCeti.Bundle.tameCayleyContraction_apply_of_apply_eq`), so the compatible structures on `V`
agreeing with the centre on `C` form a contractible space
(`TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology`). So for a
block structure `J₀` with `ω_v`-compatible vertical part, the block structures with
`ω_v`-compatible vertical part agreeing with `J₀` on `C` form a contractible space
(`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_eqOn_frameTopology`),
without σ-compactness of `M`.

## Main definitions

* `TauCeti.SmoothMappingTorus.compatibleBlockStructures φ n hσn`: the block `C^n` almost complex
  structures on `X_φ` of the `ω_v`-compatible `C^n` complex structures on `V`.
* `TauCeti.SmoothMappingTorus.blockOfCompatibleHomeomorph`: taking block structures, as a
  homeomorphism from the `ω_v`-compatible `C^n` complex structures on `V` onto these block
  structures.

## Main results

* In `TauCeti.SmoothMappingTorus`,
  `contractibleSpace_tameComplexStructures_suspensionVertical_frameTopology` and
  `contractibleSpace_compatibleComplexStructures_suspensionVertical_frameTopology`: the `ω_v`-tame
  and the `ω_v`-compatible `C^n` complex structures on `V` form contractible spaces.
* `TauCeti.SmoothMappingTorus.toContMDiff_mem_compatibleBlockStructures`: a smooth almost complex
  structure sending `∂_s` to `T`, preserving `V` and compatible with `Ω` is such a block structure.
* `TauCeti.SmoothMappingTorus.blockOfCompatible_apply_inj`: two block structures agree at a point
  exactly when their vertical parts do.
* `TauCeti.SmoothMappingTorus.isEmbedding_blockOfCompatible_frameTopology`: taking block
  structures is an embedding for the `C^n` topologies.
* `TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_frameTopology`: the
  block structures with `ω_v`-compatible vertical part form a contractible space for the `C^n`
  topology.
* `TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_eqOn_frameTopology`: the
  same for the block structures agreeing with a given one on a set `C ⊆ X_φ`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (compatible complex structures on symplectic vector bundles).
-/

public noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {n : ℕ∞}

attribute [local instance] instFiberBundleSuspensionVerticalSubspace
  instVectorBundleSuspensionVerticalSubspace instIsManifoldTopAddOne
  instContMDiffVectorBundleSuspensionVerticalSubspace

variable {ι κ : Type*}
  (e : ι → Trivialization ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (π ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU : ∀ i, (U i : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e i).baseSet)
  (e' : κ → Trivialization ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
    (π ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU' : ∀ j, (U' j : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e' j).baseSet)

/-! ### Complex structures on the vertical bundle -/

section Vertical

/-- The restriction of `ω_v` to the vertical bundle `V` is a smooth section of the bundle of
bilinear forms on `V`. -/
private theorem contMDiff_restrictFlat_mpullback_snd_fiberForm :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod
        𝓘(ℝ, (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ) →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ) →L[ℝ] ℝ)
        (E := fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q →L[ℝ] ℝ) q
        (SmoothTwoForm.restrictFlat (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
          (suspensionVerticalSubspace φ) q)) :=
  SmoothTwoForm.contMDiff_restrictFlat
    (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
    (isContMDiffDistribution_suspensionVerticalSubspace φ (m := ∞) (by simp))

variable [SigmaCompactSpace M]

/-- **The `ω_v`-tame complex structures on the vertical bundle form a contractible space.** For a
nondegenerate two-form `σ` preserved by `φ` on a σ-compact manifold, the `C^n` complex structures on
the vertical bundle `V` of `X_φ` tamed by the restriction of `ω_v` form a contractible space for the
compact derivative topology of any covering frame system of `End(V)`. -/
theorem contractibleSpace_tameComplexStructures_suspensionVertical_frameTopology
    (hσn : σ.IsNondegenerate) (hcover : ∀ q, ∃ i, q ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    ContractibleSpace (Bundle.tameComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)) :=
  Bundle.contractibleSpace_tameComplexStructures_frameTopology e U hU
    (contMDiff_restrictFlat_mpullback_snd_fiberForm (hσ := hσ)) (fun _ _ _ ↦ by simp) hcover

/-- **The `ω_v`-compatible complex structures on the vertical bundle form a contractible space.**
For a nondegenerate two-form `σ` preserved by `φ` on a σ-compact manifold, the `C^n` complex
structures on the vertical bundle `V` of `X_φ` compatible with the restriction of `ω_v` form a
contractible space for the compact derivative topology of any covering frame system of `End(V)`. -/
theorem contractibleSpace_compatibleComplexStructures_suspensionVertical_frameTopology
    (hσn : σ.IsNondegenerate) (hcover : ∀ q, ∃ i, q ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    ContractibleSpace (Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)) :=
  Bundle.contractibleSpace_compatibleComplexStructures_frameTopology e U hU
    (contMDiff_restrictFlat_mpullback_snd_fiberForm (hσ := hσ)) (fun _ _ _ ↦ by simp) hcover

end Vertical

/-! ### Block structures with compatible vertical part -/

variable (φ n) in
/-- The block `C^n` almost complex structures on `X_φ` of the `C^n` complex structures on the
vertical bundle `V` compatible with `ω_v`: the `C^n` almost complex structures whose endomorphism
section is the block section `S_X` of such a structure `S`. -/
def compatibleBlockStructures (hσn : σ.IsNondegenerate) :
    Set (ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) :=
  {J | ∃ S ∈ Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)),
    J.toEndomorphism = blockSection φ S}

/-- The defining characterization of the block structures with compatible vertical part. -/
theorem mem_compatibleBlockStructures_iff {hσn : σ.IsNondegenerate}
    {J : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)} :
    J ∈ compatibleBlockStructures (hσ := hσ) φ n hσn ↔
      ∃ S ∈ Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
          (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
            (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
            (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)),
        J.toEndomorphism = blockSection φ S :=
  Iff.rfl

/-- **Smooth block structures compatible with `Ω` have compatible vertical part.** Let `σ` be
nondegenerate. A smooth almost complex structure `J` on `X_φ` which sends `∂_s` to the suspension
vector field `T`, preserves the vertical bundle `V` and is compatible with `Ω = ds ∧ dt + σ_v`,
viewed as a `C^n` almost complex structure, is the block structure of an `ω_v`-compatible `C^n`
complex structure on `V`. -/
theorem toContMDiff_mem_compatibleBlockStructures (hσn : σ.IsNondegenerate)
    {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ q ξ, ξ ∈ suspensionVerticalSubspace φ q → J q ξ ∈ suspensionVerticalSubspace φ q)
    (hc : (suspensionForm φ σ hσ).Compatible J) :
    J.toContMDiff n ∈ compatibleBlockStructures (hσ := hσ) φ n hσn := by
  obtain ⟨S, hS⟩ := (exists_eq_blockSection_iff (J.toContMDiff n).toEndomorphism).2 <| by
    simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
    exact ⟨hs, fun q ↦ apply_symm_zero_timeVectorField (hs q), hV⟩
  -- The vertical part `S` acts as `J` on vertical vectors.
  have hSJ (q : UnitAddCircle × SmoothMappingTorus φ) (v : suspensionVerticalSubspace φ q) :
      (S q v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) = J q v := by
    rw [← blockSection_apply_of_mem S q v.property, ← hS]
    exact J.toContMDiff_apply n q v
  let K : Bundle.ContinuousComplexStructure (Fin (finrank ℝ E) → ℝ)
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦ suspensionVerticalSubspace φ q) :=
    { toFun := fun q ↦ S q
      comp_self := fun q ↦ ContinuousLinearMap.ext fun v ↦ Subtype.ext <| by
        rw [ContinuousLinearMap.comp_apply, hSJ, hSJ, SmoothAlmostComplexStructure.apply_apply]
        rfl
      continuous := S.contMDiff.continuous }
  refine ⟨S, Bundle.mem_compatibleComplexStructures (J := K) (fun _ ↦ rfl) fun q ↦ ?_, hS⟩
  -- On vertical vectors `Ω` is `ω_v`, so the compatibility of `J` with `Ω` restricts to `V`.
  simp only [SymplecticForm.compatible_iff, SymplecticForm.invariant_iff, SymplecticForm.Tames,
    SmoothTwoForm.restrictSymplecticForm_apply,
    Bundle.ContinuousComplexStructure.almostComplexStructureAt_apply]
  refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
  · have h := SmoothTwoForm.invariant_iff.1 hc.invariant q v w
    rwa [← hSJ q v, ← hSJ q w,
      eval₂_suspensionForm_of_mem_suspensionVerticalSubspace (S q v).property (S q w).property,
      eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property w.property] at h
  · have h := SmoothTwoForm.tames_iff.1 hc.tames q v (by simpa using hv)
    rwa [← hSJ q v,
      eval₂_suspensionForm_of_mem_suspensionVerticalSubspace v.property (S q v).property] at h

variable (φ) in
/-- The block `C^n` almost complex structure of an `ω_v`-compatible `C^n` complex structure on the
vertical bundle. -/
def blockOfCompatible (hσn : σ.IsNondegenerate)
    (S : Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q))) :
    ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ) :=
  blockContMDiffAlmostComplexStructure φ
    (Bundle.tameComplexStructures.complexStructure
      ⟨S.val, Bundle.compatibleComplexStructures_subset_tameComplexStructures S.property⟩) S.val
    (Bundle.tameComplexStructures.apply_eq
      ⟨S.val, Bundle.compatibleComplexStructures_subset_tameComplexStructures S.property⟩)

/-- The endomorphism section of the block structure of `S` is the block section of `S`. -/
@[simp]
theorem blockOfCompatible_toEndomorphism (hσn : σ.IsNondegenerate)
    (S : Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q))) :
    (blockOfCompatible φ hσn S).toEndomorphism = blockSection φ S :=
  blockContMDiffAlmostComplexStructure_toEndomorphism _ _ _

/-- The block structures with compatible vertical part are the block structures of the compatible
complex structures on the vertical bundle. -/
theorem range_blockOfCompatible (hσn : σ.IsNondegenerate) :
    range (blockOfCompatible (n := n) (hσ := hσ) φ hσn) =
      compatibleBlockStructures (hσ := hσ) φ n hσn := by
  ext J
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S, S.property, blockOfCompatible_toEndomorphism hσn S⟩
  · rintro ⟨S, hS, hJ⟩
    exact ⟨⟨S, hS⟩, ContMDiffAlmostComplexStructure.toEndomorphism_injective
      ((blockOfCompatible_toEndomorphism hσn ⟨S, hS⟩).trans hJ.symm)⟩

/-- **Block structures agree at a point exactly when their vertical parts do.** The block
structures of two `ω_v`-compatible complex structures on `V` agree at a point of `X_φ` exactly
when the complex structures do. -/
theorem blockOfCompatible_apply_inj {hσn : σ.IsNondegenerate}
    {S S' : Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q))}
    {q : UnitAddCircle × SmoothMappingTorus φ} :
    blockOfCompatible φ hσn S q = blockOfCompatible φ hσn S' q ↔
      (S : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I); (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
        fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) q =
        (S' : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
          (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
          fun q : UnitAddCircle × SmoothMappingTorus φ ↦
            suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) q := by
  simp only [blockOfCompatible_toEndomorphism, DFunLike.coe_fn_eq, blockSection_apply_inj]

/-- **Taking block structures is an embedding.** For `n ≤ ∞` and covering frame systems of the
endomorphism bundles of `V` and of `T X_φ`, the map sending an `ω_v`-compatible `C^n` complex
structure on `V` to its block `C^n` almost complex structure on `X_φ` is an embedding for the
compact derivative topology of `C^n` sections of `End(V)` and the `C^n` topology on almost
complex structures. -/
theorem isEmbedding_blockOfCompatible_frameTopology (hσn : σ.IsNondegenerate)
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    Topology.IsEmbedding (blockOfCompatible (n := n) (hσ := hσ) φ hσn) := by
  intro _ _
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e' U' hU'
  -- After the endomorphism section, the map is the block section of the underlying section, a
  -- closed embedding, restricted to a subspace.
  refine (ContMDiffAlmostComplexStructure.isEmbedding_toEndomorphism_frameTopology e' U'
    hU').of_comp_iff.1 ?_
  have heq : ContMDiffAlmostComplexStructure.toEndomorphism ∘
      blockOfCompatible (n := n) (hσ := hσ) φ hσn = blockSection φ ∘ Subtype.val :=
    funext (blockOfCompatible_toEndomorphism hσn)
  rw [heq]
  exact (isClosedEmbedding_blockSection_frameTopology e U hU e' U' hU' hcover
    hcover').isEmbedding.comp .subtypeVal

/-- **Block structures with prescribed values form a contractible space.** Let `σ` be a
nondegenerate two-form preserved by `φ`, let `J₀` be a block `C^n` almost complex structure on
`X_φ` with `ω_v`-compatible vertical part, and let `C ⊆ X_φ` be any set, for instance a closed
region on which `J₀` carries prescribed data. The block `C^n` almost complex structures on `X_φ`
with `ω_v`-compatible vertical part which agree with `J₀` on `C` form a contractible space for the
`C^n` topology on `C^n` almost complex structures. Here `M` need not be σ-compact. -/
theorem contractibleSpace_compatibleBlockStructures_eqOn_frameTopology (hσn : σ.IsNondegenerate)
    {J₀ : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)}
    (hJ₀ : J₀ ∈ compatibleBlockStructures (hσ := hσ) φ n hσn)
    (C : Set (UnitAddCircle × SmoothMappingTorus φ)) (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ContractibleSpace {J ∈ compatibleBlockStructures (hσ := hσ) φ n hσn |
      ∀ q ∈ C, J.toEndomorphism q = J₀.toEndomorphism q} := by
  intro _
  obtain ⟨S₀, hS₀, hJ₀S⟩ := hJ₀
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  have := Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology e₀ U₀ hU₀ hS₀ C
    hcover
  -- The prescribed block structures are the block structures of the compatible structures on
  -- `V` agreeing with `S₀` on `C`, since a block section at `q` is determined by its value on `V`.
  have hrange : range (blockOfCompatible (n := n) (hσ := hσ) φ hσn ∘
      inclusion (sep_subset _ fun S ↦ ∀ q ∈ C, S q = S₀ q)) =
      {J ∈ compatibleBlockStructures (hσ := hσ) φ n hσn |
        ∀ q ∈ C, J.toEndomorphism q = J₀.toEndomorphism q} := by
    ext J
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨range_blockOfCompatible hσn ▸ mem_range_self _, fun q hq ↦ ?_⟩
      simpa [hJ₀S] using S.property.2 q hq
    · rintro ⟨hJ, hC⟩
      rw [← range_blockOfCompatible hσn] at hJ
      obtain ⟨S, rfl⟩ := hJ
      exact ⟨⟨S, S.property, fun q hq ↦ by simpa [hJ₀S] using hC q hq⟩, rfl⟩
  rw [← hrange]
  exact (((isEmbedding_blockOfCompatible_frameTopology e₀ U₀ hU₀ e' U' hU' hσn hcover
    hcover').comp (.inclusion (sep_subset _ _))).toHomeomorph).symm.contractibleSpace

/-- **Taking block structures is a homeomorphism onto the block structures.** For `n ≤ ∞` and
covering frame systems of the endomorphism bundles of `V` and of `T X_φ`, the map sending an
`ω_v`-compatible `C^n` complex structure on `V` to its block `C^n` almost complex structure on
`X_φ` (`TauCeti.SmoothMappingTorus.blockOfCompatible`) is a homeomorphism onto the block
structures with `ω_v`-compatible vertical part, for the compact derivative topology of `C^n`
sections of `End(V)` and the `C^n` topology on almost complex structures. -/
def blockOfCompatibleHomeomorph (hσn : σ.IsNondegenerate) (hcover : ∀ q, ∃ i, q ∈ U i)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
          (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
          (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)) ≃ₜ
      compatibleBlockStructures (hσ := hσ) φ n hσn :=
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
  (isEmbedding_blockOfCompatible_frameTopology e U hU e' U' hU' hσn hcover
    hcover').toHomeomorph.trans (Homeomorph.setCongr (range_blockOfCompatible hσn))

/-- The homeomorphism `blockOfCompatibleHomeomorph` sends a compatible complex structure on `V`
to its block structure. -/
@[simp]
theorem coe_blockOfCompatibleHomeomorph_apply (hσn : σ.IsNondegenerate)
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j)
    (S : Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q))) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    (blockOfCompatibleHomeomorph e U hU e' U' hU' hσn hcover hcover' S :
        ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
          (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn S := by
  intro _ _
  simp [blockOfCompatibleHomeomorph, Homeomorph.setCongr]

/-- The block structure of the inverse image of `J` under `blockOfCompatibleHomeomorph` is `J`. -/
@[simp]
theorem blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply (hσn : σ.IsNondegenerate)
    (hcover : ∀ q, ∃ i, q ∈ U i) (hcover' : ∀ q, ∃ j, q ∈ U' j)
    (J : compatibleBlockStructures (hσ := hσ) φ n hσn) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e U hU
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    blockOfCompatible φ hσn ((blockOfCompatibleHomeomorph e U hU e' U' hU' hσn hcover
        hcover').symm J) =
      (J : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
        (UnitAddCircle × SmoothMappingTorus φ)) := by
  intro _ _
  rw [← coe_blockOfCompatibleHomeomorph_apply e U hU e' U' hU' hσn hcover hcover',
    Homeomorph.apply_symm_apply]

variable [SigmaCompactSpace M]

/-- **The block structures with compatible vertical part form a contractible space.** For a
nondegenerate two-form `σ` preserved by `φ` on a σ-compact manifold, `n ≤ ∞` and a covering frame
system of the tangent endomorphism bundle of `X_φ`, the block `C^n` almost complex structures on
`X_φ` of the `ω_v`-compatible `C^n` complex structures on the vertical bundle `V` form a
contractible space for the `C^n` topology on `C^n` almost complex structures. -/
theorem contractibleSpace_compatibleBlockStructures_frameTopology (hσn : σ.IsNondegenerate)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ContractibleSpace (compatibleBlockStructures (hσ := hσ) φ n hσn) := by
  intro _
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  have := contractibleSpace_compatibleComplexStructures_suspensionVertical_frameTopology
    (hσ := hσ) (n := n) e₀ U₀ hU₀ hσn hcover
  exact (blockOfCompatibleHomeomorph e₀ U₀ hU₀ e' U' hU' hσn hcover
    hcover').symm.contractibleSpace

end TauCeti.SmoothMappingTorus
