/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Relative
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Admissible.Contractible

/-!
# Block structures of a symplectic suspension relative to parameter faces and spatial regions

Let `φ` be a diffeomorphism of a finite-dimensional manifold `M` preserving a nondegenerate
two-form `σ`, let `Y_φ` be its smooth mapping torus, and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry
`Ω = ds ∧ dt + σ_v`. Fix `n ≤ ∞`. The block `C^n` almost complex structures on `X_φ` with
`ω_v`-compatible vertical part (`TauCeti.SmoothMappingTorus.compatibleBlockStructures`) act as an
`ω_v`-compatible complex structure on the vertical bundle `V`, send `∂_s` to the suspension field
`T` and `T` to `-∂_s`. With the `C^n` topology on almost complex structures they form a
contractible space
(`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_frameTopology`). This
file proves the relative forms of this statement, for prescriptions on closed regions of `X_φ`
and on closed faces of a parameter space.

Two block structures agree at a point of `X_φ` exactly when their vertical parts do
(`TauCeti.SmoothMappingTorus.blockOfCompatible_apply_inj`), and taking block structures is a
homeomorphism onto the block structures for the `C^n` topologies
(`TauCeti.SmoothMappingTorus.blockOfCompatibleHomeomorph`). So the Cayley
homotopies of complex structures on `V` relative to parameters and to regions of the base
(`TauCeti.Bundle.compatibleCayleyHomotopy`) carry over to block structures:

* **Spatial regions.** For a block structure `J₁` with `ω_v`-compatible vertical part and any set
  `C ⊆ X_φ`, for instance an open neighbourhood of a closed region on which the structure is
  prescribed, the block structures with `ω_v`-compatible vertical part that agree with `J₁` on `C`
  form a contractible space
  (`TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_eqOn_frameTopology`).
* **Parameter faces.** Two continuous families `f`, `g` of such block structures over a parameter
  space `X` are joined by a homotopy through such block structures which is stationary at every
  parameter `p` with `f p = g p`, for instance on a closed face of `X` on which both families take
  the prescribed values, and which keeps at every time the common value of `f p` and `g p` at each
  point of `X_φ` where they agree
  (`TauCeti.SmoothMappingTorus.exists_homotopyRel_compatibleBlockStructures`).

The homotopy statement concerns families that are continuous into the `C^n` topology. The cutoff
construction (`TauCeti.SmoothMappingTorus.exists_suspensionAlmostComplexStructure_eqOn`) produces
jointly smooth families with values prescribed on closed regions and faces; this file does not
show that such families are continuous into the `C^n` topology, so it does not apply to them
directly. No `φ`-invariant structure, no σ-compactness and no compactness of `M` is used.

## Main results

* `TauCeti.SmoothMappingTorus.contractibleSpace_compatibleBlockStructures_eqOn_frameTopology`: the
  block structures with `ω_v`-compatible vertical part agreeing with a given one on a set form a
  contractible space.
* `TauCeti.SmoothMappingTorus.exists_homotopyRel_compatibleBlockStructures`: two continuous
  families of such block structures are homotopic through such block structures relative to the
  parameters where they agree, keeping their common values on `X_φ`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Sections 2.6 and 4.1 (contractibility of spaces of compatible complex
  structures, and compatible structures with prescribed values on a closed set).
* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  symplectic mapping tori).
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

variable {κ : Type*}
  (e' : κ → Trivialization ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
    (π ((ℝ × (ℝ × E)) →L[ℝ] (ℝ × (ℝ × E)))
      (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q →L[ℝ]
          TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → TopologicalSpace.Opens (UnitAddCircle × SmoothMappingTorus φ))
  (hU' : ∀ j, (U' j : Set (UnitAddCircle × SmoothMappingTorus φ)) ⊆ (e' j).baseSet)

/-- **Block structures with prescribed values form a contractible space.** Let `σ` be a
nondegenerate two-form preserved by `φ`, let `n ≤ ∞`, and let `J₁` be a block `C^n` almost complex
structure on `X_φ` with `ω_v`-compatible vertical part. For every set `C ⊆ X_φ`, the block `C^n`
almost complex structures with `ω_v`-compatible vertical part which agree with `J₁` on `C` form a
contractible space for the `C^n` topology of any covering frame system of the tangent
endomorphism bundle of `X_φ`. -/
theorem contractibleSpace_compatibleBlockStructures_eqOn_frameTopology (hσn : σ.IsNondegenerate)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) (J₁ : compatibleBlockStructures (hσ := hσ) φ n hσn)
    (C : Set (UnitAddCircle × SmoothMappingTorus φ)) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ContractibleSpace {J ∈ compatibleBlockStructures (hσ := hσ) φ n hσn |
      ∀ q ∈ C, J q = (J₁ : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
        (UnitAddCircle × SmoothMappingTorus φ)) q} := by
  intro _
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  let Φ := blockOfCompatibleHomeomorph (hσ := hσ) (n := n) e₀ U₀ hU₀ e' U' hU' hσn hcover hcover'
  -- The vertical structures agreeing with the vertical part of `J₁` on `C` form a contractible
  -- space, and taking block structures identifies it with the given space.
  have := Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology e₀ U₀ hU₀ hcover
    (Φ.symm J₁) C
  have hΦ (S) : (Φ S : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn S :=
    coe_blockOfCompatibleHomeomorph_apply e₀ U₀ hU₀ e' U' hU' hσn hcover hcover' S
  have hJ₁ : (J₁ : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn (Φ.symm J₁) :=
    (blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn hcover
      hcover' J₁).symm
  let g := fun S : {S ∈ Bundle.compatibleComplexStructures (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (Fin (finrank ℝ E) → ℝ) n (fun q ↦ SmoothTwoForm.restrictSymplecticForm
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q _
        (nondegenerate_restrict_bilinFormAt_mpullback_snd_fiberForm hσn q)) |
      ∀ q ∈ C, S q = (Φ.symm J₁ : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
        (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
        fun q : UnitAddCircle × SmoothMappingTorus φ ↦
          suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) q} ↦
    (Φ (Set.inclusion (Set.sep_subset _ _) S) : ContMDiffAlmostComplexStructure
      (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n (UnitAddCircle × SmoothMappingTorus φ))
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp
    (Φ.isEmbedding.comp (Topology.IsEmbedding.inclusion (Set.sep_subset _ _)))
  have hrange : range g = {J ∈ compatibleBlockStructures (hσ := hσ) φ n hσn |
      ∀ q ∈ C, J q = (J₁ : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
        (UnitAddCircle × SmoothMappingTorus φ)) q} := by
    ext J
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨(Φ _).property, fun q hq ↦ ?_⟩
      dsimp only [g]
      rw [hΦ, hJ₁]
      exact blockOfCompatible_apply_inj.2 (S.property.2 q hq)
    · rintro ⟨hJ, hJC⟩
      have hS (q) (hq : q ∈ C) : blockOfCompatible φ hσn (Φ.symm ⟨J, hJ⟩) q =
          blockOfCompatible φ hσn (Φ.symm J₁) q := by
        rw [← hJ₁, blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn
          hcover hcover']
        exact hJC q hq
      exact ⟨⟨Φ.symm ⟨J, hJ⟩, (Φ.symm ⟨J, hJ⟩).property, fun q hq ↦
        blockOfCompatible_apply_inj.1 (hS q hq)⟩, congrArg Subtype.val (Φ.apply_symm_apply ⟨J, hJ⟩)⟩
  rw [← hrange]
  exact hg.toHomeomorph.symm.contractibleSpace

variable {X : Type*} [TopologicalSpace X]

/-- **Families of block structures are homotopic relative to faces and regions.** Let `σ` be a
nondegenerate two-form preserved by `φ` and let `n ≤ ∞`. For the `C^n` topology of any covering
frame system of the tangent endomorphism bundle of `X_φ`, any two continuous families `f`, `g`
over `X` of block `C^n` almost complex structures with `ω_v`-compatible vertical part are joined by
a homotopy through such block structures which is stationary at every parameter `p` with
`f p = g p`, and which at every time and parameter `p` agrees with `f p` at each point of `X_φ`
where `f p` and `g p` agree. -/
theorem exists_homotopyRel_compatibleBlockStructures (hσn : σ.IsNondegenerate)
    (hcover' : ∀ q, ∃ j, q ∈ U' j) :
    let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e' U' hU'
    ∀ f g : C(X, compatibleBlockStructures (hσ := hσ) φ n hσn),
      ∃ H : f.HomotopyRel g {p | f p = g p}, ∀ t p q,
        (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q =
          (g p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q →
        (H (t, p) : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q =
          (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
            (UnitAddCircle × SmoothMappingTorus φ)) q := by
  intro _ f g
  -- Give the `C^n` sections of `End(V)` the compact derivative topology of a covering frame
  -- system, such as the trivialization atlas.
  obtain ⟨e₀, _, U₀, hU₀, hcover⟩ := ContMDiffSection.exists_covering_frames
    ((Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ))
    (fun q : UnitAddCircle × SmoothMappingTorus φ ↦
      suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q)
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) (n := n) e₀ U₀ hU₀
  -- Taking block structures identifies the compatible structures on `V` with the block structures;
  -- run the Cayley homotopy between the vertical parts of the two families and carry it back.
  let Φ := blockOfCompatibleHomeomorph (hσ := hσ) (n := n) e₀ U₀ hU₀ e' U' hU' hσn hcover hcover'
  have hΦ (S) : (Φ S : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn S :=
    coe_blockOfCompatibleHomeomorph_apply e₀ U₀ hU₀ e' U' hU' hσn hcover hcover' S
  let H := Bundle.compatibleCayleyHomotopy e₀ U₀ hU₀ hcover
    (Φ.symm.toContinuousMap.comp f) (Φ.symm.toContinuousMap.comp g)
  have hset : {p | ((Φ.symm.toContinuousMap.comp f) p : Cₛ^n⟮𝓘(ℝ).prod (𝓘(ℝ).prod I);
      (Fin (finrank ℝ E) → ℝ) →L[ℝ] (Fin (finrank ℝ E) → ℝ),
      fun q : UnitAddCircle × SmoothMappingTorus φ ↦
        suspensionVerticalSubspace φ q →L[ℝ] suspensionVerticalSubspace φ q⟯) =
      (Φ.symm.toContinuousMap.comp g) p} = {p | f p = g p} := by
    ext p
    exact Subtype.val_inj.trans Φ.symm.injective.eq_iff
  rw [← hset]
  let H' := (H.compContinuousMap Φ.toContinuousMap).cast
    (ContinuousMap.ext fun p ↦ Φ.apply_symm_apply (f p))
    (ContinuousMap.ext fun p ↦ Φ.apply_symm_apply (g p))
  have hH' (x) : H' x = Φ (H x) :=
    (ContinuousMap.HomotopyRel.cast_apply _ _ _ x).trans
      (ContinuousMap.HomotopyRel.compContinuousMap_apply _ _ x)
  refine ⟨H', fun t p q hpq ↦ ?_⟩
  -- At a point where `f p` and `g p` agree, so do their vertical parts, and the Cayley homotopy
  -- keeps that common value.
  have hf : (f p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn (Φ.symm (f p)) :=
    (blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn hcover
      hcover' (f p)).symm
  have hg : (g p : ContMDiffAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (UnitAddCircle × SmoothMappingTorus φ)) = blockOfCompatible φ hσn (Φ.symm (g p)) :=
    (blockOfCompatible_blockOfCompatibleHomeomorph_symm_apply e₀ U₀ hU₀ e' U' hU' hσn hcover
      hcover' (g p)).symm
  rw [hf, hg, blockOfCompatible_apply_inj] at hpq
  rw [hH', hΦ, hf]
  exact blockOfCompatible_apply_inj.2 (Bundle.compatibleCayleyHomotopy_apply_of_eq e₀ U₀ hU₀
    hcover (Φ.symm.toContinuousMap.comp f) (Φ.symm.toContinuousMap.comp g) t p hpq)

end TauCeti.SmoothMappingTorus
