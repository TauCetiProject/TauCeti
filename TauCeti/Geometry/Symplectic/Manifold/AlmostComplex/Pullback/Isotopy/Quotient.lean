/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Isotopy.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Topology

/-!
# The smooth almost complex isotopy quotient of an oriented surface

A diffeomorphism smoothly ambient isotopic to the identity preserves the surface orientation.
Its pullback homeomorphism therefore restricts to the subtype of orientation-compatible smooth
almost complex structures. For the topology of a covering frame system, the quotient projection
is open because the saturation of an open subset is the union of its images under these
homeomorphisms. It is continuous for the quotient topology.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.pullbackOrientationCompatibleHomeomorph` is the restricted
  pullback homeomorphism for a fixed orientation-preserving diffeomorphism.
* `TauCeti.Manifold.Orientation.AlmostComplexIsotopyQuotient` is the quotient of the
  orientation-compatible locus by the native smooth isotopy pullback relation.
* `TauCeti.Manifold.Orientation.isOpenQuotientMap_almostComplexIsotopyQuotientMk` gives openness
  and continuity of the projection.

## References

* An analogous saturation argument for a mapping class group quotient appears in
  [OriginalModuliTopologyProof.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliTopologyProof.lean#L31-L64).
-/

public noncomputable section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : Manifold.Orientation I M (Fin 2))

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

namespace SmoothAlmostComplexStructure

/-- Pullback by an orientation-preserving smooth self-diffeomorphism is a homeomorphism of
the orientation-compatible locus in the covering-frame topology. -/
def pullbackOrientationCompatibleHomeomorph (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : M ≃ₘ⟮I, I⟯ M) (hf : ∀ x, o.IsOrientationPreservingAt o f x) :
    let _ := frameTopology e U hU
    OrientationCompatible o ≃ₜ OrientationCompatible o := by
  let _ := frameTopology e U hU
  let F := (isHomeomorph_pullback_frameTopology e U hU e U hU hcover hcover f).homeomorph
  refine F.subtype fun J ↦ ?_
  simp only [F, IsHomeomorph.homeomorph_apply]
  refine ⟨fun hJ ↦ hJ.pullback f hf, fun hJ ↦ ?_⟩
  have hinv (x : M) : o.IsOrientationPreservingAt o f.symm x :=
    (hf (f.symm x)).diffeomorph_symm (by simp)
  simpa only [pullback_symm_pullback] using hJ.pullback f.symm hinv

/-- On underlying structures, the restricted homeomorphism applies the usual pullback. -/
@[simp]
theorem coe_pullbackOrientationCompatibleHomeomorph_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : M ≃ₘ⟮I, I⟯ M) (hf : ∀ x, o.IsOrientationPreservingAt o f x)
    (J : OrientationCompatible o) :
    let _ := frameTopology e U hU
    (pullbackOrientationCompatibleHomeomorph o e U hU hcover f hf J :
      SmoothAlmostComplexStructure I M) = J.val.pullback f := by
  let _ := frameTopology e U hU
  rw [pullbackOrientationCompatibleHomeomorph, Homeomorph.subtype_apply_coe,
    IsHomeomorph.homeomorph_apply]

end SmoothAlmostComplexStructure

namespace Manifold.Orientation

open SmoothAlmostComplexStructure

/-- The native smooth isotopy pullback setoid restricted to the orientation-compatible locus. -/
def almostComplexIsotopySetoid : Setoid (OrientationCompatible o) :=
  Setoid.comap Subtype.val (I.almostComplexIsotopySetoid M)

/-- The quotient of the orientation-compatible locus by the native smooth isotopy relation. -/
abbrev AlmostComplexIsotopyQuotient :=
  Quotient o.almostComplexIsotopySetoid

/-- Send an orientation-compatible smooth almost complex structure to its isotopy class. -/
abbrev almostComplexIsotopyQuotientMk : OrientationCompatible o → o.AlmostComplexIsotopyQuotient :=
  Quotient.mk o.almostComplexIsotopySetoid

/-- Two structures represent the same class precisely when one is the pullback of the other
along a smooth diffeomorphism ambient isotopic to the identity. -/
theorem almostComplexIsotopyQuotientMk_eq_iff {J K : OrientationCompatible o} :
    o.almostComplexIsotopyQuotientMk J = o.almostComplexIsotopyQuotientMk K ↔
      ∃ f : M ≃ₘ⟮I, I⟯ M,
        SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap ∧
          J.val.pullback f = K.val := by
  rw [Quotient.eq, almostComplexIsotopySetoid, Setoid.comap_rel]
  exact ModelWithCorners.almostComplexIsotopySetoid_r_iff

private theorem isOrientationPreservingAt_of_ambientIsotopic_refl {f : M ≃ₘ⟮I, I⟯ M}
    (hf : SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap)
    (x : M) : o.IsOrientationPreservingAt o f x := by
  obtain ⟨Φ, hΦ⟩ := smoothAmbientIsotopic_def.mp hf.symm
  have hfinal : ⇑Φ.final = f := funext fun y ↦ by
    simpa only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_refl, id_eq] using
      DFunLike.congr_fun hΦ y
  rw [← hfinal]
  exact Φ.isOrientationPreservingAt_final (by simp) o x

/-- In the topology induced by a covering frame system and the corresponding quotient topology,
the projection to the smooth almost complex isotopy quotient is open and continuous. -/
theorem isOpenQuotientMap_almostComplexIsotopyQuotientMk (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    IsOpenQuotientMap o.almostComplexIsotopyQuotientMk := by
  let _ := frameTopology e U hU
  have hquot : IsQuotientMap o.almostComplexIsotopyQuotientMk := isQuotientMap_quot_mk
  refine .of_isOpenMap_isQuotientMap (fun S hS ↦ ?_) hquot
  apply hquot.isOpen_preimage.mp
  let G := {f : M ≃ₘ⟮I, I⟯ M //
    SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap}
  let pullbackHomeomorph (f : G) :=
    pullbackOrientationCompatibleHomeomorph o e U hU hcover f.val
      (o.isOrientationPreservingAt_of_ambientIsotopic_refl f.prop)
  have hSat : o.almostComplexIsotopyQuotientMk ⁻¹' (o.almostComplexIsotopyQuotientMk '' S) =
      ⋃ f : G, pullbackHomeomorph f '' S := by
    ext K
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion,
      almostComplexIsotopyQuotientMk_eq_iff]
    constructor
    · rintro ⟨J, hJ, f, hf, hJK⟩
      refine ⟨⟨f, hf⟩, J, hJ, Subtype.ext ?_⟩
      simpa only [pullbackHomeomorph, coe_pullbackOrientationCompatibleHomeomorph_apply] using hJK
    · rintro ⟨f, J, hJ, rfl⟩
      refine ⟨J, hJ, f.val, f.prop, ?_⟩
      simp only [pullbackHomeomorph, coe_pullbackOrientationCompatibleHomeomorph_apply]
  rw [hSat]
  exact isOpen_iUnion fun f ↦ (pullbackHomeomorph f).isOpenMap S hS

end Manifold.Orientation

end TauCeti
