/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Isotopy.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Orientation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback.Topology

/-!
# Smooth almost complex isotopy quotients

In the topology of a covering frame system, the smooth almost complex isotopy projection is
open because the saturation of an open subset is a union of its images under pullback
homeomorphisms.

On a surface, a diffeomorphism smoothly ambient isotopic to the identity preserves the
orientation. The orientation-compatible locus is therefore a union of isotopy classes,
so openness descends to the quotient of that locus.

## Main declarations

* `ModelWithCorners.isOpenQuotientMap_almostComplexIsotopySetoid_mk` gives openness and continuity
  of the isotopy projection on the full space of smooth almost complex structures.
* `TauCeti.SmoothAlmostComplexStructure.pullbackOrientationCompatibleHomeomorph` is the restricted
  pullback homeomorphism for an orientation-preserving diffeomorphism between surfaces.
* `TauCeti.Manifold.Orientation.AlmostComplexIsotopyQuotient` is the quotient of the
  orientation-compatible locus by the native smooth isotopy pullback relation.
* `TauCeti.Manifold.Orientation.isOpenQuotientMap_almostComplexIsotopyQuotientMk` gives openness
  and continuity of the orientation-compatible projection.

## References

* An analogous saturation argument for a mapping class group quotient appears in
  [OriginalModuliTopologyProof.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliTopologyProof.lean#L31-L64).
-/

public noncomputable section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (o : TauCeti.Manifold.Orientation I M (Fin 2))

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

namespace ModelWithCorners

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable (I M) in
/-- In the topology of a covering frame system, the projection from smooth almost complex
structures to their smooth isotopy classes is an open quotient map. -/
theorem isOpenQuotientMap_almostComplexIsotopySetoid_mk (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    IsOpenQuotientMap (Quotient.mk (I.almostComplexIsotopySetoid M)) := by
  let _ := frameTopology e U hU
  let q := Quotient.mk (I.almostComplexIsotopySetoid M)
  have hquot : IsQuotientMap q := isQuotientMap_quot_mk
  refine .of_isOpenMap_isQuotientMap (fun S hS ↦ hquot.isOpen_preimage.mp ?_) hquot
  let D := {f : M ≃ₘ⟮I, I⟯ M //
    SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap}
  have hSat : q ⁻¹' (q '' S) = ⋃ f : D, (fun J ↦ J.pullback f.val) '' S := by
    ext K
    simp only [q, mem_preimage, mem_image, mem_iUnion, Quotient.eq,
      almostComplexIsotopySetoid_r_iff]
    constructor
    · rintro ⟨J, hJ, f, hf, hJK⟩
      exact ⟨⟨f, hf⟩, J, hJ, hJK⟩
    · rintro ⟨f, J, hJ, hJK⟩
      exact ⟨J, hJ, f.val, f.prop, hJK⟩
  rw [hSat]
  exact isOpen_iUnion fun f ↦
    (isHomeomorph_pullback_frameTopology e U hU e U hU hcover hcover f.val).isOpenMap S hS

end ModelWithCorners

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E' H' N κ : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  (o' : Manifold.Orientation I' N (Fin 2))
  (e' : κ → Trivialization (E' →L[ℝ] E')
    (π (E' →L[ℝ] E') (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens N) (hU' : ∀ j, (U' j : Set N) ⊆ (e' j).baseSet)

/-- Pullback by an orientation-preserving diffeomorphism is a homeomorphism between the
orientation-compatible loci in the respective covering-frame topologies. -/
def pullbackOrientationCompatibleHomeomorph (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j)
    (f : M ≃ₘ⟮I, I'⟯ N) (hf : ∀ x, o.IsOrientationPreservingAt o' f x) :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    OrientationCompatible o' ≃ₜ OrientationCompatible o := by
  let _ := frameTopology e' U' hU'
  let _ := frameTopology e U hU
  let F := (isHomeomorph_pullback_frameTopology e U hU e' U' hU' hcover hcover' f).homeomorph
  refine F.subtype fun J ↦ ?_
  simp only [F, IsHomeomorph.homeomorph_apply]
  refine ⟨fun hJ ↦ hJ.pullback f hf, fun hJ ↦ ?_⟩
  have hinv (y : N) : o'.IsOrientationPreservingAt o f.symm y :=
    (hf (f.symm y)).diffeomorph_symm (by simp)
  simpa only [pullback_symm_pullback] using hJ.pullback f.symm hinv

/-- On underlying structures, the restricted homeomorphism applies the usual pullback. -/
@[simp]
theorem coe_pullbackOrientationCompatibleHomeomorph_apply (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (f : M ≃ₘ⟮I, I'⟯ N)
    (hf : ∀ x, o.IsOrientationPreservingAt o' f x) (J : OrientationCompatible o') :
    let _ := frameTopology e' U' hU'
    let _ := frameTopology e U hU
    (pullbackOrientationCompatibleHomeomorph o e U hU o' e' U' hU' hcover hcover' f hf J :
      SmoothAlmostComplexStructure I M) = J.val.pullback f := by
  let _ := frameTopology e' U' hU'
  let _ := frameTopology e U hU
  rw [pullbackOrientationCompatibleHomeomorph, Homeomorph.subtype_apply_coe,
    IsHomeomorph.homeomorph_apply]

end SmoothAlmostComplexStructure

namespace Manifold.Orientation

open SmoothAlmostComplexStructure

/-- The native smooth isotopy pullback setoid restricted to the orientation-compatible locus. -/
def almostComplexIsotopySetoid : Setoid (OrientationCompatible o) :=
  Setoid.comap Subtype.val (I.almostComplexIsotopySetoid M)

/-- The oriented isotopy relation is witnessed by a diffeomorphism isotopic to the identity
whose pullback sends the first representative to the second. -/
@[simp]
theorem almostComplexIsotopySetoid_r_iff {J K : OrientationCompatible o} :
    o.almostComplexIsotopySetoid.r J K ↔
      ∃ f : M ≃ₘ⟮I, I⟯ M,
        SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap ∧
          J.val.pullback f = K.val := by
  rw [almostComplexIsotopySetoid, Setoid.comap_rel]
  exact ModelWithCorners.almostComplexIsotopySetoid_r_iff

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
  rw [Quotient.eq, almostComplexIsotopySetoid_r_iff]

/-- In the topology induced by a covering frame system and the corresponding quotient topology,
the projection to the smooth almost complex isotopy quotient is open and continuous. -/
theorem isOpenQuotientMap_almostComplexIsotopyQuotientMk (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology e U hU
    IsOpenQuotientMap o.almostComplexIsotopyQuotientMk := by
  let _ := frameTopology e U hU
  have hq := I.isOpenQuotientMap_almostComplexIsotopySetoid_mk M e U hU hcover
  have hquot : IsQuotientMap o.almostComplexIsotopyQuotientMk := isQuotientMap_quot_mk
  refine .of_isOpenMap_isQuotientMap (fun S hS ↦ hquot.isOpen_preimage.mp ?_) hquot
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hS
  let q := Quotient.mk (I.almostComplexIsotopySetoid M)
  have hSat :
      o.almostComplexIsotopyQuotientMk ⁻¹'
          (o.almostComplexIsotopyQuotientMk '' (Subtype.val ⁻¹' V)) =
        Subtype.val ⁻¹' (q ⁻¹' (q '' V)) := by
    ext K
    simp only [q, mem_preimage, mem_image, Quotient.eq, Setoid.comap_rel]
    constructor
    · rintro ⟨J, hJ, hJK⟩
      exact ⟨J.val, hJ, hJK⟩
    · rintro ⟨J, hJ, hJK⟩
      obtain ⟨f, hf, h⟩ := ModelWithCorners.almostComplexIsotopySetoid_r_iff.mp
        ((I.almostComplexIsotopySetoid M).symm hJK)
      have hJo : J.IsOrientationCompatible o :=
        h ▸ K.prop.pullback f (hf.isOrientationPreservingAt o)
      exact ⟨⟨J, hJo⟩, hJ, hJK⟩
  rw [hSat]
  exact (hq.isOpenMap V hV).preimage (hq.continuous.comp continuous_subtypeVal)

end Manifold.Orientation

end TauCeti
