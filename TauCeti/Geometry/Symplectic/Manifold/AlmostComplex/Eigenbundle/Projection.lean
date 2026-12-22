/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Projection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Eigenbundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The type projections onto the eigenbundles of an almost complex structure

Let `J` be a smooth almost complex structure on a manifold `M` modelled on a finite-dimensional
real vector space `E`. The complexified tangent bundle `x ↦ ℂ ⊗[ℝ] T_x M` is the direct sum of the
eigenbundles `T^(1,0) M` and `T^(0,1) M`, the `i`- and `-i`-eigenspaces of the complex-linear
extension of `J`, which are smooth subbundles
(`TauCeti.SmoothAlmostComplexStructure.hasLocalContMDiffSubbundleFrames_eigenspace_I`). In every
fibre the projections onto the two summands are the type projections
`TauCeti.AlmostComplexStructure.holomorphicProjection`, `u ↦ (u - i J u) / 2`, and
`TauCeti.AlmostComplexStructure.antiholomorphicProjection`, `u ↦ (u + i J u) / 2`.

This file shows that these fibrewise projections assemble to smooth bundle maps: on the total space
of the complexified tangent bundle, both into the complexified tangent bundle and into the
eigenbundles with their smooth subbundle structures. On real tangent vectors the projections are
the `(1,0)`- and `(0,1)`-parts `v ↦ v^(1,0)` and `v ↦ v^(0,1)`; these identify the tangent bundle
with each eigenbundle by smooth fibrewise real-linear maps with smooth inverses `u ↦ 2 Re u`. The
map `v ↦ v^(1,0)` carries `J` to multiplication by `i`, so it identifies the tangent bundle, with
`J` as its complex structure, with the eigenbundle `T^(1,0) M`; the map `v ↦ v^(0,1)` carries `J`
to multiplication by `-i`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.contMDiff_holomorphicProjection` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_antiholomorphicProjection`: the type projections
  are smooth endomorphisms of the total space of the complexified tangent bundle.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_holomorphicPart` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_antiholomorphicPart`: the parts `v ↦ v^(1,0)` and
  `v ↦ v^(0,1)` are smooth maps from the tangent bundle to the complexified tangent bundle.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_holomorphicProjection_eigenbundle` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_antiholomorphicProjection_eigenbundle`: they are
  smooth maps onto the eigenbundles `T^(1,0) M` and `T^(0,1) M`.
* `TauCeti.SmoothAlmostComplexStructure.contMDiff_holomorphicPart_eigenbundle` and
  `TauCeti.SmoothAlmostComplexStructure.contMDiff_two_smul_realPart_eigenbundle_I`: the smooth maps
  `v ↦ v^(1,0)` from the tangent bundle to `T^(1,0) M` and `u ↦ 2 Re u` back, which are mutually
  inverse (`TauCeti.AlmostComplexStructure.realPart_holomorphicPart` and
  `TauCeti.AlmostComplexStructure.holomorphicPart_two_smul_realPart`); likewise for `T^(0,1) M`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

open Bundle Module Module.End
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {n : ℕ∞ω} [ENat.LEInfty n]

/-! ### The type projections of the complexified tangent bundle -/

/-- **The `(1,0)` projection is a smooth bundle map.** The fibrewise type projection
`u ↦ (u - i J u) / 2` onto the `i`-eigenspaces is a `C^n` map from the total space of the
complexified tangent bundle to itself. -/
theorem contMDiff_holomorphicProjection :
    ContMDiff (I.prod 𝓘(ℝ, Complexification E)) (I.prod 𝓘(ℝ, Complexification E)) n
      (fun p : TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (Complexification E) (E := fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) p.proj
          ((J.almostComplexStructureAt p.proj).holomorphicProjection p.snd)) := by
  obtain ⟨hre, him⟩ := contMDiff_complexification_totalSpace_iff.mp
    (contMDiff_id (I := I.prod 𝓘(ℝ, Complexification E)) (n := n)
      (M := TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x)))
  rw [contMDiff_complexification_totalSpace_iff]
  simp only [AlmostComplexStructure.realPart_holomorphicProjection,
    AlmostComplexStructure.imaginaryPart_holomorphicProjection, almostComplexStructureAt_apply]
  exact ⟨contMDiff_const.smul_totalSpace (ContMDiff.add_sectionAlong hre (J.contMDiff_apply him)),
    contMDiff_const.smul_totalSpace (ContMDiff.sub_sectionAlong him (J.contMDiff_apply hre))⟩

/-- **The `(0,1)` projection is a smooth bundle map.** The fibrewise type projection
`u ↦ (u + i J u) / 2` onto the `-i`-eigenspaces is a `C^n` map from the total space of the
complexified tangent bundle to itself. -/
theorem contMDiff_antiholomorphicProjection :
    ContMDiff (I.prod 𝓘(ℝ, Complexification E)) (I.prod 𝓘(ℝ, Complexification E)) n
      (fun p : TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (Complexification E) (E := fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) p.proj
          ((J.almostComplexStructureAt p.proj).antiholomorphicProjection p.snd)) := by
  obtain ⟨hre, him⟩ := contMDiff_complexification_totalSpace_iff.mp
    (contMDiff_id (I := I.prod 𝓘(ℝ, Complexification E)) (n := n)
      (M := TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x)))
  rw [contMDiff_complexification_totalSpace_iff]
  simp only [AlmostComplexStructure.realPart_antiholomorphicProjection,
    AlmostComplexStructure.imaginaryPart_antiholomorphicProjection, almostComplexStructureAt_apply]
  exact ⟨contMDiff_const.smul_totalSpace (ContMDiff.sub_sectionAlong hre (J.contMDiff_apply him)),
    contMDiff_const.smul_totalSpace (ContMDiff.add_sectionAlong him (J.contMDiff_apply hre))⟩

/-! ### The type parts of real tangent vectors -/

/-- **The `(1,0)`-part is a smooth bundle map.** The map `v ↦ v^(1,0) = (v - i J v) / 2` is a
`C^n` map from the tangent bundle to the total space of the complexified tangent bundle. -/
theorem contMDiff_holomorphicPart :
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, Complexification E)) n
      (fun p : TangentBundle I M ↦
        TotalSpace.mk' (Complexification E) (E := fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) p.proj
          ((J.almostComplexStructureAt p.proj).holomorphicPart p.snd)) := by
  rw [contMDiff_complexification_totalSpace_iff]
  simp only [AlmostComplexStructure.realPart_holomorphicPart,
    AlmostComplexStructure.imaginaryPart_holomorphicPart, ← neg_smul,
    almostComplexStructureAt_apply]
  exact ⟨contMDiff_const.smul_totalSpace contMDiff_id,
    contMDiff_const.smul_totalSpace (J.contMDiff_apply contMDiff_id)⟩

/-- **The `(0,1)`-part is a smooth bundle map.** The map `v ↦ v^(0,1) = (v + i J v) / 2` is a
`C^n` map from the tangent bundle to the total space of the complexified tangent bundle. -/
theorem contMDiff_antiholomorphicPart :
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, Complexification E)) n
      (fun p : TangentBundle I M ↦
        TotalSpace.mk' (Complexification E) (E := fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) p.proj
          ((J.almostComplexStructureAt p.proj).antiholomorphicPart p.snd)) := by
  rw [contMDiff_complexification_totalSpace_iff]
  simp only [AlmostComplexStructure.realPart_antiholomorphicPart,
    AlmostComplexStructure.imaginaryPart_antiholomorphicPart, almostComplexStructureAt_apply]
  exact ⟨contMDiff_const.smul_totalSpace contMDiff_id,
    contMDiff_const.smul_totalSpace (J.contMDiff_apply contMDiff_id)⟩

/-! ### Maps into the eigenbundles -/

variable [FiniteDimensional ℝ E]

/-- **The `(1,0)` projection onto the eigenbundle `T^(1,0) M`.** The fibrewise type projection
`u ↦ (u - i J u) / 2` is a `C^n` map from the total space of the complexified tangent bundle onto
the eigenbundle `T^(1,0) M` of `i`-eigenspaces, with its smooth subbundle structure. -/
theorem contMDiff_holomorphicProjection_eigenbundle :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        Complex.I).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Complexification E)) (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) n
      (fun p : TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) ↦
        (⟨p.proj, ⟨(J.almostComplexStructureAt p.proj).holomorphicProjection p.snd,
          (J.almostComplexStructureAt p.proj).holomorphicProjection_apply_mem p.snd⟩⟩ :
          TotalSpace (Fin (finrank ℝ E) → ℝ) fun x : M ↦
            (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
              Complex.I).restrictScalars ℝ)) :=
  J.hasLocalContMDiffSubbundleFrames_eigenspace_I.contMDiff_totalSpace_mk ENat.LEInfty.out
    J.contMDiff_holomorphicProjection fun p ↦
      (J.almostComplexStructureAt p.proj).holomorphicProjection_apply_mem p.snd

/-- **The `(0,1)` projection onto the eigenbundle `T^(0,1) M`.** The fibrewise type projection
`u ↦ (u + i J u) / 2` is a `C^n` map from the total space of the complexified tangent bundle onto
the eigenbundle `T^(0,1) M` of `-i`-eigenspaces, with its smooth subbundle structure. -/
theorem contMDiff_antiholomorphicProjection_eigenbundle :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        (-Complex.I)).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Complexification E)) (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) n
      (fun p : TotalSpace (Complexification E) (fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x) ↦
        (⟨p.proj, ⟨(J.almostComplexStructureAt p.proj).antiholomorphicProjection p.snd,
          (J.almostComplexStructureAt p.proj).antiholomorphicProjection_apply_mem p.snd⟩⟩ :
          TotalSpace (Fin (finrank ℝ E) → ℝ) fun x : M ↦
            (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
              (-Complex.I)).restrictScalars ℝ)) :=
  J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.contMDiff_totalSpace_mk ENat.LEInfty.out
    J.contMDiff_antiholomorphicProjection fun p ↦
      (J.almostComplexStructureAt p.proj).antiholomorphicProjection_apply_mem p.snd

/-! ### The tangent bundle and the eigenbundles -/

/-- **The `(1,0)`-part identifies the tangent bundle with `T^(1,0) M`.** The map
`v ↦ v^(1,0) = (v - i J v) / 2` is a `C^n` map from the tangent bundle to the eigenbundle
`T^(1,0) M`, with its smooth subbundle structure. It is real-linear and bijective on every fibre,
with inverse `u ↦ 2 Re u` (`TauCeti.AlmostComplexStructure.realPart_holomorphicPart` and
`TauCeti.AlmostComplexStructure.holomorphicPart_two_smul_realPart`), which is `C^n` by
`TauCeti.SmoothAlmostComplexStructure.contMDiff_two_smul_realPart_eigenbundle_I`, and it carries
`J` to multiplication by `i` (`TauCeti.AlmostComplexStructure.holomorphicPart_apply_apply`). -/
theorem contMDiff_holomorphicPart_eigenbundle :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        Complex.I).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) n
      (fun p : TangentBundle I M ↦
        (⟨p.proj, ⟨(J.almostComplexStructureAt p.proj).holomorphicPart p.snd,
          (J.almostComplexStructureAt p.proj).holomorphicPart_mem_eigenspace_baseChange_I
            p.snd⟩⟩ :
          TotalSpace (Fin (finrank ℝ E) → ℝ) fun x : M ↦
            (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
              Complex.I).restrictScalars ℝ)) :=
  J.hasLocalContMDiffSubbundleFrames_eigenspace_I.contMDiff_totalSpace_mk ENat.LEInfty.out
    J.contMDiff_holomorphicPart fun p ↦
      (J.almostComplexStructureAt p.proj).holomorphicPart_mem_eigenspace_baseChange_I p.snd

/-- **The inverse of the `(1,0)`-part.** The map `u ↦ 2 Re u` from the eigenbundle `T^(1,0) M`,
with its smooth subbundle structure, to the tangent bundle is `C^n`. It inverts
`v ↦ v^(1,0)` (`TauCeti.SmoothAlmostComplexStructure.contMDiff_holomorphicPart_eigenbundle`). -/
theorem contMDiff_two_smul_realPart_eigenbundle_I :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        Complex.I).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) (I.prod 𝓘(ℝ, E)) n
      (fun p : TotalSpace (Fin (finrank ℝ E) → ℝ) (fun x : M ↦
          (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
            Complex.I).restrictScalars ℝ) ↦
        (⟨p.proj, (2 : ℝ) • realPart (TangentSpace I p.proj) p.snd⟩ : TangentBundle I M)) := by
  let := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
    fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
      Complex.I).restrictScalars ℝ
  let := J.hasLocalContMDiffSubbundleFrames_eigenspace_I.fiberBundle
  exact contMDiff_const.smul_totalSpace (contMDiff_complexification_totalSpace_iff.mp
    (J.hasLocalContMDiffSubbundleFrames_eigenspace_I.contMDiff_totalSpace_inclusion.of_le
      ENat.LEInfty.out)).1

/-- **The `(0,1)`-part identifies the tangent bundle with `T^(0,1) M`.** The map
`v ↦ v^(0,1) = (v + i J v) / 2` is a `C^n` map from the tangent bundle to the eigenbundle
`T^(0,1) M`, with its smooth subbundle structure. It is real-linear and bijective on every fibre,
with inverse `u ↦ 2 Re u` (`TauCeti.AlmostComplexStructure.realPart_antiholomorphicPart` and
`TauCeti.AlmostComplexStructure.antiholomorphicPart_two_smul_realPart`), which is `C^n` by
`TauCeti.SmoothAlmostComplexStructure.contMDiff_two_smul_realPart_eigenbundle_neg_I`, and it
carries `J` to multiplication by `-i`
(`TauCeti.AlmostComplexStructure.antiholomorphicPart_apply_apply`). -/
theorem contMDiff_antiholomorphicPart_eigenbundle :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        (-Complex.I)).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) n
      (fun p : TangentBundle I M ↦
        (⟨p.proj, ⟨(J.almostComplexStructureAt p.proj).antiholomorphicPart p.snd,
          (J.almostComplexStructureAt p.proj).antiholomorphicPart_mem_eigenspace_baseChange_neg_I
            p.snd⟩⟩ :
          TotalSpace (Fin (finrank ℝ E) → ℝ) fun x : M ↦
            (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
              (-Complex.I)).restrictScalars ℝ)) :=
  J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.contMDiff_totalSpace_mk ENat.LEInfty.out
    J.contMDiff_antiholomorphicPart fun p ↦
      (J.almostComplexStructureAt p.proj).antiholomorphicPart_mem_eigenspace_baseChange_neg_I p.snd

/-- **The inverse of the `(0,1)`-part.** The map `u ↦ 2 Re u` from the eigenbundle `T^(0,1) M`,
with its smooth subbundle structure, to the tangent bundle is `C^n`. It inverts
`v ↦ v^(0,1)` (`TauCeti.SmoothAlmostComplexStructure.contMDiff_antiholomorphicPart_eigenbundle`). -/
theorem contMDiff_two_smul_realPart_eigenbundle_neg_I :
    letI := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
      fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
        (-Complex.I)).restrictScalars ℝ
    letI := J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.fiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ)) (I.prod 𝓘(ℝ, E)) n
      (fun p : TotalSpace (Fin (finrank ℝ E) → ℝ) (fun x : M ↦
          (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
            (-Complex.I)).restrictScalars ℝ) ↦
        (⟨p.proj, (2 : ℝ) • realPart (TangentSpace I p.proj) p.snd⟩ : TangentBundle I M)) := by
  let := subbundleTopology (Complexification E) (F' := Fin (finrank ℝ E) → ℝ)
    fun x : M ↦ (eigenspace ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ)
      (-Complex.I)).restrictScalars ℝ
  let := J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.fiberBundle
  exact contMDiff_const.smul_totalSpace (contMDiff_complexification_totalSpace_iff.mp
    (J.hasLocalContMDiffSubbundleFrames_eigenspace_neg_I.contMDiff_totalSpace_inclusion.of_le
      ENat.LEInfty.out)).1

end TauCeti.SmoothAlmostComplexStructure
