/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.ValuationSubring

/-!
# `GL_n` over the completion of a Dedekind domain at a finite place

Let `R` be a Dedekind domain with fraction field `K`, `v` a height one prime of `R` whose
completion `K_v` is a nonarchimedean local field (for instance any finite place of a number
field), and `𝒪_v` the integers of `K_v`. This file records that `GL_n(𝒪_v)` is a compact open
subgroup of `GL_n(K_v)`, so that it gives a Hecke triple.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isHeckeTriple_integralGL_adicCompletionIntegers`: every
  double coset of `GL_n(𝒪_v)` in `GL_n(K_v)` is a finite union of left cosets.
* `IsDedekindDomain.HeightOneSpectrum.finite_support_indicator_doubleCoset_integralGL`: the
  indicator of any double coset of `GL_ι(𝒪_v)` in `GL_ι(K_v)` is supported on finitely many left
  cosets.
* `IsDedekindDomain.HeightOneSpectrum.integralGL_eq_comap_map_adicCompletionCongr`: `GL_ι(𝒪_v)` is
  the preimage of `GL_ι(𝒪_w)` under the isomorphism of completions extending a field isomorphism
  that carries the `v`-adic valuation to the `w`-adic one.
* `IsDedekindDomain.HeightOneSpectrum.integralGL_eq_comap_map_adicCompletionExtension`: for `w`
  above `v`, `GL_ι(𝒪_v)` is the preimage of `GL_ι(𝒪_w)` under `GL_ι(K_v) → GL_ι(L_w)`.
* `IsDedekindDomain.HeightOneSpectrum.map_mapGL_mem_integralGL`: the image of `SL_ι(R)` in
  `GL_ι(K_v)` lies in `GL_ι(𝒪_v)`.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R) [IsNonarchimedeanLocalField (v.adicCompletion K)]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `GL_n(𝒪_v)` is a compact open subgroup of `GL_n(K_v)`, so every double coset of it is a finite
union of left cosets. -/
instance isHeckeTriple_integralGL_adicCompletionIntegers :
    IsHeckeTriple (⊤ : Submonoid (GL ι (v.adicCompletion K)))
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
      (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι) :=
  HeckeRing.GLn.isHeckeTriple_integralGL (R := v.adicCompletionIntegers K)
    (K := v.adicCompletion K) ι (Valued.isOpen_valuationSubring _).isOpenEmbedding_subtypeVal

/-- The indicator of any double coset of `GL_ι(𝒪_v)` in `GL_ι(K_v)` is supported on finitely many
left cosets of `GL_ι(𝒪_v)`. -/
theorem finite_support_indicator_doubleCoset_integralGL {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Zero B] [One B] (g : GL ι (v.adicCompletion K)) :
    (Function.support fun q : GL ι (v.adicCompletion K) ⧸
        HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι ↦
      (DoubleCoset.doubleCoset g
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)
        (HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι)).indicator
        (1 : GL ι (v.adicCompletion K) → B) q.out).Finite :=
  QuotientGroup.finite_support_indicator_doubleCoset
    (HeckeRing.GLn.isOpen_integralGL ι
      (Valued.isOpen_valuationSubring _).isOpenEmbedding_subtypeVal)
    (isCompact_iff_compactSpace.2
      (HeckeRing.GLn.compactSpace_integralGL ι continuous_subtypeVal)) g

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K'] {v : HeightOneSpectrum R} {w : HeightOneSpectrum R'} {e : K ≃+* K'}

/-- `GL_ι(𝒪_v)` is the preimage of `GL_ι(𝒪_w)` under the isomorphism `K_v ≃+* K'_w` of completions
extending a field isomorphism `e` that carries the `v`-adic valuation to the `w`-adic one. -/
theorem integralGL_eq_comap_map_adicCompletionCongr (ι : Type*) [Fintype ι] [DecidableEq ι]
    (he : ∀ x, w.valuation K' (e x) = v.valuation K x) :
    HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι =
      (HeckeRing.GLn.integralGL (w.adicCompletionIntegers K') (w.adicCompletion K') ι).comap
        (Matrix.GeneralLinearGroup.map (adicCompletionCongr v w e he : _ →+* _)) := by
  ext g
  rw [Subgroup.mem_comap]
  exact (Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := (v.adicCompletionIntegers K).toSubring) (s := (w.adicCompletionIntegers K').toSubring)
    (f := (adicCompletionCongr v w e he : _ →+* _))
    (fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff he) (g := g)).symm

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]

variable (K L) in
/-- For a place `w` above `v`, `GL_ι(𝒪_v)` is the preimage of `GL_ι(𝒪_w)` under the map
`GL_ι(K_v) → GL_ι(L_w)` induced by `K_v → L_w`. -/
theorem integralGL_eq_comap_map_adicCompletionExtension (v : HeightOneSpectrum R)
    (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι =
      (HeckeRing.GLn.integralGL (w.adicCompletionIntegers L) (w.adicCompletion L) ι).comap
        (Matrix.GeneralLinearGroup.map (adicCompletionExtension K L v w)) := by
  ext g
  rw [Subgroup.mem_comap]
  exact (Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := (v.adicCompletionIntegers K).toSubring) (s := (w.adicCompletionIntegers L).toSubring)
    (f := adicCompletionExtension K L v w)
    (fun y ↦ adicCompletionExtension_mem_adicCompletionIntegers_iff K L v w y) (g := g)).symm

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A matrix over `R` of determinant one lies in `GL_ι(𝒪_v)` at every place `v`. -/
theorem map_mapGL_mem_integralGL (v : HeightOneSpectrum R) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Matrix.SpecialLinearGroup ι R) :
    Matrix.GeneralLinearGroup.map (algebraMap K (v.adicCompletion K))
        (Matrix.SpecialLinearGroup.mapGL K σ) ∈
      HeckeRing.GLn.integralGL (v.adicCompletionIntegers K) (v.adicCompletion K) ι := by
  refine MonoidHom.mem_range.mpr
    ⟨Matrix.GeneralLinearGroup.map (algebraMap R (v.adicCompletionIntegers K)) σ.toGL, ?_⟩
  ext i j
  simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, ← IsScalarTower.algebraMap_apply]

end IsDedekindDomain.HeightOneSpectrum
