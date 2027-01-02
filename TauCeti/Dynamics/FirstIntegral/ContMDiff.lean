/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.FirstIntegral.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# First integrals of class `C^r` and regular first integrals

Let `R` be a relation on a manifold `M` and let `U ⊆ M`. A first integral of `R` on `U`
(`TauCeti.IsFirstIntegral`) is *of class `C^r`* when it is a `C^r` map on `U`
(`TauCeti.IsContMDiffFirstIntegral`). A `C¹` first integral on `U` is *regular* on a subset
`S ⊆ U` when every point of `S` is a regular point of it (`TauCeti.IsRegularFirstIntegral`). For a
real valued function this says that its differential vanishes at no point of `S`
(`TauCeti.isRegularFirstIntegral_iff_mvfderiv_ne_zero`).

Regularity of `F` at a point is surjectivity of `mfderiv I J F`, the differential of `F` as a map on
all of `M`. If `U` is open, as in the applications, this is the differential of the restriction of
`F` to `U`; otherwise it depends on `F` outside `U` too. More generally, regularity on `S` depends
only on `F` restricted to `U` when `S` lies in the interior of `U`
(`TauCeti.IsRegularFirstIntegral.congr`). The set `S` need not be open: at a point of
`S` which is not interior to `S`, regularity is not about a derivative within `S`.

## Main results

* `TauCeti.contMDiffFirstIntegralSubalgebra`: the first integrals of class `C^r` with values in a
  normed algebra form a subalgebra.
* `TauCeti.IsContMDiffFirstIntegral.comp_left`, `TauCeti.IsRegularFirstIntegral.comp_left`: a `C^r`
  function of a first integral of class `C^r` is one, and it is regular wherever both are.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {R R' : M → M → Prop} {U V S S' : Set M} {r r' : ℕ∞ω} {F : M → N}

variable (I J) in
/-- A **first integral of class `C^r`** of the relation `R` on `U`: a first integral which is a
`C^r` map on `U`. -/
structure IsContMDiffFirstIntegral (r : ℕ∞ω) (R : M → M → Prop) (U : Set M) (F : M → N) :
    Prop where
  /-- `F` is a first integral. -/
  isFirstIntegral : IsFirstIntegral R U F
  /-- `F` is of class `C^r` on `U`. -/
  contMDiffOn : ContMDiffOn I J r F U

variable (I J) in
/-- A **regular first integral** of the relation `R` on `U`, regular on a subset `S ⊆ U`: a first
integral of class `C¹` on `U` for which every point of `S` is a regular point. -/
structure IsRegularFirstIntegral (R : M → M → Prop) (U S : Set M) (F : M → N) : Prop
    extends IsContMDiffFirstIntegral I J 1 R U F where
  /-- The set on which `F` is regular lies in `U`. -/
  subset : S ⊆ U
  /-- The points of `S` are regular points of `F`. -/
  isRegularPoint : ∀ x ∈ S, IsRegularPoint I J F x

namespace IsContMDiffFirstIntegral

theorem mono (h : IsContMDiffFirstIntegral I J r R U F) (hVU : V ⊆ U) :
    IsContMDiffFirstIntegral I J r R V F :=
  ⟨h.isFirstIntegral.mono hVU, h.contMDiffOn.mono hVU⟩

/-- A first integral of class `C^r` of a relation is one of every relation that it contains. -/
theorem mono_rel (h : IsContMDiffFirstIntegral I J r R U F)
    (hR : ∀ x ∈ U, ∀ y ∈ U, R' x y → R x y) : IsContMDiffFirstIntegral I J r R' U F :=
  ⟨h.isFirstIntegral.mono_rel hR, h.contMDiffOn⟩

theorem of_le (h : IsContMDiffFirstIntegral I J r R U F) (hr : r' ≤ r) :
    IsContMDiffFirstIntegral I J r' R U F :=
  ⟨h.isFirstIntegral, h.contMDiffOn.of_le hr⟩

/-- Only the values on `U` matter. -/
theorem congr (h : IsContMDiffFirstIntegral I J r R U F) {G : M → N} (hG : EqOn F G U) :
    IsContMDiffFirstIntegral I J r R U G :=
  ⟨h.isFirstIntegral.congr hG, h.contMDiffOn.congr fun _ hx ↦ (hG hx).symm⟩

/-- A pair of first integrals of class `C^r` is a first integral of class `C^r`. -/
theorem prodMk (h : IsContMDiffFirstIntegral I J r R U F) {G : M → P}
    (hG : IsContMDiffFirstIntegral I K r R U G) :
    IsContMDiffFirstIntegral I (J.prod K) r R U fun x ↦ (F x, G x) :=
  ⟨h.isFirstIntegral.prodMk hG.isFirstIntegral, h.contMDiffOn.prodMk hG.contMDiffOn⟩

/-- A `C^r` function of a first integral of class `C^r` is a first integral of class `C^r`. -/
theorem comp_left (h : IsContMDiffFirstIntegral I J r R U F) {V : Set N} {g : N → P}
    (hg : ContMDiffOn J K r g V) (hV : MapsTo F U V) :
    IsContMDiffFirstIntegral I K r R U (g ∘ F) :=
  ⟨h.isFirstIntegral.comp_left g, hg.comp h.contMDiffOn hV⟩

end IsContMDiffFirstIntegral

namespace IsRegularFirstIntegral

/-- A regular first integral on `U` is one on every subset of `U` that contains `S`. -/
theorem mono (h : IsRegularFirstIntegral I J R U S F) (hVU : V ⊆ U) (hSV : S ⊆ V) :
    IsRegularFirstIntegral I J R V S F :=
  ⟨h.toIsContMDiffFirstIntegral.mono hVU, hSV, h.isRegularPoint⟩

theorem mono_right (h : IsRegularFirstIntegral I J R U S F) (hS : S' ⊆ S) :
    IsRegularFirstIntegral I J R U S' F :=
  ⟨h.toIsContMDiffFirstIntegral, hS.trans h.subset, fun x hx ↦ h.isRegularPoint x (hS hx)⟩

/-- A regular first integral of a relation is one of every relation that it contains. -/
theorem mono_rel (h : IsRegularFirstIntegral I J R U S F)
    (hR : ∀ x ∈ U, ∀ y ∈ U, R' x y → R x y) : IsRegularFirstIntegral I J R' U S F :=
  ⟨h.toIsContMDiffFirstIntegral.mono_rel hR, h.subset, h.isRegularPoint⟩

/-- If `S` lies in the interior of `U`, for instance if `U` is open, then only the values on `U`
matter. -/
theorem congr (h : IsRegularFirstIntegral I J R U S F) {G : M → N} (hG : EqOn F G U)
    (hS : S ⊆ interior U) : IsRegularFirstIntegral I J R U S G :=
  ⟨h.toIsContMDiffFirstIntegral.congr hG, h.subset, fun x hx ↦
    (h.isRegularPoint x hx).congr_of_eventuallyEq
      (hG.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hS hx)))⟩

/-- A `C¹` function `g` of a regular first integral `F` is regular wherever `F` takes regular points
of `g` as values. -/
theorem comp_left (h : IsRegularFirstIntegral I J R U S F) {V : Set N} {g : N → P}
    (hg : ContMDiffOn J K 1 g V) (hV : MapsTo F U V) (hreg : ∀ x ∈ S, IsRegularPoint J K g (F x)) :
    IsRegularFirstIntegral I K R U S (g ∘ F) :=
  ⟨h.toIsContMDiffFirstIntegral.comp_left hg hV, h.subset,
    fun x hx ↦ (hreg x hx).comp (h.isRegularPoint x hx)⟩

end IsRegularFirstIntegral

/-- **Regularity of scalar first integrals**: a scalar `C¹` first integral on `U` is regular on
`S ⊆ U` exactly when its differential vanishes at no point of `S`. -/
theorem isRegularFirstIntegral_iff_mvfderiv_ne_zero {F : M → 𝕜} :
    IsRegularFirstIntegral I 𝓘(𝕜) R U S F ↔
      IsContMDiffFirstIntegral I 𝓘(𝕜) 1 R U F ∧ S ⊆ U ∧ ∀ x ∈ S, mvfderiv I F x ≠ 0 := by
  simp only [← isRegularPoint_iff_mvfderiv_ne_zero]
  exact ⟨fun h ↦ ⟨h.toIsContMDiffFirstIntegral, h.subset, h.isRegularPoint⟩,
    fun ⟨h, hS, hreg⟩ ↦ ⟨h, hS, hreg⟩⟩

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

variable (I A) in
/-- The first integrals of class `C^r` of the relation `R` on `U` with values in a normed algebra
`A`, as a subalgebra of the functions from `M` to `A`. -/
def contMDiffFirstIntegralSubalgebra (r : ℕ∞ω) (R : M → M → Prop) (U : Set M) :
    Subalgebra 𝕜 (M → A) where
  carrier := {F | IsContMDiffFirstIntegral I 𝓘(𝕜, A) r R U F}
  mul_mem' hF hG := by
    have h := (firstIntegralSubalgebra 𝕜 A R U).mul_mem
      (mem_firstIntegralSubalgebra.2 hF.isFirstIntegral)
      (mem_firstIntegralSubalgebra.2 hG.isFirstIntegral)
    exact ⟨mem_firstIntegralSubalgebra.1 h,
      contDiff_mul.contMDiff.comp_contMDiffOn (hF.contMDiffOn.prodMk_space hG.contMDiffOn)⟩
  add_mem' hF hG := by
    have h := (firstIntegralSubalgebra 𝕜 A R U).add_mem
      (mem_firstIntegralSubalgebra.2 hF.isFirstIntegral)
      (mem_firstIntegralSubalgebra.2 hG.isFirstIntegral)
    exact ⟨mem_firstIntegralSubalgebra.1 h, hF.contMDiffOn.add hG.contMDiffOn⟩
  algebraMap_mem' s := ⟨isFirstIntegral_const (algebraMap 𝕜 A s), contMDiffOn_const⟩

@[simp]
theorem mem_contMDiffFirstIntegralSubalgebra {F : M → A} :
    F ∈ contMDiffFirstIntegralSubalgebra I A r R U ↔
      IsContMDiffFirstIntegral I 𝓘(𝕜, A) r R U F :=
  Iff.rfl

/-- The first integrals of class `C^r` are a subalgebra of all first integrals. -/
theorem contMDiffFirstIntegralSubalgebra_le :
    contMDiffFirstIntegralSubalgebra I A r R U ≤ firstIntegralSubalgebra 𝕜 A R U :=
  fun _ hF ↦ mem_firstIntegralSubalgebra.2
    (mem_contMDiffFirstIntegralSubalgebra.1 hF).isFirstIntegral

end Algebra

end TauCeti
