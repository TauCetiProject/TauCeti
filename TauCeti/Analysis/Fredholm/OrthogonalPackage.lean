/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Orthogonal Fredholm packages and the Moore–Penrose quasi-inverse

Every Fredholm operator between topological vector spaces admits a `FredholmPackage`, splitting its
domain and codomain into topological complements on which the operator has block form
$\begin{pmatrix} \Phi & 0 \\ 0 & 0 \end{pmatrix}$, and any such package determines a continuous
quasi-inverse whose range, kernel, Fredholmness, and negated index are computed in general by
`ContinuousLinearMap.FredholmPackage.range_quasiInverse`,
`ContinuousLinearMap.FredholmPackage.ker_quasiInverse`,
`ContinuousLinearMap.FredholmPackage.isFredholm_quasiInverse`, and
`ContinuousLinearMap.FredholmPackage.index_quasiInverse`. On general Banach spaces these splittings
require a noncanonical choice of topological complements to the kernel and range.

Between Hilbert spaces, a closed-range operator `T : E →L[𝕜] F` already comes with canonical
orthogonal splittings `E = (ker T)ᗮ ⊕ ker T` and `F = range T ⊕ ker T†`, and the projections onto
the summands along these orthogonal complements agree with the Hilbert-space orthogonal projections.
Specializing `IsFredholm.fredholmPackage` to these splittings produces a canonical
`IsFredholm.orthogonalFredholmPackage` whose essential isomorphism is
`ContinuousLinearMap.orthogonalKerEquivRange`.

Its associated continuous quasi-inverse `hT.orthogonalFredholmPackage.quasiInverse` vanishes on
`ker T†` and inverts `T` onto `(ker T)ᗮ`. Consequently its two compositions with `T` are the
orthogonal projections `(ker T)ᗮ.starProjection` and `(range T).starProjection`, so it satisfies all
four Penrose equations (`IsFredholm.isMoorePenroseInverse_orthogonalFredholmPackage_quasiInverse`).
Uniqueness of the Moore–Penrose inverse then shows without choosing bases that taking Hilbert
adjoints commutes with forming the canonical orthogonal quasi-inverse.

## Main declarations

* `ContinuousLinearMap.IsFredholm.hasOrthogonalProjection_range`: the range of any Fredholm
  operator into a Hilbert space admits an orthogonal projection.
* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage`: the canonical `FredholmPackage`
  built from the orthogonal splittings `E = (ker T)ᗮ ⊕ ker T` and `F = range T ⊕ ker T†`.
* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_decDom_proj`,
  `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_decCodom_proj`,
  `ContinuousLinearMap.IsFredholm.subtypeL_comp_orthogonalFredholmPackage_decDom_proj`, and
  `ContinuousLinearMap.IsFredholm.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj`: the
  essential domain and codomain projections of the orthogonal Fredholm package agree with the
  Hilbert-space orthogonal projections (both directly after transport along the summand equalities
  and in the ambient spaces).
* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_quasiInverse_comp_self`,
  `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_quasiInverse_apply_self`,
  `ContinuousLinearMap.IsFredholm.self_comp_orthogonalFredholmPackage_quasiInverse`, and
  `ContinuousLinearMap.IsFredholm.apply_orthogonalFredholmPackage_quasiInverse`: the two products
  of `T` with its orthogonal quasi-inverse are `(ker T)ᗮ.starProjection` and
  `(range T).starProjection`.
* `ContinuousLinearMap.IsFredholm.isMoorePenroseInverse_orthogonalFredholmPackage_quasiInverse`:
  the orthogonal quasi-inverse satisfies the four Penrose equations.
* `ContinuousLinearMap.IsFredholm.adjoint_orthogonalFredholmPackage_quasiInverse`: taking the
  Hilbert adjoint commutes with forming the orthogonal quasi-inverse.

## References

* N. Bourbaki, *Théories Spectrales*, Chapitre III, §3, n° 2.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.1.
-/

public section

open Module Submodule
open scoped InnerProduct

namespace ContinuousLinearMap

section HasOrthogonalProjection

variable {𝕜 G F : Type*} [RCLike 𝕜]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The range of a Fredholm operator into a Hilbert space admits an orthogonal projection. -/
theorem IsFredholm.hasOrthogonalProjection_range {S : G →L[𝕜] F} (hS : S.IsFredholm) :
    S.range.HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.mpr hS.isClosed_range

end HasOrthogonalProjection

section OrthogonalPackage

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {T : E →L[𝕜] F}

/-- The canonical `FredholmPackage` of a Fredholm operator `T : E →L[𝕜] F` between Hilbert spaces,
associated to the orthogonal decompositions `E = (ker T)ᗮ ⊕ ker T` and `F = range T ⊕ ker T†`. -/
noncomputable def IsFredholm.orthogonalFredholmPackage (hT : T.IsFredholm) :
    T.FredholmPackage :=
  hT.fredholmPackage T.ker.isTopCompl_orthogonal (T.isTopCompl_range_ker_adjoint hT.isClosed_range)

/-- The inessential domain summand of the orthogonal Fredholm package is `ker T`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_decDom_X₀ (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decDom.X₀ = T.ker :=
  (rfl)

/-- The essential domain summand of the orthogonal Fredholm package is `(ker T)ᗮ`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_decDom_X₁ (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decDom.X₁ = (T.ker)ᗮ :=
  (rfl)

/-- The essential codomain summand of the orthogonal Fredholm package is `range T`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_decCodom_X₁ (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decCodom.X₁ = T.range :=
  (rfl)

/-- The inessential codomain summand of the orthogonal Fredholm package is `ker T†`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_decCodom_X₀ (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decCodom.X₀ = (T†).ker :=
  (rfl)

/-- Transported along `orthogonalFredholmPackage_decDom_X₁`, the essential domain projection of the
orthogonal Fredholm package is `(T.ker)ᗮ.orthogonalProjectionOnto`. -/
theorem IsFredholm.orthogonalFredholmPackage_decDom_proj (hT : T.IsFredholm) :
    (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decDom_X₁ :
        hT.orthogonalFredholmPackage.decDom.X₁ →L[𝕜] (T.ker)ᗮ) ∘L
      hT.orthogonalFredholmPackage.decDom.proj = (T.ker)ᗮ.orthogonalProjectionOnto := by
  refine ContinuousLinearMap.coe_injective <|
    LinearMap.ext_on_codisjoint T.ker.isCompl_orthogonal.symm.codisjoint ?_ ?_
  · intro x hx
    have hx' : x ∈ hT.orthogonalFredholmPackage.decDom.X₁ :=
      hT.orthogonalFredholmPackage_decDom_X₁.symm ▸ hx
    apply Subtype.ext
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    refine (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁ _).trans ?_
    rw [Submodule.projectionOntoL_apply_left (x := ⟨x, hx'⟩)]
    exact (congrArg Subtype.val
      ((T.ker)ᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)).symm
  · intro x hx
    have hx' : x ∈ hT.orthogonalFredholmPackage.decDom.X₀ :=
      hT.orthogonalFredholmPackage_decDom_X₀.symm ▸ hx
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,
      Submodule.projectionOntoL_apply_right (x := ⟨x, hx'⟩), map_zero]
    exact (Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (K := LinearMap.ker (T : E →ₗ[𝕜] F)) hx).symm

/-- Transported along `orthogonalFredholmPackage_decCodom_X₁`, the essential codomain projection of
the orthogonal Fredholm package is `T.range.orthogonalProjectionOnto`. -/
theorem IsFredholm.orthogonalFredholmPackage_decCodom_proj (hT : T.IsFredholm)
    [T.range.HasOrthogonalProjection] :
    (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decCodom_X₁ :
        hT.orthogonalFredholmPackage.decCodom.X₁ →L[𝕜] T.range) ∘L
      hT.orthogonalFredholmPackage.decCodom.proj = T.range.orthogonalProjectionOnto := by
  refine ContinuousLinearMap.coe_injective <| LinearMap.ext_on_codisjoint
    (T.isTopCompl_range_ker_adjoint hT.isClosed_range).isCompl.codisjoint ?_ ?_
  · intro y hy
    have hy' : y ∈ hT.orthogonalFredholmPackage.decCodom.X₁ :=
      hT.orthogonalFredholmPackage_decCodom_X₁.symm ▸ hy
    apply Subtype.ext
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    refine (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decCodom_X₁ _).trans ?_
    rw [Submodule.projectionOntoL_apply_left (x := ⟨y, hy'⟩)]
    exact (congrArg Subtype.val
      (T.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩)).symm
  · intro y hy
    have hy' : y ∈ hT.orthogonalFredholmPackage.decCodom.X₀ :=
      hT.orthogonalFredholmPackage_decCodom_X₀.symm ▸ hy
    have hyo : y ∈ T.rangeᗮ := T.orthogonal_range.symm ▸ hy
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,
      Submodule.projectionOntoL_apply_right (x := ⟨y, hy'⟩), map_zero]
    exact (T.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hyo).symm

/-- Read in the ambient domain `E`, the essential domain projection of the orthogonal Fredholm
package is the orthogonal projection onto `(ker T)ᗮ`. -/
@[simp]
theorem IsFredholm.subtypeL_comp_orthogonalFredholmPackage_decDom_proj (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decDom.X₁.subtypeL ∘L
      hT.orthogonalFredholmPackage.decDom.proj = (T.ker)ᗮ.starProjection := by
  ext x
  have hproj := DFunLike.congr_fun hT.orthogonalFredholmPackage_decDom_proj x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hproj
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.starProjection_apply,
    ← hproj]
  exact (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁ _).symm

/-- Read in the ambient codomain `F`, the essential codomain projection of the orthogonal Fredholm
package is the orthogonal projection onto `range T`. -/
@[simp]
theorem IsFredholm.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj (hT : T.IsFredholm)
    [T.range.HasOrthogonalProjection] :
    hT.orthogonalFredholmPackage.decCodom.X₁.subtypeL ∘L
      hT.orthogonalFredholmPackage.decCodom.proj = T.range.starProjection := by
  ext y
  have hproj := DFunLike.congr_fun hT.orthogonalFredholmPackage_decCodom_proj y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hproj
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.starProjection_apply,
    ← hproj]
  exact (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decCodom_X₁ _).symm

/-- Read in the ambient codomain `F`, the codomain projection of the orthogonal Fredholm package is
`id - (ker T†).starProjection`. -/
theorem IsFredholm.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj_eq_id_sub
    (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.decCodom.X₁.subtypeL ∘L
      hT.orthogonalFredholmPackage.decCodom.proj = .id 𝕜 F - ((T†).ker).starProjection := by
  have : T.range.HasOrthogonalProjection := hT.hasOrthogonalProjection_range
  rw [hT.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj]
  simp_rw [← T.orthogonal_range, Submodule.starProjection_orthogonal, sub_sub_cancel]

/-- Transported along the public summand equalities, the essential isomorphism of the orthogonal
Fredholm package is `ContinuousLinearMap.orthogonalKerEquivRange`. -/
theorem IsFredholm.orthogonalFredholmPackage_equiv (hT : T.IsFredholm) :
    ((ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decDom_X₁.symm).trans
      hT.orthogonalFredholmPackage.equiv).trans
      (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decCodom_X₁) =
      T.orthogonalKerEquivRange hT.isClosed_range := by
  ext x
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  refine (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decCodom_X₁ _).trans ?_
  refine (congrArg Subtype.val
      (DFunLike.congr_fun hT.orthogonalFredholmPackage.equiv_eq_restrict _)).trans ?_
  rw [ContinuousLinearMap.coe_restrict_apply (hf := hT.orthogonalFredholmPackage.mapsTo),
    T.orthogonalKerEquivRange_apply]
  exact congrArg T (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁.symm x)

/-! ### The orthogonal quasi-inverse and Penrose equations -/

/-- The canonical quasi-inverse of the orthogonal Fredholm package agrees with the closed-range
orthogonal quasi-inverse `ContinuousLinearMap.orthogonalQuasiInverse`. -/
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_eq (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.quasiInverse = T.orthogonalQuasiInverse hT.isClosed_range := by
  have : T.range.HasOrthogonalProjection := hT.hasOrthogonalProjection_range
  ext y
  rw [FredholmPackage.quasiInverse, ContinuousLinearMap.orthogonalQuasiInverse_apply]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe]
  have hcod :
      ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decCodom_X₁
        (hT.orthogonalFredholmPackage.decCodom.proj y) =
        T.range.orthogonalProjectionOnto y := by
    simpa [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hT.orthogonalFredholmPackage_decCodom_proj y
  have heq := DFunLike.congr_fun hT.orthogonalFredholmPackage_equiv
    (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decDom_X₁
      (hT.orthogonalFredholmPackage.equiv.symm (hT.orthogonalFredholmPackage.decCodom.proj y)))
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply] at heq
  have hdom :
      (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decDom_X₁.symm)
        ((ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decDom_X₁)
          (hT.orthogonalFredholmPackage.equiv.symm
            (hT.orthogonalFredholmPackage.decCodom.proj y))) =
        hT.orthogonalFredholmPackage.equiv.symm (hT.orthogonalFredholmPackage.decCodom.proj y) :=
    Subtype.ext <|
      (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁.symm _).trans
        (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁ _)
  rw [hdom, ContinuousLinearEquiv.apply_symm_apply, hcod,
    ← ContinuousLinearEquiv.symm_apply_eq] at heq
  exact ((LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁ _).symm).trans
    (congrArg Subtype.val heq.symm)

/-- The canonical quasi-inverse from the orthogonal Fredholm package vanishes on `ker T†`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_apply_of_mem_ker_adjoint
    (hT : T.IsFredholm) {y : F} (hy : y ∈ (T†).ker) :
    hT.orthogonalFredholmPackage.quasiInverse y = 0 :=
  LinearMap.mem_ker.mp (hT.orthogonalFredholmPackage.ker_quasiInverse ▸ hy)

/-- Restricting the orthogonal quasi-inverse to `ker T†` gives the zero operator. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_comp_subtypeL_ker_adjoint
    (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.quasiInverse ∘L (T†).ker.subtypeL = 0 := by
  ext y
  simp

/-- Every value of the orthogonal quasi-inverse lies in `(ker T)ᗮ`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_apply_mem_orthogonal_ker
    (hT : T.IsFredholm) (y : F) :
    hT.orthogonalFredholmPackage.quasiInverse y ∈ (T.ker)ᗮ := by
  rw [← hT.orthogonalFredholmPackage_decDom_X₁, ← hT.orthogonalFredholmPackage.range_quasiInverse]
  exact LinearMap.mem_range_self _ y

/-- Precomposing the orthogonal quasi-inverse with `T` gives the orthogonal projection onto
`(ker T)ᗮ`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_comp_self (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.quasiInverse ∘L T = (T.ker)ᗮ.starProjection := by
  rw [FredholmPackage.quasiInverse_comp_self,
    hT.subtypeL_comp_orthogonalFredholmPackage_decDom_proj]

/-- Pointwise form of `orthogonalFredholmPackage_quasiInverse_comp_self`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_apply_self (hT : T.IsFredholm) (x : E) :
    hT.orthogonalFredholmPackage.quasiInverse (T x) = (T.ker)ᗮ.starProjection x := by
  rw [← comp_apply, hT.orthogonalFredholmPackage_quasiInverse_comp_self]

/-- The defect `id - Q ∘L T` of the orthogonal quasi-inverse on the domain is the orthogonal
projection onto `ker T`. -/
theorem IsFredholm.id_sub_orthogonalFredholmPackage_quasiInverse_comp_self (hT : T.IsFredholm) :
    .id 𝕜 E - hT.orthogonalFredholmPackage.quasiInverse ∘L T = T.ker.starProjection := by
  rw [hT.orthogonalFredholmPackage_quasiInverse_comp_self, Submodule.starProjection_orthogonal,
    sub_sub_cancel]

/-- Postcomposing the orthogonal quasi-inverse with `T` gives the orthogonal projection onto
`range T`. -/
@[simp]
theorem IsFredholm.self_comp_orthogonalFredholmPackage_quasiInverse (hT : T.IsFredholm)
    [T.range.HasOrthogonalProjection] :
    T ∘L hT.orthogonalFredholmPackage.quasiInverse = T.range.starProjection := by
  rw [FredholmPackage.self_comp_quasiInverse,
    hT.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj]

/-- Pointwise form of `self_comp_orthogonalFredholmPackage_quasiInverse`. -/
@[simp]
theorem IsFredholm.apply_orthogonalFredholmPackage_quasiInverse (hT : T.IsFredholm)
    [T.range.HasOrthogonalProjection] (y : F) :
    T (hT.orthogonalFredholmPackage.quasiInverse y) = T.range.starProjection y := by
  rw [← comp_apply, hT.self_comp_orthogonalFredholmPackage_quasiInverse]

/-- The defect `id - T ∘L Q` of the orthogonal quasi-inverse on the codomain is the orthogonal
projection onto `ker T†`. -/
theorem IsFredholm.id_sub_self_comp_orthogonalFredholmPackage_quasiInverse (hT : T.IsFredholm) :
    .id 𝕜 F - T ∘L hT.orthogonalFredholmPackage.quasiInverse = ((T†).ker).starProjection := by
  have : T.range.HasOrthogonalProjection := hT.hasOrthogonalProjection_range
  rw [hT.self_comp_orthogonalFredholmPackage_quasiInverse]
  simp_rw [← T.orthogonal_range, Submodule.starProjection_orthogonal]

/-- **Moore–Penrose characterization of the orthogonal quasi-inverse.** For a Fredholm operator `T`
between Hilbert spaces, `hT.orthogonalFredholmPackage.quasiInverse` satisfies all four Penrose
equations for `T`. -/
theorem IsFredholm.isMoorePenroseInverse_orthogonalFredholmPackage_quasiInverse
    (hT : T.IsFredholm) :
    LinearMap.IsMoorePenroseInverse (T : E →ₗ[𝕜] F)
      (hT.orthogonalFredholmPackage.quasiInverse : F →ₗ[𝕜] E) := by
  rw [hT.orthogonalFredholmPackage_quasiInverse_eq]
  exact T.isMoorePenroseInverse_orthogonalQuasiInverse hT.isClosed_range

/-- Taking the Hilbert adjoint commutes with forming the canonical orthogonal quasi-inverse of a
Fredholm operator. -/
@[simp]
theorem IsFredholm.adjoint_orthogonalFredholmPackage_quasiInverse (hT : T.IsFredholm) :
    (hT.orthogonalFredholmPackage.quasiInverse)† =
      hT.adjoint.orthogonalFredholmPackage.quasiInverse := by
  rw [hT.orthogonalFredholmPackage_quasiInverse_eq,
    hT.adjoint.orthogonalFredholmPackage_quasiInverse_eq]
  exact T.adjoint_orthogonalQuasiInverse hT.isClosed_range

end OrthogonalPackage

end ContinuousLinearMap

end
