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

Its associated continuous quasi-inverse `hT.orthogonalFredholmPackage.quasiInverse` agrees with the
closed-range orthogonal quasi-inverse `T.orthogonalQuasiInverse hT.isClosed_range`
(`IsFredholm.orthogonalFredholmPackage_quasiInverse_eq`), so all properties of
`T.orthogonalQuasiInverse`—its vanishing on `ker T†`, its orthogonal-projection products with `T`,
the four Penrose equations, and compatibility with Hilbert adjoints—transfer immediately.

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
* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_equiv`: the essential isomorphism of the
  orthogonal Fredholm package agrees with `ContinuousLinearMap.orthogonalKerEquivRange`.
* `ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage_quasiInverse_eq`: the orthogonal
  Fredholm package quasi-inverse equals `ContinuousLinearMap.orthogonalQuasiInverse`.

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
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decDom_X₁ _).trans ?_
  dsimp only [IsFredholm.orthogonalFredholmPackage, IsFredholm.fredholmPackage,
    FredholmDecomposition.proj]
  exact congrArg Subtype.val
    (DFunLike.congr_fun (Submodule.projectionOntoL_orthogonal_eq_orthogonalProjectionOnto _) x)

/-- Transported along `orthogonalFredholmPackage_decCodom_X₁`, the essential codomain projection of
the orthogonal Fredholm package is `T.range.orthogonalProjectionOnto`. -/
theorem IsFredholm.orthogonalFredholmPackage_decCodom_proj (hT : T.IsFredholm)
    [T.range.HasOrthogonalProjection] :
    (ContinuousLinearEquiv.ofEq _ _ hT.orthogonalFredholmPackage_decCodom_X₁ :
        hT.orthogonalFredholmPackage.decCodom.X₁ →L[𝕜] T.range) ∘L
      hT.orthogonalFredholmPackage.decCodom.proj = T.range.orthogonalProjectionOnto := by
  ext y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  refine (LinearEquiv.coe_ofEq_apply hT.orthogonalFredholmPackage_decCodom_X₁ _).trans ?_
  dsimp only [IsFredholm.orthogonalFredholmPackage, IsFredholm.fredholmPackage,
    FredholmDecomposition.proj]
  exact congrArg Subtype.val
    (DFunLike.congr_fun (T.projectionOntoL_range_ker_adjoint_eq_orthogonalProjectionOnto
      hT.isClosed_range) y)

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

/-! ### The orthogonal quasi-inverse -/

/-- The canonical quasi-inverse of the orthogonal Fredholm package agrees with the closed-range
orthogonal quasi-inverse `ContinuousLinearMap.orthogonalQuasiInverse`. -/
@[simp]
theorem IsFredholm.orthogonalFredholmPackage_quasiInverse_eq (hT : T.IsFredholm) :
    hT.orthogonalFredholmPackage.quasiInverse = T.orthogonalQuasiInverse hT.isClosed_range := by
  have : T.range.HasOrthogonalProjection := hT.hasOrthogonalProjection_range
  ext y
  have hx₁ : hT.orthogonalFredholmPackage.quasiInverse y ∈ (T.ker)ᗮ := by
    rw [← hT.orthogonalFredholmPackage_decDom_X₁, ← hT.orthogonalFredholmPackage.range_quasiInverse]
    exact LinearMap.mem_range_self _ y
  have hx₂ : T.orthogonalQuasiInverse hT.isClosed_range y ∈ (T.ker)ᗮ :=
    T.orthogonalQuasiInverse_apply_mem_orthogonal_ker hT.isClosed_range y
  have hT₁ : T (hT.orthogonalFredholmPackage.quasiInverse y) = T.range.starProjection y := by
    rw [← ContinuousLinearMap.comp_apply, FredholmPackage.self_comp_quasiInverse,
      hT.subtypeL_comp_orthogonalFredholmPackage_decCodom_proj]
  have hT₂ : T (T.orthogonalQuasiInverse hT.isClosed_range y) = T.range.starProjection y :=
    T.apply_orthogonalQuasiInverse hT.isClosed_range y
  have hker : hT.orthogonalFredholmPackage.quasiInverse y -
      T.orthogonalQuasiInverse hT.isClosed_range y ∈ T.ker := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hT₁, hT₂, sub_self]
  exact sub_eq_zero.mp <| Submodule.disjoint_def.mp T.ker.isCompl_orthogonal.symm.disjoint _
    (Submodule.sub_mem _ hx₁ hx₂) hker

end OrthogonalPackage

end ContinuousLinearMap

end
