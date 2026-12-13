/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement

/-!
# The triangular normal form of operators near a Fredholm operator

Let `T₀ : E → F` be a Fredholm operator between Banach spaces and fix a Fredholm package for it:
decompositions `E = X₁ ⊕ X₀` and `F = Y₁ ⊕ Y₀` with `X₀ = ker T₀` and `Y₁ = range T₀`, the
summands `X₀` and `Y₀` finite-dimensional, in which `T₀` is `(α₀ 0; 0 0)` with `α₀ : X₁ ≃ Y₁`.
In the same decompositions every operator `T : E → F` is a block operator

`T = (A B; C D)`,  `A : X₁ → Y₁`, `B : X₀ → Y₁`, `C : X₁ → Y₀`, `D : X₀ → Y₀`

(`ContinuousLinearMap.FredholmPackage.block₁₁` and its three siblings). The blocks depend
continuously and linearly on `T`, and `A(T₀) = α₀` is invertible, so `A(T)` stays invertible for
`T` in a neighbourhood of `T₀` (Mathlib's `FredholmPackage.eventually_nhds_isInvertible`). On the
open set where `A(T)` is invertible, the unitriangular coordinate changes

`x ↦ (x₁ + A⁻¹ B x₀, x₀)` of `E` and `y ↦ (y₁, y₀ - C A⁻¹ y₁)` of `F`

(`ContinuousLinearMap.FredholmPackage.triangularDomainEquiv`,
`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv`) bring `T` to the block-diagonal
form `A(T) ⊕ S(T)`, where

`S(T) = D - C A⁻¹ B : X₀ → Y₀`

is the Schur complement (`ContinuousLinearMap.FredholmPackage.schurComplement`), an operator
between the fixed finite-dimensional spaces `X₀` and `Y₀`
(`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv_comp`). The coordinate changes, their
inverses and the Schur complement all depend continuously on `T` in the operator norm. Hence the
kernel and cokernel of `T` are those of the finite-dimensional map `S(T)`
(`ContinuousLinearMap.FredholmPackage.kerEquivSchurComplement`,
`ContinuousLinearMap.FredholmPackage.cokerEquivSchurComplement`), `T` is Fredholm, and its index is
`dim X₀ - dim Y₀ = ind T₀` (`ContinuousLinearMap.FredholmPackage.index_eq_finrank_sub_finrank`).
This recovers the openness of the Fredholm operators and the local constancy of the index with an
explicit continuous model: all the variation of the kernel and cokernel near `T₀` takes place in
the matrix `S(T)` between two fixed finite-dimensional spaces.

Between Hilbert spaces the canonical choice is the orthogonal package
`ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage` (in
`TauCeti/Analysis/Fredholm/OrthogonalPackage.lean`), for the orthogonal complements
`X₁ = (ker T₀)ᗮ` and `Y₀ = (range T₀)ᗮ = ker T₀†`. Its projections are the orthogonal projections,
so for it the reduced operator is `S(T) : ker T₀ → ker T₀†`.

## Main definitions

* `ContinuousLinearMap.FredholmPackage.block₁₁`, `block₁₀`, `block₀₁`, `block₀₀`: the blocks of an
  operator in the decompositions of a Fredholm package.
* `ContinuousLinearMap.FredholmPackage.schurComplement`: the Schur complement `D - C A⁻¹ B`.
* `ContinuousLinearMap.FredholmPackage.triangularDomainEquiv`,
  `ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv`: the triangular coordinate changes.
* `ContinuousLinearMap.FredholmPackage.kerEquivSchurComplement`,
  `ContinuousLinearMap.FredholmPackage.cokerEquivSchurComplement`: the kernel and cokernel of `T`
  as those of its Schur complement.

## Main results

* `ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv_comp`: the triangular normal form
  `Φ(T) ∘ T = (A(T) ⊕ S(T)) ∘ Ψ(T)`.
* `ContinuousLinearMap.FredholmPackage.continuousAt_schurComplement`,
  `ContinuousLinearMap.FredholmPackage.continuousAt_triangularDomainEquiv` and its siblings: norm
  continuity of the normal form in `T`.
* `ContinuousLinearMap.FredholmPackage.isFredholm_of_isInvertible_block₁₁`,
  `ContinuousLinearMap.FredholmPackage.index_eq_finrank_sub_finrank`: comparison with the openness
  of the Fredholm locus and the local constancy of the index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators. I*, Ann. of Math. 87 (1968),
  484–530, §1.
* D. S. Freed, *The Atiyah–Singer index theorem*, Bull. Amer. Math. Soc. 58 (2021), 517–566, §3.
-/

public section

open Module Topology Submodule

namespace ContinuousLinearMap.FredholmPackage

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-! ### The blocks of an operator -/

section Blocks

/-- The upper left block `A(T) : X₁ → Y₁` of an operator `T` in the decompositions
`E = X₁ ⊕ X₀` and `F = Y₁ ⊕ Y₀` of a Fredholm package. -/
noncomputable def block₁₁ (T : E →L[𝕜] F) : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁ :=
  pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL

/-- The upper right block `B(T) : X₀ → Y₁` of an operator `T` in the decompositions of a Fredholm
package. -/
noncomputable def block₁₀ (T : E →L[𝕜] F) : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₁ :=
  pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL

/-- The lower left block `C(T) : X₁ → Y₀` of an operator `T` in the decompositions of a Fredholm
package. -/
noncomputable def block₀₁ (T : E →L[𝕜] F) : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₀ :=
  pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm ∘L T ∘L
    pkg.decDom.X₁.subtypeL

/-- The lower right block `D(T) : X₀ → Y₀` of an operator `T` in the decompositions of a Fredholm
package. -/
noncomputable def block₀₀ (T : E →L[𝕜] F) : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm ∘L T ∘L
    pkg.decDom.X₀.subtypeL

@[simp]
theorem block₁₁_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.block₁₁ T x = pkg.decCodom.proj (T x) :=
  (rfl)

@[simp]
theorem block₁₀_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₀) :
    pkg.block₁₀ T x = pkg.decCodom.proj (T x) :=
  (rfl)

@[simp]
theorem block₀₁_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.block₀₁ T x =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T x) :=
  (rfl)

@[simp]
theorem block₀₀_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₀) :
    pkg.block₀₀ T x =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T x) :=
  (rfl)

theorem continuous_block₁₁ : Continuous pkg.block₁₁ :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem continuous_block₁₀ : Continuous pkg.block₁₀ :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem continuous_block₀₁ : Continuous pkg.block₀₁ :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

theorem continuous_block₀₀ : Continuous pkg.block₀₀ :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- At the base point, the upper left block is the isomorphism `α₀` of the package. -/
@[simp]
theorem block₁₁_self : pkg.block₁₁ T₀ = (pkg.equiv : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) := by
  ext x
  simp [pkg.eq_equiv]

theorem isInvertible_block₁₁_self : (pkg.block₁₁ T₀).IsInvertible :=
  pkg.block₁₁_self ▸ isInvertible_equiv

@[simp]
theorem block₁₀_self : pkg.block₁₀ T₀ = 0 := by
  ext x
  simp [pkg.eq_equiv]

@[simp]
theorem block₀₁_self : pkg.block₀₁ T₀ = 0 := by
  ext x
  simp [pkg.eq_equiv]

@[simp]
theorem block₀₀_self : pkg.block₀₀ T₀ = 0 := by
  ext x
  simp [pkg.eq_equiv]

/-- In the decompositions `E ≃ X₁ × X₀` and `F ≃ Y₁ × Y₀` of the package, an operator `T` is the
block operator `(A B; C D)` of its blocks. -/
theorem prodEquivOfIsTopCompl_symm_comp_eq (T : E →L[𝕜] F) :
    ((prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm : F →L[𝕜] _) ∘L T =
      ((pkg.block₁₁ T).coprod (pkg.block₁₀ T)).prod ((pkg.block₀₁ T).coprod (pkg.block₀₀ T)) ∘L
        ((prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm : E →L[𝕜] _) := by
  ext x <;>
  simp [prodEquivOfIsTopCompl_symm_apply, ← map_add,
    projection_add_projection_eq_self pkg.decDom.isTopCompl.isCompl]

end Blocks

/-! ### The Schur complement -/

section SchurComplement

/-- The **Schur complement** `S(T) = D - C A⁻¹ B : X₀ → Y₀` of an operator `T` in the
decompositions of a Fredholm package. It is a map between the fixed finite-dimensional summands
`X₀ = ker T₀` and `Y₀`, and it is meaningful where `A(T)` is invertible, in particular near `T₀`.
Elsewhere `A⁻¹` is read as `ContinuousLinearMap.inverse`, which is `0` there. -/
noncomputable def schurComplement (T : E →L[𝕜] F) : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  pkg.block₀₀ T - pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T

theorem schurComplement_def (T : E →L[𝕜] F) :
    pkg.schurComplement T =
      pkg.block₀₀ T - pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T :=
  (rfl)

/-- Where `A(T)` is the continuous linear equivalence `a`, the Schur complement of the package is
the Schur complement `ContinuousLinearEquiv.schurComplement` of the block operator of `T`. -/
theorem schurComplement_eq {T : E →L[𝕜] F} (a : pkg.decDom.X₁ ≃L[𝕜] pkg.decCodom.X₁)
    (ha : (a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) = pkg.block₁₁ T) :
    pkg.schurComplement T = a.schurComplement (pkg.block₁₀ T) (pkg.block₀₁ T) (pkg.block₀₀ T) := by
  rw [ContinuousLinearEquiv.schurComplement_eq_sub_comp_inverse, ha, schurComplement_def]

/-- The Schur complement of `T₀` itself vanishes. -/
@[simp]
theorem schurComplement_self : pkg.schurComplement T₀ = 0 := by
  simp [schurComplement_def]

variable [CompleteSpace E]

/-- The set of operators whose upper left block `A(T)` is invertible is open. -/
theorem isOpen_setOf_isInvertible_block₁₁ :
    IsOpen {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} := by
  have : CompleteSpace pkg.decDom.X₁ :=
    pkg.decDom.isTopCompl.isClosed.isComplete.completeSpace_coe
  exact isOpen_iff_mem_nhds.2 fun T hT ↦
    pkg.continuous_block₁₁.continuousAt.eventually (hT.eventually_nhds)

/-- The upper left block `A(T)` is invertible for every `T` near `T₀`. -/
theorem eventually_isInvertible_block₁₁ : ∀ᶠ T in 𝓝 T₀, (pkg.block₁₁ T).IsInvertible :=
  pkg.eventually_nhds_isInvertible

/-- The inverse `A(T)⁻¹` of the upper left block depends continuously on `T`, in the operator
norm, wherever `A(T)` is invertible. -/
theorem continuousAt_inverse_block₁₁ {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt (fun T ↦ (pkg.block₁₁ T).inverse) T :=
  pkg.continuous_block₁₁.continuousAt.clm_inverse_of_eventually_isInvertible
    (pkg.isOpen_setOf_isInvertible_block₁₁.mem_nhds hT)

/-- The Schur complement depends continuously on `T`, in the operator norm, wherever `A(T)` is
invertible. -/
theorem continuousAt_schurComplement {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt pkg.schurComplement T :=
  pkg.continuous_block₀₀.continuousAt.sub (pkg.continuous_block₀₁.continuousAt.clm_comp
    ((pkg.continuousAt_inverse_block₁₁ hT).clm_comp pkg.continuous_block₁₀.continuousAt))

theorem continuousOn_schurComplement :
    ContinuousOn pkg.schurComplement {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} :=
  fun _ hT ↦ (pkg.continuousAt_schurComplement hT).continuousWithinAt

end SchurComplement

/-! ### The triangular coordinate changes -/

section Triangular

/-- The upper unitriangular change of coordinates `x ↦ (x₁ + A⁻¹ B x₀, x₀)` of the domain
`E ≃ X₁ × X₀` of a Fredholm package, for the blocks `A`, `B` of `T`. -/
noncomputable def triangularDomainEquiv (T : E →L[𝕜] F) :
    E ≃L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀ :=
  (prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm.trans
    ((pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T).shearEquiv

/-- The lower unitriangular change of coordinates `y ↦ (y₁, y₀ - C A⁻¹ y₁)` of the codomain
`F ≃ Y₁ × Y₀` of a Fredholm package, for the blocks `A`, `C` of `T`. -/
noncomputable def triangularCodomainEquiv (T : E →L[𝕜] F) :
    F ≃L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀ :=
  (prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm.trans
    ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
      (-(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse)))

@[simp]
theorem triangularDomainEquiv_apply (T : E →L[𝕜] F) (x : E) :
    pkg.triangularDomainEquiv T x =
      (pkg.decDom.proj x + (pkg.block₁₁ T).inverse (pkg.block₁₀ T
          (pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x)),
        pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x) := by
  simp [triangularDomainEquiv, prodEquivOfIsTopCompl_symm_apply]

@[simp]
theorem triangularDomainEquiv_symm_apply (T : E →L[𝕜] F)
    (z : pkg.decDom.X₁ × pkg.decDom.X₀) :
    (pkg.triangularDomainEquiv T).symm z =
      ((z.1 - (pkg.block₁₁ T).inverse (pkg.block₁₀ T z.2) : pkg.decDom.X₁) : E) + z.2 := by
  simp [triangularDomainEquiv, prodEquivOfIsTopCompl_apply]

@[simp]
theorem triangularCodomainEquiv_apply (T : E →L[𝕜] F) (y : F) :
    pkg.triangularCodomainEquiv T y =
      (pkg.decCodom.proj y,
        pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y -
          pkg.block₀₁ T ((pkg.block₁₁ T).inverse (pkg.decCodom.proj y))) := by
  simp [triangularCodomainEquiv, prodEquivOfIsTopCompl_symm_apply, sub_eq_add_neg]

@[simp]
theorem triangularCodomainEquiv_symm_apply (T : E →L[𝕜] F)
    (w : pkg.decCodom.X₁ × pkg.decCodom.X₀) :
    (pkg.triangularCodomainEquiv T).symm w =
      (w.1 : F) + ((w.2 + pkg.block₀₁ T ((pkg.block₁₁ T).inverse w.1) : pkg.decCodom.X₀) : F) := by
  simp [triangularCodomainEquiv, prodEquivOfIsTopCompl_apply]

/-- **The triangular normal form.** Where the upper left block `A(T)` is invertible, the
triangular coordinate changes bring `T` to the block-diagonal operator `A(T) ⊕ S(T)`, with the
Schur complement `S(T) = D - C A⁻¹ B`. -/
theorem triangularCodomainEquiv_comp {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    (pkg.triangularCodomainEquiv T : F →L[𝕜] _) ∘L T =
      (pkg.block₁₁ T).prodMap (pkg.schurComplement T) ∘L
        (pkg.triangularDomainEquiv T : E →L[𝕜] _) := by
  -- The square `M ∘ U⁻¹ = L ∘ (A ⊕ S)` for the block operator `M` of `T`, with the shear `U` and
  -- the skew product `L` by `C A⁻¹`, solved for `M`.
  have h := congrArg (· ∘L (((pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T).shearEquiv :
      pkg.decDom.X₁ × pkg.decDom.X₀ →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀))
    (hT.toContinuousLinearEquiv.coprod_prod_coprod_comp_shearEquiv_symm (pkg.block₁₀ T)
      (pkg.block₀₁ T) (pkg.block₀₀ T))
  simp only [← pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv,
    hT.coe_toContinuousLinearEquiv_symm, hT.coe_toContinuousLinearEquiv, comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, comp_id] at h
  -- The skew product by `-(C A⁻¹)` is the inverse of `L`.
  have hL : ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
      (-(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse)) :
        pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] _) ∘L
      ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
        (pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse) :
          pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] _) = .id 𝕜 _ := by
    ext <;> simp
  rw [triangularCodomainEquiv, triangularDomainEquiv, ← ContinuousLinearEquiv.comp_coe,
    ← ContinuousLinearEquiv.comp_coe, comp_assoc, prodEquivOfIsTopCompl_symm_comp_eq, h]
  simp only [← comp_assoc, hL, id_comp]

/-- The triangular normal form, solved for `T`. -/
theorem eq_triangularCodomainEquiv_symm_comp {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    T = ((pkg.triangularCodomainEquiv T).symm : _ →L[𝕜] F) ∘L
      (pkg.block₁₁ T).prodMap (pkg.schurComplement T) ∘L
        (pkg.triangularDomainEquiv T : E →L[𝕜] _) := by
  rw [← pkg.triangularCodomainEquiv_comp hT, ← comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, id_comp]

variable [CompleteSpace E]

/-- The triangular change of coordinates of the domain depends continuously on `T` wherever
`A(T)` is invertible. -/
theorem continuousAt_triangularDomainEquiv {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ (pkg.triangularDomainEquiv T : E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀)) T := by
  -- The shear along `f` is `id + inl ∘ f ∘ snd`, which is continuous in `f`.
  have h : (fun T ↦ (pkg.triangularDomainEquiv T : E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀)) =
      fun T ↦ (.id 𝕜 _ + inl 𝕜 _ _ ∘L ((pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T) ∘L snd 𝕜 _ _) ∘L
        ((prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm : E →L[𝕜] _) := by
    ext T x <;> simp [triangularDomainEquiv]
  rw [h]
  exact (continuousAt_const.add (continuousAt_const.clm_comp
    (((pkg.continuousAt_inverse_block₁₁ hT).clm_comp pkg.continuous_block₁₀.continuousAt).clm_comp
      continuousAt_const))).clm_comp continuousAt_const

/-- The inverse of the triangular change of coordinates of the domain depends continuously on `T`
wherever `A(T)` is invertible. -/
theorem continuousAt_triangularDomainEquiv_symm {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ ((pkg.triangularDomainEquiv T).symm : pkg.decDom.X₁ × pkg.decDom.X₀ →L[𝕜] E)) T :=
  (pkg.continuousAt_triangularDomainEquiv hT).continuousLinearEquiv_symm

/-- The triangular change of coordinates of the codomain depends continuously on `T` wherever
`A(T)` is invertible. -/
theorem continuousAt_triangularCodomainEquiv {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ (pkg.triangularCodomainEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀)) T := by
  -- The skew product along `g` is `id + inr ∘ g ∘ fst`, which is continuous in `g`.
  have h : (fun T ↦ (pkg.triangularCodomainEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀)) =
      fun T ↦ (.id 𝕜 _ + inr 𝕜 _ _ ∘L (-(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse)) ∘L
        fst 𝕜 _ _) ∘L ((prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm : F →L[𝕜] _) := by
    ext T x <;> simp [triangularCodomainEquiv]
  rw [h]
  exact (continuousAt_const.add (continuousAt_const.clm_comp
    ((pkg.continuous_block₀₁.continuousAt.clm_comp
      (pkg.continuousAt_inverse_block₁₁ hT)).neg.clm_comp continuousAt_const))).clm_comp
    continuousAt_const

/-- The inverse of the triangular change of coordinates of the codomain depends continuously on
`T` wherever `A(T)` is invertible. -/
theorem continuousAt_triangularCodomainEquiv_symm {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ ((pkg.triangularCodomainEquiv T).symm : pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] F))
      T :=
  (pkg.continuousAt_triangularCodomainEquiv hT).continuousLinearEquiv_symm

end Triangular

/-! ### Kernel, cokernel and index -/

section KerCoker

variable {T : E →L[𝕜] F}

/-- `prodEquivOfIsTopCompl_symm_comp_eq` for the underlying linear maps, with the invertible upper
left block written as a continuous linear equivalence `a`: the form taken by the comparisons of
kernels and cokernels with those of block operators. -/
private theorem toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq
    (a : pkg.decDom.X₁ ≃L[𝕜] pkg.decCodom.X₁)
    (ha : (a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) = pkg.block₁₁ T) :
    ((prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm.toLinearEquiv :
        F →ₗ[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘ₗ (T : E →ₗ[𝕜] F) =
      ((((a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).coprod (pkg.block₁₀ T)).prod
          ((pkg.block₀₁ T).coprod (pkg.block₀₀ T)) : _ →L[𝕜] _) : _ →ₗ[𝕜] _) ∘ₗ
        ((prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm.toLinearEquiv :
          E →ₗ[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) := by
  rw [ha]
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun (pkg.prodEquivOfIsTopCompl_symm_comp_eq T) x

/-- Where `A(T)` is invertible, the kernel of `T` is the kernel of its Schur complement
`S(T) = D - C A⁻¹ B`, through the projection `x ↦ x₀` onto `X₀` along `X₁`
(`ContinuousLinearMap.FredholmPackage.coe_kerEquivSchurComplement_apply`), with inverse
`z ↦ z - A⁻¹ B z` (`ContinuousLinearMap.FredholmPackage.coe_kerEquivSchurComplement_symm_apply`). -/
noncomputable def kerEquivSchurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    (T : E →ₗ[𝕜] F).ker ≃ₗ[𝕜] (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).ker :=
  (LinearMap.kerEquivOfComp _ _
      (pkg.toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq _
        hT.coe_toContinuousLinearEquiv)).trans <|
    (hT.toContinuousLinearEquiv.kerCoprodProdCoprodEquiv _ _ _).trans <| LinearEquiv.ofEq _ _ <| by
      rw [pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv]

@[simp]
theorem coe_kerEquivSchurComplement_apply (hT : (pkg.block₁₁ T).IsInvertible)
    (x : (T : E →ₗ[𝕜] F).ker) :
    (pkg.kerEquivSchurComplement hT x : pkg.decDom.X₀) =
      pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x := by
  rw [kerEquivSchurComplement, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, ContinuousLinearEquiv.coe_kerCoprodProdCoprodEquiv_apply,
    LinearMap.coe_kerEquivOfComp_apply]
  simp

@[simp]
theorem coe_kerEquivSchurComplement_symm_apply (hT : (pkg.block₁₁ T).IsInvertible)
    (z : (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).ker) :
    ((pkg.kerEquivSchurComplement hT).symm z : E) =
      ((-(pkg.block₁₁ T).inverse (pkg.block₁₀ T z) : pkg.decDom.X₁) : E) + (z : E) := by
  set w := (pkg.kerEquivSchurComplement hT).symm z
  -- The `X₀`-component of `w` is `z`, and `T w = 0` forces its `X₁`-component to be `-A⁻¹ B z`.
  have h₀ : pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm w = z := by
    rw [← coe_kerEquivSchurComplement_apply pkg hT, LinearEquiv.apply_symm_apply]
  have h₁ : pkg.block₁₁ T (pkg.decDom.proj w) + pkg.block₁₀ T (z : pkg.decDom.X₀) = 0 := by
    have h := congr(($(pkg.prodEquivOfIsTopCompl_symm_comp_eq T) w).1)
    simp only [coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      prodEquivOfIsTopCompl_symm_apply, prod_apply, coprod_apply, h₀] at h
    have hw : T w = 0 := w.property
    rw [← h, hw, map_zero]
  have h₂ : pkg.decDom.proj w = -(pkg.block₁₁ T).inverse (pkg.block₁₀ T z) := by
    rw [← hT.inverse_apply_self (pkg.decDom.proj w), eq_neg_iff_add_eq_zero.2 h₁, map_neg]
  rw [← h₂, ← h₀]
  exact (projection_add_projection_eq_self pkg.decDom.isTopCompl.isCompl _).symm

/-- Where `A(T)` is invertible, the cokernel of `T` is the cokernel of its Schur complement
`S(T) = D - C A⁻¹ B`, through `[y] ↦ [y₀ - C A⁻¹ y₁]`
(`ContinuousLinearMap.FredholmPackage.cokerEquivSchurComplement_mk`). -/
noncomputable def cokerEquivSchurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    (F ⧸ (T : E →ₗ[𝕜] F).range) ≃ₗ[𝕜]
      pkg.decCodom.X₀ ⧸ (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).range :=
  (LinearMap.cokerEquivOfComp _ _
      (pkg.toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq _
        hT.coe_toContinuousLinearEquiv)).trans <|
    (hT.toContinuousLinearEquiv.cokerCoprodProdCoprodEquiv _ _ _).trans <|
      Submodule.quotEquivOfEq _ _ <| by rw [pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv]

@[simp]
theorem cokerEquivSchurComplement_mk (hT : (pkg.block₁₁ T).IsInvertible) (y : F) :
    pkg.cokerEquivSchurComplement hT (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y -
          pkg.block₀₁ T ((pkg.block₁₁ T).inverse (pkg.decCodom.proj y))) := by
  rw [cokerEquivSchurComplement, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.cokerEquivOfComp_mk, ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv_mk,
    Submodule.quotEquivOfEq_mk]
  simp [-block₀₁_apply]

/-- Where `A(T)` is invertible, `T` has the index of its Schur complement. -/
theorem index_eq_index_schurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = (pkg.schurComplement T).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, (pkg.kerEquivSchurComplement hT).finrank_eq,
    (pkg.cokerEquivSchurComplement hT).finrank_eq]

/-- Where `A(T)` is invertible, the index of `T` is `dim X₀ - dim Y₀`, the index of `T₀`. -/
theorem index_eq_finrank_sub_finrank (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = finrank 𝕜 pkg.decDom.X₀ - finrank 𝕜 pkg.decCodom.X₀ := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  rw [pkg.index_eq_index_schurComplement hT, index_eq_of_finiteDimensional]

/-- Where `A(T)` is invertible, `T` has the index of `T₀`. -/
theorem index_eq_of_isInvertible_block₁₁ (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = T₀.index := by
  rw [pkg.index_eq_finrank_sub_finrank hT,
    pkg.index_eq_finrank_sub_finrank pkg.isInvertible_block₁₁_self]

/-- Where `A(T)` is invertible, `T` is Fredholm. -/
theorem isFredholm_of_isInvertible_block₁₁ [CompleteSpace 𝕜] (hT : (pkg.block₁₁ T).IsInvertible) :
    T.IsFredholm := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  rw [pkg.eq_triangularCodomainEquiv_symm_comp hT]
  exact ((hT.isFredholm.prodMap (isFredholm_of_finiteDimensional _)).comp_equiv _).equiv_comp _

end KerCoker

end ContinuousLinearMap.FredholmPackage
