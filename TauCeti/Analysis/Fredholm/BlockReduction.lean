/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.Analysis.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.SchurComplement
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Block triangular reduction and Schur complements for Fredholm packages

Given a `FredholmPackage` `pkg` for an operator `T₀ : E →L[𝕜] F`, the topological decompositions
`E = X₁ ⊕ X₀` and `F = Y₁ ⊕ Y₀` identify every continuous linear operator `T : E →L[𝕜] F` with a
`2 × 2` block matrix
$$\begin{pmatrix} A & B \\ C & D \end{pmatrix} : X₁ \times X₀ \to Y₁ \times Y₀,$$
where at `T = T₀` the top-left block `A` is `pkg.equiv` and `B`, `C`, `D` vanish.

Whenever the top-left block `A = pkg.topLeftBlock T` is invertible—which on normed spaces with
complete `X₁` (and in particular on Banach spaces) holds for every `T` in an operator-norm
neighborhood of `T₀`—block Gaussian elimination via the triangular coordinate equivalences
`pkg.domTriangularEquiv T` and `pkg.codomTriangularEquiv T` conjugates `T` into the exact
block-diagonal operator `A.prodMap (pkg.schurComplement T)`, where
`pkg.schurComplement T = D - C ∘L A.inverse ∘L B : X₀ →L[𝕜] Y₀` acts between the finite-dimensional
inessential summands.

Consequently:
* the kernel and cokernel of `T` are canonically isomorphic as topological vector spaces to the
  kernel and cokernel of the finite-dimensional Schur complement `pkg.schurComplement T`;
* `T` is invertible if and only if `pkg.schurComplement T` is invertible;
* `T` is Fredholm with `T.index = (pkg.schurComplement T).index = dim X₀ - dim Y₀ = T₀.index`;
* on normed spaces with complete `X₁`, `A.inverse`, `pkg.schurComplement T`, and both directions
  of the triangular coordinate equivalences depend continuously in operator norm on `T` at every
  operator with invertible top-left block, and on Banach-domain spaces the block-diagonal normal
  form holds on an operator-norm neighborhood of `T₀`.

## Main declarations

* `ContinuousLinearMap.FredholmPackage.topLeftBlock`,
  `ContinuousLinearMap.FredholmPackage.topRightBlock`,
  `ContinuousLinearMap.FredholmPackage.botLeftBlock`, and
  `ContinuousLinearMap.FredholmPackage.botRightBlock`: the four entries of `T` in the package
  splittings.
* `ContinuousLinearMap.FredholmPackage.schurComplement`: the finite-dimensional Schur complement
  `D - C ∘L A.inverse ∘L B : X₀ →L[𝕜] Y₀`.
* `ContinuousLinearMap.FredholmPackage.domTriangularEquiv` and
  `ContinuousLinearMap.FredholmPackage.codomTriangularEquiv`: the column- and row-elimination
  continuous linear equivalences.
* `ContinuousLinearMap.FredholmPackage.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv`:
  operator-level identification of `T` in package coordinates as a `2 × 2` block operator.
* `ContinuousLinearMap.FredholmPackage.codomTriangularEquiv_comp_self_comp_domTriangularEquiv`:
  exact block-diagonalization into `A.prodMap (pkg.schurComplement T)`.
* `ContinuousLinearMap.FredholmPackage.domTriangularEquiv_symm_mem_ker_iff` and
  `ContinuousLinearMap.FredholmPackage.codomTriangularEquiv_snd_mem_range_iff`: membership
  criteria for `ker T` and `range T` in triangular coordinates.
* `ContinuousLinearMap.FredholmPackage.kerEquivSchurComplementKer` and
  `ContinuousLinearMap.FredholmPackage.cokerEquivSchurComplementCoker`: continuous linear
  equivalences identifying `ker T` and `F ⧸ range T` with the kernel and cokernel of the Schur
  complement.
* `ContinuousLinearMap.FredholmPackage.isInvertible_iff_isInvertible_schurComplement`:
  invertibility reduction to the finite-dimensional Schur complement.
* `ContinuousLinearMap.FredholmPackage.isFredholm_iff_isFredholm_schurComplement`,
  `ContinuousLinearMap.FredholmPackage.isFredholm_of_isInvertible_topLeftBlock`, and
  `ContinuousLinearMap.FredholmPackage.index_eq_index_schurComplement`: Fredholmness and index
  reduction to the finite-dimensional Schur complement.
* `ContinuousLinearMap.FredholmPackage.continuousAt_schurComplement`,
  `ContinuousLinearMap.FredholmPackage.continuousAt_domTriangularEquiv`,
  `ContinuousLinearMap.FredholmPackage.continuousAt_domTriangularEquiv_symm`,
  `ContinuousLinearMap.FredholmPackage.continuousAt_codomTriangularEquiv`, and
  `ContinuousLinearMap.FredholmPackage.continuousAt_codomTriangularEquiv_symm`: operator-norm
  continuity when `X₁` is complete.
* `ContinuousLinearMap.FredholmPackage.eventually_nhds_isInvertible_topLeftBlock` and
  `eventually_nhds_codomTriangularEquiv_comp_self_comp_domTriangularEquiv`: persistence of top-left
  invertibility and block-diagonalization near `T₀` when `E` is complete.

## References

* N. Bourbaki, *Théories Spectrales*, Chapitre III, §3, n° 2–3.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.1.
-/

public section

open Filter Module Submodule Topology

namespace ContinuousLinearMap.FredholmPackage

section Blocks

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-! ### `2 × 2` blocks -/

/-- Top-left (essential-to-essential) block `X₁ →L[𝕜] Y₁` of an operator `T`. -/
noncomputable def topLeftBlock :
    (E →L[𝕜] F) →L[𝕜] (pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) :=
  pkg.decCodom.proj.postcompPrecomp pkg.decDom.X₁.subtypeL

/-- Defining formula for `topLeftBlock`. -/
theorem topLeftBlock_def (T : E →L[𝕜] F) :
    pkg.topLeftBlock T = pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL :=
  ContinuousLinearMap.postcompPrecomp_apply _ _ T

/-- Pointwise formula for `topLeftBlock`. -/
@[simp]
theorem topLeftBlock_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.topLeftBlock T x = pkg.decCodom.proj (T x) := by
  simp [topLeftBlock_def]

/-- Top-right (inessential-to-essential) block `X₀ →L[𝕜] Y₁` of an operator `T`. -/
noncomputable def topRightBlock :
    (E →L[𝕜] F) →L[𝕜] (pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₁) :=
  pkg.decCodom.proj.postcompPrecomp pkg.decDom.X₀.subtypeL

/-- Defining formula for `topRightBlock`. -/
theorem topRightBlock_def (T : E →L[𝕜] F) :
    pkg.topRightBlock T = pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₀.subtypeL :=
  ContinuousLinearMap.postcompPrecomp_apply _ _ T

/-- Pointwise formula for `topRightBlock`. -/
@[simp]
theorem topRightBlock_apply (T : E →L[𝕜] F) (k : pkg.decDom.X₀) :
    pkg.topRightBlock T k = pkg.decCodom.proj (T k) := by
  simp [topRightBlock_def]

/-- Bottom-left (essential-to-inessential) block `X₁ →L[𝕜] Y₀` of an operator `T`. -/
noncomputable def botLeftBlock :
    (E →L[𝕜] F) →L[𝕜] (pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₀) :=
  (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm).postcompPrecomp
    pkg.decDom.X₁.subtypeL

/-- Defining formula for `botLeftBlock`. -/
theorem botLeftBlock_def (T : E →L[𝕜] F) :
    pkg.botLeftBlock T =
      (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm) ∘L
        T ∘L pkg.decDom.X₁.subtypeL :=
  ContinuousLinearMap.postcompPrecomp_apply _ _ T

/-- Pointwise formula for `botLeftBlock`. -/
@[simp]
theorem botLeftBlock_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.botLeftBlock T x =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T x) := by
  simp [botLeftBlock_def]

/-- Bottom-right (inessential-to-inessential) block `X₀ →L[𝕜] Y₀` of an operator `T`. -/
noncomputable def botRightBlock :
    (E →L[𝕜] F) →L[𝕜] (pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀) :=
  (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm).postcompPrecomp
    pkg.decDom.X₀.subtypeL

/-- Defining formula for `botRightBlock`. -/
theorem botRightBlock_def (T : E →L[𝕜] F) :
    pkg.botRightBlock T =
      (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm) ∘L
        T ∘L pkg.decDom.X₀.subtypeL :=
  ContinuousLinearMap.postcompPrecomp_apply _ _ T

/-- Pointwise formula for `botRightBlock`. -/
@[simp]
theorem botRightBlock_apply (T : E →L[𝕜] F) (k : pkg.decDom.X₀) :
    pkg.botRightBlock T k =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T k) := by
  simp [botRightBlock_def]

/-- At the base operator `T₀`, the top-left block is `pkg.equiv`. -/
@[simp]
theorem topLeftBlock_self :
    pkg.topLeftBlock T₀ = (pkg.equiv : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) := by
  ext x
  simp [topLeftBlock_def, pkg.eq_equiv]

/-- At the base operator `T₀`, the top-left block is invertible. -/
theorem isInvertible_topLeftBlock_self : (pkg.topLeftBlock T₀).IsInvertible := by
  rw [pkg.topLeftBlock_self]
  exact ContinuousLinearMap.isInvertible_equiv

/-- At the base operator `T₀`, the inverse of the top-left block is `pkg.equiv.symm`. -/
theorem inverse_topLeftBlock_self :
    (pkg.topLeftBlock T₀).inverse = (pkg.equiv.symm : pkg.decCodom.X₁ →L[𝕜] pkg.decDom.X₁) := by
  rw [pkg.topLeftBlock_self, ContinuousLinearMap.inverse_equiv]

/-- At the base operator `T₀`, the top-right block vanishes. -/
@[simp]
theorem topRightBlock_self : pkg.topRightBlock T₀ = 0 := by
  ext k
  have hk : pkg.decDom.proj (k : E) = 0 :=
    pkg.decDom.X₁.projectionOntoL_apply_right pkg.decDom.isTopCompl k
  simp [topRightBlock_def, pkg.eq_equiv, hk]

/-- At the base operator `T₀`, the bottom-left block vanishes. -/
@[simp]
theorem botLeftBlock_self : pkg.botLeftBlock T₀ = 0 := by
  ext x
  simp [botLeftBlock_def, pkg.eq_equiv,
    pkg.decCodom.X₀.projectionOntoL_apply_right pkg.decCodom.isTopCompl.symm]

/-- At the base operator `T₀`, the bottom-right block vanishes. -/
@[simp]
theorem botRightBlock_self : pkg.botRightBlock T₀ = 0 := by
  ext k
  simp [botRightBlock_def, pkg.eq_equiv]

/-! ### Schur complement and triangular coordinate equivalences -/

/-- The finite-dimensional **Schur complement** `D - C ∘L A.inverse ∘L B : X₀ →L[𝕜] Y₀` of `T`
with respect to the Fredholm package `pkg`. Outside operators with invertible top-left block `A`,
`A.inverse` is `0` and this reduces to `D`. -/
noncomputable def schurComplement (T : E →L[𝕜] F) : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  (pkg.topLeftBlock T).schurComplement (pkg.topRightBlock T)
    (pkg.botLeftBlock T) (pkg.botRightBlock T)

/-- Defining formula for `schurComplement`. -/
theorem schurComplement_def (T : E →L[𝕜] F) :
    pkg.schurComplement T =
      pkg.botRightBlock T -
        pkg.botLeftBlock T ∘L (pkg.topLeftBlock T).inverse ∘L pkg.topRightBlock T :=
  ContinuousLinearMap.schurComplement_def _ _ _ _

/-- Pointwise formula for `schurComplement`. -/
@[simp]
theorem schurComplement_apply (T : E →L[𝕜] F) (k : pkg.decDom.X₀) :
    pkg.schurComplement T k =
      pkg.botRightBlock T k -
        pkg.botLeftBlock T ((pkg.topLeftBlock T).inverse (pkg.topRightBlock T k)) :=
  ContinuousLinearMap.schurComplement_apply _ _ _ _ _

/-- At the base operator `T₀`, the Schur complement vanishes. -/
@[simp]
theorem schurComplement_self : pkg.schurComplement T₀ = 0 := by
  simp [schurComplement_def]

/-- Row-elimination coordinate equivalence `F ≃L[𝕜] (Y₁ × Y₀)` sending
`y ↦ (proj y, P_Y₀ y - C (A.inverse (proj y)))`. -/
noncomputable def codomTriangularEquiv (T : E →L[𝕜] F) :
    F ≃L[𝕜] (pkg.decCodom.X₁ × pkg.decCodom.X₀) :=
  (pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm.trans
    ((pkg.topLeftBlock T).schurLowerEquiv (pkg.botLeftBlock T)).symm

/-- Pointwise formula for `codomTriangularEquiv`. -/
@[simp]
theorem codomTriangularEquiv_apply (T : E →L[𝕜] F) (y : F) :
    pkg.codomTriangularEquiv T y =
      (pkg.decCodom.proj y,
        pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y -
          pkg.botLeftBlock T ((pkg.topLeftBlock T).inverse (pkg.decCodom.proj y))) := by
  simp [codomTriangularEquiv, Submodule.prodEquivOfIsTopCompl_symm_apply]

/-- Pointwise formula for `codomTriangularEquiv.symm`. -/
@[simp]
theorem codomTriangularEquiv_symm_apply (T : E →L[𝕜] F)
    (q : pkg.decCodom.X₁ × pkg.decCodom.X₀) :
    (pkg.codomTriangularEquiv T).symm q =
      (q.1 : F) +
        ((q.2 + pkg.botLeftBlock T ((pkg.topLeftBlock T).inverse q.1) : pkg.decCodom.X₀) : F) := by
  simp [codomTriangularEquiv, Submodule.prodEquivOfIsTopCompl_apply]

/-- At the base operator `T₀`, `codomTriangularEquiv` reduces to
`(pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm`. -/
@[simp]
theorem codomTriangularEquiv_self :
    pkg.codomTriangularEquiv T₀ =
      (pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm := by
  ext y <;> simp

/-- Operator-level expression for `pkg.codomTriangularEquiv T` as a continuous linear map. -/
theorem toContinuousLinearMap_codomTriangularEquiv (T : E →L[𝕜] F) :
    (pkg.codomTriangularEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) =
      pkg.decCodom.proj.prod
        (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm -
          pkg.botLeftBlock T ∘L (pkg.topLeftBlock T).inverse ∘L pkg.decCodom.proj) :=
  ContinuousLinearMap.ext fun y ↦ Prod.ext (by simp) (by simp)

section DomTriangular

variable [IsTopologicalAddGroup E]

/-- Column-elimination coordinate equivalence `(X₁ × X₀) ≃L[𝕜] E` sending
`(x, k) ↦ ((x - A.inverse (B k) : X₁) : E) + (k : E)`. -/
noncomputable def domTriangularEquiv (T : E →L[𝕜] F) :
    (pkg.decDom.X₁ × pkg.decDom.X₀) ≃L[𝕜] E :=
  ((pkg.topLeftBlock T).schurUpperEquiv (pkg.topRightBlock T)).symm.trans
    (pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl)

/-- Pointwise formula for `domTriangularEquiv`. -/
@[simp]
theorem domTriangularEquiv_apply (T : E →L[𝕜] F) (p : pkg.decDom.X₁ × pkg.decDom.X₀) :
    pkg.domTriangularEquiv T p =
      ((p.1 - (pkg.topLeftBlock T).inverse (pkg.topRightBlock T p.2) : pkg.decDom.X₁) : E) +
        (p.2 : E) := by
  simp [domTriangularEquiv, Submodule.prodEquivOfIsTopCompl_apply]

/-- Pointwise formula for `domTriangularEquiv.symm`. -/
@[simp]
theorem domTriangularEquiv_symm_apply (T : E →L[𝕜] F) (v : E) :
    (pkg.domTriangularEquiv T).symm v =
      (pkg.decDom.proj v +
          (pkg.topLeftBlock T).inverse
            (pkg.topRightBlock T
              (pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm v)),
        pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm v) := by
  simp [domTriangularEquiv, Submodule.prodEquivOfIsTopCompl_symm_apply]

/-- At the base operator `T₀`, `domTriangularEquiv` reduces to
`pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl`. -/
@[simp]
theorem domTriangularEquiv_self :
    pkg.domTriangularEquiv T₀ =
      pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl := by
  ext p
  simp

/-- Operator-level expression for `pkg.domTriangularEquiv T` as a continuous linear map. -/
theorem toContinuousLinearMap_domTriangularEquiv (T : E →L[𝕜] F) :
    (pkg.domTriangularEquiv T : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      (pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl :
          (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) ∘L
        ((ContinuousLinearMap.fst 𝕜 pkg.decDom.X₁ pkg.decDom.X₀ -
            (pkg.topLeftBlock T).inverse ∘L pkg.topRightBlock T ∘L
              ContinuousLinearMap.snd 𝕜 pkg.decDom.X₁ pkg.decDom.X₀).prod
          (ContinuousLinearMap.snd 𝕜 pkg.decDom.X₁ pkg.decDom.X₀)) :=
  ContinuousLinearMap.ext fun p ↦ by simp [Submodule.prodEquivOfIsTopCompl_apply]

end DomTriangular

end Blocks

section TVS

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul 𝕜 F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-- Action of `T` in the product coordinates `X₁ × X₀` and `Y₁ × Y₀` in terms of its four blocks. -/
theorem decCodom_prodEquiv_symm_apply_decDom_prodEquiv (T : E →L[𝕜] F)
    (p : pkg.decDom.X₁ × pkg.decDom.X₀) :
    (pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm
        (T (pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl p)) =
      (pkg.topLeftBlock T p.1 + pkg.topRightBlock T p.2,
        pkg.botLeftBlock T p.1 + pkg.botRightBlock T p.2) := by
  simp [Submodule.prodEquivOfIsTopCompl_apply, Submodule.prodEquivOfIsTopCompl_symm_apply, map_add]

/-- In package coordinates, `T` is the `2 × 2` block operator formed by its four blocks. -/
theorem decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv (T : E →L[𝕜] F) :
    ((pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm :
        F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
      (pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl :
        (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      ((pkg.topLeftBlock T).coprod (pkg.topRightBlock T)).prod
        ((pkg.botLeftBlock T).coprod (pkg.botRightBlock T)) := by
  ext p <;> simp

/-! ### Exact block-diagonalization and kernel/cokernel reduction -/

/-- **Block-diagonalization of an operator with invertible top-left block.** Whenever
`A = pkg.topLeftBlock T` is invertible, the triangular coordinate equivalences conjugate `T` into
the block-diagonal operator `A.prodMap (pkg.schurComplement T)`. -/
theorem codomTriangularEquiv_comp_self_comp_domTriangularEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    (pkg.codomTriangularEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
        (pkg.domTriangularEquiv T : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      (pkg.topLeftBlock T).prodMap (pkg.schurComplement T) := by
  obtain ⟨A, hAe⟩ := hA
  let eDom := pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl
  let eCodom := pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl
  let L := (A : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).schurLowerEquiv (pkg.botLeftBlock T)
  let U := (A : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).schurUpperEquiv (pkg.topRightBlock T)
  have hM := pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv T
  rw [← hAe,
    ContinuousLinearEquiv.coprod_prod_coprod_eq_schurLowerEquiv_comp_prodMap_comp_schurUpperEquiv]
    at hM
  have hcodom : (pkg.codomTriangularEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) =
      (L.symm : (pkg.decCodom.X₁ × pkg.decCodom.X₀) →L[𝕜] _) ∘L
        (eCodom.symm : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) := by
    simp [codomTriangularEquiv, ← hAe, L, eCodom]
  have hdom : (pkg.domTriangularEquiv T : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      (eDom : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) ∘L
        (U.symm : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] _) := by
    simp [domTriangularEquiv, ← hAe, U, eDom]
  have hassoc : (pkg.codomTriangularEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
      (pkg.domTriangularEquiv T : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      (L.symm : (pkg.decCodom.X₁ × pkg.decCodom.X₀) →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L
        ((eCodom.symm : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
          (eDom : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E)) ∘L
          (U.symm : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) := by
    rw [hcodom, hdom]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hassoc, hM]
  ext p <;> simp [L, U, schurComplement, ← hAe]

/-- Pointwise form of the block-diagonalization identity. -/
theorem codomTriangularEquiv_apply_domTriangularEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (p : pkg.decDom.X₁ × pkg.decDom.X₀) :
    pkg.codomTriangularEquiv T (T (pkg.domTriangularEquiv T p)) =
      (pkg.topLeftBlock T p.1, pkg.schurComplement T p.2) :=
  congr($(pkg.codomTriangularEquiv_comp_self_comp_domTriangularEquiv hA) p)

/-- Reconstruction of `T` from its invertible top-left block and finite-dimensional Schur
complement. -/
theorem eq_codomTriangularEquiv_symm_comp_prodMap_comp_domTriangularEquiv_symm {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T = ((pkg.codomTriangularEquiv T).symm : (pkg.decCodom.X₁ × pkg.decCodom.X₀) →L[𝕜] F) ∘L
        ((pkg.topLeftBlock T).prodMap (pkg.schurComplement T)) ∘L
        ((pkg.domTriangularEquiv T).symm : E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) := by
  refine ContinuousLinearMap.ext fun v ↦ (pkg.codomTriangularEquiv T).injective ?_
  have h := pkg.codomTriangularEquiv_apply_domTriangularEquiv hA
    ((pkg.domTriangularEquiv T).symm v)
  rw [(pkg.domTriangularEquiv T).apply_symm_apply] at h
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact h

/-- A vector `v : E` lies in `ker T` if and only if in the column-elimination coordinates
`pkg.domTriangularEquiv T` its first coordinate is `0` and its second coordinate lies in
`ker (pkg.schurComplement T)`. -/
theorem domTriangularEquiv_symm_mem_ker_iff {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (v : E) :
    ((pkg.domTriangularEquiv T).symm v).1 = 0 ∧
        ((pkg.domTriangularEquiv T).symm v).2 ∈ (pkg.schurComplement T).ker ↔
      v ∈ T.ker := by
  obtain ⟨A, hAe⟩ := hA
  have hdiag := pkg.codomTriangularEquiv_apply_domTriangularEquiv ⟨A, hAe⟩
    ((pkg.domTriangularEquiv T).symm v)
  rw [(pkg.domTriangularEquiv T).apply_symm_apply] at hdiag
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have h1 : A ((pkg.domTriangularEquiv T).symm v).1 = 0 ↔
      ((pkg.domTriangularEquiv T).symm v).1 = 0 := A.map_eq_zero_iff
  have h2 : (pkg.codomTriangularEquiv T) (T v) = 0 ↔ T v = 0 :=
    (pkg.codomTriangularEquiv T).map_eq_zero_iff
  have h3 : (pkg.codomTriangularEquiv T) (T v) = 0 ↔
      (A ((pkg.domTriangularEquiv T).symm v).1,
        (pkg.schurComplement T) ((pkg.domTriangularEquiv T).symm v).2) = 0 := by
    rw [hdiag, ← hAe]; rfl
  exact ((and_congr_left' h1.symm).trans Prod.mk_eq_zero.symm).trans (h3.symm.trans h2)

omit [IsTopologicalAddGroup E] in
private noncomputable def topLeftBlockEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) : pkg.decDom.X₁ ≃L[𝕜] pkg.decCodom.X₁ :=
  Classical.choose hA

omit [IsTopologicalAddGroup E] in
private theorem coe_topLeftBlockEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    (pkg.topLeftBlockEquiv hA : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) = pkg.topLeftBlock T :=
  Classical.choose_spec hA

omit [IsTopologicalAddGroup E] in
private noncomputable abbrev blockMatrix {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] (pkg.decCodom.X₁ × pkg.decCodom.X₀) :=
  (((pkg.topLeftBlockEquiv hA : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).coprod
    (pkg.topRightBlock T)).prod ((pkg.botLeftBlock T).coprod (pkg.botRightBlock T)))

private theorem decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix
    {T : E →L[𝕜] F} (hA : (pkg.topLeftBlock T).IsInvertible) :
    ((pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm :
        F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
      (pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl :
        (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
      pkg.blockMatrix hA := by
  rw [pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv T, ← pkg.coe_topLeftBlockEquiv hA]

private theorem map_ker_decDom_prodEquiv_symm {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.ker.map
        ((pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl).symm :
          E →ₗ[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) =
      (pkg.blockMatrix hA).ker := by
  have hM := pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix hA
  rw [← hM, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearEquiv.ker_comp, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
  rfl

private theorem map_range_decCodom_prodEquiv_symm {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.range.map
        ((pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm :
          F →ₗ[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) =
      (pkg.blockMatrix hA).range := by
  have hM := pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix hA
  rw [← hM, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp, LinearEquiv.range_comp]

/-- **Kernel reduction to the Schur complement.** When the top-left block of `T` is invertible,
projection to `X₀` restricts to a continuous linear equivalence between `ker T` and the kernel of
the finite-dimensional Schur complement. -/
noncomputable def kerEquivSchurComplementKer {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.ker ≃L[𝕜] (pkg.schurComplement T).ker :=
  let eDom := pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl
  have hS :
      ((pkg.topLeftBlockEquiv hA : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).schurComplement
          (pkg.topRightBlock T) (pkg.botLeftBlock T) (pkg.botRightBlock T)).ker =
        (pkg.schurComplement T).ker := by
    rw [schurComplement, pkg.coe_topLeftBlockEquiv hA]
  ((eDom.symm.ofSubmodules T.ker (pkg.blockMatrix hA).ker
      (pkg.map_ker_decDom_prodEquiv_symm hA)).trans
    (ContinuousLinearEquiv.kerCoprodProdCoprodEquiv (pkg.topLeftBlockEquiv hA)
      (pkg.topRightBlock T) (pkg.botLeftBlock T) (pkg.botRightBlock T))).trans
    (ContinuousLinearEquiv.ofEq _ _ hS)

/-- `kerEquivSchurComplementKer` acts by the projection onto `pkg.decDom.X₀` along
`pkg.decDom.X₁`. -/
@[simp]
theorem coe_kerEquivSchurComplementKer_apply {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (v : T.ker) :
    (pkg.kerEquivSchurComplementKer hA v : pkg.decDom.X₀) =
      pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm v := by
  have hS :
      ((pkg.topLeftBlockEquiv hA : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).schurComplement
          (pkg.topRightBlock T) (pkg.botLeftBlock T) (pkg.botRightBlock T)).ker =
        (pkg.schurComplement T).ker := by
    rw [schurComplement, pkg.coe_topLeftBlockEquiv hA]
  rw [kerEquivSchurComplementKer, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]
  refine (LinearEquiv.coe_ofEq_apply hS _).trans ?_
  rw [ContinuousLinearEquiv.coe_kerCoprodProdCoprodEquiv_apply,
    ContinuousLinearEquiv.ofSubmodules_apply, Submodule.prodEquivOfIsTopCompl_symm_apply]

/-- `kerEquivSchurComplementKer.symm` lifts a Schur-complement kernel vector via
`domTriangularEquiv`. -/
@[simp]
theorem coe_kerEquivSchurComplementKer_symm_apply {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (k : (pkg.schurComplement T).ker) :
    ((pkg.kerEquivSchurComplementKer hA).symm k : E) =
      pkg.domTriangularEquiv T (0, k) := by
  let w : T.ker :=
    ⟨pkg.domTriangularEquiv T (0, k),
      (pkg.domTriangularEquiv_symm_mem_ker_iff hA _).mp (by simp)⟩
  have hw : pkg.kerEquivSchurComplementKer hA w = k := by
    apply Subtype.ext
    rw [pkg.coe_kerEquivSchurComplementKer_apply]
    simp [w, domTriangularEquiv_apply]
  exact congrArg Subtype.val ((ContinuousLinearEquiv.symm_apply_eq _).mpr hw.symm)

/-- A vector `y : F` lies in `range T` if and only if the second coordinate of
`pkg.codomTriangularEquiv T y` lies in `range (pkg.schurComplement T)`. -/
theorem codomTriangularEquiv_snd_mem_range_iff {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (y : F) :
    (pkg.codomTriangularEquiv T y).2 ∈ (pkg.schurComplement T).range ↔ y ∈ T.range := by
  obtain ⟨A, hAe⟩ := hA
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x₁, hx₁⟩ := A.surjective (pkg.codomTriangularEquiv T y).1
    refine ⟨pkg.domTriangularEquiv T (x₁, k), (pkg.codomTriangularEquiv T).injective ?_⟩
    rw [pkg.codomTriangularEquiv_apply_domTriangularEquiv ⟨A, hAe⟩]
    exact Prod.ext (by simpa [← hAe] using hx₁) hk
  · rintro ⟨v, rfl⟩
    refine ⟨((pkg.domTriangularEquiv T).symm v).2, ?_⟩
    have hdiag := pkg.codomTriangularEquiv_apply_domTriangularEquiv ⟨A, hAe⟩
      ((pkg.domTriangularEquiv T).symm v)
    rw [(pkg.domTriangularEquiv T).apply_symm_apply] at hdiag
    exact (congrArg Prod.snd hdiag).symm

/-- **Cokernel reduction to the Schur complement.** When the top-left block of `T` is invertible,
the second coordinate of `pkg.codomTriangularEquiv T` descends to a continuous linear equivalence
from `F ⧸ range T` onto `Y₀ ⧸ range (pkg.schurComplement T)`, with inverse induced by the inclusion
`Y₀ ↪ F`. -/
noncomputable def cokerEquivSchurComplementCoker {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    (F ⧸ T.range) ≃L[𝕜] (pkg.decCodom.X₀ ⧸ (pkg.schurComplement T).range) :=
  let eCodom := pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl
  have hS :
      ((pkg.topLeftBlockEquiv hA : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).schurComplement
          (pkg.topRightBlock T) (pkg.botLeftBlock T) (pkg.botRightBlock T)).range =
        (pkg.schurComplement T).range := by
    rw [schurComplement, pkg.coe_topLeftBlockEquiv hA]
  have hid : ((ContinuousLinearEquiv.refl 𝕜 pkg.decCodom.X₀ :
      pkg.decCodom.X₀ ≃L[𝕜] pkg.decCodom.X₀) :
      pkg.decCodom.X₀ →ₗ[𝕜] pkg.decCodom.X₀) = LinearMap.id := rfl
  ((eCodom.symm.quotientEquiv T.range (pkg.blockMatrix hA).range
      (pkg.map_range_decCodom_prodEquiv_symm hA)).trans
    (ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv (pkg.topLeftBlockEquiv hA)
      (pkg.topRightBlock T) (pkg.botLeftBlock T) (pkg.botRightBlock T))).trans
    ((ContinuousLinearEquiv.refl 𝕜 pkg.decCodom.X₀).quotientEquiv _ _
      (by rw [hid, Submodule.map_id, hS]))

/-- On a quotient representative `y : F`, `cokerEquivSchurComplementCoker` takes the class of the
second coordinate of `pkg.codomTriangularEquiv T y`. -/
@[simp]
theorem cokerEquivSchurComplementCoker_apply_mk {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (y : F) :
    pkg.cokerEquivSchurComplementCoker hA (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((pkg.codomTriangularEquiv T y).2) := by
  rw [cokerEquivSchurComplementCoker, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.quotientEquiv_mk,
    ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv_apply_mk,
    ContinuousLinearEquiv.quotientEquiv_mk]
  simp [codomTriangularEquiv_apply, ← pkg.coe_topLeftBlockEquiv hA]

/-- `cokerEquivSchurComplementCoker.symm` sends the class of `y₀ : Y₀` to the class of
`(y₀ : F)`. -/
@[simp]
theorem cokerEquivSchurComplementCoker_symm_apply_mk {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) (y₀ : pkg.decCodom.X₀) :
    (pkg.cokerEquivSchurComplementCoker hA).symm (Submodule.Quotient.mk y₀) =
      Submodule.Quotient.mk (y₀ : F) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, pkg.cokerEquivSchurComplementCoker_apply_mk,
    codomTriangularEquiv_apply]
  have hy₀ : pkg.decCodom.proj (y₀ : F) = 0 :=
    pkg.decCodom.X₁.projectionOntoL_apply_right pkg.decCodom.isTopCompl y₀
  simp [hy₀]

/-- **Invertibility reduction to the Schur complement.** Whenever `A = pkg.topLeftBlock T` is
invertible, `T` is invertible if and only if its finite-dimensional Schur complement is. -/
theorem isInvertible_iff_isInvertible_schurComplement {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.IsInvertible ↔ (pkg.schurComplement T).IsInvertible := by
  have h := congrArg IsInvertible
    (pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix hA)
  simpa [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv,
    ContinuousLinearEquiv.isInvertible_coprod_prod_coprod_iff,
    schurComplement, pkg.coe_topLeftBlockEquiv hA] using h

/-- **Index reduction to the Schur complement.** Whenever the top-left block of `T` is invertible,
`T` has the same index as its finite-dimensional Schur complement. -/
theorem index_eq_index_schurComplement {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.index = (pkg.schurComplement T).index := by
  have h := congrArg ContinuousLinearMap.index
    (pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix hA)
  simpa [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearEquiv.index_coprod_prod_coprod,
    schurComplement, pkg.coe_topLeftBlockEquiv hA] using h

/-- Whenever the top-left block of `T` is invertible, the index of `T` is `dim X₀ - dim Y₀`. -/
theorem index_eq_finrank_sub_of_isInvertible_topLeftBlock {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.index = (finrank 𝕜 pkg.decDom.X₀ : ℤ) - finrank 𝕜 pkg.decCodom.X₀ := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  rw [pkg.index_eq_index_schurComplement hA, ContinuousLinearMap.index_eq_of_finiteDimensional]

/-- Whenever the top-left block of `T` is invertible, `T` has the same index as `T₀`. -/
theorem index_eq_of_isInvertible_topLeftBlock {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.index = T₀.index := by
  rw [pkg.index_eq_finrank_sub_of_isInvertible_topLeftBlock hA,
    pkg.index_eq_finrank_sub_of_isInvertible_topLeftBlock pkg.isInvertible_topLeftBlock_self]

/-- **Fredholm reduction to the Schur complement.** Whenever `A = pkg.topLeftBlock T` is
invertible, `T` is Fredholm if and only if its finite-dimensional Schur complement is. -/
theorem isFredholm_iff_isFredholm_schurComplement {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.IsFredholm ↔ (pkg.schurComplement T).IsFredholm := by
  have hconj :
      ((pkg.decCodom.X₁.prodEquivOfIsTopCompl pkg.decCodom.X₀ pkg.decCodom.isTopCompl).symm :
          F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T =
        pkg.blockMatrix hA ∘L
          ((pkg.decDom.X₁.prodEquivOfIsTopCompl pkg.decDom.X₀ pkg.decDom.isTopCompl).symm :
            E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) := by
    rw [← pkg.decCodom_prodEquiv_symm_comp_comp_decDom_prodEquiv_eq_blockMatrix hA]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _ hconj,
    ContinuousLinearEquiv.isFredholm_coprod_prod_coprod_iff, schurComplement,
    pkg.coe_topLeftBlockEquiv hA]

/-- **Fredholmness from an invertible top-left block.** Over a complete scalar field, any operator
whose top-left block in `pkg` is invertible is Fredholm. -/
theorem isFredholm_of_isInvertible_topLeftBlock [CompleteSpace 𝕜]
    [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] [T2Space pkg.decCodom.X₀]
    {T : E →L[𝕜] F} (hA : (pkg.topLeftBlock T).IsInvertible) :
    T.IsFredholm := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  exact (pkg.isFredholm_iff_isFredholm_schurComplement hA).mpr
    (ContinuousLinearMap.isFredholm_of_finiteDimensional _)

end TVS

/-! ### Continuity and openness in operator norm -/

section Normed

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

section CompleteDom

variable [CompleteSpace pkg.decDom.X₁]

/-- If `pkg.topLeftBlock T` is invertible, it stays invertible in an operator-norm neighborhood
of `T`. -/
theorem eventually_nhds_isInvertible_topLeftBlock_of_isInvertible {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ∀ᶠ S in 𝓝 T, (pkg.topLeftBlock S).IsInvertible :=
  pkg.topLeftBlock.continuous.continuousAt.eventually hA.eventually_nhds

/-- The inverse of the top-left block is continuous in operator norm at every operator where the
top-left block is invertible. -/
theorem continuousAt_inverse_topLeftBlock {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt (fun S ↦ (pkg.topLeftBlock S).inverse) T :=
  pkg.topLeftBlock.continuous.continuousAt.clm_inverse_of_eventually_isInvertible
    (pkg.eventually_nhds_isInvertible_topLeftBlock_of_isInvertible hA)

/-- The Schur complement is continuous in operator norm at every operator where the top-left block
is invertible. -/
theorem continuousAt_schurComplement {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt pkg.schurComplement T := by
  have := pkg.continuousAt_inverse_topLeftBlock hA
  rw [funext pkg.schurComplement_def]
  fun_prop

/-- The forward column-elimination equivalence `pkg.domTriangularEquiv S` depends continuously on
`S` in operator norm at every `T` with invertible top-left block. -/
theorem continuousAt_domTriangularEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt
      (fun S ↦ (pkg.domTriangularEquiv S : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E)) T := by
  have := pkg.continuousAt_inverse_topLeftBlock hA
  simp_rw [pkg.toContinuousLinearMap_domTriangularEquiv]
  fun_prop

/-- The inverse column-elimination equivalence `(pkg.domTriangularEquiv S).symm` depends
continuously on `S` in operator norm at every `T` with invertible top-left block. -/
theorem continuousAt_domTriangularEquiv_symm {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt
      (fun S ↦ ((pkg.domTriangularEquiv S).symm : E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀)) T := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    (pkg.continuousAt_domTriangularEquiv hA).clm_inverse_of_eventually_isInvertible
      (.of_forall fun _ ↦ ContinuousLinearMap.isInvertible_equiv)

/-- The forward row-elimination equivalence `pkg.codomTriangularEquiv S` depends continuously on
`S` in operator norm at every `T` with invertible top-left block. -/
theorem continuousAt_codomTriangularEquiv {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt
      (fun S ↦ (pkg.codomTriangularEquiv S : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀)) T := by
  have := pkg.continuousAt_inverse_topLeftBlock hA
  simp_rw [pkg.toContinuousLinearMap_codomTriangularEquiv]
  fun_prop

/-- The inverse row-elimination equivalence `(pkg.codomTriangularEquiv S).symm` depends
continuously on `S` in operator norm at every `T` with invertible top-left block. -/
theorem continuousAt_codomTriangularEquiv_symm {T : E →L[𝕜] F}
    (hA : (pkg.topLeftBlock T).IsInvertible) :
    ContinuousAt
      (fun S ↦ ((pkg.codomTriangularEquiv S).symm :
        (pkg.decCodom.X₁ × pkg.decCodom.X₀) →L[𝕜] F)) T := by
  simpa only [ContinuousLinearMap.inverse_equiv] using
    (pkg.continuousAt_codomTriangularEquiv hA).clm_inverse_of_eventually_isInvertible
      (.of_forall fun _ ↦ ContinuousLinearMap.isInvertible_equiv)

end CompleteDom

section CompleteAmbient

variable [CompleteSpace E]

/-- In an operator-norm neighborhood of the base operator `T₀`, `pkg.topLeftBlock T` stays
invertible. -/
theorem eventually_nhds_isInvertible_topLeftBlock :
    ∀ᶠ T in 𝓝 T₀, (pkg.topLeftBlock T).IsInvertible := by
  simpa only [← pkg.topLeftBlock_def] using pkg.eventually_nhds_isInvertible

/-- **Local block-diagonalization near the base operator.** For every `T` in an operator-norm
neighborhood of `T₀`, the triangular coordinate equivalences conjugate `T` into the
block-diagonal operator `(pkg.topLeftBlock T).prodMap (pkg.schurComplement T)`. -/
theorem eventually_nhds_codomTriangularEquiv_comp_self_comp_domTriangularEquiv :
    ∀ᶠ T in 𝓝 T₀,
      (pkg.codomTriangularEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘L T ∘L
          (pkg.domTriangularEquiv T : (pkg.decDom.X₁ × pkg.decDom.X₀) →L[𝕜] E) =
        (pkg.topLeftBlock T).prodMap (pkg.schurComplement T) := by
  filter_upwards [pkg.eventually_nhds_isInvertible_topLeftBlock] with T hT
  exact pkg.codomTriangularEquiv_comp_self_comp_domTriangularEquiv hT

end CompleteAmbient

end Normed

end ContinuousLinearMap.FredholmPackage

end
