/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Constructions.Basic

/-!
# The parameter projection of a universal linearization

A transversality argument in Floer theory never perturbs a single equation; it perturbs a whole
family. One writes the equation as `f x l = 0` for `x` in a Banach space `E` of maps and `l` in a
Banach space `Λ` of parameters -- almost complex structures, Hamiltonians, metrics -- and studies
the **universal zero set** `{(x, l) | f x l = 0}` rather than any one fibre. Linearizing at a
solution turns that geometric picture into a purely linear one: the total derivative is a
continuous linear map `E × Λ →L[𝕜] F`, its restriction `D₁` to `E × 0` is the linearization of the
single equation at the fixed parameter, its restriction `D₂` to `0 × Λ` records how the equation
moves with the parameter, the kernel of the total derivative is the tangent space to the universal
zero set when the nonlinear hypotheses make that zero set a manifold (and is its candidate tangent
space in general), and the projection to `Λ` of that kernel is the linearization of "forget the
solution, remember the parameter".

This file analyses that projection. Writing the total derivative as a coproduct
`D₁.coprod D₂ : E × Λ →L[𝕜] F`, which by `ContinuousLinearMap.coprod_comp_inl_inr` is no loss of
generality, `ContinuousLinearMap.parameterProj D₁ D₂` is the restriction of `Prod.snd` to
`(D₁.coprod D₂).ker`, and the two theorems that transversality arguments run on are:

* the projection is **surjective exactly when `D₁` is**, provided the total linearization is
  surjective -- so a parameter is a regular value of the projection exactly when the equation it
  indexes is regular;
* when `E` has continuous addition and `Λ` continuous negation (for instance normed spaces, with
  no completeness) the projection is **Fredholm whenever `D₁` is Fredholm**;
  if the total linearization is surjective it has the **same index as `D₁`** -- so the
  parametrized problem carries the same expected dimension count as the unparametrized one.

Together these are the linear engine of the parametric transversality theorem (McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix A.3). A further step can feed the
projection to the Sard--Smale theorem of `TauCeti.Analysis.Fredholm.SardSmale`; besides a smooth
chart on the universal zero set, its residual-set conclusion requires real scalars, second
countability of the domain, and the stated `C^k` threshold. At a regular parameter,
`TauCeti.Analysis.Fredholm.LevelSet.Basic` supplies a chart modelled on a finite-dimensional
space whose dimension is the index of `D₁`. This file supplies only the linear half of that chain.

## The exact sequence

Everything below is read off one five-term exact sequence of `𝕜`-modules,
```text
0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁ → F ⧸ range (D₁.coprod D₂) → 0,
```
whose maps are `x ↦ (x, 0)` (`ContinuousLinearMap.kerCoprodHom`), the parameter projection,
the map induced by `D₂` (`ContinuousLinearMap.parameterToCoker`), and the canonical cokernel
map (`ContinuousLinearMap.cokerCoprodHom`). Its exactness is supplied by
`ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
`ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
`ContinuousLinearMap.exact_parameterToCoker_cokerCoprodHom`, with no surjectivity hypothesis.
For finite-dimensional `ker D₁`, `F ⧸ range D₁`, and `Λ`,
`ContinuousLinearMap.index_coprod` shows that adjoining the parameter directions increases
the index by `dim Λ`, whether or not the total linearization is surjective.

Exactness at `ker (D₁.coprod D₂)` says that the kernel of the projection is `ker D₁`: a point of
the universal zero set over a *fixed* parameter is a solution of the equation that parameter
indexes. Exactness at `Λ` says that the range of the projection consists of the parameter
directions whose infinitesimal effect `D₂ l` on the equation is already achievable by moving the
solution.

Surjectivity of the total linearization says exactly that `range D₁ ⊔ range D₂ = ⊤`, that is, that
the map from `Λ` to the cokernel of `D₁` is onto
(`ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`). Extending
the truncated sequence `0 → ker D₁ → ker (D₁.coprod D₂) → Λ → F ⧸ range D₁`
by `→ 0` on the right then identifies the cokernel of the projection with the
cokernel of `D₁` (`ContinuousLinearMap.quotientRangeParameterProjEquiv`), and the surjectivity
criterion is the degenerate case of that identification.

The exact sequence and its algebraic identifications hold over any ring, with continuous addition
in `F`, as do the `finrank` identifications for the parameter projection. The finite-dimensionality
statements and rank-nullity formulas hold over division rings without any norm. The projection-index
statement also holds over any ring and needs neither completeness nor the Fredholm property, because
`ContinuousLinearMap.index` is a difference of two `Module.finrank`s and the sequence matches both
of them.

Enlarging the parameter space along `ι : Λ → Λ'` with `D₂' ∘ ι = D₂` enlarges the kernel of the
total linearization by the same quotient: `(x, l) ↦ (x, ι l)`
(`ContinuousLinearMap.kerCoprodMap`) and the parameter projection followed by the quotient map
form a short exact sequence `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0`
when `ι` is injective and `D₁.coprod D₂` is onto.

The Fredholm statement additionally assumes that `D₁` is Fredholm, that `E` and `Λ` are topological
`𝕜`-modules with `E` having continuous addition and `Λ` continuous negation (for instance normed
spaces), and that `F` has continuous addition. Its closed range is the preimage of the closed range
of `D₁`, its kernel inherits a continuous projection from that of `D₁`, and strictness comes from
openness onto the range: `D₁` is open onto its range, the kernel of `D₁.coprod D₂` is the fibre
product of `D₁` and `l ↦ D₂ (-l)`, and open maps are stable under pullback. No completeness of the
spaces or of the scalar field is required.

## Main declarations

* `ContinuousLinearMap.parameterProj`: the projection to the parameter space of the kernel of a
  total linearization `D₁.coprod D₂`.
* `ContinuousLinearMap.exact_kerCoprodHom_parameterProj`,
  `ContinuousLinearMap.exact_parameterProj_parameterToCoker`, and
  `ContinuousLinearMap.exact_parameterToCoker_cokerCoprodHom`: the exact sequence above.
* `ContinuousLinearMap.cokerCoprodHom`: the surjection from the original cokernel to that
  of the total linearization, with kernel the image of `parameterToCoker`.
* `ContinuousLinearMap.index_coprod`: finite-dimensional domain extension increases the index
  by the dimension of the added variables.
* `ContinuousLinearMap.kerEquivKerParameterProj`: the kernel of the projection is `ker D₁`.
* `ContinuousLinearMap.kerCoprodEquivOfRightInverse`: when `D₂` has a continuous linear right
  inverse, the kernel of the total linearization is `E × ker D₂`.
* `ContinuousLinearMap.range_parameterProj`: its range is the preimage of `range D₁` under `D₂`.
* `ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective`: the total linearization
  is onto exactly when the parameter directions span the cokernel of `D₁`.
* `ContinuousLinearMap.exact_of_linearEquiv_ker_coprod`: for a surjective total linearization,
  the exact sequence `0 → ker D₁ → X → Λ → F ⧸ range D₁ → 0` read through an identification
  `X ≃ ker (D₁.coprod D₂)`, and its splitting when the middle map vanishes; its pieces, which need
  no surjectivity, are `ContinuousLinearMap.exact_symm_comp_kerCoprodHom_parameterProj_comp`,
  `ContinuousLinearMap.exact_parameterProj_comp_parameterToCoker`,
  `ContinuousLinearMap.surjective_symm_comp_kerCoprodHom_iff` and
  `ContinuousLinearMap.parameterToCoker_injective_iff`.
* `ContinuousLinearMap.parameterProj_eq_zero_iff`, `ContinuousLinearMap.kerCoprodHom_bijective_iff`
  and `ContinuousLinearMap.parameterToCoker_bijective_iff`: for exact stabilizers, injective with
  range meeting `range D₁` only in `0`, the projection vanishes and `ker D₁` is the kernel of the
  total linearization; if the range of `D₂` also complements `range D₁`, then `Λ` is the cokernel
  of `D₁`, through `ContinuousLinearMap.parameterToCokerEquiv`. Following `D₁` and `D₂` by an
  isomorphism of the target does not change this
  (`ContinuousLinearMap.parameterToCoker_comp_bijective_iff`).
* `ContinuousLinearMap.quotientRangeParameterProjEquiv`: for a surjective total linearization, the
  cokernel of the projection is the cokernel of `D₁`.
* `ContinuousLinearMap.parameterProj_surjective_iff`: for a surjective total linearization, the
  projection is surjective exactly when `D₁` is.
* `ContinuousLinearMap.index_parameterProj`: for a surjective total linearization, the
  projection has the same index as `D₁`.
* `ContinuousLinearMap.surjective_of_surjective_coprod_of_finrank_eq_zero` and
  `ContinuousLinearMap.finrank_ker_coprod_of_finrank_eq_zero`: for a zero-dimensional `Λ`, `D₁` is
  onto when `D₁.coprod D₂` is, and the two kernels have the same dimension.
* `ContinuousLinearMap.finrank_ker_add_finrank_range_parameterProj` and
  `ContinuousLinearMap.finrank_range_parameterProj_add_finrank_quotient_range`: the dimension
  counts of the kernel of the total linearization and, when it is onto, of the parameters.
* `ContinuousLinearMap.finrank_ker_eq_finrank_quotient_range_of_finrank_ker_coprod_eq`: when the
  total linearization is onto and its kernel has the dimension of `Λ`, the kernel and the cokernel
  of `D₁` have the same dimension.
* `ContinuousLinearMap.even_finrank_ker_coprod_add_iff`: when the total linearization is onto,
  `dim ker (D₁.coprod D₂) + dim Λ` has the parity of `dim ker D₁ + dim coker D₁`.
* `ContinuousLinearMap.isOpenMap_rangeFactorization_parameterProj`: the projection is open onto
  its range when `D₁` is.
* `ContinuousLinearMap.isFredholm_parameterProj`: when `E` has continuous addition and `Λ`
  continuous negation, if `D₁` is Fredholm then the projection is Fredholm.
* `ContinuousLinearMap.parameterToCoker_bijective_of_forall_eq_smul`: a crossing of a Fredholm
  operator `T` of index `0` whose kernel is spanned by one vector `w₀` is regular, that is
  `v ↦ [K v]` is a bijection `ker T → F ⧸ range T`, as soon as `K w₀ ∉ range T`.
* `ContinuousLinearMap.kerCoprodMap`, `ContinuousLinearMap.exact_kerCoprodMap` and
  `ContinuousLinearMap.surjective_mkQ_comp_parameterProj`: for `ι : Λ → Λ'` with `D₂' ∘ ι = D₂`,
  the short exact sequence `0 → ker (D₁.coprod D₂) → ker (D₁.coprod D₂') → Λ' ⧸ range ι → 0`
  when `ι` is injective and `D₁.coprod D₂` is onto.
* `ContinuousLinearMap.rightInverse_prodMap_comp_coprod`: for `κ : Λ → Λ'` with `D₂' ∘ κ = D₂`,
  a right inverse `Q` of `D₁.coprod D₂` gives the right inverse `(id × κ) ∘ Q` of `D₁.coprod D₂'`.
* `ContinuousLinearMap.surjective_coprod_prodMap` and
  `ContinuousLinearMap.kerCoprodProdMapEquiv`: the direct sum of two stabilized operators is the
  stabilization of the direct sum by the direct sum of the stabilizers, onto when both are, and
  its kernel is the product of the two stabilized kernels.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Appendices A.2–A.3.
-/

public section

namespace ContinuousLinearMap

open Module

section Topological

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The **parameter projection** of the total linearization `D₁.coprod D₂ : E × Λ →L[𝕜] F`: the
restriction to its kernel of the projection `E × Λ →L[𝕜] Λ`.

The kernel of the total linearization is the candidate tangent space to the universal zero set of
a parametrized equation; under the nonlinear hypotheses making that zero set a manifold, it is
its tangent space. This map is then the linearization of the projection of that zero set to the
space of parameters. Every continuous linear map out of `E × Λ` is of the form `D₁.coprod D₂`,
by `ContinuousLinearMap.coprod_comp_inl_inr`, so the coproduct source is no restriction. -/
def parameterProj : (D₁.coprod D₂).ker →L[𝕜] Λ :=
  (snd 𝕜 E Λ).domRestrict (D₁.coprod D₂).ker

/-- The parameter projection reads off the parameter component of a candidate tangent vector. -/
@[simp]
theorem parameterProj_apply (v : (D₁.coprod D₂).ker) : parameterProj D₁ D₂ v = (v : E × Λ).2 :=
  (rfl)

/-- A pair lies in the kernel of the total linearization exactly when `D₁` carries its first
component to the effect of the negated parameter. -/
theorem mem_ker_coprod_iff (x : E) (l : Λ) :
    (x, l) ∈ (D₁.coprod D₂).ker ↔ D₁ x = D₂ (-l) := by
  rw [LinearMap.mem_ker, map_neg, eq_neg_iff_add_eq_zero]
  simp

/-! ### Exactness at the candidate tangent space: the kernel of the projection -/

/-- The embedding `x ↦ (x, 0)` of `ker D₁` into the kernel of the total linearization: the formal
tangent directions to the universal zero set along which the parameter does not move. -/
def kerCoprodHom : D₁.ker →L[𝕜] (D₁.coprod D₂).ker :=
  (inl 𝕜 E Λ).restrict fun _ hx => by simpa [LinearMap.mem_ker] using hx

/-- The embedding sends `x` to the pair `(x, 0)`. -/
@[simp]
theorem kerCoprodHom_apply (x : D₁.ker) : (kerCoprodHom D₁ D₂ x : E × Λ) = ((x : E), 0) :=
  (rfl)

/-- The embedding `x ↦ (x, 0)` is injective, which is exactness of the sequence at `ker D₁`. -/
theorem kerCoprodHom_injective : Function.Injective (kerCoprodHom D₁ D₂) := by
  intro x y hxy
  apply Subtype.ext
  exact LinearMap.inl_injective (R := 𝕜) (M := E) (M₂ := Λ)
    (by simpa [kerCoprodHom] using congrArg Subtype.val hxy)

variable [Subsingleton Λ] in
/-- **The kernel of an operator stabilized by a zero space.** If `Λ` is zero, the embedding
`x ↦ (x, 0)` of `ker D₁` into the kernel of `D₁.coprod D₂ : E × Λ →L[𝕜] F`
(`ContinuousLinearMap.kerCoprodHom`) is an isomorphism. -/
noncomputable def kerCoprodHomEquiv : D₁.ker ≃ₗ[𝕜] (D₁.coprod D₂).ker :=
  LinearEquiv.ofBijective (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker)
    ⟨kerCoprodHom_injective D₁ D₂, fun y ↦ ⟨⟨(y : E × Λ).1, by
      have hy := y.property
      rw [show (y : E × Λ) = ((y : E × Λ).1, 0) from Prod.ext rfl (Subsingleton.elim _ _),
        LinearMap.mem_ker] at hy
      simpa [LinearMap.mem_ker] using hy⟩,
      Subtype.ext (Prod.ext (by simp) (Subsingleton.elim _ _))⟩⟩

variable [Subsingleton Λ] in
/-- `ContinuousLinearMap.kerCoprodHomEquiv` is the embedding `ContinuousLinearMap.kerCoprodHom`,
which sends `x` to the pair `(x, 0)`. -/
@[simp]
theorem coe_kerCoprodHomEquiv : ⇑(kerCoprodHomEquiv D₁ D₂) = kerCoprodHom D₁ D₂ :=
  (rfl)

variable [Subsingleton Λ] in
/-- The inverse of `ContinuousLinearMap.kerCoprodHomEquiv` reads off the first component of a
pair in the kernel of `D₁.coprod D₂`. -/
@[simp]
theorem coe_kerCoprodHomEquiv_symm_apply (y : (D₁.coprod D₂).ker) :
    ((kerCoprodHomEquiv D₁ D₂).symm y : E) = (y : E × Λ).1 := by
  conv_rhs => rw [← (kerCoprodHomEquiv D₁ D₂).apply_symm_apply y, coe_kerCoprodHomEquiv,
    kerCoprodHom_apply]

/-- The formal tangent directions along which the parameter does not move are exactly the
solutions of the linearized equation at the fixed parameter. -/
@[simp]
theorem range_kerCoprodHom :
    LinearMap.range (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker) =
      (parameterProj D₁ D₂).ker := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro hv
    obtain ⟨⟨x, l⟩, hk⟩ := v
    have hl : l = 0 := by simpa using hv
    subst hl
    have hx : x ∈ D₁.ker := by simpa [LinearMap.mem_ker] using hk
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Exactness of `0 → ker D₁ → ker (D₁.coprod D₂) → Λ` at the middle term. -/
theorem exact_kerCoprodHom_parameterProj :
    Function.Exact (kerCoprodHom D₁ D₂) (parameterProj D₁ D₂) :=
  LinearMap.exact_iff.mpr (range_kerCoprodHom D₁ D₂).symm

/-- **The kernel of the parameter projection is the kernel of `D₁`**, embedded by `x ↦ (x, 0)`. -/
private def kerParameterProjInverse :
    (parameterProj D₁ D₂).ker →L[𝕜] D₁.ker :=
  ((fst 𝕜 E Λ).comp (D₁.coprod D₂).ker.subtypeL).restrict fun v hv => by
    have hl : (v : E × Λ).2 = 0 := by simpa [LinearMap.mem_ker] using hv
    simpa [LinearMap.mem_ker, hl] using v.property

private def kerCoprodHomToKer :
    D₁.ker →L[𝕜] (parameterProj D₁ D₂).ker :=
  (kerCoprodHom D₁ D₂).codRestrict _ fun x => by simp [LinearMap.mem_ker]

/-- The continuous linear identification of `ker D₁` with the kernel of the projection. -/
def kerEquivKerParameterProj :
    D₁.ker ≃L[𝕜] (parameterProj D₁ D₂).ker :=
  ContinuousLinearEquiv.ofContinuousLinearMap (kerCoprodHomToKer D₁ D₂)
    (kerParameterProjInverse D₁ D₂)
    (ContinuousLinearMap.ext fun v => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · simp [kerCoprodHomToKer, kerParameterProjInverse]
      · have hv : ((v : (D₁.coprod D₂).ker) : E × Λ).2 = 0 := by
          have hv' : parameterProj D₁ D₂ (v : (D₁.coprod D₂).ker) = 0 := v.property
          simpa only [parameterProj_apply] using hv'
        simpa [kerCoprodHomToKer, kerParameterProjInverse] using hv.symm)
    (ContinuousLinearMap.ext fun x => by ext; simp [kerCoprodHomToKer, kerParameterProjInverse])

/-- The identification of `ker D₁` with the kernel of the projection is `x ↦ (x, 0)`. -/
@[simp]
theorem kerEquivKerParameterProj_apply (x : D₁.ker) :
    ((kerEquivKerParameterProj D₁ D₂ x : (D₁.coprod D₂).ker) : E × Λ) = ((x : E), 0) := by
  simp [kerEquivKerParameterProj, kerCoprodHomToKer]

/-- The inverse identification takes the first component of a vector in the projection kernel. -/
@[simp]
theorem kerEquivKerParameterProj_symm_apply (v : (parameterProj D₁ D₂).ker) :
    (((kerEquivKerParameterProj D₁ D₂).symm v : D₁.ker) : E) =
      ((v : (D₁.coprod D₂).ker) : E × Λ).1 := by
  simp [kerEquivKerParameterProj, kerParameterProjInverse]

/-! ### Exactness at the parameter space: the range of the projection -/

/-- The range of the parameter projection is the set of parameter directions whose infinitesimal
effect `D₂ l` on the equation can already be undone by moving the solution.

No hypothesis on `D₁` or on the total linearization is needed. -/
@[simp]
theorem range_parameterProj :
    (parameterProj D₁ D₂).range = D₁.range.comap (D₂ : Λ →ₗ[𝕜] F) := by
  ext l
  simp only [LinearMap.mem_range, Submodule.mem_comap, coe_coe,
    parameterProj_apply]
  constructor
  · rintro ⟨⟨⟨x, m⟩, hk⟩, rfl⟩
    exact ⟨-x, by rw [map_neg, (mem_ker_coprod_iff D₁ D₂ x m).1 hk, map_neg, neg_neg]⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(-x, l), (mem_ker_coprod_iff D₁ D₂ _ _).2 (by rw [map_neg, map_neg, hx])⟩, rfl⟩

/-- The map `Λ → F ⧸ range D₁` induced by `D₂`: it measures how far the infinitesimal effect of a
parameter direction is from being achievable by moving the solution. -/
noncomputable def parameterToCoker : Λ →ₗ[𝕜] F ⧸ D₁.range :=
  D₁.range.mkQ ∘ₗ (D₂ : Λ →ₗ[𝕜] F)

omit [ContinuousAdd F] in
/-- The induced map sends a parameter direction to the class of its infinitesimal effect. -/
@[simp]
theorem parameterToCoker_apply (l : Λ) : parameterToCoker D₁ D₂ l = D₁.range.mkQ (D₂ l) :=
  (rfl)

omit [ContinuousAdd F] in
/-- The image of the parameter map is the image of `range D₂` under the quotient map. -/
theorem range_parameterToCoker :
    LinearMap.range (parameterToCoker D₁ D₂) = D₂.range.map D₁.range.mkQ := by
  rw [parameterToCoker, LinearMap.range_comp]

/-- The kernel of the map induced by `D₂` is the range of the parameter projection: this is
`ContinuousLinearMap.range_parameterProj` read in the quotient. -/
@[simp]
theorem ker_parameterToCoker :
    LinearMap.ker (parameterToCoker D₁ D₂) = (parameterProj D₁ D₂).range := by
  rw [parameterToCoker, LinearMap.ker_comp, Submodule.ker_mkQ, range_parameterProj]

/-- Exactness of `ker (D₁.coprod D₂) → Λ → F ⧸ range D₁` at the middle term. -/
theorem exact_parameterProj_parameterToCoker :
    Function.Exact (parameterProj D₁ D₂) (parameterToCoker D₁ D₂) :=
  LinearMap.exact_iff.mpr (ker_parameterToCoker D₁ D₂)

/-- **The total linearization is surjective exactly when the parameter directions span the
cokernel of `D₁`.**

This is the criterion transversality arguments verify in practice: one exhibits enough
perturbations of the equation to cover every obstruction to solving the linearized equation. -/
theorem parameterToCoker_surjective_iff_coprod_surjective :
    Function.Surjective (parameterToCoker D₁ D₂) ↔ Function.Surjective (D₁.coprod D₂) := by
  -- `LinearMap.range_eq_top` is stated for the coercion of `D₁.coprod D₂` to a plain linear map,
  -- whose `DFunLike` coercion is only definitionally the one in the goal, so `rw` cannot reach it
  -- on the right-hand side; a typed `have` bridges the two coercions once and for all.
  have hcoprod : Function.Surjective (D₁.coprod D₂) ↔ (D₁.coprod D₂).range = ⊤ :=
    (LinearMap.range_eq_top (f := (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))).symm
  rw [hcoprod, ← LinearMap.range_eq_top, parameterToCoker, LinearMap.range_comp,
    Submodule.map_mkQ_eq_top, range_coprod]

/-! ### The exact sequence read through an identification of the kernel -/

section KernelIdentification

variable {X : Type*} [AddCommMonoid X] [Module 𝕜 X]

/-- Through an identification `e : X ≃ₗ[𝕜] ker (D₁.coprod D₂)`, the map `x ↦ e⁻¹ (x, 0)` from
`ker D₁` to `X` is injective. -/
theorem injective_symm_comp_kerCoprodHom (e : X ≃ₗ[𝕜] (D₁.coprod D₂).ker) :
    Function.Injective (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap) :=
  e.symm.injective.comp (kerCoprodHom_injective D₁ D₂)

/-- Through an identification `e : X ≃ₗ[𝕜] ker (D₁.coprod D₂)`, the sequence
`ker D₁ → X → Λ`, with maps `x ↦ e⁻¹ (x, 0)` and the parameter projection of `e`, is exact. -/
theorem exact_symm_comp_kerCoprodHom_parameterProj_comp (e : X ≃ₗ[𝕜] (D₁.coprod D₂).ker) :
    Function.Exact (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap)
      ((parameterProj D₁ D₂).toLinearMap ∘ₗ e.toLinearMap) :=
  (LinearEquiv.conj_symm_exact_iff_exact _ _ e).2 (exact_kerCoprodHom_parameterProj D₁ D₂)

/-- Through a surjection `g : X → ker (D₁.coprod D₂)`, the sequence `X → Λ → F ⧸ range D₁`, with
maps the parameter projection of `g` and `ContinuousLinearMap.parameterToCoker`, is exact. -/
theorem exact_parameterProj_comp_parameterToCoker {g : X →ₗ[𝕜] (D₁.coprod D₂).ker}
    (hg : Function.Surjective g) :
    Function.Exact ((parameterProj D₁ D₂).toLinearMap ∘ₗ g) (parameterToCoker D₁ D₂) :=
  (Function.Surjective.comp_exact_iff_exact hg).2 (exact_parameterProj_parameterToCoker D₁ D₂)

/-- **Splitting of the kernel.** Through an identification `e : X ≃ₗ[𝕜] ker (D₁.coprod D₂)`, the
map `x ↦ e⁻¹ (x, 0)` from `ker D₁` to `X` is onto exactly when the parameter projection of `e`
vanishes. -/
theorem surjective_symm_comp_kerCoprodHom_iff (e : X ≃ₗ[𝕜] (D₁.coprod D₂).ker) :
    Function.Surjective (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap) ↔
      (parameterProj D₁ D₂).toLinearMap ∘ₗ e.toLinearMap = 0 := by
  rw [← LinearMap.ker_eq_top,
    (exact_symm_comp_kerCoprodHom_parameterProj_comp D₁ D₂ e).linearMap_ker_eq,
    LinearMap.range_eq_top]

/-- **Splitting of the cokernel.** Through a surjection `g : X → ker (D₁.coprod D₂)`, the map
`Λ → F ⧸ range D₁` is injective exactly when the parameter projection of `g` vanishes. -/
theorem parameterToCoker_injective_iff {g : X →ₗ[𝕜] (D₁.coprod D₂).ker}
    (hg : Function.Surjective g) :
    Function.Injective (parameterToCoker D₁ D₂) ↔ (parameterProj D₁ D₂).toLinearMap ∘ₗ g = 0 := by
  rw [← LinearMap.ker_eq_bot, (exact_parameterProj_comp_parameterToCoker D₁ D₂ hg).linearMap_ker_eq,
    LinearMap.range_eq_bot]

/-- **The exact sequence of a surjective total linearization, read through an identification of
its kernel.** Let `e : X ≃ₗ[𝕜] ker (D₁.coprod D₂)` identify a module `X` with the kernel of a
surjective total linearization. Then the sequence `0 → ker D₁ → X → Λ → F ⧸ range D₁ → 0`, with
maps `x ↦ e⁻¹ (x, 0)`, the parameter projection of `e` and
`ContinuousLinearMap.parameterToCoker`, is exact. When the middle map vanishes, the first map is an
isomorphism `ker D₁ ≃ X` and the last one an isomorphism `Λ ≃ F ⧸ range D₁`. -/
theorem exact_of_linearEquiv_ker_coprod (e : X ≃ₗ[𝕜] (D₁.coprod D₂).ker)
    (hD : Function.Surjective (D₁.coprod D₂)) :
    Function.Injective (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap) ∧
      Function.Exact (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap)
        ((parameterProj D₁ D₂).toLinearMap ∘ₗ e.toLinearMap) ∧
      Function.Exact ((parameterProj D₁ D₂).toLinearMap ∘ₗ e.toLinearMap)
        (parameterToCoker D₁ D₂) ∧
      Function.Surjective (parameterToCoker D₁ D₂) ∧
      ((parameterProj D₁ D₂).toLinearMap ∘ₗ e.toLinearMap = 0 →
        Function.Bijective (e.symm.toLinearMap ∘ₗ (kerCoprodHom D₁ D₂).toLinearMap) ∧
          Function.Bijective (parameterToCoker D₁ D₂)) :=
  have hc := (parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 hD
  ⟨injective_symm_comp_kerCoprodHom D₁ D₂ e,
    exact_symm_comp_kerCoprodHom_parameterProj_comp D₁ D₂ e,
    exact_parameterProj_comp_parameterToCoker D₁ D₂ e.surjective, hc, fun h ↦
      ⟨⟨injective_symm_comp_kerCoprodHom D₁ D₂ e,
        (surjective_symm_comp_kerCoprodHom_iff D₁ D₂ e).2 h⟩,
        (parameterToCoker_injective_iff D₁ D₂ e.surjective).2 h, hc⟩⟩

end KernelIdentification

/-! ### Exact stabilizers -/

/-- **The parameter projection vanishes exactly for exact stabilizers.** Every vector in the kernel
of the total linearization has zero parameter component exactly when `D₂` is injective and its
range meets that of `D₁` only in `0`. -/
theorem parameterProj_eq_zero_iff :
    parameterProj D₁ D₂ = 0 ↔ Disjoint D₁.range D₂.range ∧ Function.Injective D₂ := by
  rw [← range_toLinearMap_eq_bot, range_parameterProj]
  constructor
  · intro h
    have hl0 : ∀ l, D₂ l ∈ D₁.range → l = 0 := fun l hl ↦ by
      rw [← Submodule.mem_bot 𝕜, ← h]
      exact Submodule.mem_comap.2 hl
    refine ⟨Submodule.disjoint_def.2 fun y hy hy₂ ↦ ?_,
      (injective_iff_map_eq_zero D₂).2 fun l hl ↦ hl0 l (by rw [hl]; exact D₁.range.zero_mem)⟩
    obtain ⟨l, rfl⟩ := LinearMap.mem_range.1 hy₂
    rw [hl0 l hy, map_zero]
  · rintro ⟨hd, hk⟩
    refine eq_bot_iff.2 fun l hl ↦ (injective_iff_map_eq_zero D₂).1 hk l ?_
    exact Submodule.disjoint_def.1 hd _ (Submodule.mem_comap.1 hl) ⟨l, rfl⟩

/-- **The kernel of a total linearization with exact stabilizers.** The embedding `x ↦ (x, 0)`
identifies `ker D₁` with the kernel of `D₁.coprod D₂` exactly when `D₂` is injective and its range
meets that of `D₁` only in `0`. -/
theorem kerCoprodHom_bijective_iff :
    Function.Bijective (kerCoprodHom D₁ D₂) ↔
      Disjoint D₁.range D₂.range ∧ Function.Injective D₂ := by
  rw [← parameterProj_eq_zero_iff, ← toLinearMap_eq_zero, ← LinearMap.ker_eq_top,
    ← range_kerCoprodHom, LinearMap.range_eq_top]
  exact and_iff_right (kerCoprodHom_injective D₁ D₂)

/-- **The stabilizers of a complement of the range.** The map `Λ → F ⧸ range D₁` induced by `D₂`
is an isomorphism exactly when `D₂` is injective with range a complement of the range of `D₁`. -/
theorem parameterToCoker_bijective_iff :
    Function.Bijective (parameterToCoker D₁ D₂) ↔
      IsCompl D₁.range D₂.range ∧ Function.Injective D₂ := by
  -- As in `parameterToCoker_surjective_iff_coprod_surjective`, a typed `have` bridges the
  -- coercion of `D₁.coprod D₂` to a plain linear map.
  have hs : Function.Surjective (D₁.coprod D₂) ↔ D₁.range ⊔ D₂.range = ⊤ := by
    rw [← range_coprod]
    exact (LinearMap.range_eq_top (f := (D₁.coprod D₂ : E × Λ →ₗ[𝕜] F))).symm
  have hi : Function.Injective (parameterToCoker D₁ D₂) ↔
      Disjoint D₁.range D₂.range ∧ Function.Injective D₂ := by
    rw [← LinearMap.ker_eq_bot, ker_parameterToCoker, range_toLinearMap_eq_bot]
    exact parameterProj_eq_zero_iff D₁ D₂
  rw [Function.Bijective, hi, parameterToCoker_surjective_iff_coprod_surjective, hs, isCompl_iff,
    codisjoint_iff]
  tauto

/-- **The stabilizers of a complement of the range as the cokernel.** If `D₂` is injective with
range a complement of the range of `D₁`, the map `Λ → F ⧸ range D₁` induced by `D₂` is a linear
isomorphism (`ContinuousLinearMap.parameterToCoker_bijective_iff`). -/
noncomputable def parameterToCokerEquiv (h : IsCompl D₁.range D₂.range)
    (hi : Function.Injective D₂) : Λ ≃ₗ[𝕜] F ⧸ D₁.range :=
  LinearEquiv.ofBijective _ ((parameterToCoker_bijective_iff D₁ D₂).2 ⟨h, hi⟩)

/-- The isomorphism `Λ ≃ F ⧸ range D₁` sends a parameter direction to the class of its
infinitesimal effect. -/
@[simp]
theorem parameterToCokerEquiv_apply (h : IsCompl D₁.range D₂.range)
    (hi : Function.Injective D₂) (l : Λ) :
    parameterToCokerEquiv D₁ D₂ h hi l = Submodule.Quotient.mk (D₂ l) :=
  (LinearEquiv.ofBijective_apply _ _).trans
    ((parameterToCoker_apply D₁ D₂ l).trans (Submodule.mkQ_apply _ _))

/-- The inverse of the isomorphism `Λ ≃ F ⧸ range D₁` sends the class of `D₂ l` to `l`. -/
@[simp]
theorem parameterToCokerEquiv_symm_mk (h : IsCompl D₁.range D₂.range)
    (hi : Function.Injective D₂) (l : Λ) :
    (parameterToCokerEquiv D₁ D₂ h hi).symm (Submodule.Quotient.mk (D₂ l)) = l :=
  (LinearEquiv.symm_apply_eq _).2 (parameterToCokerEquiv_apply D₁ D₂ h hi l).symm

omit [ContinuousAdd F] in
/-- **Changing the target by an isomorphism.** Following both `D₁` and the parameter directions
`D₂` by an isomorphism `Φ` of the target does not change whether the map `Λ → F ⧸ range D₁`
induced by `D₂` is bijective: the map induced by `Φ ∘ D₂` at `Φ ∘ D₁` is this one followed by the
isomorphism of cokernels induced by `Φ`. -/
theorem parameterToCoker_comp_bijective_iff {F' : Type*} [AddCommGroup F'] [Module 𝕜 F']
    [TopologicalSpace F'] (Φ : F ≃L[𝕜] F') :
    Function.Bijective
        (parameterToCoker ((Φ : F →L[𝕜] F').comp D₁) ((Φ : F →L[𝕜] F').comp D₂)) ↔
      Function.Bijective (parameterToCoker D₁ D₂) := by
  have hr : D₁.range.map (Φ.toLinearEquiv : F →ₗ[𝕜] F') = ((Φ : F →L[𝕜] F').comp D₁).range := by
    -- `Φ.toLinearEquiv` and `(Φ : F →L[𝕜] F')` are the same linear map by definition; Mathlib
    -- states this only for the underlying functions (`ContinuousLinearEquiv.coe_toLinearEquiv`).
    rw [toLinearMap_comp, LinearMap.range_comp]
    rfl
  have h : parameterToCoker ((Φ : F →L[𝕜] F').comp D₁) ((Φ : F →L[𝕜] F').comp D₂) =
      (Submodule.Quotient.equiv _ _ Φ.toLinearEquiv hr).toLinearMap ∘ₗ parameterToCoker D₁ D₂ := by
    ext l
    simp only [LinearMap.coe_comp, Function.comp_apply, parameterToCoker_apply,
      Submodule.mkQ_apply, LinearEquiv.coe_toLinearMap, Submodule.Quotient.equiv_apply,
      Submodule.mapQ_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [h, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective]

/-! ### Exactness at the original cokernel -/

/-- Adjoining parameter directions enlarges the range of the original operator. -/
theorem range_le_range_coprod : D₁.range ≤ (D₁.coprod D₂).range := by
  rw [range_coprod]
  exact le_sup_left

/-- The canonical map from the cokernel of `D₁` onto the cokernel after
adjoining the parameter directions `D₂`. -/
noncomputable def cokerCoprodHom : (F ⧸ D₁.range) →ₗ[𝕜] F ⧸ (D₁.coprod D₂).range :=
  Submodule.factor (range_le_range_coprod D₁ D₂)

/-- The cokernel map preserves the representative in the common target. -/
@[simp]
theorem cokerCoprodHom_mk (y : F) :
    cokerCoprodHom D₁ D₂ (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
  (rfl)

/-- Every obstruction class for the total linearization comes from an
obstruction class for the original operator. -/
theorem cokerCoprodHom_surjective : Function.Surjective (cokerCoprodHom D₁ D₂) :=
  Submodule.factor_surjective (range_le_range_coprod D₁ D₂)

/-- The obstructions removed by the parameter directions are precisely the
image of those directions in the original cokernel. -/
@[simp]
theorem ker_cokerCoprodHom :
    LinearMap.ker (cokerCoprodHom D₁ D₂) = LinearMap.range (parameterToCoker D₁ D₂) := by
  -- `Submodule.factor` abbreviates the identity-induced `mapQ`, whose kernel has a named lemma.
  rw [cokerCoprodHom, Submodule.ker_mapQ, Submodule.comap_id, range_coprod,
    Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, range_parameterToCoker]

/-- Exactness at the original cokernel in the domain-extension sequence.
Together with `exact_kerCoprodHom_parameterProj`,
`exact_parameterProj_parameterToCoker`, and the injectivity and surjectivity
of the end maps, this gives the full five-term exact sequence. -/
theorem exact_parameterToCoker_cokerCoprodHom :
    Function.Exact (parameterToCoker D₁ D₂) (cokerCoprodHom D₁ D₂) :=
  LinearMap.exact_iff.mpr (ker_cokerCoprodHom D₁ D₂)

/-! ### The cokernel of the projection -/

/-- The cokernel of the parameter projection is the range of the map from parameters into the
cokernel of `D₁`. -/
noncomputable def quotientRangeParameterProjEquivRange :
    (Λ ⧸ (parameterProj D₁ D₂).range) ≃ₗ[𝕜] LinearMap.range (parameterToCoker D₁ D₂) :=
  (Submodule.quotEquivOfEq _ _ (ker_parameterToCoker D₁ D₂).symm).trans
    (LinearMap.quotKerEquivRange (parameterToCoker D₁ D₂))

/-- The range equivalence sends the class of `l` to the image of `l` in the cokernel. -/
@[simp]
theorem quotientRangeParameterProjEquivRange_mk (l : Λ) :
    ((quotientRangeParameterProjEquivRange D₁ D₂ (Submodule.Quotient.mk l) :
      LinearMap.range (parameterToCoker D₁ D₂)) : F ⧸ D₁.range) = D₁.range.mkQ (D₂ l) := by
  simp only [quotientRangeParameterProjEquivRange, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk,
    parameterToCoker_apply]

/-- **For a surjective total linearization, the cokernel of the parameter projection is the
cokernel of `D₁`**, identified by the map induced by `D₂`.

`ContinuousLinearMap.ker_parameterToCoker` identifies the kernel of the map from parameters to the
cokernel with `range (parameterProj D₁ D₂)`, making the descended map on the quotient injective.
Surjectivity of the total linearization is what makes that descended map onto. -/
noncomputable def quotientRangeParameterProjEquiv (hD : Function.Surjective (D₁.coprod D₂)) :
    (Λ ⧸ (parameterProj D₁ D₂).range) ≃ₗ[𝕜] F ⧸ D₁.range :=
  (Submodule.quotEquivOfEq _ _ (ker_parameterToCoker D₁ D₂).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).mpr hD))

/-- The cokernel equivalence sends the class of `l` to the class of `D₂ l`. -/
@[simp]
theorem quotientRangeParameterProjEquiv_mk (hD : Function.Surjective (D₁.coprod D₂)) (l : Λ) :
    quotientRangeParameterProjEquiv D₁ D₂ hD (Submodule.Quotient.mk l) =
      Submodule.Quotient.mk (D₂ l) :=
  by simp [quotientRangeParameterProjEquiv]

/-- If `D₁` is onto, then so is the parameter projection, with no hypothesis on the total
linearization. -/
theorem range_parameterProj_eq_top_of_range_eq_top (hD₁ : D₁.range = ⊤) :
    (parameterProj D₁ D₂).range = ⊤ := by
  rw [range_parameterProj, hD₁, Submodule.comap_top]

/-- The `Function.Surjective` form of
`ContinuousLinearMap.range_parameterProj_eq_top_of_range_eq_top`. -/
theorem parameterProj_surjective_of_surjective (hD₁ : Function.Surjective D₁) :
    Function.Surjective (parameterProj D₁ D₂) :=
  LinearMap.range_eq_top.mp
    (range_parameterProj_eq_top_of_range_eq_top D₁ D₂ (LinearMap.range_eq_top.mpr hD₁))

/-- Assuming the total linearization is surjective, the parameter projection is onto exactly when
`D₁` is. In the nonlinear application, this says that a parameter is a regular value of the
projection from the universal zero set precisely when the equation it indexes is regular. -/
theorem range_parameterProj_eq_top_iff (hD : (D₁.coprod D₂).range = ⊤) :
    (parameterProj D₁ D₂).range = ⊤ ↔ D₁.range = ⊤ := by
  rw [range_coprod] at hD
  refine ⟨fun h => ?_, range_parameterProj_eq_top_of_range_eq_top D₁ D₂⟩
  refine top_unique ?_
  rw [← hD]
  refine sup_le le_rfl ?_
  rintro _ ⟨l, rfl⟩
  have hl : l ∈ (parameterProj D₁ D₂).range := h.ge Submodule.mem_top
  rwa [range_parameterProj] at hl

/-- The `Function.Surjective` form of `ContinuousLinearMap.range_parameterProj_eq_top_iff`. -/
theorem parameterProj_surjective_iff (hD : Function.Surjective (D₁.coprod D₂)) :
    Function.Surjective (parameterProj D₁ D₂) ↔ Function.Surjective D₁ := by
  have h := range_parameterProj_eq_top_iff D₁ D₂ (LinearMap.range_eq_top.mpr hD)
  rw [LinearMap.range_eq_top, LinearMap.range_eq_top] at h
  exact h

/-! ### The dimensions of the kernel and cokernel -/

/-- The kernel of the parameter projection has the same dimension as the kernel of `D₁`. -/
@[simp]
theorem finrank_ker_parameterProj :
    finrank 𝕜 ((parameterProj D₁ D₂).ker) = finrank 𝕜 D₁.ker :=
  (kerEquivKerParameterProj D₁ D₂).toLinearEquiv.finrank_eq.symm

/-- For a surjective total linearization, the cokernel of the parameter projection has the same
dimension as the cokernel of `D₁`. -/
theorem finrank_quotient_range_parameterProj (hD : Function.Surjective (D₁.coprod D₂)) :
    finrank 𝕜 (Λ ⧸ (parameterProj D₁ D₂).range) = finrank 𝕜 (F ⧸ D₁.range) :=
  (quotientRangeParameterProjEquiv D₁ D₂ hD).finrank_eq

/-- **The parameter projection of a surjective total linearization has the same index as `D₁`.**

Under the hypotheses needed to apply `TauCeti.Analysis.Fredholm.LevelSet.Basic`, this equality
gives the dimension of the finite-dimensional model space for a regular fibre.

Neither operator is assumed Fredholm: both sides are differences of `Module.finrank`s, and the
exact sequence matches the four dimensions in pairs, junk values included. -/
theorem index_parameterProj (hD : Function.Surjective (D₁.coprod D₂)) :
    index (parameterProj D₁ D₂) = index D₁ := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    finrank_ker_parameterProj, finrank_quotient_range_parameterProj D₁ D₂ hD]

end Topological

section ChangeOfParameters

/-! ### Changing the parameter space -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ Λ' F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ']
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₂' : Λ' →L[𝕜] F} {ι : Λ →ₗ[𝕜] Λ'}

/-- If the parameter directions `D₂` factor as `D₂' ∘ ι` and `D₁.coprod D₂` is onto, then so is
`D₁.coprod D₂'`. -/
theorem surjective_coprod_of_comp (hι : ∀ l, D₂' (ι l) = D₂ l)
    (h : Function.Surjective (D₁.coprod D₂)) : Function.Surjective (D₁.coprod D₂') := by
  intro y
  obtain ⟨⟨x, l⟩, rfl⟩ := h y
  exact ⟨(x, ι l), by simp [hι]⟩

/-- If the parameter directions `D₂` factor as `D₂' ∘ κ`, then `D₁.coprod D₂'` takes at
`(x, κ l)` the value that `D₁.coprod D₂` takes at `(x, l)`. -/
theorem coprod_apply_prodMap {κ : Λ →L[𝕜] Λ'} (hκ : ∀ l, D₂' (κ l) = D₂ l) (x : E × Λ) :
    D₁.coprod D₂' ((ContinuousLinearMap.id 𝕜 E).prodMap κ x) = D₁.coprod D₂ x := by
  simp [hκ]

/-- **Enlarging the parameters of a right inverse.** If the parameter directions `D₂` factor as
`D₂' ∘ κ`, a right inverse `Q` of `D₁.coprod D₂` gives the right inverse `(id × κ) ∘ Q` of
`D₁.coprod D₂'`. -/
theorem rightInverse_prodMap_comp_coprod {κ : Λ →L[𝕜] Λ'} (hκ : ∀ l, D₂' (κ l) = D₂ l)
    {Q : F →L[𝕜] E × Λ} (hQ : Function.RightInverse Q (D₁.coprod D₂)) :
    Function.RightInverse (((ContinuousLinearMap.id 𝕜 E).prodMap κ).comp Q) (D₁.coprod D₂') :=
  fun y ↦ by rw [comp_apply, coprod_apply_prodMap hκ, hQ y]

variable (D₁) in
/-- The map `(x, l) ↦ (x, ι l)` between the kernels of two total linearizations with
`D₂' ∘ ι = D₂`. -/
def kerCoprodMap (hι : ∀ l, D₂' (ι l) = D₂ l) :
    (D₁.coprod D₂).ker →ₗ[𝕜] (D₁.coprod D₂').ker :=
  (LinearMap.prodMap LinearMap.id ι).restrict fun v hv ↦ by
    simpa [LinearMap.mem_ker, hι] using hv

/-- `ContinuousLinearMap.kerCoprodMap` keeps the first component and applies `ι` to the
parameter. -/
@[simp]
theorem coe_kerCoprodMap (hι : ∀ l, D₂' (ι l) = D₂ l) (v : (D₁.coprod D₂).ker) :
    (kerCoprodMap D₁ hι v : E × Λ') = ((v : E × Λ).1, ι (v : E × Λ).2) :=
  (rfl)

/-- For injective `ι`, the map `ContinuousLinearMap.kerCoprodMap` of kernels is injective. -/
theorem kerCoprodMap_injective (hι : ∀ l, D₂' (ι l) = D₂ l)
    (hι' : Function.Injective ι) : Function.Injective (kerCoprodMap D₁ hι) := by
  intro v w hvw
  have h := congrArg Subtype.val hvw
  simp only [coe_kerCoprodMap, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 (hι' h.2))

/-- The kernel of the larger total linearization maps to `Λ' ⧸ range ι` by the parameter
projection, with kernel the image of the kernel of the smaller one under
`ContinuousLinearMap.kerCoprodMap`. -/
theorem exact_kerCoprodMap (hι : ∀ l, D₂' (ι l) = D₂ l) :
    Function.Exact (kerCoprodMap D₁ hι)
      ((LinearMap.range ι).mkQ ∘ₗ (parameterProj D₁ D₂' : (D₁.coprod D₂').ker →ₗ[𝕜] Λ')) := by
  rintro ⟨⟨x, l'⟩, hv⟩
  have hv' : D₁ x + D₂' l' = 0 := by simpa [LinearMap.mem_ker] using hv
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe,
    parameterProj_apply]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨⟨(x, l), by simpa [LinearMap.mem_ker, ← hι] using hv'⟩, rfl⟩
  · rintro ⟨w, hw⟩
    have hw' := congrArg (fun v : (D₁.coprod D₂').ker ↦ (v : E × Λ').2) hw
    exact ⟨(w : E × Λ).2, by simpa [coe_kerCoprodMap] using hw'⟩

/-- If `D₁.coprod D₂` is onto and `D₂' ∘ ι = D₂`, then the kernel of `D₁.coprod D₂'` surjects
onto `Λ' ⧸ range ι` through the parameter projection. -/
theorem surjective_mkQ_comp_parameterProj (hι : ∀ l, D₂' (ι l) = D₂ l)
    (h : Function.Surjective (D₁.coprod D₂)) :
    Function.Surjective
      ((LinearMap.range ι).mkQ ∘ₗ (parameterProj D₁ D₂' : (D₁.coprod D₂').ker →ₗ[𝕜] Λ')) := by
  rintro ⟨l'⟩
  obtain ⟨⟨x, l⟩, hxl⟩ := h (D₂' l')
  refine ⟨⟨(-x, l' - ι l), ?_⟩, ?_⟩
  · simp only [LinearMap.mem_ker, coe_coe, coprod_apply, map_neg, map_sub, hι] at hxl ⊢
    rw [← hxl]
    abel
  · simp only [LinearMap.coe_comp, Function.comp_apply, coe_coe, parameterProj_apply,
      Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq _).2 (by simp)

end ChangeOfParameters

section DirectSum

/-! ### Direct sums of stabilized operators -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F E' Λ' F' : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E']
variable [AddCommGroup Λ'] [Module 𝕜 Λ'] [TopologicalSpace Λ']
variable [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F'] [ContinuousAdd F']
variable {D₁ : E →L[𝕜] F} {D₂ : Λ →L[𝕜] F} {D₁' : E' →L[𝕜] F'} {D₂' : Λ' →L[𝕜] F'}

/-- The direct sum of two stabilized operators is the stabilization of the direct sum by the
direct sum of the stabilizers: it is onto when both are. -/
theorem surjective_coprod_prodMap (h : Function.Surjective (D₁.coprod D₂))
    (h' : Function.Surjective (D₁'.coprod D₂')) :
    Function.Surjective ((D₁.prodMap D₁').coprod (D₂.prodMap D₂')) := by
  rintro ⟨y, y'⟩
  obtain ⟨⟨x, l⟩, hx⟩ := h y
  obtain ⟨⟨x', l'⟩, hx'⟩ := h' y'
  exact ⟨((x, x'), (l, l')), by simp_all⟩

variable (D₁ D₂ D₁' D₂') in
/-- **The stabilized kernel of a direct sum.** The kernel of the direct sum
`(D₁.prodMap D₁').coprod (D₂.prodMap D₂')` of two stabilized operators is the product of the
stabilized kernels, through `((x, l), (x', l')) ↦ ((x, x'), (l, l'))`. -/
noncomputable def kerCoprodProdMapEquiv :
    ((D₁.coprod D₂).ker × (D₁'.coprod D₂').ker) ≃ₗ[𝕜]
      ((D₁.prodMap D₁').coprod (D₂.prodMap D₂')).ker :=
  (Submodule.prodEquiv _ _).symm.trans
    ((LinearEquiv.prodProdProdComm 𝕜 E Λ E' Λ').ofSubmodules _ _ (by
      ext ⟨⟨x, x'⟩, ⟨l, l'⟩⟩
      simp [Submodule.mem_map_equiv, Prod.ext_iff]))

/-- `ContinuousLinearMap.kerCoprodProdMapEquiv` sends `((x, l), (x', l'))` to
`((x, x'), (l, l'))`. -/
@[simp]
theorem coe_kerCoprodProdMapEquiv_apply
    (v : (D₁.coprod D₂).ker × (D₁'.coprod D₂').ker) :
    (kerCoprodProdMapEquiv D₁ D₂ D₁' D₂' v : (E × E') × (Λ × Λ')) =
      (((v.1 : E × Λ).1, (v.2 : E' × Λ').1), ((v.1 : E × Λ).2, (v.2 : E' × Λ').2)) :=
  (rfl)

/-- The first component of the inverse of `ContinuousLinearMap.kerCoprodProdMapEquiv`: it sends
`((x, x'), (l, l'))` to `((x, l), (x', l'))`. -/
@[simp]
theorem coe_kerCoprodProdMapEquiv_symm_apply_fst
    (w : ((D₁.prodMap D₁').coprod (D₂.prodMap D₂')).ker) :
    (((kerCoprodProdMapEquiv D₁ D₂ D₁' D₂').symm w).1 : E × Λ) =
      ((w : (E × E') × (Λ × Λ')).1.1, (w : (E × E') × (Λ × Λ')).2.1) :=
  (rfl)

/-- The second component of the inverse of `ContinuousLinearMap.kerCoprodProdMapEquiv`: it sends
`((x, x'), (l, l'))` to `((x, l), (x', l'))`. -/
@[simp]
theorem coe_kerCoprodProdMapEquiv_symm_apply_snd
    (w : ((D₁.prodMap D₁').coprod (D₂.prodMap D₂')).ker) :
    (((kerCoprodProdMapEquiv D₁ D₂ D₁' D₂').symm w).2 : E' × Λ') =
      ((w : (E × E') × (Λ × Λ')).1.2, (w : (E × E') × (Λ × Λ')).2.2) :=
  (rfl)

end DirectSum

section SplitParameters

/-! ### Split parameter directions -/

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [IsTopologicalAddGroup Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F) {σ : F →L[𝕜] Λ}

/-- When the parameter directions `D₂` have a continuous linear right inverse `σ`, the kernel of
the total linearization `D₁.coprod D₂` is `E × ker D₂`: the pair `(x, l)` corresponds to
`(x, l + σ (D₁ x))`. Since `D₂` is then onto, the total linearization is onto whatever `D₁` is,
and this identifies its kernel with one model however `D₁` varies. -/
def kerCoprodEquivOfRightInverse (hσ : Function.RightInverse σ D₂) :
    (D₁.coprod D₂).ker ≃L[𝕜] E × D₂.ker :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((fst 𝕜 E Λ ∘L (D₁.coprod D₂).ker.subtypeL).prod
      (codRestrict ((snd 𝕜 E Λ + σ ∘L D₁ ∘L fst 𝕜 E Λ) ∘L (D₁.coprod D₂).ker.subtypeL) D₂.ker
        fun v ↦ by
          have h := v.property
          rw [LinearMap.mem_ker] at h
          simp only [coe_coe, coprod_apply] at h
          simp [LinearMap.mem_ker, hσ _, add_comm, h]))
    (codRestrict ((fst 𝕜 E D₂.ker).prod
        (D₂.ker.subtypeL ∘L snd 𝕜 E D₂.ker - σ ∘L D₁ ∘L fst 𝕜 E D₂.ker))
      (D₁.coprod D₂).ker fun p ↦ by simp [LinearMap.mem_ker, hσ _])
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp)
    (ContinuousLinearMap.ext fun v ↦ by ext <;> simp)

/-- The identification of `ker (D₁.coprod D₂)` with `E × ker D₂` keeps the first component. -/
@[simp]
theorem kerCoprodEquivOfRightInverse_apply_fst (hσ : Function.RightInverse σ D₂)
    (v : (D₁.coprod D₂).ker) :
    (kerCoprodEquivOfRightInverse D₁ D₂ hσ v).1 = (v : E × Λ).1 :=
  (rfl)

/-- The identification of `ker (D₁.coprod D₂)` with `E × ker D₂` sends `(x, l)` to
`l + σ (D₁ x)` in the second component. -/
@[simp]
theorem coe_kerCoprodEquivOfRightInverse_apply_snd (hσ : Function.RightInverse σ D₂)
    (v : (D₁.coprod D₂).ker) :
    ((kerCoprodEquivOfRightInverse D₁ D₂ hσ v).2 : Λ) = (v : E × Λ).2 + σ (D₁ (v : E × Λ).1) :=
  (rfl)

/-- The inverse identification sends `(x, l)` with `l ∈ ker D₂` to `(x, l - σ (D₁ x))`. -/
@[simp]
theorem coe_kerCoprodEquivOfRightInverse_symm_apply (hσ : Function.RightInverse σ D₂)
    (p : E × D₂.ker) :
    (((kerCoprodEquivOfRightInverse D₁ D₂ hσ).symm p : (D₁.coprod D₂).ker) : E × Λ) =
      (p.1, (p.2 : Λ) - σ (D₁ p.1)) :=
  (rfl)

end SplitParameters

section Dimension

variable {𝕜 : Type*} [DivisionRing 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The kernel of the parameter projection is finite dimensional as soon as that of `D₁` is. -/
theorem finiteDimensional_ker_parameterProj [FiniteDimensional 𝕜 D₁.ker] :
    FiniteDimensional 𝕜 ((parameterProj D₁ D₂).ker) :=
  (kerEquivKerParameterProj D₁ D₂).toLinearEquiv.finiteDimensional

/-- Adjoining finitely many domain variables preserves finite-dimensionality of the kernel. -/
theorem finiteDimensional_ker_coprod [FiniteDimensional 𝕜 D₁.ker]
    [FiniteDimensional 𝕜 Λ] : FiniteDimensional 𝕜 (D₁.coprod D₂).ker := by
  have := finiteDimensional_ker_parameterProj D₁ D₂
  have : FiniteDimensional 𝕜 ((D₁.coprod D₂).ker ⧸ (parameterProj D₁ D₂).ker) :=
    (LinearMap.quotKerEquivRange (parameterProj D₁ D₂).toLinearMap).symm.finiteDimensional
  exact Module.Finite.of_submodule_quotient (parameterProj D₁ D₂).ker

/-- The kernel of `D₁` is finite dimensional as soon as that of a stabilization `D₁.coprod D₂` is,
since `ContinuousLinearMap.kerCoprodHom` embeds the first into the second. -/
theorem finiteDimensional_ker_of_finiteDimensional_ker_coprod
    [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] : FiniteDimensional 𝕜 D₁.ker :=
  Module.Finite.of_injective (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker)
    (kerCoprodHom_injective D₁ D₂)

variable {D₁ D₂} in
/-- **A stabilization by no directions.** If `Λ` is zero-dimensional and `D₁.coprod D₂` is onto,
then so is `D₁`, since `D₂` is zero. -/
theorem surjective_of_surjective_coprod_of_finrank_eq_zero [FiniteDimensional 𝕜 Λ]
    (h : Function.Surjective (D₁.coprod D₂)) (hΛ : finrank 𝕜 Λ = 0) : Function.Surjective D₁ := by
  have : Subsingleton Λ := Module.finrank_zero_iff.mp hΛ
  intro y
  obtain ⟨⟨x, l⟩, rfl⟩ := h y
  exact ⟨x, by simp [Subsingleton.elim l 0]⟩

/-- **The kernel of a stabilization by no directions.** If `Λ` is zero-dimensional, the embedding
`x ↦ (x, 0)` (`ContinuousLinearMap.kerCoprodHom`) of the kernel of `D₁` into that of
`D₁.coprod D₂` is onto, so the two kernels have the same dimension. -/
theorem finrank_ker_coprod_of_finrank_eq_zero [FiniteDimensional 𝕜 Λ] (hΛ : finrank 𝕜 Λ = 0) :
    finrank 𝕜 (D₁.coprod D₂).ker = finrank 𝕜 D₁.ker := by
  have : Subsingleton Λ := Module.finrank_zero_iff.mp hΛ
  exact (LinearEquiv.ofBijective (kerCoprodHom D₁ D₂ : D₁.ker →ₗ[𝕜] (D₁.coprod D₂).ker)
    ((kerCoprodHom_bijective_iff D₁ D₂).2 ⟨by simp [Subsingleton.elim D₂ 0],
      Function.injective_of_subsingleton _⟩)).finrank_eq.symm

/-- The cokernel of the parameter projection is finite dimensional as soon as that of `D₁` is;
surjectivity of the total linearization is not needed. -/
theorem finiteDimensional_quotient_range_parameterProj
    [FiniteDimensional 𝕜 (F ⧸ D₁.range)] :
    FiniteDimensional 𝕜 (Λ ⧸ (parameterProj D₁ D₂).range) :=
  (quotientRangeParameterProjEquivRange D₁ D₂).symm.finiteDimensional

/-- The cokernel of `D₁.coprod D₂` is finite dimensional as soon as that of `D₁` is, since the
cokernel of `D₁` maps onto it (`ContinuousLinearMap.cokerCoprodHom_surjective`). -/
theorem finiteDimensional_quotient_range_coprod [FiniteDimensional 𝕜 (F ⧸ D₁.range)] :
    FiniteDimensional 𝕜 (F ⧸ (D₁.coprod D₂).range) :=
  Module.Finite.of_surjective _ (cokerCoprodHom_surjective D₁ D₂)

/-- Kernel growth is the dimension of the extra variables minus the
number of independent old obstructions they remove. -/
theorem finrank_ker_coprod_add_finrank_range_parameterToCoker
    [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] [FiniteDimensional 𝕜 Λ] :
    finrank 𝕜 (D₁.coprod D₂).ker + finrank 𝕜 (LinearMap.range (parameterToCoker D₁ D₂)) =
      finrank 𝕜 D₁.ker + finrank 𝕜 Λ := by
  have hproj := (parameterProj D₁ D₂).toLinearMap.finrank_range_add_finrank_ker
  have hparam := (parameterToCoker D₁ D₂).finrank_range_add_finrank_ker
  rw [finrank_ker_parameterProj] at hproj
  rw [ker_parameterToCoker] at hparam
  omega

variable {D₁ D₂} in
/-- The parity of `dim K + dim Λ` for a surjective stabilization `D₁.coprod D₂` with stabilized
kernel `K` is that of `dim ker D₁ + dim coker D₁`, since
`dim K + dim coker D₁ = dim ker D₁ + dim Λ`. -/
theorem even_finrank_ker_coprod_add_iff [FiniteDimensional 𝕜 D₁.ker] [FiniteDimensional 𝕜 Λ]
    (h : Function.Surjective (D₁.coprod D₂)) :
    Even (finrank 𝕜 (D₁.coprod D₂).ker + finrank 𝕜 Λ) ↔
      Even (finrank 𝕜 D₁.ker + finrank 𝕜 (F ⧸ D₁.range)) := by
  have := finiteDimensional_ker_coprod D₁ D₂
  have hK := finrank_ker_coprod_add_finrank_range_parameterToCoker D₁ D₂
  rw [LinearMap.range_eq_top.mpr ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h),
    finrank_top] at hK
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- The kernel of the total linearization splits into a copy of the kernel of `D₁` and the range
of the parameter projection. -/
theorem finrank_ker_add_finrank_range_parameterProj [FiniteDimensional 𝕜 (D₁.coprod D₂).ker] :
    finrank 𝕜 D₁.ker + finrank 𝕜 (parameterProj D₁ D₂).range =
      finrank 𝕜 (D₁.coprod D₂).ker := by
  rw [← finrank_ker_parameterProj D₁ D₂, add_comm]
  exact (parameterProj D₁ D₂).toLinearMap.finrank_range_add_finrank_ker

/-- For a surjective total linearization, the parameters split into the range of the parameter
projection and a copy of the cokernel of `D₁`. -/
theorem finrank_range_parameterProj_add_finrank_quotient_range [FiniteDimensional 𝕜 Λ]
    (hD : Function.Surjective (D₁.coprod D₂)) :
    finrank 𝕜 (parameterProj D₁ D₂).range + finrank 𝕜 (F ⧸ D₁.range) = finrank 𝕜 Λ := by
  rw [← finrank_quotient_range_parameterProj D₁ D₂ hD, add_comm]
  exact Submodule.finrank_quotient_add_finrank _

variable {D₁ D₂} in
/-- If stabilizing `D₁` by finitely many parameters makes it onto with a kernel whose dimension is
the number of parameters, then the kernel and the cokernel of `D₁` have the same dimension. -/
theorem finrank_ker_eq_finrank_quotient_range_of_finrank_ker_coprod_eq [FiniteDimensional 𝕜 Λ]
    (hD : Function.Surjective (D₁.coprod D₂))
    (hker : finrank 𝕜 (D₁.coprod D₂).ker = finrank 𝕜 Λ) :
    finrank 𝕜 D₁.ker = finrank 𝕜 (F ⧸ D₁.range) := by
  have h := finrank_range_parameterProj_add_finrank_quotient_range D₁ D₂ hD
  rcases Nat.eq_zero_or_pos (finrank 𝕜 Λ) with hΛ | hΛ
  · rw [← finrank_ker_coprod_of_finrank_eq_zero D₁ D₂ hΛ]
    omega
  · have := Module.finite_of_finrank_pos (hker ▸ hΛ)
    have h' := finrank_ker_add_finrank_range_parameterProj D₁ D₂
    omega

/-- The extended cokernel is smaller by the rank of the parameter map
into the old cokernel. No finiteness of the parameter space is needed. -/
theorem finrank_quotient_range_coprod_add_finrank_range_parameterToCoker
    [FiniteDimensional 𝕜 (F ⧸ D₁.range)] :
    finrank 𝕜 (F ⧸ (D₁.coprod D₂).range) +
      finrank 𝕜 (LinearMap.range (parameterToCoker D₁ D₂)) = finrank 𝕜 (F ⧸ D₁.range) := by
  have h := (cokerCoprodHom D₁ D₂).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cokerCoprodHom_surjective D₁ D₂),
    finrank_top, ker_cokerCoprodHom] at h
  exact h

/-- Adjoining finitely many domain variables increases the index by their dimension,
provided the original kernel and cokernel are finite dimensional.
Neither Fredholmness nor surjectivity of the extension is required. -/
theorem index_coprod [FiniteDimensional 𝕜 D₁.ker]
    [FiniteDimensional 𝕜 (F ⧸ D₁.range)] [FiniteDimensional 𝕜 Λ] :
    (D₁.coprod D₂).index = D₁.index + finrank 𝕜 Λ := by
  have := finiteDimensional_ker_coprod D₁ D₂
  have hker := finrank_ker_coprod_add_finrank_range_parameterToCoker D₁ D₂
  have hcoker := finrank_quotient_range_coprod_add_finrank_range_parameterToCoker D₁ D₂
  rw [index_eq_finrank_sub, index_eq_finrank_sub]
  omega

/-- **The index from a surjective stabilization.** If adjoining finitely many domain variables
makes `D₁` surjective, the index of `D₁` is the dimension of the kernel of the extension minus the
number of variables, provided the kernel of `D₁` is finite dimensional. The cokernel of `D₁` is
then finite dimensional too, spanned by the parameter directions. -/
theorem index_eq_finrank_ker_coprod_sub_of_surjective [FiniteDimensional 𝕜 D₁.ker]
    [FiniteDimensional 𝕜 Λ] (h : Function.Surjective (D₁.coprod D₂)) :
    D₁.index = finrank 𝕜 (D₁.coprod D₂).ker - finrank 𝕜 Λ := by
  have : FiniteDimensional 𝕜 (F ⧸ D₁.range) := Module.Finite.of_surjective _
    ((parameterToCoker_surjective_iff_coprod_surjective D₁ D₂).2 h)
  have hi := index_coprod D₁ D₂
  rw [index_of_surjective _ h] at hi
  omega

/-- **The kernel of a surjective stabilization.** If adjoining finitely many domain variables makes
`D₁` surjective, the kernel of the extension has dimension the index of `D₁` plus the number of
variables, provided the kernel of `D₁` is finite dimensional. -/
theorem finrank_ker_coprod_eq_index_add_of_surjective [FiniteDimensional 𝕜 D₁.ker]
    [FiniteDimensional 𝕜 Λ] (h : Function.Surjective (D₁.coprod D₂)) :
    (finrank 𝕜 (D₁.coprod D₂).ker : ℤ) = D₁.index + finrank 𝕜 Λ := by
  rw [index_eq_finrank_ker_coprod_sub_of_surjective D₁ D₂ h, sub_add_cancel]

end Dimension

section OpenMap

variable {𝕜 : Type*} [Ring 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [ContinuousNeg Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- The parameter projection of the kernel of `D₁.coprod D₂` is open onto its range as soon as
`D₁` is open onto its range: this kernel is the fibre product of `D₁` and `l ↦ D₂ (-l)`, and open
maps are stable under pullback (`Topology.IsInducing.isOpenMap_rangeFactorization_snd_comp`). -/
theorem isOpenMap_rangeFactorization_parameterProj
    (hopen : IsOpenMap (Set.rangeFactorization D₁)) :
    IsOpenMap (Set.rangeFactorization (parameterProj D₁ D₂)) := by
  have hproj : ⇑(parameterProj D₁ D₂) = Prod.snd ∘ Subtype.val :=
    funext (parameterProj_apply D₁ D₂)
  rw [hproj]
  refine Topology.IsInducing.subtypeVal.isOpenMap_rangeFactorization_snd_comp
    (g := fun l ↦ D₂ (-l)) ?_ hopen (by fun_prop)
  ext ⟨x, l⟩
  simpa only [Subtype.range_val_subtype, Set.mem_ofPred_eq, SetLike.mem_coe] using
    mem_ker_coprod_iff D₁ D₂ x l

end OpenMap

section Fredholm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E Λ F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
variable [AddCommGroup Λ] [Module 𝕜 Λ] [TopologicalSpace Λ] [ContinuousNeg Λ]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F]
variable (D₁ : E →L[𝕜] F) (D₂ : Λ →L[𝕜] F)

/-- **The parameter projection is Fredholm** as soon as `D₁` is, when `E` has continuous addition,
`Λ` continuous negation and `F` continuous addition. When the total linearization is
surjective, `ContinuousLinearMap.index_parameterProj` also identifies their indices.

Applying Sard--Smale in the nonlinear setting is a further step requiring a suitable smooth chart,
real scalars, second countability, and the theorem's `C^k` threshold. -/
theorem isFredholm_parameterProj (hD₁ : IsFredholm D₁) :
    IsFredholm (parameterProj D₁ D₂) := by
  have hker := hD₁.finite_ker
  have hcoker := hD₁.finite_coker
  have hclosed : IsClosed ((parameterProj D₁ D₂).range : Set Λ) := by
    simpa only [range_parameterProj, Submodule.comap_coe, coe_coe] using
      hD₁.isClosed_range.preimage D₂.continuous
  refine ⟨?_, hclosed, finiteDimensional_ker_parameterProj D₁ D₂,
    finiteDimensional_quotient_range_parameterProj D₁ D₂, ?_⟩
  · -- Strictness: `D₁` is a quotient map onto its range, hence open onto it (`LinearMap.range D₁`
    -- has carrier `Set.range D₁`), and the projection inherits this by pullback.
    have hq : Topology.IsQuotientMap ((D₁ : E →ₗ[𝕜] F).rangeRestrict) := hD₁.isStrictMap
    have hopen : IsOpenMap (Set.rangeFactorization D₁) :=
      (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
    exact IsOpenMap.isQuotientMap (isOpenMap_rangeFactorization_parameterProj D₁ D₂ hopen)
      (parameterProj D₁ D₂).continuous.rangeFactorization Set.rangeFactorization_surjective
  · obtain ⟨P, hP⟩ := hD₁.closedComplemented_ker
    refine ⟨(kerEquivKerParameterProj D₁ D₂).toContinuousLinearMap.comp
      (P.comp ((fst 𝕜 E Λ).comp (D₁.coprod D₂).ker.subtypeL)), ?_⟩
    intro v
    apply (kerEquivKerParameterProj D₁ D₂).symm.injective
    simpa using hP ((kerEquivKerParameterProj D₁ D₂).symm v)

end Fredholm

section Crossing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Regular crossings with a one-dimensional kernel.** Let `T` be Fredholm of index `0` with
kernel spanned by `w₀`, and let `K` be an operator with `K w₀ ∉ range T`. Then the crossing map
`ker T → F ⧸ range T`, `v ↦ [K v]`, is bijective. -/
theorem parameterToCoker_bijective_of_forall_eq_smul {T K : E →L[𝕜] F} (hT : T.IsFredholm)
    (hind : T.index = 0) {w₀ : E}
    (hker : ∀ v ∈ LinearMap.ker (T : E →ₗ[𝕜] F), ∃ y : 𝕜, v = y • w₀)
    (hK : K w₀ ∉ LinearMap.range (T : E →ₗ[𝕜] F)) :
    Function.Bijective
      (parameterToCoker T (K ∘L (LinearMap.ker (T : E →ₗ[𝕜] F)).subtypeL)) := by
  have := hT.finite_ker
  have := hT.finite_coker
  have hdim := T.index_eq_finrank_sub
  rw [hind] at hdim
  have hinj : Function.Injective
      (parameterToCoker T (K ∘L (LinearMap.ker (T : E →ₗ[𝕜] F)).subtypeL)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨y, hy⟩ := hker v v.property
    rw [parameterToCoker_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      comp_apply, Submodule.subtypeL_apply, hy, map_smul] at hv
    by_cases hy0 : y = 0
    · exact Subtype.ext (by rw [hy, hy0, zero_smul, Submodule.coe_zero])
    · exact absurd ((Submodule.smul_mem_iff _ hy0).1 hv) hK
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hinj⟩

end Crossing

end ContinuousLinearMap
