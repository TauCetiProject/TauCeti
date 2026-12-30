/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.ContMDiff.Prod
-- Access the body of `IsLocalDiffeomorphAt` to lower the regularity of its witness.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Constructions of partial diffeomorphisms

Basic ways of producing a `PartialDiffeomorph` include lowering the regularity of a given one and
reading a continuous linear equivalence as one at any regularity. Mathlib's
`ContinuousLinearEquiv.toDiffeomorph` gives the latter at regularity `∞` only, so it does not cover
the analytic regularity `ω`. An open partial homeomorphism between manifolds which is `C^n` in
both directions is a `C^n` partial diffeomorphism, so it and its inverse are `C^n` local
diffeomorphisms on its source and its target. A transition between charts taking specified points
to the same coordinate gives a local change of parameters intertwining those charts. The file also
records that the coordinate axes of a partial diffeomorphism into a real Euclidean space, centred
at a point, pull back to curves through that point.

It also provides extensionality for `PartialDiffeomorph` via its underlying `PartialEquiv`, and
records the source, target, forward map and inverse map of Mathlib's composition
`PartialDiffeomorph.trans`, so that callers need not unfold it through `OpenPartialHomeomorph`.

## Main definitions

* `PartialDiffeomorph.ofLE`: a `C^n` partial diffeomorphism as a `C^m` one, for `m ≤ n`.
* `PartialDiffeomorph.ofIsEmpty`: the partial diffeomorphism between two empty manifolds.
* `OpenPartialHomeomorph.toPartialDiffeomorphOfContMDiffOn`: an open partial homeomorphism between
  manifolds which is `C^n` in both directions, as a partial diffeomorphism. The model-space case is
  `TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`.
* `ContinuousLinearEquiv.toPartialDiffeomorph`: a continuous linear equivalence as a `C^n` partial
  diffeomorphism defined everywhere, for any `n`.
* `ContinuousLinearEquiv.toPartialDiffeomorphProd`: a continuous linear equivalence onto a product
  `F × G` as a `C^n` partial diffeomorphism onto the product manifold, modelled on
  `𝓘(𝕜, F).prod 𝓘(𝕜, G)`.
* `PartialDiffeomorph.trans_source`, `PartialDiffeomorph.trans_target`,
  `PartialDiffeomorph.coe_trans`, `PartialDiffeomorph.coe_trans_symm`: the composition of partial
  diffeomorphisms, computed componentwise.

## Main results

* `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn`,
  `OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_contMDiffOn`: an open partial homeomorphism
  which is `C^n` in both directions, and its inverse, are `C^n` local diffeomorphisms on its source
  and on its target.
* `PartialDiffeomorph.contDiffOn_comp_of_contMDiffOn`: the coordinate map `Φ ∘ u` of a `Cᵏ` map
  `u` from a normed space into the source of a `Cⁿ` partial diffeomorphism `Φ` into a normed
  space is `Cᵏ`, for `k ≤ n`.
* `PartialDiffeomorph.contDiffWithinAt_comp_of_contMDiffWithinAt`: its pointwise form, for a map
  `u` which is `Cᵏ` within a set at a point that it sends into the source of `Φ`.
* `PartialDiffeomorph.toPartialEquiv_injective` and `PartialDiffeomorph.ext`: extensionality for
  `PartialDiffeomorph` through its underlying `PartialEquiv`.
* `PartialDiffeomorph.coe_toPartialEquiv_symm`: the inverse of the underlying `PartialEquiv` is
  the inverse of the partial diffeomorphism.
* `PartialDiffeomorph.exists_transition`: charts with a common coordinate induce a local change
  of parameters carrying the specified points to one another.
* `ContinuousLinearEquiv.hasMFDerivAt_toPartialDiffeomorphProd`: for `A : E ≃L[𝕜] F × G`, the
  partial diffeomorphism `A.toPartialDiffeomorphProd` has derivative `A` at every point.
* `PartialDiffeomorph.exists_curve_single_axis`: pulling a coordinate axis back through a
  partial diffeomorphism into `EuclideanSpace ℝ ι` gives a curve through the centre point, `C^n`
  near `0`.
-/

public section

noncomputable section

open Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {m n : WithTop ℕ∞}

namespace PartialDiffeomorph

/-- A partial diffeomorphism is determined by its underlying `PartialEquiv`. -/
theorem toPartialEquiv_injective :
    Function.Injective (toPartialEquiv : PartialDiffeomorph I J M N n → PartialEquiv M N)
  | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

/-- Two partial diffeomorphisms are equal when their forward maps, inverse maps, and sources
agree. -/
@[ext]
protected theorem ext {Φ Ψ : PartialDiffeomorph I J M N n} (h : ∀ x, Φ x = Ψ x)
    (hinv : ∀ y, Φ.symm y = Ψ.symm y) (hs : Φ.source = Ψ.source) : Φ = Ψ :=
  toPartialEquiv_injective (PartialEquiv.ext h hinv hs)

/-- The inverse of the partial equivalence underlying a partial diffeomorphism is, as a function,
the inverse of the partial diffeomorphism. Not `@[simp]`: with `symm_toPartialEquiv` it would
change the simp-normal form of existing `toPartialEquiv.symm` lemmas. -/
theorem coe_toPartialEquiv_symm (Φ : PartialDiffeomorph I J M N n) :
    ⇑Φ.toPartialEquiv.symm = ⇑Φ.symm :=
  (rfl)

/-- A `C^n` partial diffeomorphism as a `C^m` one, for `m ≤ n`. -/
def ofLE (Φ : PartialDiffeomorph I J M N n) (hmn : m ≤ n) : PartialDiffeomorph I J M N m where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn.of_le hmn
  contMDiffOn_invFun := Φ.symm.contMDiffOn.of_le hmn

/-- Lowering the regularity keeps the underlying partial equivalence. -/
@[simp]
theorem ofLE_toPartialEquiv (Φ : PartialDiffeomorph I J M N n) (hmn : m ≤ n) :
    (Φ.ofLE hmn).toPartialEquiv = Φ.toPartialEquiv :=
  (rfl)

section OfIsEmpty

variable [IsEmpty M] [IsEmpty N]

variable (I J M N n) in
/-- The partial diffeomorphism between two empty manifolds, defined everywhere. -/
def ofIsEmpty : PartialDiffeomorph I J M N n where
  toPartialEquiv := (Equiv.equivOfIsEmpty M N).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun x := isEmptyElim x
  contMDiffOn_invFun y := isEmptyElim y

@[simp]
theorem ofIsEmpty_source : (ofIsEmpty I J M N n).source = Set.univ :=
  (rfl)

@[simp]
theorem ofIsEmpty_target : (ofIsEmpty I J M N n).target = Set.univ :=
  (rfl)

end OfIsEmpty

section ContDiffOn

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The coordinate map in a chart is `Cᵏ`.** The coordinate map `Φ ∘ u` of a `Cᵏ` map `u` on a
set `U` of a normed space, with values in the source of a `Cⁿ` partial diffeomorphism `Φ` into a
normed space, is `Cᵏ` on `U` when `k ≤ n`. -/
theorem contDiffOn_comp_of_contMDiffOn {k : WithTop ℕ∞} (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (hk : k ≤ n) {u : G → M} {U : Set G} (hu : ContMDiffOn 𝓘(𝕜, G) I k u U)
    (huΦ : ∀ z ∈ U, u z ∈ Φ.source) :
    ContDiffOn 𝕜 k (Φ ∘ u) U :=
  contMDiffOn_iff_contDiffOn.1 <| (Φ.contMDiffOn.of_le hk).comp hu huΦ

/-- **The coordinate map in a chart is `Cᵏ` at a point.** The coordinate map `Φ ∘ u` of a map `u`
from a normed space, `Cᵏ` within `U` at a point `z` that `u` sends into the source of a `Cⁿ` partial
diffeomorphism `Φ` into a normed space, is `Cᵏ` within `U` at `z` when `k ≤ n`. This is the
pointwise form of `PartialDiffeomorph.contDiffOn_comp_of_contMDiffOn`: only `u z` needs to lie in
the source of `Φ`. -/
theorem contDiffWithinAt_comp_of_contMDiffWithinAt {k : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n) (hk : k ≤ n) {u : G → M} {U : Set G} {z : G}
    (hu : ContMDiffWithinAt 𝓘(𝕜, G) I k u U z) (hz : u z ∈ Φ.source) :
    ContDiffWithinAt 𝕜 k (Φ ∘ u) U z :=
  contMDiffWithinAt_iff_contDiffWithinAt.1 <|
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).of_le hk).comp_contMDiffWithinAt z hu

end ContDiffOn

section Trans

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 F' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n)

/-- The source of a composition of partial diffeomorphisms. -/
theorem trans_source : (Φ.trans Ψ).source = Φ.source ∩ Φ ⁻¹' Ψ.source :=
  (rfl)

/-- The target of a composition of partial diffeomorphisms. -/
theorem trans_target : (Φ.trans Ψ).target = Ψ.target ∩ Ψ.symm ⁻¹' Φ.target :=
  (rfl)

/-- The forward map of a composition of partial diffeomorphisms is the composition of the forward
maps. -/
theorem coe_trans : ⇑(Φ.trans Ψ) = Ψ ∘ Φ :=
  (rfl)

/-- The inverse map of a composition of partial diffeomorphisms is the composition of the inverse
maps, in the opposite order. -/
theorem coe_trans_symm : ⇑(Φ.trans Ψ).symm = Φ.symm ∘ Ψ.symm :=
  (rfl)

end Trans

open Set

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Two charts taking specified source points to the same coordinate induce a local change of
parameters. The transition sends `x` to `y`, stays in both chart domains, and intertwines
the coordinate maps. -/
theorem exists_transition (c : PartialDiffeomorph I K M P n)
    (d : PartialDiffeomorph J K N P n) {x : M} {y : N}
    (hx : x ∈ c.source) (hy : y ∈ d.source) (hxy : c x = d y) :
    ∃ e : PartialDiffeomorph I J M N n,
      x ∈ e.source ∧ e x = y ∧ e.source ⊆ c.source ∧
        MapsTo e e.source d.source ∧ ∀ z ∈ e.source, d (e z) = c z := by
  have hsource : (c.trans d.symm).source = c.source ∩ c ⁻¹' d.target := by
    simp [trans_toPartialEquiv, symm_toPartialEquiv]
  have hcoe (z : M) : (c.trans d.symm) z = d.symm (c z) := by
    simp [trans_toPartialEquiv, symm_toPartialEquiv]
  refine ⟨c.trans d.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsource]
    refine ⟨hx, ?_⟩
    rw [mem_preimage, hxy]
    exact d.map_source hy
  · rw [hcoe, hxy]
    exact d.left_inv hy
  · intro z hz
    exact (hsource ▸ hz).1
  · intro z hz
    rw [hcoe]
    exact d.map_target (hsource ▸ hz).2
  · intro z hz
    rw [hcoe]
    exact d.right_inv (hsource ▸ hz).2

section Axis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pulling a coordinate axis of a `C^n` partial diffeomorphism `ψ` into `EuclideanSpace ℝ ι`
with `ψ x = 0` back through the inverse chart gives a curve through `x`, `C^n` near the parameter
`0`, which at every parameter near `0` lies in the chart source and maps to the point of the axis
with that coordinate. -/
theorem exists_curve_single_axis {x : M}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ ι) M (EuclideanSpace ℝ ι) n)
    (hxψ : x ∈ ψ.source) (hψx : ψ x = 0) (i : ι) :
    ∃ γ : ℝ → M, (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) I n γ t) ∧ γ 0 = x ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ ψ.source ∧ ψ (γ t) = EuclideanSpace.single i t := by
  have haxis : ContDiff ℝ n fun t : ℝ ↦ EuclideanSpace.single i t := by
    rw [contDiff_piLp]
    intro j
    simp only [PiLp.single_apply]
    split_ifs <;> fun_prop
  have haxis0 : EuclideanSpace.single i (0 : ℝ) = (0 : EuclideanSpace ℝ ι) := by simp
  have hzero : (0 : EuclideanSpace ℝ ι) ∈ ψ.target := by
    simpa only [hψx] using ψ.map_source hxψ
  -- Openness of the chart target makes the inverse-chart curve valid near zero.
  have hTarget : ∀ᶠ t in 𝓝 (0 : ℝ), EuclideanSpace.single i t ∈ ψ.target := by
    apply haxis.continuous.continuousAt
    simpa only [haxis0] using ψ.open_target.mem_nhds hzero
  refine ⟨fun t ↦ ψ.toOpenPartialHomeomorph.symm (EuclideanSpace.single i t),
    hTarget.mono fun t ht ↦ ?_, ?_, hTarget.mono fun t ht ↦ ⟨ψ.map_target ht, ψ.right_inv ht⟩⟩
  · -- The inverse chart is `C^n` on its open target.
    exact (ψ.contMDiffOn_invFun.contMDiffAt (ψ.open_target.mem_nhds ht)).comp t
      haxis.contMDiff.contMDiffAt
  · simp only [haxis0]
    rw [← hψx]
    exact ψ.left_inv hxψ

end Axis

end PartialDiffeomorph

/-- A `C^n` local diffeomorphism at a point is a `C^m` one, for `m ≤ n`. -/
theorem IsLocalDiffeomorphAt.of_le {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J n f x)
    (hmn : m ≤ n) : IsLocalDiffeomorphAt I J m f x := by
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf
  exact ⟨Φ.ofLE hmn, by simpa using hxΦ, by simpa using hfΦ⟩

/-- A `C^n` local diffeomorphism is a `C^m` one, for `m ≤ n`. -/
theorem IsLocalDiffeomorph.of_le {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hmn : m ≤ n) :
    IsLocalDiffeomorph I J m f :=
  fun x ↦ (hf x).of_le hmn

namespace ContinuousLinearEquiv

/-- A continuous linear equivalence as a `C^n` partial diffeomorphism defined everywhere, for any
regularity `n`, including the analytic regularity `ω` not reached by
`ContinuousLinearEquiv.toDiffeomorph`. -/
def toPartialDiffeomorph (A : E ≃L[𝕜] F) : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n where
  toPartialEquiv := A.toEquiv.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := A.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := A.symm.contDiff.contMDiff.contMDiffOn

/-- The partial equivalence underlying `ContinuousLinearEquiv.toPartialDiffeomorph` is the
underlying equivalence, on the whole space. -/
@[simp]
theorem toPartialDiffeomorph_toPartialEquiv (A : E ≃L[𝕜] F) :
    (A.toPartialDiffeomorph (n := n)).toPartialEquiv = A.toEquiv.toPartialEquiv :=
  (rfl)

/-- The forward map of a continuous linear equivalence viewed as a partial diffeomorphism. -/
theorem coe_toPartialDiffeomorph (A : E ≃L[𝕜] F) :
    ⇑(A.toPartialDiffeomorph (n := n)) = A := by
  simp

section Prod

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear equivalence onto a product `F × G` as a `C^n` partial diffeomorphism
defined everywhere, onto the product manifold `F × G` modelled on `𝓘(𝕜, F).prod 𝓘(𝕜, G)` rather
than on the self-model `𝓘(𝕜, F × G)` used by `ContinuousLinearEquiv.toPartialDiffeomorph`. -/
def toPartialDiffeomorphProd (A : E ≃L[𝕜] F × G) :
    PartialDiffeomorph 𝓘(𝕜, E) (𝓘(𝕜, F).prod 𝓘(𝕜, G)) E (F × G) n where
  toPartialEquiv := A.toEquiv.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (A.contDiff.fst.contMDiff.prodMk A.contDiff.snd.contMDiff).contMDiffOn
  contMDiffOn_invFun :=
    contMDiffOn_prod_modelWithCornersSelf_iff.2 A.symm.contDiff.contMDiff.contMDiffOn

/-- The partial equivalence underlying `ContinuousLinearEquiv.toPartialDiffeomorphProd` is the
underlying equivalence, on the whole space. -/
@[simp]
theorem toPartialDiffeomorphProd_toPartialEquiv (A : E ≃L[𝕜] F × G) :
    (A.toPartialDiffeomorphProd (n := n)).toPartialEquiv = A.toEquiv.toPartialEquiv :=
  (rfl)

/-- The forward map of a continuous linear equivalence onto a product viewed as a partial
diffeomorphism. -/
theorem coe_toPartialDiffeomorphProd (A : E ≃L[𝕜] F × G) :
    ⇑(A.toPartialDiffeomorphProd (n := n)) = A := by
  simp

/-- A continuous linear equivalence onto a product, viewed as a partial diffeomorphism, is defined
everywhere. -/
theorem toPartialDiffeomorphProd_source (A : E ≃L[𝕜] F × G) :
    (A.toPartialDiffeomorphProd (n := n)).source = Set.univ := by
  simp

/-- A continuous linear equivalence onto a product, viewed as a partial diffeomorphism onto the
product manifold, has derivative itself at every point. -/
theorem hasMFDerivAt_toPartialDiffeomorphProd (A : E ≃L[𝕜] F × G) (x : E) :
    HasMFDerivAt 𝓘(𝕜, E) (𝓘(𝕜, F).prod 𝓘(𝕜, G)) (A.toPartialDiffeomorphProd (n := n)) x
      A.toContinuousLinearMap := by
  rw [coe_toPartialDiffeomorphProd]
  -- The two components of `A` are continuous linear maps into the factors.
  exact ((ContinuousLinearMap.fst 𝕜 F G).comp A.toContinuousLinearMap).hasMFDerivAt.prodMk
    ((ContinuousLinearMap.snd 𝕜 F G).comp A.toContinuousLinearMap).hasMFDerivAt

end Prod

end ContinuousLinearEquiv

namespace OpenPartialHomeomorph

variable (Θ : OpenPartialHomeomorph M N)

/-- An open partial homeomorphism between manifolds which is `C^n` on its source, with `C^n`
inverse on its target, is a `C^n` partial diffeomorphism. -/
def toPartialDiffeomorphOfContMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) : PartialDiffeomorph I J M N n where
  toPartialEquiv := Θ.toPartialEquiv
  open_source := Θ.open_source
  open_target := Θ.open_target
  contMDiffOn_toFun := hΘ
  contMDiffOn_invFun := hΘsymm

/-- The partial equivalence underlying `Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm` is that of
`Θ`. -/
@[simp]
theorem toPartialDiffeomorphOfContMDiffOn_toPartialEquiv (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    (Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm).toPartialEquiv = Θ.toPartialEquiv :=
  (rfl)

/-- The forward map of `Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm` is `Θ`. -/
theorem coe_toPartialDiffeomorphOfContMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    ⇑(Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm) = Θ :=
  (rfl)

/-- The inverse of `Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm` is `Θ.symm`. -/
theorem coe_toPartialDiffeomorphOfContMDiffOn_symm (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    ⇑(Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm).symm = Θ.symm :=
  (rfl)

/-- The source of `Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm` is that of `Θ`. -/
theorem toPartialDiffeomorphOfContMDiffOn_source (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    (Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm).source = Θ.source :=
  (rfl)

/-- The target of `Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm` is that of `Θ`. -/
theorem toPartialDiffeomorphOfContMDiffOn_target (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) :
    (Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm).target = Θ.target :=
  (rfl)

/-- An open partial homeomorphism which is `C^n` in both directions is a `C^n` local
diffeomorphism at every point of its source. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) {x : M} (hx : x ∈ Θ.source) :
    IsLocalDiffeomorphAt I J n Θ x :=
  ⟨Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm, hx, fun _ _ ↦ rfl⟩

/-- The inverse of an open partial homeomorphism which is `C^n` in both directions is a `C^n` local
diffeomorphism at every point of its target. -/
theorem isLocalDiffeomorphAt_symm_of_contMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) {y : N} (hy : y ∈ Θ.target) :
    IsLocalDiffeomorphAt J I n Θ.symm y :=
  ⟨(Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm).symm, hy, fun _ _ ↦ rfl⟩

end OpenPartialHomeomorph

/-- An open embedding between manifolds is a `C⁰` local diffeomorphism. -/
theorem Topology.IsOpenEmbedding.isLocalDiffeomorph_zero {f : M → N} (hf : IsOpenEmbedding f) :
    IsLocalDiffeomorph I J 0 f := fun x ↦ by
  have : Nonempty M := ⟨x⟩
  exact ⟨(hf.toOpenPartialHomeomorph f).toPartialDiffeomorphOfContMDiffOn
    (contMDiffOn_zero_iff.2 (hf.toOpenPartialHomeomorph f).continuousOn)
    (contMDiffOn_zero_iff.2 (hf.toOpenPartialHomeomorph f).continuousOn_symm),
    by simp, fun _ _ ↦ by simp⟩

/-- Postcomposing a partial diffeomorphism with a continuous linear equivalence keeps its
source. -/
theorem PartialDiffeomorph.trans_toPartialDiffeomorph_source
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (Φ : PartialDiffeomorph I 𝓘(𝕜, F) M F n)
    (A : F ≃L[𝕜] G) : (Φ.trans (A.toPartialDiffeomorph (n := n))).source = Φ.source := by
  rw [PartialDiffeomorph.trans_source]
  simp
