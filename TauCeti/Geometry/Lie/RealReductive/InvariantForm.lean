/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-!
# Reductive Cartan data

A **reductive Cartan datum** (`TauCeti.Lie.ReductiveCartanDatum I G`) of a real Lie group `G` is a
Cartan involution datum (`TauCeti.Lie.CartanInvolution`), with involution `θ`, together with a
symmetric bilinear form `B` on the Lie algebra `𝔤` of `G`, invariant under `Ad g` for every `g : G`
and under `dθ`, which is negative definite on `𝔨 = ker (dθ - 1)` and positive definite on
`𝔭 = ker (dθ + 1)`. These are the axioms (i)–(iv) of a reductive Lie group in Knapp's book; his
axiom (v), that every `Ad g` is inner on `𝔤 ⊗ ℂ`, is not required.

Nondegeneracy of `B` (`TauCeti.Lie.ReductiveCartanDatum.nondegenerate_form`) and orthogonality of
`𝔨` and `𝔭` (`TauCeti.Lie.ReductiveCartanDatum.form_eq_zero`) follow from these conditions.

## Main definitions

* `TauCeti.Lie.ReductiveCartanDatum`: a Cartan involution datum with a compatible form `B`.
* `TauCeti.Lie.ReductiveCartanDatum.innerForm`: the form `B_θ (X, Y) = -B (X, dθ Y)`.

## Main results

* `TauCeti.Lie.ReductiveCartanDatum.isSymm_innerForm` and
  `TauCeti.Lie.ReductiveCartanDatum.posDef_innerForm`: `B_θ` is an inner product.
* `TauCeti.Lie.ReductiveCartanDatum.lieInvariant_form`: `B` is invariant under `ad`.
* `TauCeti.Lie.ReductiveCartanDatum.ad_mem_selfAdjointSubmodule_innerForm` and
  `TauCeti.Lie.ReductiveCartanDatum.ad_mem_skewAdjointSubmodule_innerForm`: `ad X` is symmetric for
  `B_θ` when `X ∈ 𝔭`, and skew when `X ∈ 𝔨`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VII, Section 2.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **A reductive Cartan datum** of a real Lie group `G`: a Cartan involution datum with a symmetric
bilinear form on the Lie algebra, invariant under `Ad` and `dθ`, negative definite on
`𝔨 = ker (dθ - 1)` and positive definite on `𝔭 = ker (dθ + 1)`. -/
structure ReductiveCartanDatum (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] extends CartanInvolution I G where
  /-- The compatible bilinear form `B` on the Lie algebra. -/
  form : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)
  /-- `B` is symmetric. -/
  isSymm_form : form.IsSymm
  /-- `B` is invariant under the adjoint action of `G`. -/
  form_Ad (g : G) (X Y : LeftInvariantDerivation I G) :
    form (Ad (I := I) g X) (Ad (I := I) g Y) = form X Y
  /-- `B` is invariant under `dθ`. -/
  form_differential (X Y : LeftInvariantDerivation I G) :
    form (toCartanInvolution.differential X) (toCartanInvolution.differential Y) = form X Y
  /-- `B` is negative definite on `𝔨`. -/
  form_self_neg {X : LeftInvariantDerivation I G}
    (hX : X ∈ toCartanInvolution.differential.toLieHom.fixedSubalgebra) (h0 : X ≠ 0) :
    form X X < 0
  /-- `B` is positive definite on `𝔭`. -/
  form_self_pos {X : LeftInvariantDerivation I G}
    (hX : X ∈ toCartanInvolution.differential.cartanP) (h0 : X ≠ 0) : 0 < form X X

namespace ReductiveCartanDatum

variable {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (D : ReductiveCartanDatum I G)

/-- A reductive Cartan datum is determined by its Cartan involution datum and its form. -/
@[ext]
theorem ext {D D' : ReductiveCartanDatum I G}
    (h : D.toCartanInvolution = D'.toCartanInvolution) (hB : D.form = D'.form) : D = D' := by
  cases D
  cases D'
  cases h
  cases hB
  rfl

/-- `𝔨` and `𝔭` are orthogonal for `B`. -/
theorem form_eq_zero {X Y : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) (hY : Y ∈ D.differential.cartanP) :
    D.form X Y = 0 := by
  have h := D.form_differential X Y
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom] at hX
  rw [hX, LieEquiv.mem_cartanP.1 hY, map_neg] at h
  linarith

/-- `B` is an invariant form of the adjoint representation of `G`. -/
theorem isInvariantForm_form [T2Space G] :
    Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation D.form :=
  Representation.isInvariantForm_iff.2 fun g X Y ↦ by
    simpa only [ContRepresentation.toRepresentation_apply,
      continuousAdjointRepresentation_apply] using D.form_Ad g X Y

/-- `B` is invariant under `ad`: `B (⁅X, Y⁆, Z) = -B (Y, ⁅X, Z⁆)`. -/
theorem lieInvariant_form : D.form.lieInvariant (LeftInvariantDerivation I G) :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  lieInvariant_of_isInvariantForm D.isInvariantForm_form

/-! ### The inner product `B_θ` -/

/-- The form `B_θ (X, Y) = -B (X, dθ Y)` of a reductive Cartan datum. It is an inner product, by
`TauCeti.Lie.ReductiveCartanDatum.isSymm_innerForm` and
`TauCeti.Lie.ReductiveCartanDatum.posDef_innerForm`. -/
def innerForm : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
  -D.form.compRight D.differential.toLieHom.toLinearMap

@[simp]
theorem innerForm_apply (X Y : LeftInvariantDerivation I G) :
    D.innerForm X Y = -D.form X (D.differential Y) :=
  (rfl)

/-- `dθ` is an involution. -/
theorem involutive_differential : Function.Involutive D.differential :=
  D.isReductiveCartanInvolution_differential.involutive

/-- `B_θ` is symmetric. -/
theorem isSymm_innerForm : D.innerForm.IsSymm where
  eq X Y := by
    rw [innerForm_apply, innerForm_apply, ← D.form_differential X, D.involutive_differential,
      ← D.isSymm_form.eq (D.differential X)]

/-- **`B_θ` is positive definite.** -/
theorem posDef_innerForm : D.innerForm.toQuadraticMap.PosDef := by
  intro X hX
  obtain ⟨K, P, hK, hP, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (D.differential.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit
      D.involutive_differential).codisjoint X
  have hθK : D.differential K = K := LieHom.mem_fixedSubalgebra.1 hK
  rw [LinearMap.BilinMap.toQuadraticMap_apply, innerForm_apply, map_add D.differential,
    hθK, LieEquiv.mem_cartanP.1 hP]
  -- `B (K + P, K - P) = B (K, K) - B (P, P)`, since `𝔨` and `𝔭` are orthogonal
  have hKP : D.form K P = 0 := D.form_eq_zero hK hP
  have hPK : D.form P K = 0 := by simpa [hKP] using (D.isSymm_form.eq K P).symm
  simp only [map_add, map_neg, LinearMap.add_apply, hKP, hPK]
  rcases eq_or_ne K 0 with rfl | hK0
  · have := D.form_self_pos hP (by simpa using hX)
    simpa using this
  · have h1 := D.form_self_neg hK hK0
    have h2 : 0 ≤ D.form P P := by
      rcases eq_or_ne P 0 with rfl | hP0
      · simp
      · exact (D.form_self_pos hP hP0).le
    linarith

/-- **`B` is nondegenerate.** -/
theorem nondegenerate_form : D.form.Nondegenerate := by
  refine D.isSymm_form.isRefl.nondegenerate_iff_separatingLeft.2 fun X hX ↦ ?_
  by_contra h0
  have := D.posDef_innerForm X h0
  rw [LinearMap.BilinMap.toQuadraticMap_apply, innerForm_apply, hX, neg_zero] at this
  exact this.false

/-- The adjoint of `ad X` for `B_θ` is `ad (-dθ X)`: `B_θ (⁅X, Y⁆, Z) = B_θ (Y, ⁅-dθ X, Z⁆)`. -/
theorem innerForm_lie_apply (X Y Z : LeftInvariantDerivation I G) :
    D.innerForm ⁅X, Y⁆ Z = D.innerForm Y ⁅-D.differential X, Z⁆ := by
  rw [innerForm_apply, innerForm_apply, D.lieInvariant_form, LieEquiv.map_lie, map_neg,
    D.involutive_differential, neg_lie, map_neg]

/-- For `X ∈ 𝔭`, `ad X` is symmetric for `B_θ`. -/
theorem ad_mem_selfAdjointSubmodule_innerForm {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.cartanP) :
    LieAlgebra.ad ℝ _ X ∈ D.innerForm.selfAdjointSubmodule := by
  rw [LinearMap.mem_selfAdjointSubmodule]
  intro Y Z
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, innerForm_lie_apply, LieEquiv.mem_cartanP.1 hX,
    neg_neg]

/-- For `X ∈ 𝔨`, `ad X` is skew for `B_θ`. -/
theorem ad_mem_skewAdjointSubmodule_innerForm {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) :
    LieAlgebra.ad ℝ _ X ∈ D.innerForm.skewAdjointSubmodule := by
  have hX' : D.differential X = X := LieHom.mem_fixedSubalgebra.1 hX
  rw [LinearMap.mem_skewAdjointSubmodule]
  intro Y Z
  rw [LieAlgebra.ad_apply, Pi.neg_apply, LieAlgebra.ad_apply, innerForm_lie_apply, hX', neg_lie]

end ReductiveCartanDatum

end TauCeti.Lie
