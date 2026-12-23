/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Doubling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Neg
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# The doubled space

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`, and
`V⁻ = (−J, (x_∞, x_f c))` its negative for a finite adele `c` with `conj c · c = −1`
(`TauCeti.FramedHermitianSpace.neg`). The doubled space `V ⊕ V⁻` has Gram matrix `diag(J, −J)`,
which is split over the empty core by the diagonal `k = (1; 1)` and the antidiagonal
`l = ½ (J⁻¹; −J⁻¹)`. More generally every rational isometry `δ` of `V` gives a complete splitting
of `V ⊕ V⁻` with frames `k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)`, whose Lagrangian is the graph
`{(δ y, y)}`; the graph determines `δ`, and `δ = 1` gives the frames of the diagonal splitting.

## Main definitions

* `TauCeti.FramedHermitianSpace.doublingSplitting`: the diagonal splitting of `V ⊕ V⁻` over the
  standard space on the empty index type.
* `TauCeti.FramedHermitianSpace.graphSplitting`: the complete splitting of `V ⊕ V⁻` with frames
  `k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_lagrangian_graphSplitting_iff`: the Lagrangian of the graph
  splitting of `δ` is the graph `{(δ y, y)}`.
* `TauCeti.FramedHermitianSpace.graphSplitting_k`, `TauCeti.FramedHermitianSpace.graphSplitting_l`:
  the frames `k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)` of the graph splitting of `δ`.
* `TauCeti.FramedHermitianSpace.graphSplitting_one_k`,
  `TauCeti.FramedHermitianSpace.graphSplitting_one_l`: at `δ = 1` these are the frames of the
  diagonal splitting.
* `TauCeti.FramedHermitianSpace.lagrangian_graphSplitting_injective`: the graph determines `δ`.

## Provenance

Ported from `New.Space.diagonalSplitting` in the files
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` and
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The graph splitting is adapted from
`New.SiegelWeil.graphSplitting` and `New.SiegelWeil.graphSplitting_lagrangian_injective` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean` of the same repository and commit, where the graph
is `{(δ y, −y)}`; here it is `{(δ y, y)}`, as in `TauCeti.IsotropicSplitting.graph`.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {c : 𝔸ᶠ[E]}
  (hc : star c * c = -1)

/-- The **diagonal splitting** of the doubled space `V ⊕ V⁻` over the standard space on the empty
index type, with isotropic frames the diagonal `k = (1; 1)` and the antidiagonal
`l = ½ (J⁻¹; −J⁻¹)`. -/
noncomputable def doublingSplitting :
    IsotropicSplitting (V.sum (V.neg hc)).gram (standard E Empty).gram ι :=
  (IsotropicSplitting.doubling V.isHermitian_gram V.isUnit_gram _).copy
    (A' := (V.sum (V.neg hc)).gram) (A₀' := (standard E Empty).gram) (by rw [gram_sum, gram_neg])
    rfl

/-- The frame `k` of the diagonal splitting of `V ⊕ V⁻` is the diagonal `(1; 1)`. -/
@[simp]
theorem doublingSplitting_k : (V.doublingSplitting hc).k = fromRows 1 1 := by
  simp [doublingSplitting]

/-- The core embedding of the diagonal splitting of `V ⊕ V⁻` is zero, the core being empty. -/
@[simp]
theorem doublingSplitting_ι : (V.doublingSplitting hc).ι = 0 :=
  Subsingleton.elim _ _

/-- The frame `l` of the diagonal splitting of `V ⊕ V⁻` is the antidiagonal `½ (J⁻¹; −J⁻¹)`. -/
@[simp]
theorem doublingSplitting_l :
    (V.doublingSplitting hc).l = fromRows ((⅟2 : E) • V.gram⁻¹) (-((⅟2 : E) • V.gram⁻¹)) := by
  simp [doublingSplitting]

/-- The **graph splitting** of the doubled space `V ⊕ V⁻` at a rational isometry `δ` of `V`: the
complete splitting with frames `k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)`, whose Lagrangian is the
graph `{(δ y, y)}`. -/
noncomputable def graphSplitting (δ : unitaryGroupOf V.gram) :
    CompleteSplitting (V.sum (V.neg hc)).gram ι :=
  (IsotropicSplitting.graph V.isHermitian_gram V.isUnit_gram (1 : Matrix Empty Empty E)
    (δ := ((δ : GL ι E) : Matrix ι ι E)) (mem_unitaryGroupOf_iff.1 δ.property)).copy
    (by rw [gram_sum, gram_neg]) rfl

/-- The frame `k` of the graph splitting of `δ` is `(δ; 1)`. -/
@[simp]
theorem graphSplitting_k (δ : unitaryGroupOf V.gram) :
    (V.graphSplitting hc δ).k = fromRows ((δ : GL ι E) : Matrix ι ι E) 1 := by
  rw [graphSplitting, IsotropicSplitting.copy_k, IsotropicSplitting.graph_k]

/-- The frame `l` of the graph splitting of `δ` is `½ (δ J⁻¹; −J⁻¹)`. -/
@[simp]
theorem graphSplitting_l (δ : unitaryGroupOf V.gram) :
    (V.graphSplitting hc δ).l =
      fromRows (((δ : GL ι E) : Matrix ι ι E) * ((⅟2 : E) • V.gram⁻¹))
        (-((⅟2 : E) • V.gram⁻¹)) := by
  rw [graphSplitting, IsotropicSplitting.copy_l, IsotropicSplitting.graph_l]

/-- The core embedding of the graph splitting is zero, the core being empty. -/
@[simp]
theorem graphSplitting_ι (δ : unitaryGroupOf V.gram) : (V.graphSplitting hc δ).ι = 0 :=
  Subsingleton.elim _ _

/-- The frame `k` of the graph splitting of `δ = 1` is that of the diagonal splitting. -/
theorem graphSplitting_one_k : (V.graphSplitting hc 1).k = (V.doublingSplitting hc).k := by
  simp

/-- The frame `l` of the graph splitting of `δ = 1` is that of the diagonal splitting. -/
theorem graphSplitting_one_l : (V.graphSplitting hc 1).l = (V.doublingSplitting hc).l := by
  simp

/-- The Lagrangian of the graph splitting of `δ` is that of the graph splitting of the matrix `δ`
for the form `diag(J, −J)`. -/
theorem lagrangian_graphSplitting (δ : unitaryGroupOf V.gram) :
    (V.graphSplitting hc δ).lagrangian = CompleteSplitting.lagrangian
      (IsotropicSplitting.graph V.isHermitian_gram V.isUnit_gram (1 : Matrix Empty Empty E)
        (mem_unitaryGroupOf_iff.1 δ.property)) := by
  rw [CompleteSplitting.lagrangian_def, CompleteSplitting.lagrangian_def, graphSplitting,
    IsotropicSplitting.copy_k]

/-- A vector `v` of `V ⊕ V⁻` lies in the Lagrangian of the graph splitting of `δ` exactly when its
part in `V` is `δ` applied to its part in `V⁻`: the Lagrangian is the graph `{(δ y, y)}`. -/
@[simp]
theorem mem_lagrangian_graphSplitting_iff (δ : unitaryGroupOf V.gram) {v : ι ⊕ ι → E} :
    v ∈ (V.graphSplitting hc δ).lagrangian ↔
      v ∘ Sum.inl = ((δ : GL ι E) : Matrix ι ι E) *ᵥ (v ∘ Sum.inr) := by
  rw [lagrangian_graphSplitting]
  exact IsotropicSplitting.mem_lagrangian_graph_iff V.isHermitian_gram V.isUnit_gram
    (mem_unitaryGroupOf_iff.1 δ.property)

/-- **The graph determines the isometry**: the Lagrangians of the graph splittings of `δ` and `δ′`
are equal only when `δ = δ′`. -/
theorem lagrangian_graphSplitting_injective :
    Function.Injective fun δ : unitaryGroupOf V.gram ↦ (V.graphSplitting hc δ).lagrangian :=
  fun δ₁ δ₂ h ↦ Subtype.ext (Units.ext
    ((IsotropicSplitting.lagrangian_graph_inj V.isHermitian_gram V.isUnit_gram
      (mem_unitaryGroupOf_iff.1 δ₁.property) (mem_unitaryGroupOf_iff.1 δ₂.property)).1
      (by simpa only [lagrangian_graphSplitting] using h)))

end FramedHermitianSpace

end TauCeti
