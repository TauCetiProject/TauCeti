/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# The archimedean components of `G_∞(s)` in the unitary groups of the Fock model

Let `E` be a CM field with a CM type `Φ`. The component of `g ∈ G_∞(s)` at an infinite place `w`,
read in `ℂ` through the embedding `Φ_w` (`TauCeti.CMType.unitaryAt`), lies in `U(diag s)(ℂ)`. This
file transports it to the unitary group `TauCeti.Fock.unitaryGroup s` of the Fock model, the
group on which the Fock multiplier and the Weil actions of the Fock model are defined.

For a number field `E` and signs `s` on `ι`, the components at all infinite places together give
the block diagonal element `(Φ_w g_w)_w` of the unitary group of the Fock model on `ℂ^{Φ × ι}`,
for the signs `(w, i) ↦ s_i` (`TauCeti.fockBlockUnitary`).

## Main definitions

* `TauCeti.fockUnitaryAt Φ w s`: the component at `w` of `g ∈ G_∞(s)` read through `Φ_w`, in the
  unitary group `TauCeti.Fock.unitaryGroup s` of the Fock model, with topological group
  isomorphism `TauCeti.fockUnitaryEquiv Φ s : G_∞(s) ≃ₜ* ∏_w U(s)`.
* `TauCeti.fockBlockUnitary Φ s`: the block diagonal element `(Φ_w g_w)_w` of the unitary group of
  the Fock model on `ℂ^{Φ × ι}` attached to `g ∈ G_∞(s)`.

## Main results

* `TauCeti.coe_fockUnitaryAt`: the transport does not change the matrix.
* `TauCeti.continuous_fockUnitaryAt`: the component is continuous.
* `TauCeti.fockUnitaryAt_ofPlaces`: the Fock unitary component of `Φ.ofPlaces s p` at `w`.
* `TauCeti.fockUnitaryEquiv_apply`, `TauCeti.fockUnitaryEquiv_symm_apply`,
  `TauCeti.fockUnitaryAt_fockUnitaryEquiv_symm`: evaluating `fockUnitaryEquiv Φ s` and its
  inverse on components.
* `TauCeti.multiplier_fockBlockUnitary`: the Fock multiplier of `(Φ_w g_w)_w` is
  `∏_w Δ_∞(Φ_w g_w)`.

## Attribution

`TauCeti.fockBlockUnitary` and `TauCeti.multiplier_fockBlockUnitary` are ported from
`New.Fock.blockU` and `New.Fock.realMultiplier_blockU` in `src/Lib/Weil/Fock/Basic.lean` of the
community Riemann Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the
blocks are arbitrary unitary matrices; here they are the components `Φ_w g_w` of `g ∈ G_∞(s)`.
-/

public noncomputable section

open NumberField Matrix

namespace TauCeti

section Component

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

/-- The component of `g ∈ G_∞(s)` at `w` read through `Φ_w`, as an element of the unitary group
`TauCeti.Fock.unitaryGroup s` of the Fock model: `TauCeti.CMType.unitaryAt` followed by the
identification `TauCeti.Fock.signMatrixEquiv` of `U(diag s)(ℂ)` with `U(s)`. -/
def fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup s :=
  (Fock.signMatrixEquiv s).toMonoidHom.comp (Φ.unitaryAt w s)

/-- The transport to `U(s)` does not change the matrix. -/
@[simp]
theorem coe_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    (fockUnitaryAt Φ w s g : GL ι ℂ) = Φ.unitaryAt w s g := by
  simp [fockUnitaryAt]

/-- The component of `G_∞(s)` at `w`, read in `U(s)` through `Φ_w`, is continuous. -/
@[fun_prop]
theorem continuous_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    Continuous (fockUnitaryAt Φ w s) :=
  (Fock.signMatrixEquiv s).continuous.comp (Φ.continuous_unitaryAt w s)

/-- The Fock unitary component of `Φ.ofPlaces s p` at `w` is `Fock.signMatrixEquiv s (p w)`. -/
@[simp]
theorem fockUnitaryAt_ofPlaces (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ)
    (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) :
    fockUnitaryAt Φ w s (Φ.ofPlaces s p) = Fock.signMatrixEquiv s (p w) := by
  simp [fockUnitaryAt]

/-- The **product identification of `G_∞(s)` through a CM type `Φ`**: the topological group
isomorphism `G_∞(s) ≃ₜ* ∏_w U(s)` whose `w`-th component is `TauCeti.fockUnitaryAt Φ w s`. -/
def fockUnitaryEquiv (Φ : CMType E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s ≃ₜ* (InfinitePlace E → Fock.unitaryGroup s) :=
  (Φ.placeEquiv s).trans
    { MulEquiv.piCongrRight fun _ ↦ (Fock.signMatrixEquiv s).toMulEquiv with
      continuous_toFun := continuous_pi fun w ↦
        (Fock.signMatrixEquiv s).continuous.comp (continuous_apply w)
      continuous_invFun := continuous_pi fun w ↦
        (Fock.signMatrixEquiv s).symm.continuous.comp (continuous_apply w) }

/-- Evaluating `fockUnitaryEquiv Φ s` at an infinite place `w` gives `fockUnitaryAt Φ w s`. -/
@[simp]
theorem fockUnitaryEquiv_apply (Φ : CMType E) (s : ι → ℤˣ)
    (g : infiniteAdelicUnitaryGroup E s) (w : InfinitePlace E) :
    fockUnitaryEquiv Φ s g w = fockUnitaryAt Φ w s g := by
  simp [fockUnitaryEquiv, fockUnitaryAt]

/-- The inverse of `fockUnitaryEquiv Φ s` reconstructs the archimedean element from its Fock
unitary components via `Φ.ofPlaces` and `(Fock.signMatrixEquiv s).symm`. -/
@[simp]
theorem fockUnitaryEquiv_symm_apply (Φ : CMType E) (s : ι → ℤˣ)
    (h : InfinitePlace E → Fock.unitaryGroup s) :
    (fockUnitaryEquiv Φ s).symm h = Φ.ofPlaces s fun w ↦ (Fock.signMatrixEquiv s).symm (h w) := by
  apply (fockUnitaryEquiv Φ s).injective
  funext w
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp

/-- Reading `(fockUnitaryEquiv Φ s).symm h` at an infinite place `w` recovers `h w`. -/
theorem fockUnitaryAt_fockUnitaryEquiv_symm (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ)
    (h : InfinitePlace E → Fock.unitaryGroup s) :
    fockUnitaryAt Φ w s ((fockUnitaryEquiv Φ s).symm h) = h w := by
  simp

end Component

section Block

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **block diagonal Fock element** of `g ∈ G_∞(s)`: the element `(Φ_w g_w)_w` of the unitary
group of the Fock model on `ℂ^{Φ × ι}` for the signs `(w, i) ↦ s_i`, whose block at the infinite
place `w` is the component `g_w` read through `Φ_w` (`TauCeti.fockUnitaryAt`). -/
def fockBlockUnitary (Φ : CMType E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) s) :=
  (Fock.blockDiagonalHom (InfinitePlace E)).comp (MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s)

/-- The block of the block diagonal Fock element of `g` at `w` is `Φ_w g_w`. -/
theorem fockBlockUnitary_apply (Φ : CMType E) {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    fockBlockUnitary Φ s g =
      Fock.blockDiagonalHom (InfinitePlace E) fun w ↦ fockUnitaryAt Φ w s g :=
  (rfl)

/-- The Fock multiplier of the block diagonal Fock element of `g` is the product of the Fock
multipliers of its blocks: `Δ_∞((Φ_w g_w)_w) = ∏_w Δ_∞(Φ_w g_w)`. -/
theorem multiplier_fockBlockUnitary (Φ : CMType E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    Fock.multiplier (Fock.blockSign (InfinitePlace E) s) (fockBlockUnitary Φ s g) =
      ∏ w : InfinitePlace E, Fock.multiplier s (fockUnitaryAt Φ w s g) := by
  rw [fockBlockUnitary_apply, Fock.multiplier_blockDiagonalHom]

end Block

end TauCeti
