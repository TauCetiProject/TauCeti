/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteCocycle

/-!
# The cocycle of the adelic multiplier

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `s` be signs on a
finite set `ι`. The adelic unitary group `G(s) = G_∞(s) × G_f` acts on `𝔸^ι = E_∞^ι × 𝔸_f^ι` with
the adelic multiplier `Δ` (`TauCeti.WeilData.adelicMultiplier`).

In the real and finite coordinates `(y, z) ↦ (κ y, α z)` of `𝔸^ι`
(`TauCeti.WeilData.coordEquiv`), the adelic Heisenberg datum and vacuum are the orthogonal sum
of the Fock datum on `ℂ^{Φ × ι}`, for the signs `(w, i) ↦ s_i`, and of the finite datum
(`TauCeti.WeilData.adelicOrthogonalSum`). The infinite component `g_∞` of `g ∈ G(s)` acts on the
real coordinates by the block diagonal element `(Φ_w g_w)_w` of the unitary group of the Fock
model on `ℂ^{Φ × ι}` (`TauCeti.fockBlockUnitary`), and `g_f` acts on the finite coordinates by
itself. The multiplier splits accordingly: `Δ(g)` is the Fock multiplier of `(Φ_w g_w)_w`, which
is `∏_w Δ_∞(Φ_w g_w)`, times the finite multiplier `Δ_f(g_f)`.

Hence the cocycle of `Δ` on the adelic vacuum is the product of the Fock cocycle of the block
diagonal elements and of the finite cocycle `c_f`. The Fock cocycle is trivial
(`TauCeti.Fock.cocycle_multiplier`), so the cocycle of `Δ` is `c_f(g_f, h_f)`.

## Main results

* `TauCeti.coe_fockBlockUnitary`: the matrix of `(Φ_w g_w)_w` is the real matrix `Φ(g)`.
* `TauCeti.WeilData.realCoord_fockBlockUnitary_smul`,
  `TauCeti.WeilData.smul_coordEquiv`: `G_∞(s)` acts on the real coordinates through
  `fockBlockUnitary`, and `G(s)` acts on the coordinates componentwise.
* `TauCeti.WeilData.weilMultiplier_eq_mul`: `Δ(g)` is the Fock multiplier of
  `fockBlockUnitary g_∞` times `Δ_f(g_f)`.
* `TauCeti.WeilData.adelicMultiplier_cocycle_eq_mul`,
  `TauCeti.WeilData.adelicMultiplier_cocycle_eq`: the cocycle of `Δ` on the adelic vacuum is the
  product of the Fock cocycle and the finite cocycle, hence equals the finite cocycle.

## Attribution

Ported from the field `cocycle` of `New.adelicAction` and from `New.weilMultiplier` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean), with the block diagonal
element of `New.Fock.blockU` in `src/Lib/Weil/Fock/Basic.lean`. There the infinite component is
already a family of complex matrices, and the cocycle identity is a field of a structure; here the
infinite component is read through the embeddings of the CM type, and the cocycle is computed
through the product lemma `TauCeti.HeisenbergDatum.OrthogonalSum.cocycle_eq_mul`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the block diagonal Fock element of `g ∈ G_∞(s)` is the real matrix of `g`:
`(Φ_w g_w)_w = Φ(g)`. -/
theorem coe_fockBlockUnitary (Φ : CMType E) {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    (((fockBlockUnitary Φ s g : Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) s)) :
        GL (InfinitePlace E × ι) ℂ) : Matrix (InfinitePlace E × ι) (InfinitePlace E × ι) ℂ) =
      Φ.realMatrix ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) := by
  ext ⟨w, i⟩ ⟨v, j⟩
  simp [fockBlockUnitary_apply, Fock.val_blockDiagonalHom, CMType.realMatrix_apply,
    blockDiagonal_apply]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- **`G_∞(s)` acts on the real coordinates block by block**: for `g ∈ G_∞(s)`,
`κ ((Φ_w g_w)_w y) = g (κ y)`. -/
theorem realCoord_fockBlockUnitary_smul (g : infiniteAdelicUnitaryGroup E s)
    (y : InfinitePlace E × ι → ℂ) :
    W.realCoord (fockBlockUnitary Φ s g • y) = g • W.realCoord y := by
  rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, coe_fockBlockUnitary,
    realCoord_realMatrix_mulVec, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec]

/-- **`G(s)` acts on the coordinates componentwise**: `g (κ y, α z) = (κ ((Φ_w g_w)_w y),
α (g_f z))`. -/
theorem smul_coordEquiv (g : adelicUnitaryGroup E s)
    (x : (InfinitePlace E × ι → ℂ) × (ι → 𝔸ᶠ[E])) :
    g • W.coordEquiv x = W.coordEquiv
      (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g) • x.1,
        adelicUnitaryGroup.finitePart E s g • x.2) := by
  rw [adelicUnitaryGroup.smul_def, coordEquiv_apply, coordEquiv_apply,
    realCoord_fockBlockUnitary_smul, finCoord_apply, finCoord_apply]
  congr 1
  simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]

/-- **The adelic multiplier splits**: `Δ(g)` is the Fock multiplier of the block diagonal Fock
element `(Φ_w g_w)_w` times the finite multiplier `Δ_f(g_f)`. -/
theorem weilMultiplier_eq_mul (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g =
      Fock.multiplier (Fock.blockSign (InfinitePlace E) s)
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) *
        W.unitaryFinMultiplier ι (adelicUnitaryGroup.finitePart E s g) := by
  rw [multiplier_fockBlockUnitary, unitaryFinMultiplier_apply, weilMultiplier_def]
  simp only [Fock.multiplier_apply, coe_fockUnitaryAt]

/-- **The cocycle of the adelic multiplier is a product**: the cocycle of `Δ` on the adelic
vacuum is the Fock cocycle of the block diagonal Fock elements of `g_∞`, `h_∞` times the finite
cocycle `c_f(g_f, h_f)`. -/
theorem adelicMultiplier_cocycle_eq_mul (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h =
      (Fock.multiplier (Fock.blockSign (InfinitePlace E) s)).cocycle
          (Fock.gaussian (InfinitePlace E × ι))
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g))
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s h)) *
        (W.unitaryFinMultiplier ι).cocycle (W.finiteVacuum ι)
          (adelicUnitaryGroup.finitePart E s g) (adelicUnitaryGroup.finitePart E s h) :=
  (W.adelicOrthogonalSum s).cocycle_eq_mul (W.adelicMultiplier s) (Fock.multiplier _)
    (W.unitaryFinMultiplier ι)
    ((fockBlockUnitary Φ s).comp (adelicUnitaryGroup.infinitePart E s))
    (adelicUnitaryGroup.finitePart E s)
    (fun g ↦ by
      rw [adelicMultiplier_apply, MonoidHom.comp_apply]; exact W.weilMultiplier_eq_mul g)
    (fun g x ↦ by
      rw [adelicOrthogonalSum_equiv, MonoidHom.comp_apply]; exact W.smul_coordEquiv g x) g h

omit [DecidableEq (InfinitePlace E)] in
/-- **The cocycle of the adelic multiplier is the finite cocycle**: the Fock cocycle is trivial,
so the cocycle of `Δ` on the adelic vacuum is `c_f(g_f, h_f)`. -/
theorem adelicMultiplier_cocycle_eq (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h =
      (W.unitaryFinMultiplier ι).cocycle (W.finiteVacuum ι)
        (adelicUnitaryGroup.finitePart E s g) (adelicUnitaryGroup.finitePart E s h) := by
  classical
  rw [adelicMultiplier_cocycle_eq_mul, Fock.cocycle_multiplier, one_mul]

end WeilData

end TauCeti
