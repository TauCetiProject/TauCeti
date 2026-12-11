/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteMultiplier
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# The adelic multiplier of Weil data

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `s` be signs on a
finite set `n`. The adelic unitary group `G(s) = G_∞(s) × G_f` (`TauCeti.adelicUnitaryGroup`)
acts on `𝔸^n`. At an infinite place `w`, the embedding `Φ_w : E_w → ℂ` of `Φ` above `w` turns the
component `g_w` of `g ∈ G_∞(s)` into an element of the unitary group `U(s)` of the hermitian form
`diag(s)` on `ℂ^n` (`TauCeti.CMType.unitaryAt`), on which the Fock model has the multiplier
`Δ_∞(u) = conj (det u₋₋)` (`TauCeti.Fock.multiplier`), `u₋₋` the block of `u` on the coordinates of
sign `−1`.

The **adelic multiplier** of `g ∈ G(s)` is `Δ(g) = ∏_w Δ_∞(g_w) · Δ_f(g_f)`
(`TauCeti.WeilData.weilMultiplier`), where `Δ_f` is the finite multiplier
(`TauCeti.WeilData.finMultiplier`). It is `1` at `1`, satisfies `Δ(g⁻¹) = conj Δ(g)`, and
restricts to `Δ_f` on `G_f` and to `∏_w Δ_∞` on `G_∞(s)`.

## Main definitions

* `TauCeti.CMType.infiniteAdeleToComplex`: the ring homomorphism `E_∞ → ℂ`, `a ↦ Φ_w(a_w)`.
* `TauCeti.CMType.unitaryAt`: the component `G_∞(s) → U(s)` at an infinite place, read through
  `Φ_w`.
* `TauCeti.WeilData.weilMultiplier`: the adelic multiplier `Δ`.

## Main results

* `TauCeti.WeilData.weilMultiplier_one`, `TauCeti.WeilData.weilMultiplier_inv`: `Δ(1) = 1` and
  `Δ(g⁻¹) = conj Δ(g)`.
* `TauCeti.WeilData.weilMultiplier_ofFinite`, `TauCeti.WeilData.weilMultiplier_ofInfinite`: the
  restrictions of `Δ` to `G_f` and to `G_∞(s)`.

## Attribution

Ported from `New.weilMultiplier` in `src/Lib/Weil/Construction/AdelicRepresentation.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the infinite component of an element of
the adelic unitary group is already a family of complex matrices; here it is read through the
embeddings of the CM type.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace CMType

variable (Φ : CMType E)

/-- The ring homomorphism `E_∞ → ℂ`, `a ↦ Φ_w(a_w)`: the component of an infinite adele at the
infinite place `w`, read in `ℂ` through the embedding `Φ_w` of `Φ` above `w`. -/
def infiniteAdeleToComplex (w : InfinitePlace E) : InfiniteAdeleRing E →+* ℂ :=
  (Φ.completionEmbedding w).comp (Pi.evalRingHom _ w)

omit [NumberField E] [IsCMField E] in
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    Φ.infiniteAdeleToComplex w a = Φ.completionEmbedding w (a w) :=
  (rfl)

/-- `a ↦ Φ_w(a_w)` turns the conjugation of `E_∞` into complex conjugation. -/
theorem infiniteAdeleToComplex_star (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    Φ.infiniteAdeleToComplex w (star a) = star (Φ.infiniteAdeleToComplex w a) :=
  Φ.completionEmbedding_star_apply a w

/-- The component at the infinite place `w` of `g ∈ G_∞(s)`, read through `Φ_w` as an element
of the unitary group `U(s)` of the form `diag(s)` on `ℂ^n`. -/
def unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup s :=
  ((GeneralLinearGroup.map (Φ.infiniteAdeleToComplex w)).comp
    (infiniteAdelicUnitaryGroup E s).subtype).codRestrict _ fun g ↦ by
      have h := map_mem_unitaryGroupOf (Φ.infiniteAdeleToComplex_star w) g.property
      rw [diagonal_map (map_zero _)] at h
      change GeneralLinearGroup.map _ (g : GL ι (InfiniteAdeleRing E)) ∈ _ -- unfold `comp`
      convert h using 2
      rw [Fock.signMatrix_eq_diagonal]
      simp

/-- The matrix of `Φ.unitaryAt w s g` is that of `g` with the entries read through `Φ_w`. -/
@[simp]
theorem coe_unitaryAt (w : InfinitePlace E) (s : ι → ℤˣ) (g : infiniteAdelicUnitaryGroup E s) :
    ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ) =
      ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex w) :=
  (rfl)

end CMType

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- The **adelic multiplier** `Δ(g) = ∏_w Δ_∞(g_w) · Δ_f(g_f)` of `g ∈ G(s)`: the product over
the infinite places `w` of the Fock multipliers `Δ_∞(g_w) = conj (det (g_w)₋₋)` of the components
of `g` read through `Φ_w`, times the finite multiplier `Δ_f(g_f)`. -/
def weilMultiplier (g : adelicUnitaryGroup E s) : ℂ :=
  (∏ w : InfinitePlace E,
    Fock.multiplier s (Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g))) *
      W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E])

/-- The defining formula `Δ(g) = ∏_w Δ_∞(g_w) · Δ_f(g_f)`. -/
theorem weilMultiplier_def (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g = (∏ w : InfinitePlace E,
      Fock.multiplier s (Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g))) *
        W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) :=
  (rfl)

/-- `Δ(1) = 1`. -/
@[simp]
theorem weilMultiplier_one : W.weilMultiplier (1 : adelicUnitaryGroup E s) = 1 := by
  simp [weilMultiplier_def]

/-- `Δ(g⁻¹) = conj Δ(g)`. -/
theorem weilMultiplier_inv (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g⁻¹ = conj (W.weilMultiplier g) := by
  simp only [weilMultiplier_def, map_inv, map_mul, map_prod, HeisenbergDatum.Multiplier.map_inv,
    Subgroup.coe_inv]
  rw [W.finMultiplier_inv_of_mem (adelicUnitaryGroup.finitePart E s g).property]

/-- On `G_f`, the adelic multiplier is the finite multiplier: `Δ(1, g) = Δ_f(g)`. -/
@[simp]
theorem weilMultiplier_ofFinite (g : finiteAdelicUnitaryGroup E ι) :
    W.weilMultiplier (adelicUnitaryGroup.ofFinite E s g) = W.finMultiplier (g : GL ι 𝔸ᶠ[E]) := by
  simp [weilMultiplier_def, adelicUnitaryGroup.infinitePart_ofFinite]

/-- On `G_∞(s)`, the adelic multiplier is the product of the Fock multipliers:
`Δ(g, 1) = ∏_w Δ_∞(g_w)`. -/
@[simp]
theorem weilMultiplier_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    W.weilMultiplier (adelicUnitaryGroup.ofInfinite E s g) =
      ∏ w : InfinitePlace E, Fock.multiplier s (Φ.unitaryAt w s g) := by
  simp [weilMultiplier_def, adelicUnitaryGroup.infinitePart_ofInfinite,
    adelicUnitaryGroup.finitePart_ofInfinite]

end WeilData

end TauCeti
