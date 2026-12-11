/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier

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

The adelic multiplier is the scalar normalisation of the Weil representation of `G(s)` on the
space of data: there `g` acts by `ω(g) = Δ(g)⁻¹ ∏_w ω_∞(g_w) ⊗ ω_f(g_f)`, the factors at the
infinite places being the Fock operators and the finite factor the operator moving the lattice
vacuum, so that `Δ` fixes the scalar ambiguity of the product of the local operators. As the
Fock multipliers and `Δ_f` do not vanish, neither does `Δ`
(`TauCeti.WeilData.weilMultiplier_ne_zero`).

## Main definitions

* `TauCeti.WeilData.weilMultiplier`: the adelic multiplier `Δ`.

## Main results

* `TauCeti.WeilData.weilMultiplier_one`, `TauCeti.WeilData.weilMultiplier_inv`,
  `TauCeti.WeilData.weilMultiplier_ne_zero`, `TauCeti.WeilData.continuous_weilMultiplier`:
  `Δ(1) = 1`, `Δ(g⁻¹) = conj Δ(g)`, `Δ(g) ≠ 0`, and `Δ` is continuous.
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

/-- The component of `g ∈ G_∞(s)` at `w` read through `Φ_w`, as an element of the unitary group
`TauCeti.Fock.unitaryGroup s` of the Fock model: `TauCeti.CMType.unitaryAt` followed by the
identification of `U(diag s)(ℂ)` with `U(s)` (`TauCeti.Fock.signMatrix_eq_diagonal`). -/
private def fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    infiniteAdelicUnitaryGroup E s →* Fock.unitaryGroup s :=
  (MulEquiv.subgroupCongr
    (congrArg unitaryGroupOf (Fock.signMatrix_eq_diagonal s)).symm).toMonoidHom.comp
      (Φ.unitaryAt w s)

/-- The transport to `U(s)` does not change the matrix. -/
private theorem coe_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) {s : ι → ℤˣ}
    (g : infiniteAdelicUnitaryGroup E s) :
    (fockUnitaryAt Φ w s g : GL ι ℂ) = Φ.unitaryAt w s g := by
  rw [fockUnitaryAt, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.subgroupCongr_apply]

/-- The component of `G_∞(s)` at `w`, read in `U(s)` through `Φ_w`, is continuous. -/
private theorem continuous_fockUnitaryAt (Φ : CMType E) (w : InfinitePlace E) (s : ι → ℤˣ) :
    Continuous (fockUnitaryAt Φ w s) :=
  continuous_induced_rng.2 <| (continuous_subtypeVal.comp (Φ.continuous_unitaryAt w s)).congr
    fun g ↦ (coe_fockUnitaryAt Φ w g).symm

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- The **adelic multiplier** `Δ(g) = ∏_w Δ_∞(g_w) · Δ_f(g_f)` of `g ∈ G(s)`: the product over
the infinite places `w` of the Fock multipliers `Δ_∞(g_w) = conj (det (g_w)₋₋)` of the components
of `g` read through `Φ_w` (`TauCeti.CMType.unitaryAt`, whose target `U(diag s)(ℂ)` is the
unitary group `U(s)` of the Fock model), times the finite multiplier `Δ_f(g_f)`. -/
def weilMultiplier (g : adelicUnitaryGroup E s) : ℂ :=
  (∏ w : InfinitePlace E, Fock.multiplier s
    (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g))) *
      W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E])

/-- The adelic multiplier through the Fock multipliers of the components in `U(s)`. -/
private theorem weilMultiplier_eq (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g = (∏ w : InfinitePlace E, Fock.multiplier s
      (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g))) *
        W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) :=
  (rfl)

/-- The Fock multiplier of the component at `w` read through `Φ_w` is
`conj (det (Φ_w g)₋₋)`. -/
private theorem multiplier_fockUnitaryAt (w : InfinitePlace E)
    (g : infiniteAdelicUnitaryGroup E s) :
    Fock.multiplier s (fockUnitaryAt Φ w s g) =
      conj (Fock.negBlock s ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)).det := by
  rw [Fock.multiplier_apply, coe_fockUnitaryAt]

/-- The defining formula `Δ(g) = ∏_w Δ_∞(g_w) · Δ_f(g_f)`, where `Δ_∞(g_w) = conj (det (g_w)₋₋)`
is the Fock multiplier (`TauCeti.Fock.multiplier_apply`) of the component `g_w` of `g` read
through `Φ_w`. -/
theorem weilMultiplier_def (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g = (∏ w : InfinitePlace E, conj (Fock.negBlock s
      ((Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g) : GL ι ℂ) : Matrix ι ι ℂ)).det) *
        W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) := by
  simp only [weilMultiplier_eq, multiplier_fockUnitaryAt]

/-- `Δ(1) = 1`. -/
@[simp]
theorem weilMultiplier_one : W.weilMultiplier (1 : adelicUnitaryGroup E s) = 1 := by
  simp [weilMultiplier_eq]

/-- `Δ(g⁻¹) = conj Δ(g)`. -/
@[simp]
theorem weilMultiplier_inv (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g⁻¹ = conj (W.weilMultiplier g) := by
  simp only [weilMultiplier_eq, map_inv, map_mul, map_prod, HeisenbergDatum.Multiplier.map_inv,
    Subgroup.coe_inv]
  rw [W.finMultiplier_inv_of_mem (adelicUnitaryGroup.finitePart E s g).property]

/-- The adelic multiplier does not vanish. -/
theorem weilMultiplier_ne_zero (g : adelicUnitaryGroup E s) : W.weilMultiplier g ≠ 0 := by
  rw [weilMultiplier_eq]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ ↦ Fock.multiplier_ne_zero _)
    (W.finMultiplier_ne_zero _)

/-- The adelic multiplier is continuous: the Fock multipliers are continuous and the finite
multiplier is locally constant. -/
theorem continuous_weilMultiplier : Continuous (W.weilMultiplier (s := s)) := by
  have hf : Continuous fun g : adelicUnitaryGroup E s ↦
      W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) :=
    W.isLocallyConstant_finMultiplier.continuous.comp
      (continuous_subtypeVal.comp (adelicUnitaryGroup.continuous_finitePart s))
  have hw (w : InfinitePlace E) : Continuous fun g : adelicUnitaryGroup E s ↦
      Fock.multiplier s (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g)) :=
    (Fock.multiplier s).continuous.comp ((continuous_fockUnitaryAt Φ w s).comp
      (adelicUnitaryGroup.continuous_infinitePart s))
  exact ((continuous_finsetProd _ fun w _ ↦ hw w).mul hf).congr fun g ↦
    (W.weilMultiplier_eq g).symm

/-- On `G_f`, the adelic multiplier is the finite multiplier: `Δ(1, g) = Δ_f(g)`. -/
@[simp]
theorem weilMultiplier_ofFinite (g : finiteAdelicUnitaryGroup E ι) :
    W.weilMultiplier (adelicUnitaryGroup.ofFinite E s g) = W.finMultiplier (g : GL ι 𝔸ᶠ[E]) := by
  simp [weilMultiplier_eq, adelicUnitaryGroup.infinitePart_ofFinite]

/-- On `G_∞(s)`, the adelic multiplier is the product of the Fock multipliers:
`Δ(g, 1) = ∏_w Δ_∞(g_w)`, where `Δ_∞(g_w) = conj (det (g_w)₋₋)`. -/
@[simp]
theorem weilMultiplier_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    W.weilMultiplier (adelicUnitaryGroup.ofInfinite E s g) =
      ∏ w : InfinitePlace E,
        conj (Fock.negBlock s ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)).det := by
  simp [weilMultiplier_def, adelicUnitaryGroup.infinitePart_ofInfinite,
    adelicUnitaryGroup.finitePart_ofInfinite]

end WeilData

end TauCeti
