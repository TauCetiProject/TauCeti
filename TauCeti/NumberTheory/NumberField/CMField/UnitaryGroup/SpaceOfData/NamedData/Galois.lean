/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Galois

/-!
# The Galois law on named data

Let `L` be a `σ`-semilinear map of the space of data `𝒮(V)` that scales the finite translations by a
finite adele `b` (`TauCeti.WeilData.ScalesTranslations`), and let `S` be a set of finite places
disjoint from its conjugate. Write `b = u a` with `u` unitary and `a` an integral unit that is `1`
on `S`. Then `L` sends the vacuum to a multiple `c · ω_V(u) vac`, where `u` acts as a scalar matrix,
and it sends the vector `Ψ·vac` named by a Schwartz–Bruhat function `Ψ` above `S` to
`c · ω_V(u) ((σ ∘ Ψ)·vac)`, with the same `c` and `u` for all `Ψ`.

Since `a` is `1` on `S`, `σ` takes the Schrödinger translate `ρ(y) 1_{B_S}` of the box indicator to
`ρ(a y) 1_{B_S}` (`TauCeti.WeilData.comp_schrodingerCombination`), and these translates span the
Schwartz–Bruhat functions above `S`.

## Main results

* `TauCeti.WeilData.ScalesTranslations.exists_map_schrodingerOp_dataVacuum`: the formulas for
  `L(vac)` and `L(Ψ·vac)`.

## Attribution

Adapted from `New.Space.ScalesTranslations.exists_map_schrodingerOp` and
`New.Space.ScalesTranslations.map_schrodingerOp_of_map_vacElem` in
`src/Lib/Weil/DualPair/GaloisLaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.ScalesTranslations

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

/-- **The Galois law on named data.** Let `L` be a `σ`-semilinear map of the space of data that
scales the finite translations by `b`, and `S` a set of finite places disjoint from its conjugate.
Then `b = u a` with `u` unitary and `a` an integral unit that is `1` on `S`, and there is `c ∈ ℂ`
such that, with `u` acting as a scalar matrix, `L(vac) = c · ω_V(u) vac` and
`L(Ψ·vac) = c · ω_V(u) ((σ ∘ Ψ)·vac)` for every `Ψ` Schwartz–Bruhat above `S`. -/
theorem exists_map_schrodingerOp_dataVacuum (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    ∃ (u : unitary 𝔸ᶠ[E]) (a : (integralAdeles (𝓞 E) E)ˣ) (g : finiteAdelicUnitaryGroup E n)
      (c : ℂ), b = u * (a : 𝔸ᶠ[E]) ∧ indicatorOne S * (a : 𝔸ᶠ[E]) = indicatorOne S ∧
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = scalar n (u : 𝔸ᶠ[E]) ∧
      L (W.dataVacuum s) =
        c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) ∧
      ∀ (Ψ : (n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove S Ψ),
        L (W.schrodingerOp s hS ⟨Ψ, W.mem_range_schrodingerCombination hS hΨ⟩ (W.dataVacuum s)) =
          c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
            (W.schrodingerOp s hS ⟨σ ∘ Ψ, W.mem_range_schrodingerCombination hS
              (hΨ.comp_left (map_zero σ))⟩ (W.dataVacuum s)) := by
  classical
  obtain ⟨u, a, g, hb, ha, hg, c, hc⟩ := hL.exists_map_dataVacuum h₄ h₇ (S := S)
    (Set.disjoint_left.2 (indicatorOne_mul_star_eq_zero_iff.1 hS))
  refine ⟨u, a, g, c, hb, ha, hg, hc, fun Ψ hΨ ↦ ?_⟩
  -- `b * star b = a * star a`, so `σ` scales the character by `a * star a`.
  have hσ (z : 𝔸ᶠ[E]) : σ (W.selfDualAddChar z) =
      W.selfDualAddChar ((a : 𝔸ᶠ[E]) * star (a : 𝔸ᶠ[E]) * z) := by
    rw [hL.map_selfDualAddChar, hb, star_mul', mul_mul_mul_comm,
      Unitary.mul_star_self_of_mem u.property, one_mul]
  -- `g` moves the translation by `e_T (a y)` to that by `b (e_T y)`.
  have hmove (T : Set (HeightOneSpectrum (𝓞 E))) (y : n → 𝔸ᶠ[E]) :
      adelicUnitaryGroup.ofFinite E s g • W.finVec (projectPlaces T ((a : 𝔸ᶠ[E]) • y)) =
        W.finVec (b • projectPlaces T y) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero,
      adelicUnitaryGroup.finitePart_ofFinite, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, hg,
      scalar_apply, diagonal_const_mulVec, hb, mul_smul, projectPlaces_eq_smul,
      projectPlaces_eq_smul, smul_comm (indicatorOne T)]
  obtain ⟨d, rfl⟩ := W.mem_range_schrodingerCombination hS hΨ
  simp only [W.comp_schrodingerCombination hσ ha d, schrodingerOp_schrodingerCombination]
  -- Compare the two combinations of translates of the vacuum term by term.
  clear hΨ
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' =>
    simp only [Finsupp.mapRange_add (map_add σ), Finsupp.mapDomain_add, map_add, _root_.add_apply,
      hd, hd', smul_add]
  | single y r =>
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, heisenbergCombination_single_apply,
      heisenbergCombination_single_apply, projOn_dataVacuum, map_smulₛₗ,
      hL.map_dataHeisenbergRep_finVec (W.dataVacuum_mem_finitePart s), hc, map_smul, map_smul,
      dataWeilRep_dataHeisenbergRep, hmove, smul_comm c]

end TauCeti.WeilData.ScalesTranslations
