/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Galois

/-!
# Galois scaling of named data

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, let `σ` be a ring endomorphism of `ℂ`, and let `L` be a `σ`-semilinear map of the space
of data `𝒮(V)` that scales the finite translations by a finite adele `b`
(`TauCeti.WeilData.ScalesTranslations`). Let `S` be a set of finite places disjoint from its
conjugate, and let `Ψ·vac` be the vector named by a Schwartz–Bruhat function `Ψ` above `S`
(`TauCeti.WeilData.schrodingerOp`).

The map `L` acts on all these vectors in the same way: there are `c ∈ ℂ` and a unitary finite adele
`u`, independent of `Ψ`, with `L(vac) = c · ω_V(u) vac` and `L(Ψ·vac) = c · ω_V(u)((σ ∘ Ψ)·vac)`,
where `u` acts as a scalar matrix. So, up to the central element `u` and the constant `c`, `L`
conjugates the values of the function naming a vector.

## Main results

* `TauCeti.WeilData.ScalesTranslations.exists_map_schrodingerOp_dataVacuum`: the formulas above.

## Attribution

Ported from `New.Space.ScalesTranslations.exists_map_schrodingerOp`, with its step
`New.Space.ScalesTranslations.map_schrodingerOp_of_map_vacElem`, in
`src/Lib/Weil/DualPair/GaloisLaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0;
it descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.ScalesTranslations

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

/-- **A map scaling the finite translations acts on named data by conjugating the function.** Let
`L` be `σ`-semilinear and scale the finite translations, and let `S` be a set of finite places
disjoint from its conjugate. There are a unitary finite adele `u`, acting through its scalar matrix
`g ∈ G_f`, and `c ∈ ℂ` with `L(vac) = c · ω_V(g) vac` and
`L(Ψ·vac) = c · ω_V(g)((σ ∘ Ψ)·vac)` for every `Ψ` Schwartz–Bruhat above `S`. -/
theorem exists_map_schrodingerOp_dataVacuum (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) :
    ∃ (u : unitary 𝔸ᶠ[E]) (g : finiteAdelicUnitaryGroup E n) (c : ℂ),
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = scalar n (u : 𝔸ᶠ[E]) ∧
      L (W.dataVacuum s) =
        c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) ∧
      ∀ {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ),
        L (W.schrodingerOp s hS ⟨Ψ, W.mem_range_schrodingerCombination hS hΨ⟩ (W.dataVacuum s)) =
          c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
            (W.schrodingerOp s hS
              ⟨σ ∘ Ψ, W.mem_range_schrodingerCombination hS (hΨ.comp_left (map_zero σ))⟩
              (W.dataVacuum s)) := by
  classical
  -- `b = u a` with `a` a unit of `Ô` that is `1` on `S`
  obtain ⟨u, a, g, hb, ha, hg, c, hc⟩ := hL.exists_map_dataVacuum h₄ h₇
    (Set.disjoint_left.2 (indicatorOne_mul_star_eq_zero_iff.1 hS))
  refine ⟨u, g, c, hg, hc, fun {Ψ} hΨ ↦ ?_⟩
  have hσ (z : 𝔸ᶠ[E]) : σ (W.selfDualAddChar z) =
      W.selfDualAddChar ((a : 𝔸ᶠ[E]) * star (a : 𝔸ᶠ[E]) * z) := by
    rw [hL.map_selfDualAddChar, hb, star_mul', mul_mul_mul_comm,
      Unitary.mul_star_self_of_mem u.property, one_mul]
  -- `g` moves the translation by `a y` to the translation by `b y`
  have hvec (y : n → 𝔸ᶠ[E]) : adelicUnitaryGroup.ofFinite E s g •
      W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) ((a : 𝔸ᶠ[E]) • y)) =
        W.finVec (b • projectPlaces (S ∪ conjPlace ⁻¹' S) y) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero,
      adelicUnitaryGroup.finitePart_ofFinite]
    congr 2
    funext i
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, hg, scalar_apply,
      mulVec_diagonal, projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul, hb]
    ring
  -- compare both sides on the combinations of translates that `Ψ` and `σ ∘ Ψ` name
  have hcomb (d : (n → 𝔸ᶠ[E]) →₀ ℂ) : L (W.heisenbergCombination s S d (W.dataVacuum s)) =
      c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.heisenbergCombination s S
          ((d.mapRange σ (map_zero σ)).mapDomain ((a : 𝔸ᶠ[E]) • ·)) (W.dataVacuum s)) := by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' =>
      rw [Finsupp.mapRange_add (map_add σ), Finsupp.mapDomain_add, map_add, map_add,
        _root_.add_apply, _root_.add_apply, map_add, map_add, hd, hd', smul_add]
    | single y t =>
      rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, heisenbergCombination_single_apply,
        heisenbergCombination_single_apply, projOn_dataVacuum, map_smulₛₗ,
        hL.map_dataHeisenbergRep_finVec (W.dataVacuum_mem_finitePart s), hc, map_smul, map_smul,
        dataWeilRep_dataHeisenbergRep, hvec, smul_comm c]
  obtain ⟨d, rfl⟩ := W.mem_range_schrodingerCombination hS hΨ
  have hrange : (⟨σ ∘ W.schrodingerCombination S d,
      W.mem_range_schrodingerCombination hS (hΨ.comp_left (map_zero σ))⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨W.schrodingerCombination S ((d.mapRange σ (map_zero σ)).mapDomain ((a : 𝔸ᶠ[E]) • ·)),
          LinearMap.mem_range_self _ _⟩ :=
    Subtype.ext (W.comp_schrodingerCombination hσ ha d)
  rw [hrange, schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination, hcomb]

end TauCeti.WeilData.ScalesTranslations
