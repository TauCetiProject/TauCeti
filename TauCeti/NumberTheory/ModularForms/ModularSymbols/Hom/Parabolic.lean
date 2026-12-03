/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Parabolic cohomology and modular symbols modulo Eisenstein symbols

Let `Γ ≤ SL(2, ℤ)` act on an `R`-module `V` through a representation `ρ`. The **parabolic
cohomology** `H¹_par(Γ, V)` is the submodule of `H¹(Γ, V)` of the classes whose restriction to the
stabiliser `Γ_c` of every cusp `c ∈ ℙ¹(ℚ)` vanishes; on cocycles, a cocycle represents a parabolic
class iff it is a coboundary on each cusp stabiliser, with a coboundary depending on the cusp. This
is the cohomological target of the Eichler–Shimura isomorphism: a cusp form of weight `k + 2` and
level `Γ` gives a parabolic class with coefficients in the binary forms of degree `k`.

Since `Γ_{γ c} = γ Γ_c γ⁻¹` (`TauCeti.ModularSymbol.cuspStabilizer_smul_eq_map_conj`) and a class
restricts to zero on a subgroup iff it restricts to zero on its conjugates
(`groupCohomology.resNatTrans_app_map_conj_eq_zero_iff`), it suffices to test one cusp in each
`Γ`-orbit, so `H¹_par(Γ, V)` is the kernel of `H¹(Γ, V) → ∏_c H¹(Γ_c, V)` for any choice of orbit
representatives `c`.

The boundary exact sequence of modular symbols
(`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Cohomology`) identifies the image of the
connecting map `δ : Symb_Γ(V) → H¹(Γ, V)` with `H¹_par(Γ, V)` and its kernel with the Eisenstein
symbols `Eis_Γ(V)`. Hence `δ` induces an isomorphism
`Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)`, for every subgroup `Γ` and every representation `V`, with no
invertibility hypothesis. For the full modular group with trivial coefficients both sides vanish.

## Main definitions

* `TauCeti.ModularSymbol.parabolicH1 ρ`: the parabolic cohomology `H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.toParabolicH1 ρ`: the map `δ : Symb_Γ(V) → H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.symbQuotEisEquiv ρ`: the isomorphism
  `Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)` induced by `δ`.

## Main results

* `TauCeti.ModularSymbol.H1π_mem_parabolicH1_iff`: the class of a cocycle is parabolic iff the
  cocycle is a coboundary on every cusp stabiliser.
* `TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`: one cusp in each
  `Γ`-orbit suffices.
* `TauCeti.ModularSymbol.range_toH1`: the image of `δ` is `H¹_par(Γ, V)`.
* `TauCeti.ModularSymbol.ker_toParabolicH1` and `TauCeti.ModularSymbol.toParabolicH1_surjective`:
  `δ : Symb_Γ(V) → H¹_par(Γ, V)` is surjective with kernel `Eis_Γ(V)`.
* `TauCeti.ModularSymbol.parabolicH1_eq_bot_of_isTrivial`: `H¹_par(SL(2, ℤ), V) = 0` for a
  trivial action.

## Implementation notes

Following Wiese, Proposition 4.14, the parabolic condition asks that each restriction is a
coboundary. Wiese's Definition 6.12 instead asks for a cocycle whose restrictions to the cusp
stabilisers are zero as cocycles; the two predicates on cocycles are different, and only the
former is invariant under adding a coboundary.

## References

* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Proposition 4.14, Theorem 5.9 (the homological counterpart) and Definition 6.12.
* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
-/

public section

open Matrix.SpecialLinearGroup OnePoint Representation groupCohomology
open scoped MatrixGroups

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {Γ : Subgroup SL(2, ℤ)}

/-! ### Parabolic cohomology -/

section ParabolicH1

variable (ρ : Representation R Γ V)

/-- **Parabolic cohomology** `H¹_par(Γ, V)`: the classes in `H¹(Γ, V)` whose restriction to the
stabiliser `Γ_c` of every cusp `c ∈ ℙ¹(ℚ)` vanishes. One cusp in each `Γ`-orbit suffices
(`TauCeti.ModularSymbol.mem_parabolicH1_iff_of_forall_exists_smul_mem`). -/
noncomputable def parabolicH1 : Submodule R (H1 (Rep.of ρ)) :=
  ⨅ c : OnePoint ℚ,
    LinearMap.ker ((resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ)).hom

variable {ρ}

/-- A class is parabolic iff its restriction to the stabiliser of every cusp vanishes. -/
@[simp]
theorem mem_parabolicH1_iff {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  simp only [parabolicH1, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The class of a cocycle `f` is parabolic iff, for every cusp `c`, `f` is a coboundary
`γ ↦ ρ(γ) v - v` on the stabiliser `Γ_c`, for some `v` depending on `c`. -/
theorem H1π_mem_parabolicH1_iff (f : cocycles₁ (Rep.of ρ)) :
    H1π (Rep.of ρ) f ∈ parabolicH1 ρ ↔
      ∀ c : OnePoint ℚ, ∃ v : V, ∀ γ ∈ cuspStabilizer Γ c, ρ γ v - v = f γ := by
  rw [mem_parabolicH1_iff]
  exact forall_congr' fun c ↦ resNatTrans_app_H1π_eq_zero_iff (Rep.of ρ) f

/-- **One cusp in each orbit suffices.** If every `Γ`-orbit of cusps meets `s`, a class is
parabolic iff its restriction to the stabiliser of every cusp in `s` vanishes. -/
theorem mem_parabolicH1_iff_of_forall_exists_smul_mem {s : Set (OnePoint ℚ)}
    (hs : ∀ c : OnePoint ℚ, ∃ γ : Γ, mapGL ℚ (γ : SL(2, ℤ)) • c ∈ s) {y : H1 (Rep.of ρ)} :
    y ∈ parabolicH1 ρ ↔
      ∀ c ∈ s, (resNatTrans R (cuspStabilizer Γ c).subtype 1).app (Rep.of ρ) y = 0 := by
  refine ⟨fun h c _ ↦ mem_parabolicH1_iff.1 h c, fun h ↦ mem_parabolicH1_iff.2 fun c ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hs c
  rw [← resNatTrans_app_map_conj_eq_zero_iff _ γ, ← cuspStabilizer_smul_eq_map_conj]
  exact h _ hγ

end ParabolicH1

/-! ### Modular symbols modulo Eisenstein symbols -/

section SymbQuotEis

variable (ρ : Representation R Γ V)

/-- **The image of `δ : Symb_Γ(V) → H¹(Γ, V)` is the parabolic cohomology** `H¹_par(Γ, V)`. -/
theorem range_toH1 : LinearMap.range (toH1 ρ) = parabolicH1 ρ := by
  ext y
  rw [mem_range_toH1_iff, mem_parabolicH1_iff]

variable {ρ} in
/-- The class `δ(φ)` of a modular symbol is parabolic. -/
theorem toH1_mem_parabolicH1 (φ : symb ρ) : toH1 ρ φ ∈ parabolicH1 ρ :=
  range_toH1 ρ ▸ LinearMap.mem_range_self _ φ

/-- **The map `δ : Symb_Γ(V) → H¹_par(Γ, V)`**: the class of a modular symbol, as an element of
the parabolic cohomology. -/
noncomputable def toParabolicH1 : symb ρ →ₗ[R] parabolicH1 ρ :=
  (toH1 ρ).codRestrict (parabolicH1 ρ) toH1_mem_parabolicH1

@[simp]
theorem coe_toParabolicH1_apply (φ : symb ρ) : (toParabolicH1 ρ φ : H1 (Rep.of ρ)) = toH1 ρ φ :=
  LinearMap.codRestrict_apply _ _ _

/-- Every parabolic class is the class `δ(φ)` of a modular symbol `φ`. -/
theorem toParabolicH1_surjective : Function.Surjective (toParabolicH1 ρ) := by
  rw [← LinearMap.range_eq_top, toParabolicH1, LinearMap.range_codRestrict, range_toH1,
    Submodule.comap_subtype_self]

/-- The kernel of `δ : Symb_Γ(V) → H¹_par(Γ, V)` is the module `Eis_Γ(V)` of Eisenstein
symbols. -/
theorem ker_toParabolicH1 :
    LinearMap.ker (toParabolicH1 ρ) = (eis ρ).comap (symb ρ).subtype := by
  rw [toParabolicH1, LinearMap.ker_codRestrict, ker_toH1]

/-- **Modular symbols modulo Eisenstein symbols are parabolic cohomology**: `δ` induces an
isomorphism `Symb_Γ(V) / Eis_Γ(V) ≃ H¹_par(Γ, V)`, for every subgroup `Γ ≤ SL(2, ℤ)` and every
representation `V`, with no invertibility hypothesis. -/
noncomputable def symbQuotEisEquiv :
    (symb ρ ⧸ (eis ρ).comap (symb ρ).subtype) ≃ₗ[R] parabolicH1 ρ :=
  (Submodule.quotEquivOfEq _ _ (ker_toParabolicH1 ρ).symm).trans
    ((toParabolicH1 ρ).quotKerEquivOfSurjective (toParabolicH1_surjective ρ))

@[simp]
theorem symbQuotEisEquiv_mk (φ : symb ρ) :
    symbQuotEisEquiv ρ (Submodule.Quotient.mk φ) = toParabolicH1 ρ φ := by
  rw [symbQuotEisEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end SymbQuotEis

/-- **Parabolic cohomology of the full modular group with trivial coefficients vanishes**:
`H¹_par(SL(2, ℤ), V) = 0` for the trivial action. -/
theorem parabolicH1_eq_bot_of_isTrivial (ρ : Representation R (⊤ : Subgroup SL(2, ℤ)) V)
    [ρ.IsTrivial] : parabolicH1 ρ = ⊥ := by
  rw [← range_toH1, LinearMap.range_eq_bot]
  refine LinearMap.ext fun φ ↦ ?_
  have hφ : φ = 0 := Subtype.ext <| by simpa [symb_trivial_eq_bot] using φ.property
  rw [hφ, map_zero, LinearMap.zero_apply]

end TauCeti.ModularSymbol
