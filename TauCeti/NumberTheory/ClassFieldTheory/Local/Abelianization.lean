/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Coordinates
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.RingTheory.RootsOfUnity.PPower
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.UnitFiltration.Structure
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# The structure of the abelianized absolute Galois group of a `p`-adic field

Let `K` be a finite extension of `ℚ_[p]` of degree `d`, with residue field of cardinality `q`.
Local class field theory, through the Artin coordinates `𝒪[K]ˣ × ℤ̂ ≃ G_K^ab` attached to a
uniformizer, the Teichmüller splitting `𝒪[K]ˣ ≃ μ_{q-1}(K) × U(K,1)` and the structure
`U(K,1) ≃ ℤ_[p]^d × μ_{p^∞}(K)` of the principal units, describes the abelianized absolute Galois
group as

`G_K^ab ≃ₜ* ℤ_[p]^d × ℤ̂ × μ(K)`,

where `μ(K)` is the finite group of roots of unity of `K`. In particular the torsion of `G_K^ab`
is `μ(K)`, of order `(q - 1) · #μ_{p^∞}(K)`.

## Main results

* `TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization`:
  `G_K^ab ≃ₜ* ℤ_[p]^d × ℤ̂ × μ(K)`.
* `TauCeti.ClassFieldTheory.natCard_torsion_absoluteGaloisGroupAbelianization`: the torsion of
  `G_K^ab` has `(q - 1) · #μ_{p^∞}(K)` elements.

## References

* S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Proposition 1.2.
* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  Proposition 3.1.
-/

public section

noncomputable section

open CommGroup (torsion)
open ValuativeRel

namespace TauCeti.ClassFieldTheory

section Regroup

variable (A F B Z : Type*) [Mul A] [Add F] [Mul B] [Mul Z]
  [TopologicalSpace A] [TopologicalSpace F] [TopologicalSpace B] [TopologicalSpace Z]

/-- The regrouping `(A × (F × B)) × Z ≃ (F × Z) × (A × B)` of the factors of `G_K^ab`, with the
factors `F × B` and `F × Z` written additively. -/
private def regroupContinuousMulEquiv :
    (A × Multiplicative (F × Additive B)) × Z ≃ₜ*
      Multiplicative (F × Additive Z) × (A × B) where
  toFun x := (.ofAdd (x.1.2.toAdd.1, .ofMul x.2), (x.1.1, x.1.2.toAdd.2.toMul))
  invFun y := ((y.2.1, .ofAdd (y.1.toAdd.1, .ofMul y.2.2)), y.1.toAdd.2.toMul)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    have h := continuous_toAdd.comp (continuous_snd.comp continuous_fst)
    (continuous_ofAdd.comp ((continuous_fst.comp h).prodMk
      (continuous_ofMul.comp continuous_snd))).prodMk
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_toMul.comp (continuous_snd.comp h)))
  continuous_invFun :=
    have h := continuous_toAdd.comp continuous_fst
    ((continuous_fst.comp continuous_snd).prodMk (continuous_ofAdd.comp
      ((continuous_fst.comp h).prodMk (continuous_ofMul.comp
        (continuous_snd.comp continuous_snd))))).prodMk
          (continuous_toMul.comp (continuous_snd.comp h))

end Regroup

section Structure

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- **The structure of `G_K^ab`** [Mochizuki 1997, Prop. 1.2]. For a finite extension `K` of
`ℚ_[p]`, the abelianized absolute Galois group is `ℤ_[p]^[K : ℚ_[p]] × ℤ̂ × μ(K)` as a topological
group, where `μ(K)` is the group of roots of unity of `K`. -/
theorem nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization :
    Nonempty (Field.absoluteGaloisGroupAbelianization K ≃ₜ*
      Multiplicative (((Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) × Additive zHat.{0}) ×
        Additive (torsion Kˣ))) := by
  have := FinitePadicExtension.charZero K p
  have := charP_residueField K p
  have hp : ringChar 𝓀[K] = p := ringChar.eq 𝓀[K] p
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := K)
  obtain ⟨u⟩ := nonempty_continuousMulEquiv_unitFiltration_one (K := K) p
  -- `G_K^ab ≃ 𝒪[K]ˣ × ℤ̂ ≃ (μ_{q-1}(K) × U(K,1)) × ℤ̂`.
  let a := (artinCoordinateEquiv hϖ).symm.trans
    ((unitFiltrationZeroContinuousMulEquivIntegerUnits.symm.trans
      (unitFiltrationZeroEquivProd K)).prodCongr (.refl zHat.{0}))
  -- `μ_{q-1}(K) × μ_{p^∞}(K) ≃ μ(K)`, an isomorphism of finite discrete groups.
  let t₀ : rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K ≃* torsion Kˣ :=
    (MulEquiv.prodCongr (.refl _) (.subgroupCongr (by rw [hp]))).trans
      (torsionUnitsEquivProd K).symm
  have : Finite (rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K) :=
    .of_equiv _ t₀.symm.toEquiv
  let t : rootsOfUnity (Nat.card 𝓀[K] - 1) K × pPowerRootsOfUnity p K ≃ₜ* torsion Kˣ :=
    { t₀ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  -- Insert `U(K,1) ≃ ℤ_[p]^d × μ_{p^∞}(K)` and regroup the factors.
  exact ⟨((a.trans (((ContinuousMulEquiv.refl _).prodCongr u).prodCongr (.refl _))).trans
    (regroupContinuousMulEquiv _ _ _ _)).trans (((ContinuousMulEquiv.refl _).prodCongr
      (t.trans (ContinuousMulEquiv.multiplicativeAdditive _).symm)).trans
        (ContinuousMulEquiv.prodMultiplicative _ _).symm)⟩

end Structure

section Torsion

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The torsion of `G_K^ab` is the group `μ(K)` of roots of unity, so it has
`(q - 1) · #μ_{p^∞}(K)` elements, where `q` is the cardinality of the residue field. -/
theorem natCard_torsion_absoluteGaloisGroupAbelianization :
    Nat.card (torsion (Field.absoluteGaloisGroupAbelianization K)) =
      (Nat.card 𝓀[K] - 1) * Nat.card (pPowerRootsOfUnity p K) := by
  have := charP_residueField K p
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_absoluteGaloisGroupAbelianization (K := K) p
  rw [natCard_torsion_of_mulEquiv isAddTorsion_of_finite e.toMulEquiv,
    Nat.card_congr Additive.toMul, natCard_torsion_units, ringChar.eq 𝓀[K] p]

end Torsion

end TauCeti.ClassFieldTheory
