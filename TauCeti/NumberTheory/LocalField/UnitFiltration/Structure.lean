/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.IwasawaLog.Rational
public import TauCeti.RingTheory.RootsOfUnity.PPower
public import TauCeti.Topology.Algebra.Group.Generation.Basic
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteGeneration
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion.Basic

/-!
# The structure of the principal units of a finite extension of `ℚ_[p]`

Let `K` be a finite extension of `ℚ_[p]` of degree `d`. This file proves that the group of
principal units `U(K,1) = 1 + 𝓂[K]` is the product of the finite group `μ_{p^∞}(K)` of `p`-power
roots of unity of `K` and of `d` copies of `ℤ_[p]`:

`U(K,1) ≃ₜ* μ_{p^∞}(K) × ℤ_[p]^d`,

as topological groups.

Together with the Teichmüller splitting `𝒪[K]ˣ ≃ μ_{q-1}(K) × U(K,1)` this describes the integral
units of `K`, and through local class field theory the abelianized absolute Galois group of `K`.

The proof combines three facts. In characteristic zero the `p`-th powers of `U(K,1)` contain a
deep step `U(K,j)` of the unit filtration (`TauCeti.map_powMonoidHom_unitFiltration`), so they form
an open subgroup and the pro-`p` group `U(K,1)` is topologically finitely generated
(`TauCeti.isTopologicallyFinitelyGenerated_unitFiltration_one`). The structure theorem for such
groups then gives `U(K,1) ≃ ℤ_[p]^r × T` as `ℤ_[p]`-modules, with `T` the torsion submodule. The
torsion of `U(K,1)` is `μ_{p^∞}(K)`, and the rank `r` is `d` because the Iwasawa logarithm
identifies `ℚ_[p] ⊗ U(K,1)` with `K` (`TauCeti.isBaseChange_principalUnitIwasawaLog`).

## Main results

* `TauCeti.isTopologicallyFinitelyGenerated_unitFiltration_one`: in characteristic zero the
  principal units are topologically finitely generated.
* `TauCeti.finrank_additive_unitFiltration_one`: the `ℤ_[p]`-rank of `U(K,1)` is `[K : ℚ_[p]]`.
* `TauCeti.nonempty_continuousMulEquiv_unitFiltration_one`: `U(K,1) ≃ₜ* ℤ_[p]^d × μ_{p^∞}(K)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition 5.7.
-/

public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The principal units are topologically finitely generated** in characteristic zero. In
characteristic `p` this fails: for `K = 𝔽_q((t))` the quotient of `U(K,1)` by its `p`-th powers is
infinite. -/
theorem isTopologicallyFinitelyGenerated_unitFiltration_one [CharZero K] :
    IsTopologicallyFinitelyGenerated (unitFiltration K 1) := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := CharP.char_is_prime 𝓀[K] _
  have : Fact p.Prime := ⟨hp⟩
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hA := unitFiltration_one_isProP (K := K) p rfl
  set i := natCastValuation K p hpK + 1
  -- `p`-th powers of `U(K,i)` fill `U(K,i + v_K(p))`, and `U(K,i) ≤ U(K,1)`.
  have hi : ∀ ℓ : ℕ, ℓ.Prime → ∀ hℓK : (ℓ : K) ≠ 0, ℓ ∣ p →
      natCastValuation K ℓ hℓK < (ℓ - 1) * i := fun ℓ hℓ hℓK hℓp ↦
    natCastValuation_lt_sub_one_mul_of_lt_of_dvd hpK (Nat.lt_succ_self _) hℓ hℓK hℓp
  rw [hA.isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini,
    proPFrattini_eq_range_powMonoidHom hp]
  refine Subgroup.isOpen_mono (H₁ := (unitFiltration K (i + natCastValuation K p hpK)).subgroupOf
    (unitFiltration K 1)) (fun x hx ↦ ?_) ((isOpen_unitFiltration _).preimage continuous_subtypeVal)
  rw [Subgroup.mem_subgroupOf, ← map_powMonoidHom_unitFiltration hpK hi] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  exact ⟨⟨y, unitFiltration_antitone (by omega) hy⟩, Subtype.ext hyx⟩

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- **The rank of the principal units.** For the `p`-adic power module structure, the principal
units of a finite extension `K` of `ℚ_[p]` have `ℤ_[p]`-rank `[K : ℚ_[p]]`. -/
theorem finrank_additive_unitFiltration_one :
    letI := charP_residueField K p
    Module.finrank ℤ_[p] (Additive (unitFiltration K 1)) = Module.finrank ℚ_[p] K := by
  have := charP_residueField K p
  let _ := Module.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] K := IsScalarTower.of_compHom ℤ_[p] ℚ_[p] K
  exact (isBaseChange_principalUnitIwasawaLog (K := K) p).finrank_eq.symm

/-- The torsion submodule of the principal units, for the `p`-adic power module structure, is
topologically isomorphic to the group of `p`-power roots of unity, written additively. -/
private def torsionContinuousAddEquivPPowerRootsOfUnity :
    letI := charP_residueField K p
    Submodule.torsion ℤ_[p] (Additive (unitFiltration K 1)) ≃ₜ+
      Additive (pPowerRootsOfUnity p K) :=
  letI := charP_residueField K p
  have hA := isProP_unitFiltration_succ (K := K) p 0
  { toFun x := .ofMul ⟨(x.val.toMul : Kˣ),
      (mem_torsion_unitFiltration_one_iff p _).1
        ((hA.mem_torsion_module_iff x.val).1 x.property)⟩
    invFun ζ := ⟨.ofMul ⟨ζ.toMul, pPowerRootsOfUnity_le_unitFiltration_one ζ.toMul.property⟩,
      (hA.mem_torsion_module_iff _).2
        ((mem_torsion_unitFiltration_one_iff p _).2 ζ.toMul.property)⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    continuous_toFun := continuous_ofMul.comp ((continuous_subtypeVal.comp
      (continuous_toMul.comp continuous_subtypeVal)).subtype_mk _)
    continuous_invFun := (continuous_ofMul.comp
      ((continuous_subtypeVal.comp continuous_toMul).subtype_mk _)).subtype_mk _ }

/-- **The structure of the principal units** (Neukirch II.5.7). The principal units of a finite
extension `K` of `ℚ_[p]` are isomorphic, as a topological group, to
`ℤ_[p]^[K : ℚ_[p]] × μ_{p^∞}(K)`. -/
theorem nonempty_continuousMulEquiv_unitFiltration_one :
    Nonempty (unitFiltration K 1 ≃ₜ*
      Multiplicative ((Fin (Module.finrank ℚ_[p] K) → ℤ_[p]) ×
        Additive (pPowerRootsOfUnity p K))) := by
  have := charP_residueField K p
  have := FinitePadicExtension.charZero K p
  have hA := unitFiltration_one_isProP (K := K) p (ringChar.eq 𝓀[K] p)
  have := hA.continuousSMul_module
  obtain ⟨r, ⟨e⟩⟩ := hA.exists_continuousLinearEquiv_pi_padicInt_prod_torsion
    isTopologicallyFinitelyGenerated_unitFiltration_one
  -- The torsion factor does not contribute to the rank, so `r` is the rank of `U(K,1)`.
  have hr : r = Module.finrank ℚ_[p] K := by
    rw [← finrank_additive_unitFiltration_one p, e.toLinearEquiv.finrank_eq,
      Module.finrank_prod_of_isTorsion
        (N := Submodule.torsion ℤ_[p] (Additive (unitFiltration K 1))) Submodule.torsion_isTorsion,
      Module.finrank_fin_fun]
  subst hr
  exact ⟨(ContinuousMulEquiv.multiplicativeAdditive _).symm.trans
    (e.toContinuousAddEquiv.toMultiplicative.trans
      ((ContinuousMulEquiv.prodMultiplicative _ _).trans
        (((ContinuousMulEquiv.refl _).prodCongr
          (torsionContinuousAddEquivPPowerRootsOfUnity p).toMultiplicative).trans
            (ContinuousMulEquiv.prodMultiplicative _ _).symm)))⟩

end TauCeti
