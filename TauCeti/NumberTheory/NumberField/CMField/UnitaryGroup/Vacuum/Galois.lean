/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.GaloisScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.GaloisRatio
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units

/-!
# The Galois law of the finite Weil representation

A semilinear map scaling finite translations by `b` also scales the normalized Heisenberg
operators. Factor `b = u a` with `u` unitary and `a` an integral unit equal to one at the
prescribed places. The image of the vacuum is fixed by the semicharacter-normalized
Heisenberg operators indexed by `u Ôⁿ = b Ôⁿ`, so it lies on the line of the vacuum moved by
the scalar matrix of `u`.

Such a map `L` also intertwines the action of the finite unitary group `G_f` on the finite part
`𝒮_f(V)`, up to the Galois ratio `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)` of the finite multiplier: the moved
vacuum `ω_V(g) vac` is `Δ_f(g) / |Δ_f(g)|²` times a finite sum of translates of the vacuum, and
`|Δ_f(g)|²` is a natural number.

## Main results

* `TauCeti.WeilData.ScalesTranslations.exists_map_dataVacuum`: `L(vac) = c · ω_V(u) vac` for
  some `c ∈ ℂ` and some unitary finite adele `u`, acting as a scalar matrix.
* `TauCeti.WeilData.ScalesTranslations.map_dataWeilRep_ofFinite`: the Galois law
  `L(ω_V(g) f) = r_σ(g) · ω_V(g) L(f)` for `g ∈ G_f` and `f ∈ 𝒮_f(V)`.

## Attribution

The vacuum statement adapts the vacuum case of
`New.Space.ScalesTranslations.exists_map_schrodingerOp` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
The proof of the vacuum formula was written independently.

The Galois law is ported from `New.Space.ScalesTranslations.map_omega`, with its steps
`map_omega_vacElem_of_unit` and `map_omega_of_unit`, in `src/Lib/Weil/DualPair/GaloisLaw.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0;
it descends from https://github.com/lsernau/grh-lean). There the law is proved first
for a map scaling the translations by a unit of `Ô`; here directly for `b`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.ScalesTranslations

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-- The vacuum maps to a multiple of a unitary scalar translate. The integral factor
can be chosen trivial on any prescribed set disjoint from its conjugate. -/
theorem exists_map_dataVacuum (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : Disjoint S (HeightOneSpectrum.conjPlace ⁻¹' S)) :
    ∃ (u : unitary 𝔸ᶠ[E]) (a : (integralAdeles (𝓞 E) E)ˣ) (g : finiteAdelicUnitaryGroup E n),
      b = u * (a : 𝔸ᶠ[E]) ∧ indicatorOne S * (a : 𝔸ᶠ[E]) = indicatorOne S ∧
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = scalar n (u : 𝔸ᶠ[E]) ∧
      ∃ c : ℂ, L (W.dataVacuum s) =
        c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) := by
  obtain ⟨u, a, hb, ha⟩ := exists_unitary_mul_unit hS
    (W.valued_mul_star_eq_one_of_forall_map_selfDualAddChar_eq hL.map_selfDualAddChar)
  let g : finiteAdelicUnitaryGroup E n := finiteAdelicUnitaryGroup.scalar E n u
  have hg : ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = scalar n (u : 𝔸ᶠ[E]) := by
    rw [finiteAdelicUnitaryGroup.coe_scalar, GeneralLinearGroup.coe_scalar,
      Unitary.val_toUnits_apply]
  refine ⟨u, a, g, hb, ha, hg, W.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum h₄ h₇
    (hL.mapsTo_finitePart (W.dataVacuum_mem_finitePart s)) ?_⟩
  intro y hy
  let x := (↑a⁻¹ : 𝔸ᶠ[E]) • y
  have hx : x ∈ piIntegralAdeles (𝓞 E) E n :=
    mem_piIntegralAdeles.mpr fun i ↦ mul_mem (a⁻¹).val.property (mem_piIntegralAdeles.mp hy i)
  have he : g • y = b • x := by
    rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
    have hi : (a : 𝔸ᶠ[E]) * (↑a⁻¹ : 𝔸ᶠ[E]) = 1 :=
      congrArg (fun t : integralAdeles (𝓞 E) E ↦ (t : 𝔸ᶠ[E])) (Units.mul_inv a)
    funext i
    rw [hg, scalar_apply, mulVec_diagonal, hb]
    simp only [x, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← mul_assoc (a : 𝔸ᶠ[E]), hi, one_mul]
  rw [he, ← hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s),
    finHeisenbergOp_dataVacuum _ _ hx]

/-- The law `TauCeti.WeilData.ScalesTranslations.map_dataWeilRep_ofFinite` on the vacuum. -/
private theorem map_dataWeilRep_ofFinite_dataVacuum (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (g : finiteAdelicUnitaryGroup E n) :
    L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
      W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) •
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L (W.dataVacuum s)) := by
  -- `L vac = c • ω_V(k) vac`, with `k` the scalar matrix of `u` and `b = u a`
  obtain ⟨u, a, k, hb, -, hk, c, hc⟩ := hL.exists_map_dataVacuum h₄ h₇ (S := ∅) disjoint_bot_left
  have hsmul (x : n → 𝔸ᶠ[E]) : k • g • a • x = b • g • x := by
    funext i
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Subalgebra.smul_def,
      mulVec_smul, hk, scalar_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hb]
    ring
  have hcomm : Commute g k := by
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, hk]
    exact (scalar_commute _ (Commute.all _) _).symm
  have hright : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L (W.dataVacuum s)) =
      c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s k)
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) := by
    have hω := (hcomm.map (adelicUnitaryGroup.ofFinite E s)).map (W.dataWeilRep s h₄ h₇)
    rw [hc, map_smul, ← mul_apply_eq_comp, hω.eq, mul_apply_eq_comp]
  have : Fintype (Ôⁿ ⧸ (Ôⁿ.comap ((g : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ) :=
    AddSubgroup.fintypeOfIndexNeZero <| by
      rw [finiteAdelicUnitaryGroup.index_addSubgroupOf_comap_piIntegralAdeles]
      exact finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g
  -- expand `ω_V(g) vac` over representatives `y_q` on the left, and over the `a y_q` on the right:
  -- both sides are multiples of `Σ_q ϱ_f(b g y_q) (L vac)`
  rw [hright]
  conv_rhs => rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum_units_smul h₄ h₇ g a
    (r := Quotient.out) fun q ↦ Quotient.out_eq q]
  rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g (r := Quotient.out)
    fun q ↦ Quotient.out_eq q]
  simp only [finsum_eq_sum_of_fintype, map_smulₛₗ, RingHom.id_apply, map_sum, Complex.ofReal_pow,
    hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s), hc, map_finMultiplier_div_norm_sq,
    dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite, hsmul, ← Finset.smul_sum,
    mul_smul]
  rw [smul_comm c]

/-- **The Galois law of the finite Weil representation.** Let `L` be a `σ`-semilinear map of the
space of data that scales the finite translations by some `b ∈ 𝔸_f`. For `g ∈ G_f` and `f` in the
finite part `𝒮_f(V)`, `L(ω_V(g) f) = r_σ(g) · ω_V(g) L(f)`, where `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)` is
the Galois ratio of the finite multiplier (`TauCeti.WeilData.multiplierRatio`). -/
theorem map_dataWeilRep_ofFinite (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (g : finiteAdelicUnitaryGroup E n) {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) =
      W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) •
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L f) := by
  have hsmul (z : n → 𝔸ᶠ[E]) : b • g • z = g • b • z := by
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]
  rw [finitePart_def] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    -- both sides turn `ϱ_f(z)` into `ϱ_f(b g z)`
    have hleft : L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.finHeisenbergOp s z (W.dataVacuum s))) = W.finHeisenbergOp s (b • g • z)
          (L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))) := by
      rw [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite,
        hL.map_finHeisenbergOp (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ g
          (W.dataVacuum_mem_finitePart s))]
    have hright : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (L (W.finHeisenbergOp s z (W.dataVacuum s))) = W.finHeisenbergOp s (b • g • z)
          (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L (W.dataVacuum s))) := by
      rw [hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s), dataWeilRep_finHeisenbergOp,
        adelicUnitaryGroup.finitePart_ofFinite, hsmul]
    dsimp only
    rw [hleft, hright, hL.map_dataWeilRep_ofFinite_dataVacuum h₄ h₇ g, map_smul]
  | zero => simp only [map_zero, smul_zero]
  | add f f' _ _ hf hf' => simp only [map_add, hf, hf', smul_add]
  | smul t f _ hf => rw [map_smul, map_smulₛₗ, hf, map_smulₛₗ, map_smul, smul_comm]

end TauCeti.WeilData.ScalesTranslations
