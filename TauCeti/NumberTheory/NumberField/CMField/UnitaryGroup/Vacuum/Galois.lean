/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.GaloisScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.GaloisRatio
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units

/-!
# Galois scaling of the vacuum and of the finite Weil representation

A semilinear map scaling finite translations by `b` also scales the normalized Heisenberg
operators. Factor `b = u a` with `u` unitary and `a` an integral unit equal to one at the
prescribed places. The image of the vacuum is fixed by the semicharacter-normalized
Heisenberg operators indexed by `u Ôⁿ = b Ôⁿ`, so it lies on the line of the vacuum moved by
the scalar matrix of `u`.

Such a map `L` intertwines the action of the finite unitary group `G_f` on the finite part `𝒮_f(V)`
up to the Galois ratio `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)` of the finite multiplier:
`L(ω_V(g) f) = r_σ(g) · ω_V(g) L(f)`. On the vacuum this follows from the expansion of `ω_V(g) vac`
into translates over `Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`, whose classes the unit `a` permutes; the scalar matrix of
`u` commutes with `g`.

## Main results

* `TauCeti.WeilData.ScalesTranslations.exists_map_dataVacuum`: the image of the vacuum.
* `TauCeti.WeilData.ScalesTranslations.map_dataWeilRep_ofFinite`: the Galois law of the finite Weil
  representation.

## Attribution

The vacuum statement adapts the vacuum case of
`New.Space.ScalesTranslations.exists_map_schrodingerOp` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
The proof of the vacuum formula was written independently.

`map_dataWeilRep_ofFinite` is adapted from `New.Space.ScalesTranslations.map_omega`, with its
auxiliary lemmas `map_omega_vacElem_of_unit` and `map_omega_of_unit`, in
`src/Lib/Weil/DualPair/GaloisLaw.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
There the law is first proved for `ω(u)⁻¹ L`, which scales translations by `a`; here the scalar
matrix of `u` is carried along.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.ScalesTranslations

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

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
  let g : finiteAdelicUnitaryGroup E n :=
    unitarySubgroupUnitsEquiv.symm (UnitaryGroup.scalarHom n _ u)
  have hg : ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = scalar n (u : 𝔸ᶠ[E]) := by
    unfold g
    rw [coe_unitarySubgroupUnitsEquiv_symm_apply,
      Unitary.val_toUnits_apply, UnitaryGroup.coe_scalarHom]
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

/-- **The Galois law of the finite Weil representation.** Let `L` be a `σ`-semilinear map of the
space of data that scales the finite translations by `b`. On the finite part `𝒮_f(V)`, `L`
intertwines the action of `g ∈ G_f` up to the Galois ratio `r_σ(g) = σ(Δ_f(g)) / Δ_f(g)` of the
finite multiplier: `L(ω_V(g) f) = r_σ(g) · ω_V(g) L(f)`. -/
theorem map_dataWeilRep_ofFinite (hL : W.ScalesTranslations s σ b L)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (g : finiteAdelicUnitaryGroup E n) {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) =
      W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) •
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L f) := by
  have hcomm (c : 𝔸ᶠ[E]) (y : n → 𝔸ᶠ[E]) : g • c • y = c • g • y := by
    simp only [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, mulVec_smul]
  -- The vacuum: write `b = u a` and `L(vac) = c ω(h) vac`, with `h` the scalar matrix of `u`.
  have hvac : L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
      W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) •
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (L (W.dataVacuum s)) := by
    obtain ⟨u, a, h, hb, -, hh, c, hc⟩ :=
      hL.exists_map_dataVacuum h₄ h₇ (S := ∅) (Set.empty_disjoint _)
    -- Expand `ω(g) vac` into translates of the vacuum, on the right with representatives scaled
    -- by `a`.
    have hr := W.dataWeilRep_ofFinite_dataVacuum_eq_finsum (s := s) h₄ h₇ g (r := Quotient.out)
      fun q ↦ q.out_eq'
    have hr' := W.dataWeilRep_ofFinite_dataVacuum_eq_finsum_smul (s := s) h₄ h₇ a g
      (r := Quotient.out) fun q ↦ q.out_eq'
    have hfin := finiteAdelicUnitaryGroup.finite_quotient_comap g
    have hterm (y : n → 𝔸ᶠ[E]) : L (W.finHeisenbergOp s (g • y) (W.dataVacuum s)) =
        c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s h)
          (W.finHeisenbergOp s (g • (a : 𝔸ᶠ[E]) • y) (W.dataVacuum s)) := by
      have hpt : h • g • (a : 𝔸ᶠ[E]) • y = b • g • y := by
        rw [hcomm, Subgroup.smul_def h, Units.smul_def, smul_eq_mulVec, hh, scalar_apply,
          diagonal_const_mulVec, smul_smul, ← hb]
      rw [hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s), hc, map_smul,
        dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite, hpt]
    have hgh : Commute g h := Subtype.ext <| Units.ext <| by
      simpa only [Subgroup.coe_mul, Units.val_mul, hh] using
        (scalar_commute (u : 𝔸ᶠ[E]) (fun _ ↦ Commute.all _ _) _).symm.eq
    calc L (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))
        = W.multiplierRatio σ (g : GL n 𝔸ᶠ[E]) • c •
            W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s h)
              (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) := by
          conv_lhs => rw [hr]
          rw [hr', map_smulₛₗ, map_finsum L (Set.toFinite _), Complex.ofReal_pow,
            map_finMultiplier_div_norm_sq, map_smul, map_finsum _ (Set.toFinite _), mul_smul,
            smul_comm c, smul_finsum c]
          simp only [hterm]
      _ = _ := by
          rw [hc, map_smul, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
            ← map_mul, ← map_mul, hgh.eq]
  -- Both sides turn `ϱ_f(z)` into `ϱ_f(b g z)`, and the translates of the vacuum span.
  rw [finitePart_def] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    simp only [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite]
    rw [hL.map_finHeisenbergOp
        (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ g (W.dataVacuum_mem_finitePart s)),
      hvac, map_smul, hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s),
      dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite, hcomm]
  | zero => simp
  | add f f' _ _ hf hf' => simp only [map_add, hf, hf', smul_add]
  | smul r f _ hf => simp only [map_smul, map_smulₛₗ, hf, smul_comm (σ r)]

end TauCeti.WeilData.ScalesTranslations
