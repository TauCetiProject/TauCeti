/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.GaloisScaling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units

/-!
# Galois scaling of the vacuum

A semilinear map scaling finite translations by `b` also scales the normalized Heisenberg
operators. Factor `b = u a` with `u` unitary and `a` an integral unit equal to one at the
prescribed places. The image of the vacuum is fixed by translations by `u Ôⁿ = b Ôⁿ`,
so it lies on the line of the vacuum moved by the scalar matrix of `u`.

## Attribution

The vacuum statement adapts the vacuum case of
`New.Space.ScalesTranslations.exists_map_schrodingerOp` in
`grh/src/Lib/Weil/DualPair/GaloisLaw.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC).
The proofs of the translation law and the vacuum formula were written independently.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData.ScalesTranslations

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {σ : ℂ →+* ℂ} {b : 𝔸ᶠ[E]}
  {L : W.spaceOfData s →ₛₗ[σ] W.spaceOfData s}

/-- The normalization by the semicharacter respects the same scaling as the translations. -/
theorem map_finHeisenbergOp (hL : W.ScalesTranslations s σ b L)
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) (x : n → 𝔸ᶠ[E]) :
    L (W.finHeisenbergOp s x f) = W.finHeisenbergOp s (b • x) (L f) := by
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smulₛₗ,
    hL.map_dataHeisenbergRep_finVec hf, semichar_apply, hL.map_selfDualAddChar, semichar_apply]
  congr 3
  simp only [Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem norm_valued (hL : W.ScalesTranslations s σ b L) :
    ∀ w, Valued.v ((b * star b) w) = 1 := by
  obtain ⟨hc, a, ha⟩ := exists_isUnit_of_forall_mul_mem_integralAdeles_iff
    (c := b * star b) fun z ↦ by
      rw [← W.forall_selfDualAddChar_mul_eq_one_iff, ← W.forall_selfDualAddChar_mul_eq_one_iff]
      simp_rw [mul_assoc (b * star b), ← Circle.coe_eq_one, ← hL.map_selfDualAddChar,
        map_eq_one_iff σ σ.injective]
  let v : 𝔸ᶠ[E]ˣ := Units.map (integralAdeles (𝓞 E) E).val.toRingHom a
  have hv : v ∈ integralUnits (𝓞 E) E :=
    mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨a.val.property, a.inv.property⟩
  rw [← show (v : 𝔸ᶠ[E]) = b * star b from congrArg Subtype.val ha]
  exact mem_integralUnits_iff.mp hv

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
  obtain ⟨u, a, hb, ha⟩ := exists_unitary_mul_unit hS hL.norm_valued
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
    change ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *ᵥ y = _
    have hi : (a : 𝔸ᶠ[E]) * (↑a⁻¹ : 𝔸ᶠ[E]) = 1 :=
      congrArg (fun t : integralAdeles (𝓞 E) E ↦ (t : 𝔸ᶠ[E])) (Units.mul_inv a)
    funext i
    rw [hg, scalar_apply, mulVec_diagonal, hb]
    change _ = ((u : 𝔸ᶠ[E]) * (a : 𝔸ᶠ[E])) * ((↑a⁻¹ : 𝔸ᶠ[E]) * y i)
    rw [mul_assoc, ← mul_assoc (a : 𝔸ᶠ[E]), hi, one_mul]
  rw [he, ← hL.map_finHeisenbergOp (W.dataVacuum_mem_finitePart s),
    finHeisenbergOp_dataVacuum _ _ hx]

end TauCeti.WeilData.ScalesTranslations
