/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Finite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.Iwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion

/-!
# The zero-term lattice and vacuum expansion of the finite zero term

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces over `E`, and `D` an isotropic
splitting of `V` over `V₀` along `p`, with finite-place frames `ι = D.finiteSplitting.ι` and
`k = D.finiteSplitting.k` (`TauCeti.IsotropicSplitting.finiteSplitting`). The **zero-term lattice**
`L' = TauCeti.IsotropicSplitting.zeroTermLattice D` of `V₀ = I^⊥ / I` is the image of
`Ô^n ∩ I^⊥`, consisting of the vectors `w ∈ 𝔸_f^{n₀}` for which `ι w + k b ∈ Ô^n` for some
`b ∈ 𝔸_f^p`.

Using the Iwasawa decomposition with an adapted factor
(`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`), there exist
a finite unitary point `u ∈ G_f(n₀)` and a matrix `c` such that `B = ι u + k c` has integral
entries. For any such integral lift `B`, the zero-term lattice equals `u Ô^{n₀}`; hence `L'` is
unimodular (self-dual under `TauCeti.WeilData.selfDualAddChar`), has finite index over
`L' ∩ Ô^{n₀}`, and equals `u' Ô^{n₀}` whenever it contains `u' Ô^{n₀}` for a unitary `u'`.

For a family `T` with the mixed law of `D`, nonzero at `0`, and `g` adapted to `t`, the finite
zero term `Z_f = TauCeti.WeilData.finZeroTerm (T 0) g` sends the vacuum `vac` to a nonzero vector
of `𝒮_f(V₀)` fixed by the finite Heisenberg translates of `L'`, hence to a nonzero multiple of the
sum of vacuum translates over representatives of `L'` modulo `L' ∩ Ô^{n₀}`. On an arbitrary finite
translate `ϱ_f(y) vac`, `Z_f(ϱ_f(y) vac)` is either `0` or a root of unity times
`ϱ_f(u Bᴴ y) Z_f(vac)`.

## Main definitions

* `TauCeti.IsotropicSplitting.zeroTermLattice`: the lattice `L'` of `w ∈ 𝔸_f^{n₀}` with
  `ι w + k b ∈ Ô^n` for some `b ∈ 𝔸_f^p`.

## Main results

* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_inv_smul_mem`: if `B = ι u + k c` is
  integral with `u ∈ G_f(n₀)`, then `w ∈ L' ↔ u⁻¹ • w ∈ Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.exists_zeroTermLattice_eq_map`: `L' = u Ô^{n₀}` for some
  `u ∈ G_f(n₀)`.
* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`: `L'` is unimodular.
* `TauCeti.IsotropicSplitting.zeroTermLattice_eq_map_of_le`: if `u Ô^{n₀} ≤ L'`, then
  `L' = u Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.relIndex_zeroTermLattice_ne_zero`: `Ô^{n₀}.relIndex L' ≠ 0`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum`: translations by
  `L'` fix `Z_f(vac)`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum`: `Z_f(vac)` is a
  nonzero multiple of the sum of vacuum translates over representatives of `L'` modulo `Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul`:
  `Z_f(ϱ_f(y) vac) = ζ • ϱ_f(u Bᴴ y) Z_f(vac)` with `ζ = 0` or `IsOfFinOrder ζ`.

## Attribution

Adapted from `New.Seesaw.zeroTermLattice`, `New.Seesaw.finFrameVector_zero`,
`New.Seesaw.finHeisenbergOp_zeroTermFin_vacElem`,
`New.Seesaw.conjTranspose_mulVec_iFin_add_isotropicBasisFin`,
`New.Seesaw.map_stdLattice_le_zeroTermLattice`, `New.Seesaw.mem_zeroTermLattice_iff`,
`New.Seesaw.exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul`,
`New.Seesaw.exists_zeroTermLattice_eq_map`, `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
`New.Seesaw.zeroTermLattice_eq_map_of_le`, `New.Seesaw.relIndex_zeroTermLattice_ne_zero`,
`New.Seesaw.exists_zeroTermFin_vacElem_eq_sum` and
`New.Seesaw.exists_zeroTermFin_finHeisenbergOp_eq_smul` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/lsernau/grh-lean (commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData

section Lattice

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- The **zero-term lattice** `L'` of `V₀ = I^⊥ / I`: the image of `Ô^n ∩ I^⊥`, consisting of the
finite adelic vectors `w ∈ 𝔸_f^{n₀}` for which `ι w + k b ∈ Ô^n` for some `b ∈ 𝔸_f^p`, where
`ι = D.finiteSplitting.ι` and `k = D.finiteSplitting.k`. -/
def zeroTermLattice : AddSubgroup (n₀ → 𝔸ᶠ[E]) where
  carrier := {w : n₀ → 𝔸ᶠ[E] |
    ∃ b : p → 𝔸ᶠ[E], D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈
      piIntegralAdeles (𝓞 E) E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by simpa only [mulVec_add, add_add_add_comm] using add_mem hb hb'⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨b, hb⟩ ↦
    ⟨-b, by simpa only [mulVec_neg, neg_add] using neg_mem hb⟩

/-- Membership in `D.zeroTermLattice`: `w ∈ L'` if and only if `ι w + k b ∈ Ô^n` for some `b`. -/
@[simp]
theorem mem_zeroTermLattice_iff {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∃ b : p → 𝔸ᶠ[E], D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈
        piIntegralAdeles (𝓞 E) E n :=
  Iff.rfl

/-- At `g = 1`, `t = 1` and `a = 0`, the finite frame vector is `ι w + k b`. -/
theorem finFrameVector_one_one_zero (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    D.finFrameVector 1 1 0 w b = D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b := by
  rw [finFrameVector_def, adelicFramesAt_one_one, adelicFrames_snd_eq_fromCols_finiteSplitting,
    fromCols_mulVec, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl,
    Sum.elim_comp_inr, mulVec_zero, zero_add, add_comm]

/-- For `B = ι u + k c` with `u ∈ G_f(n₀)`, the adjoint `Bᴴ` sends `ι w + k b` to `u⁻¹ • w`. -/
theorem conjTranspose_mulVec_finiteSplitting_ι_add_k {D : IsotropicSplitting V.gram V₀.gram p}
    {u : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    Bᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = u⁻¹ • w := by
  have hι : D.finiteSplitting.ιᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = w := by
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have h1 : D.finiteSplitting.ιᴴ * D.finiteSplitting.ι = 1 := by
      simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιι
    have h2 : D.finiteSplitting.ιᴴ * D.finiteSplitting.k = 0 := by
      simpa only [Matrix.mul_one] using D.finiteSplitting.gram_ιk
    rw [h1, h2, one_mulVec, zero_mulVec, add_zero]
  have hk : D.finiteSplitting.kᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = 0 := by
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have h1 : D.finiteSplitting.kᴴ * D.finiteSplitting.ι = 0 := by
      simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kι
    have h2 : D.finiteSplitting.kᴴ * D.finiteSplitting.k = 0 := by
      simpa only [Matrix.mul_one] using D.finiteSplitting.gram_kk
    rw [h1, h2, zero_mulVec, zero_mulVec, add_zero]
  have hu : ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])ᴴ =
      ((u⁻¹ : finiteAdelicUnitaryGroup E n₀) : GL n₀ 𝔸ᶠ[E]) := by
    rw [Subgroup.coe_inv, coe_inv_eq_star_of_mem_unitarySubgroup u.property, star_eq_conjTranspose]
  rw [hB, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, hι, hk, mulVec_zero, add_zero, hu]
  simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]

/-- If `B = ι u + k c` has integral entries with `u ∈ G_f(n₀)`, then
`u Ô^{n₀} ≤ D.zeroTermLattice`. -/
theorem map_piIntegralAdeles_le_zeroTermLattice {D : IsotropicSplitting V.gram V₀.gram p}
    {u : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB_def : B = D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) :
    (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) ≤
      D.zeroTermLattice := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  have hvec : D.finiteSplitting.ι *ᵥ (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u x) +
      D.finiteSplitting.k *ᵥ (c *ᵥ x) = B *ᵥ x := by
    rw [hB_def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, Units.smul_def,
      Matrix.smul_eq_mulVec]
  rw [hvec]
  refine mem_piIntegralAdeles.2 fun i ↦ ?_
  exact sum_mem fun j _ ↦ mul_mem (hB i j) (mem_piIntegralAdeles.1 hx j)

/-- If `B = ι u + k c` has integral entries with `u ∈ G_f(n₀)`, then
`w ∈ D.zeroTermLattice ↔ u⁻¹ • w ∈ Ô^{n₀}`. -/
theorem mem_zeroTermLattice_iff_inv_smul_mem {D : IsotropicSplitting V.gram V₀.gram p}
    {u : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB_def : B = D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔ u⁻¹ • w ∈ piIntegralAdeles (𝓞 E) E n₀ := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hx ↦
    map_piIntegralAdeles_le_zeroTermLattice hB_def hB ⟨_, hx, smul_inv_smul u w⟩⟩
  rw [← conjTranspose_mulVec_finiteSplitting_ι_add_k hB_def w b]
  refine mem_piIntegralAdeles.2 fun i ↦ ?_
  exact sum_mem fun j _ ↦ mul_mem
    (IsCMField.star_mem_integralAdeles_iff.2 (hB j i)) (mem_piIntegralAdeles.1 hb j)

/-- When `E` contains primitive fourth and seventh roots of unity, there exist `u ∈ G_f(n₀)` and
`c : Matrix p n₀ 𝔸ᶠ[E]` such that `ι u + k c` has integral entries. -/
theorem exists_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ (u : finiteAdelicUnitaryGroup E n₀) (c : Matrix p n₀ 𝔸ᶠ[E]),
      ∀ i j, (D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
        D.finiteSplitting.k * c) i j ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨c, z, a, g₀, h, hh, h1⟩ :=
    D.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted h₄ h₇ hj 1 1
  have hinv : D.adelicUnipotent hj c z * D.adelicLevi (a, g₀) = h⁻¹ :=
    eq_inv_of_mul_eq_one_left h1.symm
  let u : finiteAdelicUnitaryGroup E n₀ := adelicUnitaryGroup.finitePart E s₀ g₀
  let c' : Matrix p n₀ 𝔸ᶠ[E] := c.2ᴴ * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])
  have hcol : (↑(h⁻¹ : adelicUnitaryGroup E s).val.2 : Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.ι =
      D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
        D.finiteSplitting.k * c' := by
    rw [← hinv, Subgroup.coe_mul, Prod.snd_mul, Units.val_mul, Matrix.mul_assoc,
      adelicLevi_snd, D.finiteSplitting.levi_mul_ι, ← Matrix.mul_assoc, adelicUnipotent_snd,
      D.finiteSplitting.unipotent_mul_ι, Matrix.add_mul, Matrix.mul_assoc D.finiteSplitting.k]
    simp [u, c', Matrix.mul_one]
  refine ⟨u, c', fun i j ↦ ?_⟩
  have hF := (isAdapted_iff.1 hh).mem_integralAdeles i (Sum.inr j)
  rw [adelicFramesAt_snd, adelicFrames_snd_eq_fromCols_finiteSplitting, Prod.snd_one,
    frameScaling_one, Matrix.mul_one, Matrix.mul_fromCols, fromCols_apply_inr, hcol] at hF
  exact hF

/-- **The zero-term lattice is a unitary translate of `Ô^{n₀}`**: when `E` contains primitive fourth
and seventh roots of unity, `D.zeroTermLattice = u Ô^{n₀}` for some `u ∈ G_f(n₀)`. -/
theorem exists_zeroTermLattice_eq_map {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ u : finiteAdelicUnitaryGroup E n₀,
      D.zeroTermLattice =
        (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) := by
  obtain ⟨u, c, hB⟩ := D.exists_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul h₄ h₇
  exact ⟨u, le_antisymm
    (fun w hw ↦ ⟨u⁻¹ • w, (mem_zeroTermLattice_iff_inv_smul_mem rfl hB).1 hw, smul_inv_smul u w⟩)
    (map_piIntegralAdeles_le_zeroTermLattice rfl hB)⟩

/-- **The zero-term lattice has finite index over `L' ∩ Ô^{n₀}`**:
`Ô^{n₀}.relIndex D.zeroTermLattice ≠ 0`. -/
theorem relIndex_zeroTermLattice_ne_zero {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) :
    (piIntegralAdeles (𝓞 E) E n₀).relIndex D.zeroTermLattice ≠ 0 := by
  obtain ⟨u, hu⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  rw [hu]
  let f : (n₀ → 𝔸ᶠ[E]) →+ (n₀ → 𝔸ᶠ[E]) := DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u
  have hcomap : (piIntegralAdeles (𝓞 E) E n₀).comap f =
      (piIntegralAdeles (𝓞 E) E n₀).comap
        (((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) := rfl
  have hrel : (piIntegralAdeles (𝓞 E) E n₀).relIndex
      ((piIntegralAdeles (𝓞 E) E n₀).map f) =
      ((piIntegralAdeles (𝓞 E) E n₀).comap f).relIndex (piIntegralAdeles (𝓞 E) E n₀) :=
    (AddSubgroup.relIndex_comap (piIntegralAdeles (𝓞 E) E n₀) f
      (piIntegralAdeles (𝓞 E) E n₀)).symm
  rw [hrel, hcomap, ← finiteAdelicUnitaryGroup.relIndexLattice_def]
  exact finiteAdelicUnitaryGroup.relIndexLattice_ne_zero u

/-- If `D.zeroTermLattice` contains a unitary translate `u Ô^{n₀}`, the two lattices are equal. -/
theorem zeroTermLattice_eq_map_of_le {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {u : finiteAdelicUnitaryGroup E n₀}
    (hle : (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) ≤
      D.zeroTermLattice) :
    D.zeroTermLattice =
      (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) := by
  obtain ⟨u₀, hu₀⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  rw [hu₀] at hle ⊢
  refine le_antisymm ?_ hle
  -- `k = u₀⁻¹ * u` maps `Ô^{n₀}` into `Ô^{n₀}`, so its entries are integral; hence `k⁻¹ = kᴴ`
  -- also has integral entries and maps `Ô^{n₀}` into `Ô^{n₀}`.
  let k : finiteAdelicUnitaryGroup E n₀ := u₀⁻¹ * u
  have hk_smul (y : n₀ → 𝔸ᶠ[E]) (hy : y ∈ piIntegralAdeles (𝓞 E) E n₀) :
      k • y ∈ piIntegralAdeles (𝓞 E) E n₀ := by
    obtain ⟨z, hz, hzu⟩ := hle ⟨y, hy, rfl⟩
    have hEq : k • y = z := by
      rw [← smul_left_cancel_iff u₀, ← mul_smul, mul_inv_cancel_left]
      exact hzu.symm
    rwa [hEq]
  have hk_int (i j : n₀) :
      (((k : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) i j) ∈ integralAdeles (𝓞 E) E := by
    have h1 := mem_piIntegralAdeles.1 (hk_smul (Pi.single j 1)
      (mem_piIntegralAdeles.2 fun l ↦ by
        by_cases hlj : l = j <;> simp [hlj, zero_mem, one_mem])) i
    simpa [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_single] using h1
  have hk_inv : (((k⁻¹ : finiteAdelicUnitaryGroup E n₀) : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) =
      ((k : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])ᴴ := by
    rw [Subgroup.coe_inv, coe_inv_eq_star_of_mem_unitarySubgroup k.property, star_eq_conjTranspose]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨k⁻¹ • x, ?_, ?_⟩
  · refine mem_piIntegralAdeles.2 fun i ↦ ?_
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, hk_inv]
    exact sum_mem fun j _ ↦ mul_mem
      (IsCMField.star_mem_integralAdeles_iff.2 (hk_int j i)) (mem_piIntegralAdeles.1 hx j)
  · simp [k, mul_smul]

end Lattice

section Unimodular

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **The zero-term lattice is unimodular**: `w ∈ L'` if and only if `ψ₀(x* w) = 1` for all
`x ∈ L'`. -/
theorem mem_zeroTermLattice_iff_selfDualAddChar {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∀ x ∈ D.zeroTermLattice, W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  obtain ⟨u, hu⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  simpa only [hu] using W.mem_map_piIntegralAdeles_iff_selfDualAddChar u

end Unimodular

section VacuumExpansion

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {g : adelicUnitaryGroup E s} [DecidableEq (InfinitePlace E)]

/-- **Vectors of the zero-term lattice fix `Z_f(vac)`**: for `w ∈ D.zeroTermLattice`,
`ϱ_f(w) (Z_f(vac)) = Z_f(vac)`. -/
theorem IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum (hT : D.IsMixedLaw W T)
    {w : n₀ → 𝔸ᶠ[E]} (hw : w ∈ D.zeroTermLattice) :
    W.finHeisenbergOp s₀ w (W.finZeroTerm (T 0) g (W.dataVacuum s)) =
      W.finZeroTerm (T 0) g (W.dataVacuum s) := by
  obtain ⟨b, hb⟩ := hw
  rw [← hT.finZeroTerm_finHeisenbergOp_finFrameVector w b, D.finFrameVector_one_one_zero w b,
    W.finHeisenbergOp_dataVacuum s hb]

include h₄ h₇ in
/-- **Vacuum expansion of the finite zero term**: for `T` with the mixed law of `D`, `T 0 ≠ 0`,
`g` adapted to `t`, and a finite family `r : R → n₀ → 𝔸ᶠ[E]` of representatives of
`D.zeroTermLattice` modulo `Ô^{n₀}`, `Z_f(vac)` is a nonzero multiple of
`∑ a : R, ϱ_f(r a) vac₀`. -/
theorem IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (hT0 : T 0 ≠ 0) {R : Type*} [Fintype R] {r : R → n₀ → 𝔸ᶠ[E]}
    (hr_mem : ∀ a : R, r a ∈ D.zeroTermLattice)
    (hr_rep : ∀ z ∈ D.zeroTermLattice, ∃! a : R, z - r a ∈ piIntegralAdeles (𝓞 E) E n₀) :
    ∃ c ≠ (0 : ℂ),
      W.finZeroTerm (T 0) g (W.dataVacuum s) =
        c • ∑ a : R, W.finHeisenbergOp s₀ (r a) (W.dataVacuum s₀) := by
  obtain ⟨u, hu⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  obtain ⟨C, hC⟩ := W.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum h₄ h₇ (g := u)
    (hg.finZeroTerm_mem_finitePart h₄ h₇ hT (W.dataVacuum_mem_finitePart s))
    fun y hy ↦ hT.finHeisenbergOp_finZeroTerm_dataVacuum (hu.ge ⟨y, hy, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC0 ↦
    hg.finZeroTerm_dataVacuum_ne_zero h₄ h₇ hT hT0 (by rw [hC, hC0, zero_smul])
  rw [hu] at hr_mem hr_rep
  obtain ⟨c, hc_ne, hc⟩ := W.exists_dataWeilRep_ofFinite_dataVacuum_eq_sum h₄ h₇ u hr_mem hr_rep
  exact ⟨C * c, mul_ne_zero hC_ne hc_ne, by rw [hC, hc, mul_smul]⟩

/-- **Finite zero term of a vacuum translate**: let `B = ι u + k c` have integral entries with
`u ∈ G_f(n₀)`. For every `y : n → 𝔸ᶠ[E]`, `Z_f(ϱ_f(y) vac)` is either `0` or a root of unity times
`ϱ_f(u Bᴴ y) Z_f(vac)`. -/
theorem IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul (hT : D.IsMixedLaw W T)
    {u : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB_def : B = D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) (y : n → 𝔸ᶠ[E]) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) =
        ζ • W.finHeisenbergOp s₀ (u • (Bᴴ *ᵥ y))
          (W.finZeroTerm (T 0) g (W.dataVacuum s)) := by
  by_cases h0 : W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) = 0
  · exact ⟨0, Or.inl rfl, by rw [h0, zero_smul]⟩
  obtain ⟨z, hz, w, b, rfl⟩ := hT.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero h0
  have hshift := W.finHeisenbergOp_dataVacuum_eq_smul_add s (D.finFrameVector 1 1 0 w b + z)
    (neg_mem hz)
  rw [add_neg_cancel_right] at hshift
  have hclass : W.finZeroTerm (T 0) g
      (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b + z) (W.dataVacuum s)) =
      (((W.semichar (D.finFrameVector 1 1 0 w b + z) * W.semichar (-z) /
          W.semichar (D.finFrameVector 1 1 0 w b) : Circle) : ℂ) *
        W.finiteDatum n (D.finFrameVector 1 1 0 w b + z) (-z)) •
        W.finHeisenbergOp s₀ w (W.finZeroTerm (T 0) g (W.dataVacuum s)) := by
    rw [hshift, map_smul, hT.finZeroTerm_finHeisenbergOp_finFrameVector]
  let x : n₀ → 𝔸ᶠ[E] := u • (Bᴴ *ᵥ z)
  have hx : x ∈ D.zeroTermLattice := by
    rw [mem_zeroTermLattice_iff_inv_smul_mem hB_def hB, inv_smul_smul]
    refine mem_piIntegralAdeles.2 fun i ↦ ?_
    exact sum_mem fun j _ ↦ mul_mem
      (IsCMField.star_mem_integralAdeles_iff.2 (hB j i)) (mem_piIntegralAdeles.1 hz j)
  have hsum : u • (Bᴴ *ᵥ (D.finFrameVector 1 1 0 w b + z)) = w + x := by
    rw [D.finFrameVector_one_one_zero w b, mulVec_add,
      conjTranspose_mulVec_finiteSplitting_ι_add_k hB_def w b, smul_add, smul_inv_smul]
  set ζ₁ : ℂ := ((W.semichar (D.finFrameVector 1 1 0 w b + z) * W.semichar (-z) /
      W.semichar (D.finFrameVector 1 1 0 w b) : Circle) : ℂ) *
    W.finiteDatum n (D.finFrameVector 1 1 0 w b + z) (-z)
  set ζ₂ : ℂ := ((W.semichar w * W.semichar x / W.semichar (w + x) : Circle) : ℂ) *
    W.finiteDatum n₀ w x
  have hζ₁ : IsOfFinOrder ζ₁ := by
    simpa only [ζ₁, add_neg_cancel_right] using
      W.isOfFinOrder_finHeisenbergOp_scalar (D.finFrameVector 1 1 0 w b + z) (-z)
  have hζ₂ : IsOfFinOrder ζ₂ := W.isOfFinOrder_finHeisenbergOp_scalar w x
  refine ⟨ζ₁ * ζ₂, Or.inr (hζ₁.mul hζ₂), ?_⟩
  have hcomp := W.finHeisenbergOp_finHeisenbergOp s₀ w x (W.finZeroTerm (T 0) g (W.dataVacuum s))
  rw [hT.finHeisenbergOp_finZeroTerm_dataVacuum hx] at hcomp
  rw [hclass, hsum, hcomp, smul_smul]

end VacuumExpansion

end IsotropicSplitting

end TauCeti
