/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Finite
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.Iwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The zero-term lattice and vacuum expansion of the finite zero term

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces over `E`, and `D` an isotropic
splitting of `V` over `V₀` along `p`, with finite-place frames `ι = D.finiteSplitting.ι` and
`k = D.finiteSplitting.k` (`TauCeti.IsotropicSplitting.finiteSplitting`). The **zero-term lattice**
`L' = TauCeti.IsotropicSplitting.zeroTermLattice D` of `V₀ = I^⊥ / I` is the image of
`Ô^n ∩ I^⊥`, consisting of the vectors `w ∈ 𝔸_f^{n₀}` for which `ι w + k b ∈ Ô^n` for some
`b ∈ 𝔸_f^p`.

The hermitian pairing `star w ⬝ᵥ w'` is integral on `L'`, from which it follows unconditionally
that `L'` has finite index over `L' ∩ Ô^{n₀}` and equals `u' Ô^{n₀}` whenever it contains
`u' Ô^{n₀}` for a unitary `u' ∈ G_f(n₀)`.

When `E` contains a primitive fourth and a primitive seventh root of unity, the Iwasawa
decomposition with an adapted factor
(`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`) produces a
finite unitary point `u ∈ G_f(n₀)` and a matrix `c` such that `B = ι u + k c` has integral
entries. For any such integral lift `B`, the zero-term lattice equals `u Ô^{n₀}`; hence, under the
same root-of-unity hypotheses, `L'` is unimodular (self-dual under
`TauCeti.WeilData.selfDualAddChar`).

For a family `T` with the mixed law of `D` and `g ∈ G(s)`, the finite zero term
`Z_f = TauCeti.WeilData.finZeroTerm (T 0) g` satisfies `ϱ_f(w) Z_f(vac) = Z_f(vac)` for all
`w ∈ L'`, and for any integral lift `B = ι u + k c` and arbitrary `y ∈ 𝔸_f^n`, `Z_f(ϱ_f(y) vac)`
is either `0` or a root of unity times `ϱ_f(u Bᴴ y) Z_f(vac)`. When `E` contains primitive fourth
and seventh roots of unity, `T 0 ≠ 0`, and `g` is adapted to `t`, `Z_f(vac)` is a nonzero vector
of `𝒮_f(V₀)` and hence a nonzero multiple of the sum of vacuum translates over representatives of
`L'` modulo `L' ∩ Ô^{n₀}`.

## Main definitions

* `TauCeti.IsotropicSplitting.zeroTermLattice`: the lattice `L'` of `w ∈ 𝔸_f^{n₀}` with
  `ι w + k b ∈ Ô^n` for some `b ∈ 𝔸_f^p`.

## Main results

* `TauCeti.IsotropicSplitting.star_dotProduct_mem_integralAdeles_of_mem_zeroTermLattice`: the
  hermitian pairing `star w ⬝ᵥ w'` is integral on `L'`.
* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_inv_smul_mem`: if `B = ι u + k c` is
  integral with `u ∈ G_f(n₀)`, then `w ∈ L' ↔ u⁻¹ • w ∈ Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.exists_zeroTermLattice_eq_map`: when `E` contains primitive fourth
  and seventh roots of unity, `L' = u Ô^{n₀}` for some `u ∈ G_f(n₀)`.
* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`: when `E` contains
  primitive fourth and seventh roots of unity, `L'` is unimodular.
* `TauCeti.IsotropicSplitting.zeroTermLattice_eq_map_of_le`: if `u Ô^{n₀} ≤ L'`, then
  `L' = u Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.relIndex_zeroTermLattice_ne_zero`: `Ô^{n₀}.relIndex L' ≠ 0`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum`: translations by
  `L'` fix `Z_f(vac)`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum`: when `E` contains
  primitive fourth and seventh roots of unity, `Z_f(vac)` is a nonzero multiple of the sum of
  vacuum translates over representatives of `L'` modulo `Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul`:
  `Z_f(ϱ_f(y) vac) = ζ • ϱ_f(u Bᴴ y) Z_f(vac)` with `ζ = 0` or `IsOfFinOrder ζ`.

## Attribution

Adapted from `New.Seesaw.zeroTermLattice`,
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

/-- The hermitian pairing `star w ⬝ᵥ w'` is integral on `D.zeroTermLattice`. -/
theorem star_dotProduct_mem_integralAdeles_of_mem_zeroTermLattice
    {D : IsotropicSplitting V.gram V₀.gram p} {w w' : n₀ → 𝔸ᶠ[E]} (hw : w ∈ D.zeroTermLattice)
    (hw' : w' ∈ D.zeroTermLattice) : star w ⬝ᵥ w' ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨b, hb⟩ := hw
  obtain ⟨b', hb'⟩ := hw'
  have hdot : star (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) ⬝ᵥ
      (D.finiteSplitting.ι *ᵥ w' + D.finiteSplitting.k *ᵥ b') = star w ⬝ᵥ w' := by
    rw [← D.finFrameVector_one_one_zero w b, ← D.finFrameVector_one_one_zero w' b',
      D.star_finFrameVector_dotProduct]
    simp
  rw [← hdot]
  exact TauCeti.dotProduct_mem
    (NumberField.IsCMField.forall_star_apply_mem_integralAdeles_iff.2 (mem_piIntegralAdeles.1 hb))
    (mem_piIntegralAdeles.1 hb')

/-- For `B = ι u + k c` with `u ∈ G_f(n₀)`, the adjoint `Bᴴ` sends `ι w + k b` to `u⁻¹ • w`. -/
theorem conjTranspose_mulVec_finiteSplitting_ι_add_k {D : IsotropicSplitting V.gram V₀.gram p}
    {u : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((u : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    Bᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = u⁻¹ • w := by
  have h := D.conjTranspose_mulVec_finFrameVector 1 1 0 w b
  rw [D.finFrameVector_one_one_zero, adelicFramesAt_one_one,
    adelicFrames_snd_eq_fromCols_finiteSplitting] at h
  have hι : D.finiteSplitting.ιᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = w := by
    funext i
    simpa only [mulVec, dotProduct, conjTranspose_apply, fromCols_apply_inr, Sum.elim_inr] using
      congrFun h (Sum.inr i)
  have hk : D.finiteSplitting.kᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = 0 := by
    funext i
    simpa only [mulVec, dotProduct, conjTranspose_apply, fromCols_apply_inl, fromCols_apply_inr,
      Sum.elim_inl, Sum.elim_inr] using congrFun h (Sum.inl (Sum.inr i))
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
  exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem hB (mem_piIntegralAdeles.1 hx))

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
  exact mem_piIntegralAdeles.2
    (Matrix.mulVec_apply_mem (conjTranspose_apply_mem_integralAdeles hB)
      (mem_piIntegralAdeles.1 hb))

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
theorem relIndex_zeroTermLattice_ne_zero :
    (piIntegralAdeles (𝓞 E) E n₀).relIndex D.zeroTermLattice ≠ 0 := by
  obtain ⟨N, hN, hNι⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    (fun ij : n × n₀ ↦ D.finiteSplitting.ι ij.1 ij.2)
  have hsingle (i : n₀) : Pi.single i (N : 𝔸ᶠ[E]) ∈ D.zeroTermLattice := by
    refine ⟨0, mem_piIntegralAdeles.2 fun j ↦ ?_⟩
    simpa [mulVec_single, mul_comm] using hNι (j, i)
  set c : 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] ((N : E)⁻¹)
  have hcN : c * (N : 𝔸ᶠ[E]) = 1 := by
    rw [← map_natCast (algebraMap E 𝔸ᶠ[E]) N, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN), map_one]
  set K : AddSubgroup (n₀ → 𝔸ᶠ[E]) :=
    (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) c)
  have hle : D.zeroTermLattice ≤ K := by
    intro w hw
    refine ⟨(N : 𝔸ᶠ[E]) • w, mem_piIntegralAdeles.2 fun i ↦ ?_, ?_⟩
    · have hpair := star_dotProduct_mem_integralAdeles_of_mem_zeroTermLattice (hsingle i) hw
      simpa [dotProduct, Pi.single_apply] using hpair
    · simp only [DistribSMul.toAddMonoidHom_apply, smul_smul, hcN, one_smul]
  have hK_compact : IsCompact (K : Set (n₀ → 𝔸ᶠ[E])) := by
    have hO : IsCompact (piIntegralAdeles (𝓞 E) E n₀ : Set (n₀ → 𝔸ᶠ[E])) :=
      coe_piIntegralAdeles (𝓞 E) E n₀ ▸ isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
    simpa [K, Set.image_eq_range] using hO.image (continuous_const_smul c)
  have := AddSubgroup.isFiniteRelIndex_of_isOpen_of_isCompact
    (isOpen_piIntegralAdeles (𝓞 E) E n₀) hK_compact
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ hle).relIndex_ne_zero

/-- If `D.zeroTermLattice` contains a unitary translate `u Ô^{n₀}`, the two lattices are equal. -/
theorem zeroTermLattice_eq_map_of_le {u : finiteAdelicUnitaryGroup E n₀}
    (hle : (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) ≤
      D.zeroTermLattice) :
    D.zeroTermLattice =
      (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) u) := by
  refine le_antisymm ?_ hle
  intro w hw
  refine ⟨u⁻¹ • w, mem_piIntegralAdeles.2 fun i ↦ ?_, smul_inv_smul u w⟩
  have he_mem : Pi.single i (1 : 𝔸ᶠ[E]) ∈ piIntegralAdeles (𝓞 E) E n₀ :=
    mem_piIntegralAdeles.2 fun j ↦ by by_cases hji : j = i <;> simp [hji, zero_mem, one_mem]
  have hpair := star_dotProduct_mem_integralAdeles_of_mem_zeroTermLattice
    (hle ⟨Pi.single i 1, he_mem, rfl⟩) hw
  have hdot : star (u • Pi.single i (1 : 𝔸ᶠ[E])) ⬝ᵥ w = (u⁻¹ • w) i := by
    have hunit : star (u • Pi.single i (1 : 𝔸ᶠ[E])) ⬝ᵥ (u • (u⁻¹ • w)) =
        star (Pi.single i (1 : 𝔸ᶠ[E])) ⬝ᵥ (u⁻¹ • w) := by
      simpa only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] using
        Matrix.star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
          (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 u.property)
          (Pi.single i (1 : 𝔸ᶠ[E])) (u⁻¹ • w)
    rw [smul_inv_smul] at hunit
    simpa [dotProduct, Pi.single_apply] using hunit
  rwa [← hdot]

end Lattice

section Unimodular

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **The zero-term lattice is unimodular**: when `E` contains primitive fourth and seventh roots
of unity, `w ∈ L'` if and only if `ψ₀(x* w) = 1` for all `x ∈ L'`. -/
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
/-- **Vacuum expansion of the finite zero term**: when `E` contains primitive fourth and seventh
roots of unity, for `T` with the mixed law of `D`, `T 0 ≠ 0`, `g` adapted to `t`, and a finite
family `r : R → n₀ → 𝔸ᶠ[E]` of representatives of `D.zeroTermLattice` modulo `Ô^{n₀}`,
`Z_f(vac)` is a nonzero multiple of `∑ a : R, ϱ_f(r a) vac₀`. -/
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
    exact mem_piIntegralAdeles.2
      (Matrix.mulVec_apply_mem (conjTranspose_apply_mem_integralAdeles hB)
        (mem_piIntegralAdeles.1 hz))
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
