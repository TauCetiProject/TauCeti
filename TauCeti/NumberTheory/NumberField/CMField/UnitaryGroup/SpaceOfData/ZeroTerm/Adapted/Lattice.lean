/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.Iwasawa
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Finite
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVacuum.Torsion
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.ParabolicAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index

/-!
# The zero-term lattice of an isotropic splitting

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces of signs `s` and `s₀`, and
`D = (k, l, ι)` a rational isotropic splitting of `V` over `V₀` along `p`, with finite adelic
frames `D.finiteSplitting.ι` and `D.finiteSplitting.k` in the coordinates of the lattices of `V`
and `V₀`. The **zero-term lattice** `D.zeroTermLattice`
(`TauCeti.IsotropicSplitting.zeroTermLattice`) is the subgroup of `𝔸_f^{n₀}` consisting of those `w`
for which `ι w + k b` lies in the standard lattice `Ôⁿ` for some `b ∈ 𝔸_f^p` — that is, the image of
`Ôⁿ ∩ I^⊥` in `I^⊥ / I`, where `I` is the isotropic subspace spanned by the columns of `k`.

If `g ∈ G_f(n₀)` is unitary and `B = ι g + k c` has integral entries, then `D.zeroTermLattice` is
`g Ô^{n₀}` (`TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff`). Using the Iwasawa decomposition
with an adapted factor
(`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`),
such a pair `(g, c)` always exists when `E` contains primitive fourth and seventh roots of unity,
so `D.zeroTermLattice` is the image of `Ô^{n₀}` under a finite unitary element
(`TauCeti.IsotropicSplitting.exists_zeroTermLattice_eq_map`), has finite index over its intersection
with `Ô^{n₀}` (`TauCeti.IsotropicSplitting.relIndex_zeroTermLattice_ne_zero`), is self-dual for the
self-dual additive character (`TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`),
and is determined by containing any unitary translate of `Ô^{n₀}`
(`TauCeti.IsotropicSplitting.zeroTermLattice_eq_map_of_le`).

For the finite zero term `Z_f` (`TauCeti.WeilData.finZeroTerm`) of a mixed-law family `T` at an
adapted point, `Z_f(vac)` is fixed by the finite Heisenberg operators of `D.zeroTermLattice`, hence
is a nonzero multiple of the sum of the translates of `vac₀` over any finite set of representatives
of `D.zeroTermLattice` modulo `Ô^{n₀}`
(`TauCeti.IsotropicSplitting.IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum`). Moreover, for any
integral lift `B = ι g + k c`, `Z_f(ϱ_f(y) vac)` is `0` or a root of unity times
`ϱ_f(g Bᴴ y) Z_f(vac)`
(`TauCeti.IsotropicSplitting.IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul`).

## Main definitions

* `TauCeti.IsotropicSplitting.zeroTermLattice`: the image of `Ôⁿ ∩ I^⊥` in `I^⊥ / I`.

## Main results

* `TauCeti.IsotropicSplitting.map_piIntegralAdeles_le_zeroTermLattice`,
  `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff`: an integral lift `B = ι g + k c` identifies
  `D.zeroTermLattice` with `g Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.exists_forall_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul`,
  `TauCeti.IsotropicSplitting.exists_zeroTermLattice_eq_map`: existence of an integral lift and of
  `g ∈ G_f(n₀)` with `D.zeroTermLattice = g Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.zeroTermLattice_eq_map_of_le`,
  `TauCeti.IsotropicSplitting.relIndex_zeroTermLattice_ne_zero`,
  `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_selfDualAddChar`: maximality, finite relative
  index and self-duality of `D.zeroTermLattice`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum`: vectors of
  `D.zeroTermLattice` fix `Z_f(vac)`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum`: `Z_f(vac)` as a
  nonzero multiple of the sum over coset representatives of `D.zeroTermLattice` modulo `Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul`: `Z_f` on a
  finite Heisenberg translate of the vacuum, through an integral lift `B = ι g + k c`.

## Provenance

Adapted from `New.Seesaw.zeroTermLattice`, `New.Seesaw.finFrameVector_zero`,
`New.Seesaw.finHeisenbergOp_zeroTermFin_vacElem`,
`New.Seesaw.conjTranspose_mulVec_iFin_add_isotropicBasisFin`,
`New.Seesaw.map_stdLattice_le_zeroTermLattice`, `New.Seesaw.mem_zeroTermLattice_iff`,
`New.Seesaw.exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul`,
`New.Seesaw.exists_zeroTermLattice_eq_map`, `New.Seesaw.mem_map_stdLattice_iff_selfDualAddChar`,
`New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`, `New.Seesaw.zeroTermLattice_eq_map_of_le`,
`New.Seesaw.relIndex_zeroTermLattice_ne_zero`, `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum` and
`New.Seesaw.exists_zeroTermFin_finHeisenbergOp_eq_smul` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC, and
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`). Here
`zeroTermLattice_eq_map_of_le` is proved directly from the subgroup property of
`integralAdelicUnitaryGroup` without invoking `WeilData`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- With `g = 1`, `t = 1` and no component along `l`, the finite frame vector is
`D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b`. -/
theorem finFrameVector_one_one_zero (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    D.finFrameVector 1 1 0 w b =
      D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b := by
  ext i
  simp only [finFrameVector_def, adelicFramesAt_snd, adelicFrames_snd_eq_fromCols_finiteSplitting,
    Prod.snd_one, frameScaling_one, Matrix.mul_one, inv_one, Subgroup.coe_one, Units.val_one,
    Matrix.one_mul, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fromCols_apply_inl, fromCols_apply_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_add, Pi.add_apply]
  rw [add_comm]

/-- The **zero-term lattice** of a splitting `D` of `V` over `V₀`: the image of `Ôⁿ ∩ I^⊥` in
`I^⊥ / I`, consisting of those `w ∈ 𝔸_f^{n₀}` for which `ι w + k b ∈ Ôⁿ` for some `b ∈ 𝔸_f^p`. -/
def zeroTermLattice : AddSubgroup (n₀ → 𝔸ᶠ[E]) where
  carrier := {w | ∃ b : p → 𝔸ᶠ[E],
    D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by rw [mulVec_add, mulVec_add, add_add_add_comm]; exact add_mem hb hb'⟩
  zero_mem' := ⟨0, by rw [mulVec_zero, mulVec_zero, add_zero]; exact zero_mem _⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by rw [mulVec_neg, mulVec_neg, ← neg_add]; exact neg_mem hb⟩

/-- Membership in `D.zeroTermLattice`: `w ∈ D.zeroTermLattice` iff `ι w + k b ∈ Ôⁿ` for some `b`. -/
@[simp]
theorem mem_zeroTermLattice {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∃ b : p → 𝔸ᶠ[E],
        D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n :=
  Iff.rfl

/-- For `B = ι g + k c` with `g ∈ G_f(n₀)`, the adjoint `Bᴴ` sends `ι w + k b` to `g⁻¹ • w`. -/
theorem conjTranspose_mulVec_finiteSplitting_ι_add_k {D : IsotropicSplitting V.gram V₀.gram p}
    {g : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    Bᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = g⁻¹ • w := by
  have hF := D.conjTranspose_mulVec_finFrameVector 1 1 0 w b
  rw [finFrameVector_one_one_zero, adelicFramesAt_snd, adelicFrames_snd_eq_fromCols_finiteSplitting,
    Prod.snd_one, frameScaling_one, Matrix.mul_one, inv_one, Subgroup.coe_one, Prod.snd_one,
    Units.val_one, Matrix.one_mul] at hF
  have h_ι : D.finiteSplitting.ιᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = w := by
    funext j
    simpa only [mulVec, dotProduct, conjTranspose_apply, fromCols_apply_inr, Sum.elim_inr] using
      congrFun hF (Sum.inr j)
  have h_k : D.finiteSplitting.kᴴ *ᵥ (D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b) = 0 := by
    funext j
    simpa only [mulVec, dotProduct, conjTranspose_apply, fromCols_apply_inl, fromCols_apply_inr,
      Sum.elim_inl, Sum.elim_inr] using congrFun hF (Sum.inl (Sum.inr j))
  have h_inv : (((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])ᴴ) =
      (((g⁻¹ : finiteAdelicUnitaryGroup E n₀) : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) := by
    rw [Subgroup.coe_inv, ← star_eq_conjTranspose,
      coe_inv_eq_star_of_mem_unitarySubgroup g.property]
  rw [hB, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, add_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, h_ι, h_k, mulVec_zero, add_zero, h_inv]
  rfl

/-- If `g ∈ G_f(n₀)` and `B = ι g + k c` has integral entries, then
`g Ô^{n₀} ≤ D.zeroTermLattice`. -/
theorem map_piIntegralAdeles_le_zeroTermLattice {D : IsotropicSplitting V.gram V₀.gram p}
    {g : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB_int : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) :
    (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) ≤
      D.zeroTermLattice := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  have hgx : (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) x =
      ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) *ᵥ x := rfl
  rw [hgx, mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← hB]
  exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem hB_int (mem_piIntegralAdeles.1 hx))

/-- If `g ∈ G_f(n₀)` and `B = ι g + k c` has integral entries, then `D.zeroTermLattice` is
`g Ô^{n₀}`: a vector `w` lies in it iff `g⁻¹ • w ∈ Ô^{n₀}`. -/
theorem mem_zeroTermLattice_iff {D : IsotropicSplitting V.gram V₀.gram p}
    {g : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB_int : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔ g⁻¹ • w ∈ piIntegralAdeles (𝓞 E) E n₀ := by
  constructor
  · rintro ⟨b, hb⟩
    rw [← conjTranspose_mulVec_finiteSplitting_ι_add_k hB w b]
    exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem
      (fun i j ↦ star_mem_integralAdeles_iff.2 (hB_int j i)) (mem_piIntegralAdeles.1 hb))
  · exact fun hw ↦
      map_piIntegralAdeles_le_zeroTermLattice hB hB_int ⟨g⁻¹ • w, hw, smul_inv_smul g w⟩

/-- **Existence of an integral lift.** When `E` contains primitive fourth and seventh roots of
unity, there are `g ∈ G_f(n₀)` and `c : Matrix p n₀ 𝔸_f` such that `ι g + k c` has integral
entries. -/
theorem exists_forall_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ (g : finiteAdelicUnitaryGroup E n₀) (c : Matrix p n₀ 𝔸ᶠ[E]),
      ∀ i j, (D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
        D.finiteSplitting.k * c) i j ∈ integralAdeles (𝓞 E) E := by
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  obtain ⟨c, z, a, g₀, h, hh, h_one⟩ :=
    D.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted h₄ h₇ hj 1 1
  have h_inv : D.adelicUnipotent hj c z * D.adelicLevi (a, g₀) = h⁻¹ :=
    eq_inv_of_mul_eq_one_left h_one.symm
  have h_factor : (((h⁻¹ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
        Matrix n n 𝔸ᶠ[E]) =
      ((D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 z.2 :
        GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
        ((D.finiteSplitting.levi (a.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
          (adelicUnitaryGroup.finitePart E s₀ g₀)) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) := by
    rw [← h_inv, Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd, adelicLevi_snd, Units.val_mul]
  have hι : (((h⁻¹ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
        Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.ι =
      D.finiteSplitting.ι *
          ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
        D.finiteSplitting.k *
          (c.2ᴴ *
            ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
    rw [h_factor, Matrix.mul_assoc, levi_mul_ι, ← Matrix.mul_assoc, unipotent_mul_ι, Matrix.mul_one,
      MulEquiv.subgroupCongr_apply, Matrix.add_mul, Matrix.mul_assoc]
  refine ⟨adelicUnitaryGroup.finitePart E s₀ g₀,
    c.2ᴴ * ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]),
    fun i k ↦ ?_⟩
  rw [← hι]
  have hh_int := (isAdapted_iff.1 hh).mem_integralAdeles i (Sum.inr k)
  simpa only [adelicFramesAt_snd, Prod.snd_one, frameScaling_one, Matrix.mul_one,
    adelicFrames_snd_eq_fromCols_finiteSplitting, mul_fromCols, fromCols_apply_inr] using hh_int

/-- The zero-term lattice `D.zeroTermLattice` is the image of `Ô^{n₀}` under some `g ∈ G_f(n₀)`. -/
theorem exists_zeroTermLattice_eq_map {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ g : finiteAdelicUnitaryGroup E n₀,
      D.zeroTermLattice =
        (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) := by
  obtain ⟨g, c, hB⟩ := D.exists_forall_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul h₄ h₇
  refine ⟨g, le_antisymm (fun w hw ↦ ⟨g⁻¹ • w, (mem_zeroTermLattice_iff rfl hB).1 hw,
    smul_inv_smul g w⟩) (map_piIntegralAdeles_le_zeroTermLattice rfl hB)⟩

/-- If `D.zeroTermLattice` contains `g Ô^{n₀}` for some `g ∈ G_f(n₀)`, then they are equal. -/
theorem zeroTermLattice_eq_map_of_le {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {g : finiteAdelicUnitaryGroup E n₀}
    (h_le : (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) ≤
      D.zeroTermLattice) :
    D.zeroTermLattice =
      (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) := by
  obtain ⟨g₁, hg₁⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  rw [hg₁] at h_le ⊢
  have hmem : g₁⁻¹ * g ∈ integralAdelicUnitaryGroup E n₀ := by
    rw [mem_integralAdelicUnitaryGroup_iff]
    intro i j
    have hgj : g • (Pi.single j (1 : 𝔸ᶠ[E])) ∈
        (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g₁) :=
      h_le ⟨Pi.single j 1, mem_piIntegralAdeles.2 fun k ↦ by
        by_cases hk : k = j <;> simp [hk, zero_mem, one_mem], rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hgj
    have hmul : (g₁⁻¹ * g) • (Pi.single j (1 : 𝔸ᶠ[E])) = y := by
      rw [DistribSMul.toAddMonoidHom_apply] at hy_eq
      rw [mul_smul, ← hy_eq, inv_smul_smul]
    have hcol : ((g₁⁻¹ * g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) i j = y i := by
      simpa [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, mulVec_single] using
        congrFun hmul i
    exact hcol ▸ mem_piIntegralAdeles.1 hy i
  have hinv : g⁻¹ * g₁ ∈ integralAdelicUnitaryGroup E n₀ := by
    simpa [_root_.mul_inv_rev] using Subgroup.inv_mem _ hmem
  refine le_antisymm ?_ h_le
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(g⁻¹ * g₁) • x, ?_, by
    simp only [DistribSMul.toAddMonoidHom_apply, ← mul_smul, mul_inv_cancel_left]⟩
  exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem
    (mem_integralAdelicUnitaryGroup_iff.1 hinv) (mem_piIntegralAdeles.1 hx))

/-- The quotient `D.zeroTermLattice / (D.zeroTermLattice ∩ Ô^{n₀})` is finite: its relative index
is nonzero. -/
theorem relIndex_zeroTermLattice_ne_zero {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    (piIntegralAdeles (𝓞 E) E n₀).relIndex D.zeroTermLattice ≠ 0 := by
  obtain ⟨g, hg⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  rw [hg]
  have h_eq : (piIntegralAdeles (𝓞 E) E n₀).relIndex
      ((piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g)) =
      finiteAdelicUnitaryGroup.relIndexLattice g := by
    rw [finiteAdelicUnitaryGroup.relIndexLattice_def, ← AddSubgroup.relIndex_comap]
    rfl
  rw [h_eq]
  exact finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g

end IsotropicSplitting

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- For `g ∈ G_f(n)`, the lattice `g Ôⁿ` is self-dual for `W.selfDualAddChar`. -/
theorem mem_map_piIntegralAdeles_iff_selfDualAddChar (g : finiteAdelicUnitaryGroup E n)
    {w : n → 𝔸ᶠ[E]} :
    w ∈ (piIntegralAdeles (𝓞 E) E n).map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔
      ∀ x ∈ (piIntegralAdeles (𝓞 E) E n).map (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g),
        W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸ᶠ[E], g • v = w := MulAction.surjective g w
  have h_dot (y : n → 𝔸ᶠ[E]) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    have hg : (((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E])ᴴ) *
        ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = 1 := by
      rw [← star_eq_conjTranspose, ← coe_inv_eq_star_of_mem_unitarySubgroup g.property,
        Units.inv_mul]
    simp only [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hg, one_mulVec]
  have h_symm (y : n → 𝔸ᶠ[E]) :
      W.selfDualAddChar (star y ⬝ᵥ v) = 1 ↔ W.selfDualAddChar (star v ⬝ᵥ y) = 1 := by
    have hstar : star (star y ⬝ᵥ v) = star v ⬝ᵥ y := by
      simp [dotProduct, star_sum, star_mul', mul_comm]
    rw [← hstar, W.selfDualAddChar_star, AddChar.map_neg_eq_inv, inv_eq_one]
  have h_mem : g • v ∈ (piIntegralAdeles (𝓞 E) E n).map
      (DistribSMul.toAddMonoidHom (n → 𝔸ᶠ[E]) g) ↔ v ∈ piIntegralAdeles (𝓞 E) E n :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [h_mem, ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff]
  constructor
  · rintro hv _ ⟨y, hy, rfl⟩
    rw [DistribSMul.toAddMonoidHom_apply, h_dot, h_symm]
    exact hv y hy
  · intro hw y hy
    rw [← h_symm, ← h_dot y]
    exact hw (g • y) ⟨y, hy, rfl⟩

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} {Φ : CMType E} {W : WeilData Φ}

/-- `D.zeroTermLattice` is self-dual for `W.selfDualAddChar`. -/
theorem mem_zeroTermLattice_iff_selfDualAddChar {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∀ x ∈ D.zeroTermLattice, W.selfDualAddChar (star x ⬝ᵥ w) = 1 := by
  obtain ⟨g, hg⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  simpa only [hg] using W.mem_map_piIntegralAdeles_iff_selfDualAddChar g

variable {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
  {g : adelicUnitaryGroup E s} [DecidableEq (InfinitePlace E)]

/-- The finite Heisenberg operators of vectors in `D.zeroTermLattice` fix `Z_f(vac)`. -/
theorem IsMixedLaw.finHeisenbergOp_finZeroTerm_dataVacuum (hT : D.IsMixedLaw W T)
    {x : n₀ → 𝔸ᶠ[E]} (hx : x ∈ D.zeroTermLattice) :
    W.finHeisenbergOp s₀ x (W.finZeroTerm (T 0) g (W.dataVacuum s)) =
      W.finZeroTerm (T 0) g (W.dataVacuum s) := by
  obtain ⟨b, hb⟩ := hx
  rw [← hT.finZeroTerm_finHeisenbergOp_finFrameVector x b, finFrameVector_one_one_zero,
    W.finHeisenbergOp_dataVacuum s hb]

/-- **The finite zero term of the vacuum as a sum over coset representatives.** Let `T` have the
mixed law of `D`, `T_0 ≠ 0`, and let `g` be adapted to `t`. For any finite family `r : R → 𝔸_f^{n₀}`
of representatives of `D.zeroTermLattice` modulo `Ô^{n₀}`, there is `c ≠ 0` such that
`Z_f(vac) = c • ∑ a : R, ϱ_f(r a) vac₀`. -/
theorem IsAdapted.exists_finZeroTerm_dataVacuum_eq_sum {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hT : D.IsMixedLaw W T) (hg : D.IsAdapted g t)
    (hT0 : T 0 ≠ 0) {R : Type*} [Fintype R] {r : R → n₀ → 𝔸ᶠ[E]}
    (hr_mem : ∀ a : R, r a ∈ D.zeroTermLattice)
    (hr_rep : ∀ z ∈ D.zeroTermLattice, ∃! a : R, z - r a ∈ piIntegralAdeles (𝓞 E) E n₀) :
    ∃ c ≠ (0 : ℂ), W.finZeroTerm (T 0) g (W.dataVacuum s) =
      c • ∑ a : R, W.finHeisenbergOp s₀ (r a) (W.dataVacuum s₀) := by
  obtain ⟨γ, hγ⟩ := D.exists_zeroTermLattice_eq_map h₄ h₇
  obtain ⟨C, hC⟩ := W.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum h₄ h₇ (g := γ)
    (hg.finZeroTerm_mem_finitePart h₄ h₇ hT (W.dataVacuum_mem_finitePart s))
    fun x hx ↦ hT.finHeisenbergOp_finZeroTerm_dataVacuum (hγ.ge ⟨x, hx, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC0 ↦
    hg.finZeroTerm_dataVacuum_ne_zero h₄ h₇ hT hT0 (by rw [hC, hC0, zero_smul])
  rw [hγ] at hr_mem hr_rep
  have hsum := W.dataWeilRep_ofFinite_dataVacuum_eq_sum (s := s₀) h₄ h₇ γ hr_mem hr_rep
  have hmul_ne : W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (W.finMultiplier_ne_zero _)
      (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero _))))
  exact ⟨C * (W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E]) /
      ((‖W.finMultiplier (γ : GL n₀ 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ)),
    mul_ne_zero hC_ne hmul_ne, by rw [hC, hsum, mul_smul]⟩

/-- **The finite zero term on a translate of the vacuum.** Let `T` have the mixed law of `D`, let
`γ ∈ G_f(n₀)` and let `B = ι γ + k c` have integral entries. Then `Z_f(ϱ_f(y) vac)` is `0` or a
root of unity times `ϱ_f(γ (Bᴴ y)) (Z_f(vac))`. -/
theorem IsMixedLaw.exists_finZeroTerm_finHeisenbergOp_eq_smul (hT : D.IsMixedLaw W T)
    {γ : finiteAdelicUnitaryGroup E n₀} {c : Matrix p n₀ 𝔸ᶠ[E]} {B : Matrix n n₀ 𝔸ᶠ[E]}
    (hB : B = D.finiteSplitting.ι * ((γ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * c)
    (hB_int : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) (y : n → 𝔸ᶠ[E]) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) =
        ζ • W.finHeisenbergOp s₀ (γ • (Bᴴ *ᵥ y))
          (W.finZeroTerm (T 0) g (W.dataVacuum s)) := by
  by_cases h0 : W.finZeroTerm (T 0) g (W.finHeisenbergOp s y (W.dataVacuum s)) = 0
  · exact ⟨0, Or.inl rfl, by rw [h0, zero_smul]⟩
  obtain ⟨z, hz, w, b, rfl⟩ := hT.exists_eq_finFrameVector_add_of_finZeroTerm_ne_zero h0
  have hshift := W.finHeisenbergOp_dataVacuum_eq_smul_add s (D.finFrameVector 1 1 0 w b + z)
    (neg_mem hz)
  set ζ₁ : ℂ := ((W.semichar (D.finFrameVector 1 1 0 w b + z) * W.semichar (-z) /
    W.semichar (D.finFrameVector 1 1 0 w b + z + -z) : Circle) *
    W.finiteDatum n (D.finFrameVector 1 1 0 w b + z) (-z) : ℂ)
  have hζ₁ : IsOfFinOrder ζ₁ := W.isOfFinOrder_finHeisenbergOp_scalar _ _
  have hclass : W.finZeroTerm (T 0) g
      (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b + z) (W.dataVacuum s)) =
      ζ₁ • W.finZeroTerm (T 0) g
        (W.finHeisenbergOp s (D.finFrameVector 1 1 0 w b) (W.dataVacuum s)) := by
    rw [hshift, add_neg_cancel_right, map_smul]
  rw [hT.finZeroTerm_finHeisenbergOp_finFrameVector] at hclass
  let x : n₀ → 𝔸ᶠ[E] := γ • (Bᴴ *ᵥ z)
  have hx : x ∈ D.zeroTermLattice := by
    rw [mem_zeroTermLattice_iff hB hB_int, inv_smul_smul]
    exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem
      (fun i j ↦ star_mem_integralAdeles_iff.2 (hB_int j i)) (mem_piIntegralAdeles.1 hz))
  have hsum : γ • (Bᴴ *ᵥ (D.finFrameVector 1 1 0 w b + z)) = w + x := by
    rw [mulVec_add, finFrameVector_one_one_zero,
      conjTranspose_mulVec_finiteSplitting_ι_add_k hB w b, smul_add, smul_inv_smul]
  have hcomp := W.finHeisenbergOp_finHeisenbergOp s₀ w x (W.finZeroTerm (T 0) g (W.dataVacuum s))
  rw [hT.finHeisenbergOp_finZeroTerm_dataVacuum hx] at hcomp
  set ζ₂ : ℂ := ((W.semichar w * W.semichar x / W.semichar (w + x) : Circle) *
    W.finiteDatum n₀ w x : ℂ)
  have hζ₂ : IsOfFinOrder ζ₂ := W.isOfFinOrder_finHeisenbergOp_scalar w x
  refine ⟨ζ₁ * ζ₂, Or.inr (hζ₁.mul hζ₂), ?_⟩
  rw [hclass, hsum, hcomp, smul_smul]

end IsotropicSplitting

end TauCeti
