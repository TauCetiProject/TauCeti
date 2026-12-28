/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Orthogonal
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.Iwasawa
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The zero-term lattice of an isotropic splitting

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces of signs `s` and `s₀`, and
`D = (k, l, ι)` a rational isotropic splitting of `V` over `V₀` along `p`, with finite adelic
frames `D.finiteSplitting.ι` and `D.finiteSplitting.k` in the coordinates of the lattices of `V`
and `V₀`. The **zero-term lattice** `D.zeroTermLattice`
(`TauCeti.IsotropicSplitting.zeroTermLattice`) is the subgroup of `𝔸_f^{n₀}` consisting of those `w`
for which `ι w + k b` lies in the standard lattice `Ôⁿ` for some `b ∈ 𝔸_f^p` — that is, the image of
`Ôⁿ ∩ I^⊥` in `I^⊥ / I`, where `I` is the isotropic subspace spanned by the columns of `k`.

The lattice has finite index over its intersection with `Ô^{n₀}` and is its own hermitian dual, and
it equals `g Ô^{n₀}` as soon as it contains it, for `g ∈ G_f(n₀)` unitary. If `B = ι g + k c` has
integral entries, then `D.zeroTermLattice` is `g Ô^{n₀}`. When `E` contains primitive fourth and
seventh roots of unity, such a pair `(g, c)` exists by the Iwasawa decomposition with an adapted
factor (`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`).

## Main definitions

* `TauCeti.IsotropicSplitting.zeroTermLattice`: the image of `Ôⁿ ∩ I^⊥` in `I^⊥ / I`.

## Main results

* `TauCeti.IsotropicSplitting.map_piIntegralAdeles_le_zeroTermLattice`,
  `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff`: an integral lift `B = ι g + k c` identifies
  `D.zeroTermLattice` with `g Ô^{n₀}`.
* `TauCeti.IsotropicSplitting.zeroTermLattice_eq_map_of_le`: if `D.zeroTermLattice` contains
  `g Ô^{n₀}`, it equals it.
* `TauCeti.IsotropicSplitting.relIndex_zeroTermLattice_ne_zero`: `D.zeroTermLattice ∩ Ô^{n₀}` has
  finite index in `D.zeroTermLattice`.
* `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_forall_star_dotProduct_mem`:
  `D.zeroTermLattice` is its own dual for the hermitian pairing `x* w` with values in `Ô`.
* `TauCeti.IsotropicSplitting.exists_forall_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul`,
  `TauCeti.IsotropicSplitting.exists_zeroTermLattice_eq_map`: existence of an integral lift and of
  `g ∈ G_f(n₀)` with `D.zeroTermLattice = g Ô^{n₀}`, when `E` contains primitive fourth and seventh
  roots of unity.

## Provenance

Adapted from `New.Seesaw.zeroTermLattice`, `New.Seesaw.map_stdLattice_le_zeroTermLattice`,
`New.Seesaw.mem_zeroTermLattice_iff`,
`New.Seesaw.exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul`,
`New.Seesaw.exists_zeroTermLattice_eq_map`, `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
`New.Seesaw.zeroTermLattice_eq_map_of_le` and `New.Seesaw.relIndex_zeroTermLattice_ne_zero` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC, and
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`). Here maximality,
finite relative index and self-duality are proved without the Iwasawa decomposition, hence without
roots of unity in `E`, and self-duality is stated for the hermitian pairing itself.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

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
  rw [DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec,
    mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← hB]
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
      (conjTranspose_apply_mem_integralAdeles hB_int) (mem_piIntegralAdeles.1 hb))
  · exact fun hw ↦
      map_piIntegralAdeles_le_zeroTermLattice hB hB_int ⟨g⁻¹ • w, hw, smul_inv_smul g w⟩

/-- If `D.zeroTermLattice` contains `g Ô^{n₀}` for some `g ∈ G_f(n₀)`, then they are equal. -/
theorem zeroTermLattice_eq_map_of_le {g : finiteAdelicUnitaryGroup E n₀}
    (h_le : (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) ≤
      D.zeroTermLattice) :
    D.zeroTermLattice =
      (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) := by
  -- Lifts of the vectors `g eⱼ` are the columns of an integral `ι g + k c`.
  have h_lift (j : n₀) : ∃ b : p → 𝔸ᶠ[E], D.finiteSplitting.ι *ᵥ (g • Pi.single j 1) +
      D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n :=
    h_le ⟨Pi.single j 1, mem_piIntegralAdeles.2 fun k ↦ by
      by_cases hk : k = j <;> simp [hk], DistribSMul.toAddMonoidHom_apply _ _ _⟩
  choose b hb using h_lift
  have hB (i : n) (j : n₀) : (D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * (Matrix.of b)ᵀ) i j ∈ integralAdeles (𝓞 E) E := by
    have h := mem_piIntegralAdeles.1 (hb j) i
    rwa [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, mulVec_mulVec, mulVec_single_one] at h
  exact le_antisymm (fun w hw ↦ ⟨g⁻¹ • w, (mem_zeroTermLattice_iff rfl hB).1 hw,
    smul_inv_smul g w⟩) h_le

/-- The quotient `D.zeroTermLattice / (D.zeroTermLattice ∩ Ô^{n₀})` is finite: its relative index
is nonzero. -/
theorem relIndex_zeroTermLattice_ne_zero :
    (piIntegralAdeles (𝓞 E) E n₀).relIndex D.zeroTermLattice ≠ 0 := by
  -- As `ιᴴ (ι w + k b) = w`, the lattice lies in the compact subgroup `ιᴴ Ôⁿ`.
  have h_le : D.zeroTermLattice ≤
      (piIntegralAdeles (𝓞 E) E n).map D.finiteSplitting.ιᴴ.mulVecLin.toAddMonoidHom := by
    rintro w ⟨b, hb⟩
    refine ⟨_, hb, ?_⟩
    have h := conjTranspose_mulVec_finiteSplitting_ι_add_k (D := D) (g := 1) (c := 0)
      (B := D.finiteSplitting.ι) (by simp) w b
    rwa [inv_one, one_smul] at h
  refine mt (AddSubgroup.relIndex_eq_zero_of_le_right h_le)
    (AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact (isOpen_piIntegralAdeles _ _ _) ?_)
  rw [AddSubgroup.coe_map, coe_piIntegralAdeles]
  exact (isCompact_univ_pi fun _ ↦ isCompact_integralAdeles (R := 𝓞 E) (K := E)).image
    (continuous_const.matrix_mulVec continuous_id)

/-- **`D.zeroTermLattice` is its own hermitian dual**: `w` lies in it if and only if `x* w ∈ Ô` for
every `x` in it. -/
theorem mem_zeroTermLattice_iff_forall_star_dotProduct_mem {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔ ∀ x ∈ D.zeroTermLattice, star x ⬝ᵥ w ∈ integralAdeles (𝓞 E) E := by
  constructor
  · rintro ⟨b, hb⟩ x ⟨c, hc⟩
    rw [← finFrameVector_one_one_zero] at hb hc
    have h := D.star_finFrameVector_dotProduct 1 1 0 x c 0 w b
    rw [star_zero, zero_dotProduct, dotProduct_zero, zero_add, zero_add] at h
    rw [← h]
    exact dotProduct_mem (forall_star_apply_mem_integralAdeles_iff.2 (mem_piIntegralAdeles.1 hc))
      (mem_piIntegralAdeles.1 hb)
  intro hw
  set S := D.finiteSplitting
  -- `X = (ι, k)` has a left inverse, so `X U` is primitive for some invertible `U`.
  have hL : fromRows S.ιᴴ S.lᴴ * fromCols S.ι S.k = 1 := by
    have h_ιι := S.gram_ιι
    have h_ιk := S.gram_ιk
    have h_lι := S.gram_lι
    have h_lk := S.gram_lk
    rw [Matrix.mul_one] at h_ιι h_ιk h_lι h_lk
    rw [fromRows_mul_fromCols, h_ιι, h_ιk, h_lι, h_lk, fromBlocks_one]
  obtain ⟨U, -, Y, M, hMY, hXU⟩ := Subring.IsValuationPair.exists_blockTriangular_mul_eq_map
    (isValuationPair_integralAdeles (𝓞 E) E) (fun _ : n₀ ⊕ p ↦ (0 : ℕ)) hL
  -- The `n₀`-parts of the columns of `U` lie in the lattice, so `Uᴴ (w, 0)` is integral.
  have hU (j : n₀ ⊕ p) :
      ((U : Matrix (n₀ ⊕ p) (n₀ ⊕ p) 𝔸ᶠ[E])ᴴ *ᵥ Sum.elim w 0) j ∈ integralAdeles (𝓞 E) E := by
    set u := (U : Matrix (n₀ ⊕ p) (n₀ ⊕ p) 𝔸ᶠ[E]) *ᵥ Pi.single j 1 with hu
    have hXu := (Subring.forall_mulVec_mem_iff_exists_eq_mulVec hMY hXU u).2
      ⟨Pi.single j 1, fun k ↦ by by_cases hk : k = j <;> simp [hk, zero_mem, one_mem], hu⟩
    rw [← Sum.elim_comp_inl_inr u, fromCols_mulVec_sumElim] at hXu
    have h := hw _ ⟨u ∘ .inr, mem_piIntegralAdeles.2 hXu⟩
    have h_dot : star u ⬝ᵥ Sum.elim w 0 = star (u ∘ Sum.inl) ⬝ᵥ w := by
      simp [dotProduct, Fintype.sum_sum_type]
    rwa [← h_dot, hu, star_mulVec, ← dotProduct_mulVec, ← Pi.single_star, star_one,
      single_one_dotProduct] at h
  -- Hence `(w, 0) = Xᴴ z` for an integral `z`: it is orthogonal to `k` and lifts `w`.
  obtain ⟨z, hz, hXz⟩ := Subring.exists_forall_mem_conjTranspose_mulVec_eq
    (fun x hx ↦ star_mem_integralAdeles_iff.2 hx) hMY hXU hU
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec, Sum.elim_eq_iff] at hXz
  have h_orth := S.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_of_orthogonal (y := z)
    fun a ↦ by rw [one_mulVec, star_mulVec, ← dotProduct_mulVec, hXz.2, dotProduct_zero]
  have h_ι := S.conjTranspose_ι_mul
  rw [Matrix.mul_one, Matrix.one_mul] at h_ι
  rw [← h_ι, hXz.1, add_comm] at h_orth
  exact ⟨S.kCoord *ᵥ z, by rw [h_orth]; exact mem_piIntegralAdeles.2 hz⟩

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

end TauCeti.IsotropicSplitting
