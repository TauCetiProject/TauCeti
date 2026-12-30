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
frames `ι_f = D.finiteSplitting.ι` and `k_f = D.finiteSplitting.k` in the coordinates of the
lattices of `V` and `V₀`. The **zero-term lattice** `D.zeroTermLattice`
(`TauCeti.IsotropicSplitting.zeroTermLattice`) is the subgroup of `𝔸_f^{n₀}` consisting of those `w`
for which `ι_f w + k_f b` lies in the standard lattice `Ôⁿ` for some `b ∈ 𝔸_f^p` — that is, the
image of `Ôⁿ ∩ I^⊥` in `I^⊥ / I`, where `I` is the isotropic subspace spanned by the columns of
`k_f`.

The lattice has finite index over its intersection with `Ô^{n₀}` and is its own hermitian dual, and
it equals `g Ô^{n₀}` as soon as it contains it, for `g ∈ G_f(n₀)` unitary. If `B = ι_f g + k_f c`
has integral entries, then `D.zeroTermLattice` is `g Ô^{n₀}`. When `E` contains primitive fourth
and seventh roots of unity, such a pair `(g, c)` exists by the Iwasawa decomposition with an adapted
factor (`TauCeti.IsotropicSplitting.exists_eq_adelicUnipotent_mul_adelicLevi_mul_isAdapted`).

## Main definitions

* `TauCeti.IsotropicSplitting.zeroTermLattice`: the image of `Ôⁿ ∩ I^⊥` in `I^⊥ / I`.

## Main results

* `TauCeti.IsotropicSplitting.map_piIntegralAdeles_le_zeroTermLattice`,
  `TauCeti.IsotropicSplitting.mem_zeroTermLattice_iff_inv_smul_mem_piIntegralAdeles`: an integral
  lift `B = ι_f g + k_f c` identifies `D.zeroTermLattice` with `g Ô^{n₀}`.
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
`I^⊥ / I`, consisting of those `w ∈ 𝔸_f^{n₀}` for which `ι_f w + k_f b ∈ Ôⁿ` for some
`b ∈ 𝔸_f^p`, where `ι_f = D.finiteSplitting.ι` and `k_f = D.finiteSplitting.k`. -/
def zeroTermLattice : AddSubgroup (n₀ → 𝔸ᶠ[E]) where
  carrier := {w | ∃ b : p → 𝔸ᶠ[E],
    D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by rw [mulVec_add, mulVec_add, add_add_add_comm]; exact add_mem hb hb'⟩
  zero_mem' := ⟨0, by rw [mulVec_zero, mulVec_zero, add_zero]; exact zero_mem _⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by rw [mulVec_neg, mulVec_neg, ← neg_add]; exact neg_mem hb⟩

/-- Membership in `D.zeroTermLattice`: `w ∈ D.zeroTermLattice` iff `ι_f w + k_f b ∈ Ôⁿ` for
some `b`. -/
@[simp]
theorem mem_zeroTermLattice {w : n₀ → 𝔸ᶠ[E]} :
    w ∈ D.zeroTermLattice ↔
      ∃ b : p → 𝔸ᶠ[E],
        D.finiteSplitting.ι *ᵥ w + D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n :=
  Iff.rfl

/-- `D.zeroTermLattice` is closed under scalar multiplication by `Ô`. -/
theorem smul_mem_zeroTermLattice {D : IsotropicSplitting V.gram V₀.gram p}
    {u : 𝔸ᶠ[E]} {x : n₀ → 𝔸ᶠ[E]}
    (hu : u ∈ integralAdeles (𝓞 E) E) (hx : x ∈ D.zeroTermLattice) :
    u • x ∈ D.zeroTermLattice := by
  obtain ⟨b, hb⟩ := hx
  refine ⟨u • b, mem_piIntegralAdeles.2 fun i ↦ ?_⟩
  rw [mulVec_smul, mulVec_smul, ← smul_add]
  exact mul_mem hu (mem_piIntegralAdeles.1 hb i)

/-- If `g : Matrix n₀ m 𝔸ᶠ[E]`, `c : Matrix p m 𝔸ᶠ[E]` and `B = ι_f g + k_f c` has integral
entries, then `g Ôᵐ ≤ D.zeroTermLattice`. -/
theorem map_piIntegralAdeles_le_zeroTermLattice {D : IsotropicSplitting V.gram V₀.gram p}
    {m : Type*} [Fintype m] {g : Matrix n₀ m 𝔸ᶠ[E]} {c : Matrix p m 𝔸ᶠ[E]}
    {B : Matrix n m 𝔸ᶠ[E]} (hB : B = D.finiteSplitting.ι * g + D.finiteSplitting.k * c)
    (hB_int : ∀ i j, B i j ∈ integralAdeles (𝓞 E) E) :
    (piIntegralAdeles (𝓞 E) E m).map g.mulVecLin.toAddMonoidHom ≤ D.zeroTermLattice := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  rw [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
    ← add_mulVec, ← hB]
  exact mem_piIntegralAdeles.2 (Matrix.mulVec_apply_mem hB_int (mem_piIntegralAdeles.1 hx))

/-- If `g ∈ G_f(n₀)` and `B = ι_f g + k_f c` has integral entries, then `D.zeroTermLattice` is
`g Ô^{n₀}`: a vector `w` lies in it iff `g⁻¹ • w ∈ Ô^{n₀}`. -/
theorem mem_zeroTermLattice_iff_inv_smul_mem_piIntegralAdeles
    {D : IsotropicSplitting V.gram V₀.gram p}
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
  · exact fun hw ↦ map_piIntegralAdeles_le_zeroTermLattice hB hB_int ⟨g⁻¹ • w, hw, by
      rw [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, ← smul_eq_mulVec, ← Units.smul_def,
        ← Subgroup.smul_def, smul_inv_smul]⟩

/-- If `D.zeroTermLattice` contains `g Ô^{n₀}` for some `g ∈ G_f(n₀)`, then they are equal. -/
theorem zeroTermLattice_eq_map_of_le {g : finiteAdelicUnitaryGroup E n₀}
    (h_le : (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) ≤
      D.zeroTermLattice) :
    D.zeroTermLattice =
      (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) := by
  -- Lifts of the vectors `g eⱼ` are the columns of an integral `ι_f g + k_f c`.
  have h_lift (j : n₀) : ∃ b : p → 𝔸ᶠ[E], D.finiteSplitting.ι *ᵥ (g • Pi.single j 1) +
      D.finiteSplitting.k *ᵥ b ∈ piIntegralAdeles (𝓞 E) E n :=
    h_le ⟨Pi.single j 1, mem_piIntegralAdeles.2 fun k ↦ by
      by_cases hk : k = j <;> simp [hk], DistribSMul.toAddMonoidHom_apply _ _ _⟩
  choose b hb using h_lift
  have hB (i : n) (j : n₀) : (D.finiteSplitting.ι * ((g : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
      D.finiteSplitting.k * (Matrix.of b)ᵀ) i j ∈ integralAdeles (𝓞 E) E := by
    have h := mem_piIntegralAdeles.1 (hb j) i
    rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, mulVec_single_one] at h
    rw [← col_apply (D.finiteSplitting.ι * _ + _), col_add, Pi.add_apply, col_mul_eq_mulVec_col,
      col_mul_eq_mulVec_col, col_transpose, row_of]
    exact h
  exact le_antisymm (fun w hw ↦ ⟨g⁻¹ • w,
    (mem_zeroTermLattice_iff_inv_smul_mem_piIntegralAdeles rfl hB).1 hw, smul_inv_smul g w⟩) h_le

/-- The quotient `D.zeroTermLattice / (D.zeroTermLattice ∩ Ô^{n₀})` is finite: its relative index
is nonzero. -/
theorem relIndex_zeroTermLattice_ne_zero :
    (piIntegralAdeles (𝓞 E) E n₀).relIndex D.zeroTermLattice ≠ 0 := by
  -- As `ι_fᴴ (ι_f w + k_f b) = w`, the lattice lies in the compact subgroup `ι_fᴴ Ôⁿ`.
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
  -- `X = (ι_f, k_f)` has a left inverse, so `X U` is primitive for some invertible `U`.
  have hL : fromRows S.ιCoord S.kCoord * fromCols S.ι S.k = 1 := by
    rw [fromRows_mul_fromCols]
    simp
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
  -- Hence `(w, 0) = Xᴴ z` for an integral `z`: it is orthogonal to `k_f` and lifts `w`.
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
unity, there are `g ∈ G_f(n₀)` and `c : Matrix p n₀ 𝔸_f` such that `ι_f g + k_f c` has integral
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
  have hι : (((h⁻¹ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
        Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.ι =
      D.finiteSplitting.ι *
          ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]) +
        D.finiteSplitting.k *
          (c.2ᴴ *
            ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
    rw [← h_inv, D.adelicUnipotent_mul_adelicLevi_snd_mul_finiteSplitting_ι,
      ← adelicUnitaryGroup.coe_finitePart, Matrix.add_mul, Matrix.mul_assoc]
  refine ⟨adelicUnitaryGroup.finitePart E s₀ g₀,
    c.2ᴴ * ((adelicUnitaryGroup.finitePart E s₀ g₀ : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ 𝔸ᶠ[E]),
    fun i k ↦ ?_⟩
  rw [← hι]
  have hh_int := (isAdapted_iff.1 hh).mem_integralAdeles i (Sum.inr k)
  simpa only [adelicFramesAt_snd, Prod.snd_one, frameScaling_one, Matrix.mul_one,
    adelicFrames_snd_eq_fromCols_finiteSplitting, mul_fromCols, fromCols_apply_inr] using hh_int

/-- When `E` contains primitive fourth and seventh roots of unity, `D.zeroTermLattice` is the
image of `Ô^{n₀}` under some `g ∈ G_f(n₀)`. -/
theorem exists_zeroTermLattice_eq_map {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) :
    ∃ g : finiteAdelicUnitaryGroup E n₀,
      D.zeroTermLattice =
        (piIntegralAdeles (𝓞 E) E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸ᶠ[E]) g) := by
  obtain ⟨g, c, hB⟩ := D.exists_forall_mem_integralAdeles_finiteSplitting_ι_mul_add_k_mul h₄ h₇
  exact ⟨g, D.zeroTermLattice_eq_map_of_le fun _ ⟨x, hx, hgx⟩ ↦
    map_piIntegralAdeles_le_zeroTermLattice rfl hB ⟨x, hx, by
      simpa only [DistribSMul.toAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec] using hgx⟩⟩

end TauCeti.IsotropicSplitting
