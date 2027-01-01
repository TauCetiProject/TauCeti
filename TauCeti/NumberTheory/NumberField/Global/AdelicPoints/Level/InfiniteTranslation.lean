/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient

/-!
# Right translation of level quotients by the infinite points

Let `X_{U,K_∞} = G(K)\G(𝔸_K)/K_∞U` be the level quotient
`TauCeti.AdelicPoints.LevelQuotient U K_∞`. Right multiplication by an infinite point
`h ∈ G(K_∞)` commutes with the level `U` and conjugates the archimedean level, so it induces a
homeomorphism `X_{U,h K_∞ h⁻¹} ≃ X_{U,K_∞}`, `[x] ↦ [x h]`. It commutes with the level maps and
with the Hecke translations by finite adelic points, and it does not change the class in
`G(K)\G(𝔸_{K,f})/U`.

When `K_∞` is normal in `G(K_∞)`, for instance trivial or central, these translations are a
continuous right action of `G(K_∞)` on `X_{U,K_∞}`. It is stated as a left action of the opposite
group `G(K_∞)ᵐᵒᵖ`.

## Main declarations

* `TauCeti.AdelicPoints.LevelQuotient.translateInfinite`: the translation
  `X_{U,h K_∞ h⁻¹} ≃ₜ X_{U,K_∞}`, with `TauCeti.AdelicPoints.LevelQuotient.translateInfinite_one`
  and `TauCeti.AdelicPoints.LevelQuotient.translateInfinite_trans`.
* `TauCeti.AdelicPoints.LevelQuotient.op_smul_mk`: `[x] · h = [x h]` for the right action of
  `G(K_∞)` on `X_{U,K_∞}` for normal `K_∞`. The level maps and the Hecke translations are
  equivariant (`TauCeti.AdelicPoints.LevelQuotient.levelMap_op_smul`,
  `TauCeti.AdelicPoints.LevelQuotient.translate_op_smul`).

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §2, pp. 11–13.
-/

public section

open IsDedekindDomain MulOpposite

namespace TauCeti.AdelicPoints.LevelQuotient

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {U U' : Subgroup (FiniteAdelicPoints R K H)} {Kinf Kinf' Kinf'' : Subgroup (InfinitePoints K H)}

/-! ### Translation by an infinite point -/

/-- **Right translation by an infinite point** `h`: the homeomorphism `X_{U,K_∞'} ≃ X_{U,K_∞}`,
`[x] ↦ [x h]`, for `K_∞' = h K_∞ h⁻¹` (given on elements, so that no particular form of the
conjugate subgroup is fixed), where `h` is viewed as an adelic point with trivial finite
component. -/
noncomputable def translateInfinite (h : InfinitePoints K H)
    (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) : LevelQuotient U Kinf' ≃ₜ LevelQuotient U Kinf :=
  DoubleCoset.quotientMulRightHomeomorph _ (infiniteEmbed R K H h) fun _ ↦ by simp [hh]

/-- The translation by `h` sends the class of `x` to the class of `x h`. -/
@[simp]
theorem translateInfinite_mk (h : InfinitePoints K H) (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf)
    (x : AdelicPoints R K H) :
    translateInfinite h hh (mk U Kinf' x) = mk U Kinf (x * infiniteEmbed R K H h) := by
  rw [mk_def, mk_def, translateInfinite, DoubleCoset.quotientMulRightHomeomorph_apply_mk]

/-- The inverse of the translation by `h` sends the class of `x` to the class of `x h⁻¹`. -/
@[simp]
theorem translateInfinite_symm_mk (h : InfinitePoints K H)
    (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) (x : AdelicPoints R K H) :
    (translateInfinite h hh).symm (mk U Kinf x) = mk U Kinf' (x * (infiniteEmbed R K H h)⁻¹) := by
  rw [mk_def, mk_def, translateInfinite, DoubleCoset.quotientMulRightHomeomorph_symm_apply_mk]

/-- The translation by `1` is the identity. -/
@[simp]
theorem translateInfinite_one (h : ∀ k, k ∈ Kinf ↔ 1⁻¹ * k * 1 ∈ Kinf) :
    translateInfinite 1 h = Homeomorph.refl (LevelQuotient U Kinf) := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-- Translating by `g` and then by `h` is translating by `g h`. -/
theorem translateInfinite_trans {g h : InfinitePoints K H}
    (hg : ∀ k, k ∈ Kinf'' ↔ g⁻¹ * k * g ∈ Kinf') (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) :
    (translateInfinite (U := U) g hg).trans (translateInfinite h hh) =
      translateInfinite (g * h) fun k ↦ (hg k).trans <| (hh _).trans <| by
        simp only [mul_inv_rev, mul_assoc] := by
  ext q
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp [mul_assoc]

/-- Translations by infinite points commute with level maps. -/
theorem translateInfinite_levelMap {h : InfinitePoints K H}
    {L L' : Subgroup (InfinitePoints K H)} (hU : U' ≤ U) (hL : L' ≤ L) (hK : Kinf' ≤ Kinf)
    (hh : ∀ k, k ∈ L ↔ h⁻¹ * k * h ∈ Kinf) (hh' : ∀ k, k ∈ L' ↔ h⁻¹ * k * h ∈ Kinf')
    (q : LevelQuotient U' L') :
    translateInfinite h hh (levelMap hU hL q) = levelMap hU hK (translateInfinite h hh' q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp only [levelMap_mk, translateInfinite_mk]

/-- Translations by infinite points commute with the Hecke translations by finite adelic
points. -/
theorem translateInfinite_translate {h : InfinitePoints K H} {g : FiniteAdelicPoints R K H}
    (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U)
    (q : LevelQuotient U' Kinf') :
    translateInfinite h hh (translate g hg q) = translate g hg (translateInfinite h hh q) := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp only [translate_mk, translateInfinite_mk, mul_assoc,
    (commute_infiniteEmbed_finiteEmbed h g).eq]

/-- Translation by an infinite point preserves the class in `G(K)\G(𝔸_{K,f})/U`. -/
@[simp]
theorem toClassSet_translateInfinite (h : InfinitePoints K H)
    (hh : ∀ k, k ∈ Kinf' ↔ h⁻¹ * k * h ∈ Kinf) (q : LevelQuotient U Kinf') :
    toClassSet U Kinf (translateInfinite h hh q) = toClassSet U Kinf' q := by
  obtain ⟨x, rfl⟩ := mk_surjective _ _ q
  simp

/-! ### The right action for a normal archimedean level -/

section Normal

variable [Kinf.Normal]

/-- For normal `K_∞`, an infinite point translates the points of `X_{U,K_∞}` on the right. -/
noncomputable instance : SMul (InfinitePoints K H)ᵐᵒᵖ (LevelQuotient U Kinf) where
  smul h := translateInfinite h.unop fun _ ↦ by
    rw [Subgroup.Normal.mem_comm_iff ‹_›, mul_inv_cancel_left]

/-- The action of an infinite point `h` is the translation by `h`. -/
theorem op_smul_eq_translateInfinite (h : (InfinitePoints K H)ᵐᵒᵖ) (q : LevelQuotient U Kinf) :
    h • q = translateInfinite h.unop (fun _ ↦ by
      rw [Subgroup.Normal.mem_comm_iff ‹_›, mul_inv_cancel_left]) q :=
  (rfl)

/-- An infinite point `h` sends the class of `x` to the class of `x h`. -/
@[simp]
theorem op_smul_mk (h : (InfinitePoints K H)ᵐᵒᵖ) (x : AdelicPoints R K H) :
    h • mk U Kinf x = mk U Kinf (x * infiniteEmbed R K H h.unop) := by
  rw [op_smul_eq_translateInfinite, translateInfinite_mk]

/-- The action of `G(K_∞)` preserves the class in `G(K)\G(𝔸_{K,f})/U`. -/
@[simp]
theorem toClassSet_op_smul (h : (InfinitePoints K H)ᵐᵒᵖ) (q : LevelQuotient U Kinf) :
    toClassSet U Kinf (h • q) = toClassSet U Kinf q := by
  rw [op_smul_eq_translateInfinite, toClassSet_translateInfinite]

/-- Level maps between normal archimedean levels are equivariant for the action of `G(K_∞)`. -/
theorem levelMap_op_smul [Kinf'.Normal] (hU : U' ≤ U) (hK : Kinf' ≤ Kinf)
    (h : (InfinitePoints K H)ᵐᵒᵖ) (q : LevelQuotient U' Kinf') :
    levelMap hU hK (h • q) = h • levelMap hU hK q := by
  rw [op_smul_eq_translateInfinite, op_smul_eq_translateInfinite, translateInfinite_levelMap]

/-- The Hecke translations by finite adelic points are equivariant for the action of `G(K_∞)`. -/
theorem translate_op_smul (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U)
    (h : (InfinitePoints K H)ᵐᵒᵖ) (q : LevelQuotient U' Kinf) :
    translate g hg (h • q) = h • translate g hg q := by
  rw [op_smul_eq_translateInfinite, op_smul_eq_translateInfinite, translateInfinite_translate]

/-- For normal `K_∞`, the infinite points act on `X_{U,K_∞}` by right translation. This is a left
action of the opposite group `G(K_∞)ᵐᵒᵖ`. -/
noncomputable instance : MulAction (InfinitePoints K H)ᵐᵒᵖ (LevelQuotient U Kinf) where
  one_smul := (mk_surjective U Kinf).forall.2 fun x ↦ by simp
  mul_smul h h' := (mk_surjective U Kinf).forall.2 fun x ↦ by simp [mul_assoc]

/-- The right action of `G(K_∞)` on `X_{U,K_∞}` is jointly continuous. -/
instance : ContinuousSMul (InfinitePoints K H)ᵐᵒᵖ (LevelQuotient U Kinf) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk U Kinf)).continuous_comp_iff]
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, op_smul_mk]
    fun_prop

end Normal

end TauCeti.AdelicPoints.LevelQuotient
