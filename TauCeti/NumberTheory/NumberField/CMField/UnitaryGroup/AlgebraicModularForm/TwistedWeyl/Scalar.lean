/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.TwistedWeyl.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# The twisted Weyl representation on unitary and on scalar matrices

Let `E` be a CM field with CM type `Φ`, `κ` a weight and `ξ = TauCeti.CMType.twistedWeylRep Φ κ p m`
the twisted Weyl representation of `GL_a(E)`.

* On the unitary group of the standard hermitian space, `ξ` at the conjugate `conj w` of `w` is the
  representation of weight `κ` (`TauCeti.CMType.schurWeightRep`, through the infinite places) at
  `w`: the extended embedding is `Φ_v` on unitary matrices and the twist by the norm of the
  determinant is trivial there.
* Let `K₀` be an imaginary quadratic field with an embedding `i : K₀ → E` and a complex embedding
  `s₀`, and let `p v` say that `Φ_v ∘ i = s₀`. The scalar matrices `conj(i(x))`, `x ∈ K₀ˣ`, act by
  `∏_s s(x) ^ (-A s)` for exponents `A` with `A s₀ = m a |Φ|`.

## Main results

* `TauCeti.CMType.twistedWeylRep_map_star`: the twisted Weyl representation on unitary matrices.
* `TauCeti.CMType.exists_twistedWeylRep_scalar`: the action of the scalars from `K₀ˣ`.

## Provenance

Adapted from `New.Variety.weightRep_entryConj_eq_twistedWeylRep`,
`New.Variety.apply_eq_ite_comp_eq` and `New.Variety.exists_twistedWeylRep_scalar` in
`src/Lib/Shimura/Transfer/WeightOccurs.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. There the
quadratic field is `ℚ(√-d₀)` and the weight representation of the unitary group is
`New.Space.weightRep` at `New.Variety.entryConj y`; here `K₀` is any imaginary quadratic field and
the weight representation is `TauCeti.CMType.schurWeightRep` along the archimedean rational
embedding of the standard space.
-/

public section

open Matrix NumberField Finset

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] (Φ : CMType E) {a : ℕ}

variable [DecidableEq (InfinitePlace E)] (κ : EmbeddingWeight (InfinitePlace E) a)
  [∀ v, DecidableEq (BoundedSSYT a (κ v).detShiftShape)]

/-- If the matrix `twistedWeylMatrix z` is `c • 1`, then `twistedWeylRep z` is the scalar `c`. -/
theorem twistedWeylRep_eq_smul_id_of_twistedWeylMatrix_eq {p : InfinitePlace E → Prop}
    {_ : DecidablePred p} {m : ℕ} {z : GL (Fin a) E} {c : ℂ}
    (h : Φ.twistedWeylMatrix κ p m z = c • 1) :
    Φ.twistedWeylRep κ p m z = c • LinearMap.id :=
  LinearMap.ext fun x ↦ DualWeylModule.WeylCoord.ext (by
    rw [coords_twistedWeylRep, h, smul_mulVec, one_mulVec, LinearMap.smul_apply, LinearMap.id_apply,
      DualWeylModule.WeylCoord.coords_smul])

/-! ### Unitary matrices -/

variable [IsCMField E]

/-- **The twisted Weyl representation on the unitary group.** For `w` in the unitary group of the
standard hermitian space `I_a`, the twisted Weyl representation at the entrywise conjugate `conj w`
is the representation of weight `κ` (`TauCeti.CMType.schurWeightRep`) at the image of `w` in the
infinite unitary group: `ξ(y) = ρ_κ(conj y)` for unitary `y = conj w`. -/
theorem twistedWeylRep_map_star (p : InfinitePlace E → Prop) [DecidablePred p] (m : ℕ)
    (w : unitaryGroupOf (FramedHermitianSpace.standard E (Fin a)).gram) :
    Φ.twistedWeylRep κ p m (GeneralLinearGroup.map (starRingEnd E) (w : GL (Fin a) E)) =
      Φ.schurWeightRep a (fun v ↦ (κ v).detShiftShape) (fun v ↦ (κ v).detShift)
        ((FramedHermitianSpace.standard E (Fin a)).infiniteRationalEmbedding w) := by
  have hw : (w : GL (Fin a) E) ∈ unitarySubgroup (GL (Fin a) E) := by
    rw [← unitaryGroupOf_one, ← FramedHermitianSpace.gram_standard (E := E) (ι := Fin a)]
    exact w.prop
  have hu : star ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) * (w : GL (Fin a) E) = 1 :=
    congrArg Units.val (Unitary.star_mul_self_of_mem hw)
  have hwinv : (((w : GL (Fin a) E)⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) =
      star ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) := by
    rw [coe_units_inv]
    exact inv_eq_left_inv hu
  set d := ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det
  have hd : d * star d = 1 :=
    Unitary.mul_star_self_of_mem (det_of_mem_unitary (mem_unitaryGroup_iff'.2 hu))
  -- The determinant of `(conj w)⁻¹` is `det w`.
  have hdet : (((GeneralLinearGroup.map (starRingEnd E) (w : GL (Fin a) E))⁻¹ : GL (Fin a) E) :
      Matrix (Fin a) (Fin a) E).det = d := by
    rw [← GeneralLinearGroup.map_inv, GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hwinv, star_eq_conjTranspose, det_conjTranspose, starRingEnd_apply,
      star_star]
  refine LinearMap.ext fun x ↦ DualWeylModule.WeylCoord.ext ?_
  rw [coords_twistedWeylRep, coords_schurWeightRep_apply]
  congr 1
  simp only [twistedWeylMatrix_apply, hdet,
    IsCMField.prod_ringHom_eq_one_of_mul_star_eq_one hd, one_pow, one_smul]
  refine congrArg (fun g ↦ (DualWeylModule.prodSchurRep (N := fun _ ↦ a)
    (fun v ↦ (κ v).detShiftShape) (fun v ↦ (κ v).detShift) g).val)
    (funext fun v ↦ Units.ext ?_)
  ext i j
  have hR : ((GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt v 1
      ((FramedHermitianSpace.standard E (Fin a)).infiniteRationalEmbedding w)) : GL (Fin a) ℂ) :
        Matrix (Fin a) (Fin a) ℂ) i j =
      starRingEnd ℂ (Φ.embedding v (((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) i j)) := by
    simp [GeneralLinearGroup.map_apply, CMType.coe_unitaryAt,
      FramedHermitianSpace.coe_infiniteRationalEmbedding]
  rw [hR, Φ.extendedEmbedding_apply]
  split_ifs
  · rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply]
    exact IsCMField.complexEmbedding_complexConj E _ _
  · rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      inverseTranspose_map_comp_star_of_mem_unitarySubgroup _ hw, GeneralLinearGroup.map_apply,
      RingHom.star_apply, starRingEnd_apply]

/-! ### Scalar matrices -/

variable {K₀ : Type*} [Field K₀] [NumberField K₀] [IsTotallyComplex K₀]
  [Algebra.IsQuadraticExtension ℚ K₀]

omit [NumberField E] [DecidableEq (InfinitePlace E)] [IsCMField E] in
/-- `Φ_v ∘ i` is `s₀` or its conjugate. -/
private theorem embedding_apply_eq_ite (i : K₀ →+* E) (s₀ : K₀ →+* ℂ) (v : InfinitePlace E)
    [Decidable ((Φ.embedding v).comp i = s₀)] (x : K₀) :
    Φ.embedding v (i x) = if (Φ.embedding v).comp i = s₀ then s₀ x else star s₀ x := by
  by_cases hv : (Φ.embedding v).comp i = s₀
  · rw [ite_eq_left hv, ← RingHom.comp_apply, hv]
  · rw [ite_eq_right hv, ← RingHom.comp_apply]
    rcases ComplexEmbedding.eq_or_eq_star_of_finrank_eq_two
      (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K₀) s₀ ((Φ.embedding v).comp i) with h | h
    · exact absurd h hv
    · rw [h]

omit [DecidableEq (InfinitePlace E)] in
/-- Each component of the extended embedding of the scalar `conj(i(x))` is the scalar
`(conj s₀)(x) ^ ε`, with `ε = 1` where `Φ_v ∘ i = s₀` and `ε = -1` elsewhere. -/
private theorem extendedEmbedding_scalar_conj (i : K₀ →+* E) (s₀ : K₀ →+* ℂ)
    [DecidablePred fun v : InfinitePlace E ↦ (Φ.embedding v).comp i = s₀] (x : K₀ˣ)
    (v : InfinitePlace E) :
    Φ.extendedEmbedding (fun v ↦ (Φ.embedding v).comp i = s₀)
        (GeneralLinearGroup.scalar (Fin a) (Units.map ((starRingEnd E).comp i).toMonoidHom x)) v =
      GeneralLinearGroup.scalar (Fin a) (Units.map (star s₀).toMonoidHom x ^
        (if (Φ.embedding v).comp i = s₀ then 1 else -1 : ℤ)) := by
  have hcomp := Φ.embedding_apply_eq_ite i s₀ v (x : K₀)
  have h1 : Φ.embedding v ((starRingEnd E) (i x)) = star (Φ.embedding v (i x)) :=
    IsCMField.complexEmbedding_complexConj E _ _
  rw [Φ.extendedEmbedding_scalar]
  congr 1
  split_ifs with hv
  · rw [zpow_one]
    ext
    simp [h1, hcomp, hv, RingHom.star_apply]
  · rw [_root_.zpow_neg_one]
    congr 1
    ext
    simp [h1, hcomp, hv, RingHom.star_apply]

omit [DecidableEq (InfinitePlace E)] in
/-- The norm of the determinant of the inverse of the scalar `conj(i(x))` is
`(s₀(x) (conj s₀)(x)) ^ (-a |Φ|)`. -/
private theorem prod_det_scalar_inv (i : K₀ →+* E) (s₀ : K₀ →+* ℂ) (x : K₀ˣ) :
    ∏ σ : E →+* ℂ, σ (((GeneralLinearGroup.scalar (Fin a)
      (Units.map ((starRingEnd E).comp i).toMonoidHom x))⁻¹ : GL (Fin a) E) :
        Matrix (Fin a) (Fin a) E).det = ((s₀ x * star s₀ x) ^ Nat.card Φ)⁻¹ ^ a := by
  classical
  have hpair (v : InfinitePlace E) :
      Φ.embedding v (star (i x)) * star (Φ.embedding v) (star (i x)) = s₀ x * star s₀ x := by
    rw [RingHom.star_apply, IsCMField.star_eq_complexConj, IsCMField.complexEmbedding_complexConj,
      Complex.star_def, Complex.conj_conj, Φ.embedding_apply_eq_ite i s₀ v, RingHom.star_apply,
      Complex.star_def]
    split_ifs
    · rw [mul_comm]
    · rw [Complex.conj_conj]
  have hz : (((GeneralLinearGroup.scalar (Fin a)
      (Units.map ((starRingEnd E).comp i).toMonoidHom x))⁻¹ : GL (Fin a) E) :
        Matrix (Fin a) (Fin a) E).det = (star (i x))⁻¹ ^ a := by
    rw [← GeneralLinearGroup.val_det_apply, ← map_inv, GeneralLinearGroup.det_scalar]
    simp [starRingEnd_apply]
  simp only [hz, map_pow, map_inv₀, Finset.prod_pow, Finset.prod_inv_distrib]
  rw [Φ.prod_ringHom_eq_prod_infinitePlace, Finset.prod_congr rfl fun v _ ↦ hpair v,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Φ.card_infinitePlace]

/-- **The scalars of an imaginary quadratic subfield.** Let `i : K₀ → E` and `s₀ : K₀ → ℂ`, and let
`p v` say that `Φ_v ∘ i = s₀`. There are exponents `A` with `A s₀ = m a |Φ|` such that the scalar
matrix `conj(i(x))` acts in the twisted Weyl representation by `∏_s s(x) ^ (-A s)`, for every
`x ∈ K₀ˣ`. -/
theorem exists_twistedWeylRep_scalar (i : K₀ →+* E) (s₀ : K₀ →+* ℂ) (m : ℕ)
    [DecidablePred fun v : InfinitePlace E ↦ (Φ.embedding v).comp i = s₀] :
    ∃ A : (K₀ →+* ℂ) → ℤ, A s₀ = (m * a * Nat.card Φ : ℕ) ∧ ∀ x : K₀ˣ,
      Φ.twistedWeylRep κ (fun v ↦ (Φ.embedding v).comp i = s₀) m
          (GeneralLinearGroup.scalar (Fin a) (Units.map ((starRingEnd E).comp i).toMonoidHom x)) =
        (∏ s : K₀ →+* ℂ, s x ^ (-A s)) • LinearMap.id := by
  classical
  set μ : ℕ := m * a * Nat.card Φ with hμ
  set B : ℤ := ∑ v, (if (Φ.embedding v).comp i = s₀ then 1 else -1) *
    (a * (κ v).detShift + (κ v).detShiftShape.card) with hB
  refine ⟨fun s ↦ if s = s₀ then (μ : ℤ) else μ - B, by simp, fun x ↦ ?_⟩
  set T : ℂˣ := Units.map (star s₀).toMonoidHom x with hTdef
  have hT : star s₀ x = T := rfl
  have key : (((s₀ x * T) ^ Nat.card Φ)⁻¹ ^ a) ^ m * (T : ℂ) ^ B =
      s₀ x ^ (-(μ : ℤ)) * (T : ℂ) ^ (-((μ : ℤ) - B)) := by
    rw [show -((μ : ℤ) - B) = -(μ : ℤ) + B by ring, zpow_add₀ T.ne_zero, _root_.zpow_neg,
      _root_.zpow_neg, zpow_natCast, zpow_natCast, ← mul_assoc, ← mul_inv, ← mul_pow, hμ, inv_pow,
      inv_pow, ← pow_mul, ← pow_mul, show Nat.card Φ * (a * m) = m * a * Nat.card Φ by ring]
  refine twistedWeylRep_eq_smul_id_of_twistedWeylMatrix_eq Φ κ ?_
  rw [twistedWeylMatrix_apply, Φ.prod_det_scalar_inv i s₀ x,
    funext (Φ.extendedEmbedding_scalar_conj (a := a) i s₀ x), DualWeylModule.prodSchurRep_scalar,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_one_eq_diagonal, smul_smul,
    ComplexEmbedding.prod_eq_mul_star_of_finrank_eq_two
      (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K₀) s₀]
  beta_reduce
  rw [ite_eq_left rfl, ite_eq_right fun h ↦
      IsTotallyComplex.complexEmbedding_not_isReal s₀ (ComplexEmbedding.isReal_iff.2 h),
    hT, ← key, hB]
  simp only [← hTdef, ← _root_.zpow_mul, Finset.prod_zpow_eq_zpow_sum, Units.val_zpow_eq_zpow_val]

end CMType

end TauCeti
