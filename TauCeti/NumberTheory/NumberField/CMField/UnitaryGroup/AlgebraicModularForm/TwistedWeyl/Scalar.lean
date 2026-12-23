/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.TwistedWeyl.Basic
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.Weight
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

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

Adapted from `New.Variety.weightRep_entryConj_eq_twistedWeylRep`, `New.Variety.weylRep_of_scalar`,
`New.Variety.pair_star_eq_univ`, `New.Variety.conjugate_eq_iff_ne`,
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

/-! ### Imaginary quadratic fields -/

section Quadratic

variable {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]

/-- A complex embedding of an imaginary quadratic field differs from its conjugate. -/
theorem star_ringHom_ne_self (s₀ : K₀ →+* ℂ) : star s₀ ≠ s₀ :=
  CMType.nonempty_iff.1 inferInstance s₀

variable [Algebra.IsQuadraticExtension ℚ K₀]

/-- The complex embeddings of an imaginary quadratic field are `s₀` and its conjugate. -/
theorem eq_or_eq_star_of_quadratic (s₀ s : K₀ →+* ℂ) : s = s₀ ∨ s = star s₀ := by
  classical
  by_contra h
  simp only [not_or] at h
  have hcard : ({s, s₀, star s₀} : Finset (K₀ →+* ℂ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]),
      Finset.card_pair (star_ringHom_ne_self s₀).symm]
  have hle := Finset.card_le_univ ({s, s₀, star s₀} : Finset (K₀ →+* ℂ))
  rw [hcard, NumberField.Embeddings.card, Algebra.IsQuadraticExtension.finrank_eq_two ℚ K₀] at hle
  omega

/-- A product over the complex embeddings of an imaginary quadratic field is the product of the
factors at `s₀` and at its conjugate. -/
theorem prod_ringHom_eq_mul_star {M : Type*} [CommMonoid M] (s₀ : K₀ →+* ℂ)
    (f : (K₀ →+* ℂ) → M) : ∏ s, f s = f s₀ * f (star s₀) := by
  classical
  rw [← Finset.prod_pair (star_ringHom_ne_self s₀).symm]
  refine (Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
  rcases eq_or_eq_star_of_quadratic s₀ s with rfl | rfl <;> simp at hs

end Quadratic

namespace CMType

section Norm

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- A complex embedding of a CM field commutes with the conjugations. -/
theorem apply_star (σ : E →+* ℂ) (x : E) : σ (star x) = star (σ x) :=
  IsCMField.complexEmbedding_complexConj E σ x

/-- For `d` with `d * star d = 1`, the product of the `σ d` over all complex embeddings is `1`. -/
theorem prod_ringHom_eq_one_of_mul_star {d : E} (hd : d * star d = 1) :
    ∏ σ : E →+* ℂ, σ d = 1 := by
  obtain ⟨Ψ⟩ : Nonempty (CMType E) := inferInstance
  rw [Ψ.prod_ringHom_eq_prod_infinitePlace]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [RingHom.star_apply, ← apply_star, ← map_mul, hd, map_one]

end Norm

variable {E : Type*} [Field E] [NumberField E] (Φ : CMType E) {a : ℕ}

variable [DecidableEq (InfinitePlace E)] (κ : EmbeddingWeight (InfinitePlace E) a)
  [∀ v, DecidableEq (BoundedSSYT a (κ v).detShiftShape)]

/-- `twistedWeylRep z` is the scalar `c` exactly when its matrix is `c • 1`. -/
theorem twistedWeylRep_eq_smul_id {p : InfinitePlace E → Prop} {_ : DecidablePred p} {m : ℕ}
    {z : GL (Fin a) E} {c : ℂ} (h : Φ.twistedWeylMatrix κ p m z = c • 1) :
    Φ.twistedWeylRep κ p m z = c • LinearMap.id :=
  LinearMap.ext fun x ↦ DualWeylModule.WeylCoord.ext (by
    rw [coords_twistedWeylRep, h, smul_mulVec, one_mulVec, LinearMap.smul_apply, LinearMap.id_apply,
      DualWeylModule.WeylCoord.coords_smul])

/-- The representation of weight `κ` at a family of scalar matrices `T ^ ε v` is the scalar
`T ^ B`, for `B = ∑_v ε v (a · detShift + |shape|)`. -/
private theorem prodSchurRep_of_scalar {g : InfinitePlace E → GL (Fin a) ℂ} {T : ℂ} (hT : T ≠ 0)
    {ε : InfinitePlace E → ℤ}
    (hg : ∀ v, ((g v : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ) = T ^ ε v • 1) :
    (DualWeylModule.prodSchurRep (N := fun _ ↦ a) (fun v ↦ (κ v).detShiftShape)
      (fun v ↦ (κ v).detShift) g).val =
        T ^ (∑ v, ε v * (a * (κ v).detShift + (κ v).detShiftShape.card)) • 1 := by
  rw [DualWeylModule.coe_prodSchurRep_apply, funext hg, DualWeylModule.prodSchurMatrix_smul,
    DualWeylModule.prodSchurMatrix_one, smul_smul]
  congr 1
  simp only [Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, hg, det_smul, det_one,
    mul_one, Fintype.card_fin, ← zpow_natCast, ← _root_.zpow_mul]
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 _ hT),
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (IsUnit.mk0 _ hT), ← zpow_add₀ hT,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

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
  have hu : star ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) * (w : GL (Fin a) E) = 1 := by
    simpa using mem_unitaryGroupOf_iff.1 w.prop
  have hwinv : (((w : GL (Fin a) E)⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) =
      star ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) := by
    rw [coe_units_inv]
    exact inv_eq_left_inv hu
  set d := ((w : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det
  have hd : d * star d = 1 := by
    have h := congrArg det hu
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h
    rw [mul_comm]
    exact h
  -- The determinant of `(conj w)⁻¹` is `det w`.
  have hdet : (((GeneralLinearGroup.map (starRingEnd E) (w : GL (Fin a) E))⁻¹ : GL (Fin a) E) :
      Matrix (Fin a) (Fin a) E).det = d := by
    rw [← GeneralLinearGroup.map_inv, show ((GeneralLinearGroup.map (starRingEnd E)
      (w : GL (Fin a) E)⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E) =
        (starRingEnd E).mapMatrix (((w : GL (Fin a) E)⁻¹ : GL (Fin a) E) :
          Matrix (Fin a) (Fin a) E) from rfl, ← RingHom.map_det, hwinv, star_eq_conjTranspose,
      det_conjTranspose, starRingEnd_apply, star_star]
  refine LinearMap.ext fun x ↦ DualWeylModule.WeylCoord.ext ?_
  rw [coords_twistedWeylRep, coords_schurWeightRep_apply]
  congr 1
  simp only [twistedWeylMatrix, MonoidHom.coe_mk, OneHom.coe_mk, hdet,
    prod_ringHom_eq_one_of_mul_star hd, one_pow, one_smul]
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
    exact apply_star _ _
  · rw [GeneralLinearGroup.coe_inverseTranspose, transpose_apply, ← GeneralLinearGroup.map_inv,
      ← GeneralLinearGroup.map_inv, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply,
      hwinv, Matrix.star_apply, RingHom.star_apply, starRingEnd_apply, star_star]
    rfl

/-! ### Scalar matrices -/

variable {K₀ : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Algebra.IsQuadraticExtension ℚ K₀]

omit [NumberField E] [DecidableEq (InfinitePlace E)] [IsCMField E] in
/-- `Φ_v ∘ i` is `s₀` or its conjugate. -/
private theorem embedding_apply_eq_ite (i : K₀ →+* E) (s₀ : K₀ →+* ℂ) (v : InfinitePlace E)
    [Decidable ((Φ.embedding v).comp i = s₀)] (x : K₀) :
    Φ.embedding v (i x) = if (Φ.embedding v).comp i = s₀ then s₀ x else star s₀ x := by
  by_cases hv : (Φ.embedding v).comp i = s₀
  · rw [ite_eq_left hv, ← RingHom.comp_apply, hv]
  · rw [ite_eq_right hv, ← RingHom.comp_apply]
    rcases eq_or_eq_star_of_quadratic s₀ ((Φ.embedding v).comp i) with h | h
    · exact absurd h hv
    · rw [h]

omit [DecidableEq (InfinitePlace E)] in
/-- Each component of the extended embedding of the scalar `conj(i(x))` is the scalar
`(conj s₀)(x) ^ ε v`, with `ε v = 1` where `Φ_v ∘ i = s₀` and `ε v = -1` elsewhere. -/
private theorem coe_extendedEmbedding_scalar (i : K₀ →+* E) (s₀ : K₀ →+* ℂ)
    [DecidablePred fun v : InfinitePlace E ↦ (Φ.embedding v).comp i = s₀] (x : K₀ˣ)
    {ε : InfinitePlace E → ℤ} (hε₁ : ∀ v, (Φ.embedding v).comp i = s₀ → ε v = 1)
    (hε₂ : ∀ v, ¬ (Φ.embedding v).comp i = s₀ → ε v = -1) (v : InfinitePlace E) :
    ((Φ.extendedEmbedding (fun v ↦ (Φ.embedding v).comp i = s₀)
      (GeneralLinearGroup.scalar (Fin a) (Units.map ((starRingEnd E).comp i).toMonoidHom x)) v :
        GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ) = star s₀ x ^ ε v • 1 := by
  set z := GeneralLinearGroup.scalar (Fin a) (Units.map ((starRingEnd E).comp i).toMonoidHom x)
  have hcomp := Φ.embedding_apply_eq_ite i s₀ v (x : K₀)
  set S := s₀ x
  set T := star s₀ x
  have hTS' : starRingEnd ℂ S = T := rfl
  rw [Φ.extendedEmbedding_apply]
  ext k l
  have h1 : Φ.embedding v ((starRingEnd E) (i x)) = star (Φ.embedding v (i x)) := apply_star _ _
  by_cases hv : (Φ.embedding v).comp i = s₀
  · rw [ite_eq_left hv]
    by_cases hkl : k = l
    · subst hkl
      simp [z, hε₁ v hv, hv, GeneralLinearGroup.map_apply, h1, hcomp, hTS']
    · simp [z, hε₁ v hv, GeneralLinearGroup.map_apply, hkl]
  · rw [ite_eq_right hv, GeneralLinearGroup.coe_inverseTranspose, ← GeneralLinearGroup.map_inv,
      show z⁻¹ = GeneralLinearGroup.scalar (Fin a)
        (Units.map ((starRingEnd E).comp i).toMonoidHom x)⁻¹ from (map_inv _ _).symm]
    rw [transpose_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, diagonal_apply]
    by_cases hkl : l = k
    · subst hkl
      simp [hε₂ v hv, hv, RingHom.star_apply, h1, hcomp]
    · simp [hkl, Ne.symm hkl]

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
    rw [RingHom.star_apply, apply_star, star_star, Φ.embedding_apply_eq_ite i s₀ v]
    split_ifs
    · rw [mul_comm]
      rfl
    · exact congrArg (· * _) (star_star (s₀ x))
  have hz : (((GeneralLinearGroup.scalar (Fin a)
      (Units.map ((starRingEnd E).comp i).toMonoidHom x))⁻¹ : GL (Fin a) E) :
        Matrix (Fin a) (Fin a) E).det = (star (i x))⁻¹ ^ a := by
    simp [← map_inv, Matrix.scalar_apply, det_diagonal, starRingEnd_apply]
  simp only [hz, map_pow, map_inv₀, Finset.prod_pow, Finset.prod_inv_distrib]
  rw [Φ.prod_ringHom_eq_prod_infinitePlace, Finset.prod_congr rfl fun v _ ↦ hpair v,
    Finset.prod_const, Finset.card_univ, card_infinitePlace]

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
  set p : InfinitePlace E → Prop := fun v ↦ (Φ.embedding v).comp i = s₀
  set μ : ℕ := m * a * Nat.card Φ with hμ
  set ε : InfinitePlace E → ℤ := fun v ↦ by classical exact if p v then 1 else -1
  set B : ℤ := ∑ v, ε v * (a * (κ v).detShift + (κ v).detShiftShape.card)
  refine ⟨fun s ↦ by classical exact if s = s₀ then (μ : ℤ) else μ - B, by simp, fun x ↦ ?_⟩
  set S := s₀ x with hSdef
  set T := star s₀ x with hTdef
  have hT : T ≠ 0 := (map_ne_zero (star s₀)).2 x.ne_zero
  set z := GeneralLinearGroup.scalar (Fin a) (Units.map ((starRingEnd E).comp i).toMonoidHom x)
  have hg := Φ.coe_extendedEmbedding_scalar (a := a) i s₀ x (ε := ε) (fun v hv ↦ by simp [ε, p, hv])
    (fun v hv ↦ by simp [ε, p, hv])
  have hP := prodSchurRep_of_scalar κ hT hg
  have hN : ∏ σ : E →+* ℂ, σ ((z⁻¹ : GL (Fin a) E) : Matrix (Fin a) (Fin a) E).det =
      ((S * T) ^ Nat.card Φ)⁻¹ ^ a := Φ.prod_det_scalar_inv i s₀ x
  have key : (((S * T) ^ Nat.card Φ)⁻¹ ^ a) ^ m * T ^ B =
      S ^ (-(μ : ℤ)) * T ^ (-((μ : ℤ) - B)) := by
    rw [show -((μ : ℤ) - B) = -(μ : ℤ) + B by ring, zpow_add₀ hT, _root_.zpow_neg,
      _root_.zpow_neg, zpow_natCast, zpow_natCast, ← mul_assoc, ← mul_inv, ← mul_pow, hμ, inv_pow,
      inv_pow, ← pow_mul, ← pow_mul, show Nat.card Φ * (a * m) = m * a * Nat.card Φ by ring]
  refine twistedWeylRep_eq_smul_id Φ κ (p := p) ?_
  simp only [twistedWeylMatrix, MonoidHom.coe_mk, OneHom.coe_mk, hN]
  refine (congrArg (fun M ↦ (((S * T) ^ Nat.card Φ)⁻¹ ^ a) ^ m • M)
    (by convert hP : _ = T ^ B • (1 : Matrix _ _ ℂ))).trans ?_
  rw [smul_smul, prod_ringHom_eq_mul_star s₀, ite_eq_left rfl,
    ite_eq_right (star_ringHom_ne_self s₀), ← hSdef, ← hTdef, key]

end CMType

end TauCeti
