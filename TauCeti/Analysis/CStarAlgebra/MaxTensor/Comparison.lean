/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MaxTensor.Norm
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.Normed.Ring.Completion
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Map

/-!
# C*-norms on the tensor product of C*-algebras are bounded by the maximal norm

Let `A` and `B` be unital C*-algebras. A C*-norm on the algebraic tensor product `A ⊗[ℂ] B` is
presented here as the norm of a normed star algebra `D` satisfying the C*-identity together with
a star homomorphism `Φ : A ⊗[ℂ] B → D`: the C*-norm is `x ↦ ‖Φ x‖` (a norm when `Φ` is
injective, a seminorm in general). Every such seminorm is bounded by the maximal norm
`TauCeti.maxTensorNorm` (`NonUnitalStarAlgHom.norm_apply_le_maxTensorNorm`).

The proof: `Φ` is the integrated form of its restrictions `a ↦ Φ (a ⊗ 1)` and `b ↦ Φ (1 ⊗ b)`
(`Algebra.TensorProduct.liftNonUnitalStarAlgHom_unique`). Commuting star homomorphisms into a
C*-algebra in the universe `max u v` of `A ⊗[ℂ] B` integrate to a star homomorphism bounded by the
maximal norm, because a faithful representation of that C*-algebra turns them into a commuting
pair of representations. For general `D`, the completion of `A ⊗[ℂ] B` in the seminorm
`y ↦ ‖Φ y‖` is such a C*-algebra.

**Subcross seminorms.** For possibly nonunital `A` and `B`, every C*-seminorm on `A ⊗[ℂ] B` is
subcross, `‖Φ (a ⊗ b)‖ ≤ ‖a‖ ‖b‖` (`NonUnitalStarAlgHom.norm_apply_tmul_le`). With `p = a⋆ a`,
`q = b⋆ b` and `T = Φ (p ⊗ q) = Φ (a ⊗ b)⋆ Φ (a ⊗ b)`, the inequalities `p² ≤ ‖a‖² p` and
`q² ≤ ‖b‖² q` give `T² ≤ ‖a‖² ‖b‖² T`, so `‖T‖ ≤ ‖a‖² ‖b‖²`.

**The universal bound.** For possibly nonunital `A` and `B`, commuting star homomorphisms
`φ : A → D` and `ψ : B → D` into a C*-algebra `D` in any universe integrate to a star homomorphism
`A ⊗[ℂ] B → D` bounded by the maximal norm
(`TauCeti.norm_liftNonUnitalStarAlgHom_le_maxTensorNorm`). Both extend to unital star
homomorphisms of the unitizations into the unitization of `D`, where the bound above applies, and
`A ⊗[ℂ] B → Unitization ℂ A ⊗[ℂ] Unitization ℂ B` is contractive for the maximal norms.

For possibly nonunital `A` and `B`, the lower bound by the minimal norm
(`TauCeti.minTensorNorm_le_norm_apply_of_injective`, in
`TauCeti.Analysis.CStarAlgebra.MinTensor.Least`) and the cross-norm property
(`TauCeti.norm_apply_tmul_of_injective`, in `TauCeti.Analysis.CStarAlgebra.MinTensor.CrossNorm`)
complete the comparison of C*-norms. The nonunital case of the bound of a C*-seminorm by the maximal
norm is not in this file.

## Main declarations

* `NonUnitalStarAlgHom.norm_apply_le_maxTensorNorm`: `‖Φ x‖ ≤ ‖x‖_max` for unital `A` and `B` and
  a star homomorphism `Φ` from `A ⊗[ℂ] B` into a normed star algebra with the C*-identity.
* `NonUnitalStarAlgHom.norm_apply_tmul_le`: `‖Φ (a ⊗ b)‖ ≤ ‖a‖ ‖b‖` for such a `Φ`, with `A` and
  `B` possibly nonunital.
* `NonUnitalStarAlgHom.norm_apply_tmul_one_le`: `‖Φ (a ⊗ 1)‖ ≤ ‖a‖` for unital `B`.
* `TauCeti.norm_liftNonUnitalStarAlgHom_le_maxTensorNorm`: the universal bound of the maximal norm
  for commuting star homomorphisms into a C*-algebra in any universe.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.9.2.1–II.9.2.3, II.9.5.1–II.9.5.2.
-/

public section

noncomputable section

open UniformSpace TensorProduct TauCeti

universe u v

namespace TauCeti

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The universal bound for a C*-algebra `C` in the universe `max u v`, through a faithful
representation of `C`. -/
private theorem norm_liftNonUnitalStarAlgHom_le_maxTensorNorm_aux {C : Type (max u v)}
    [NonUnitalCStarAlgebra C] (φ : A →⋆ₙₐ[ℂ] C) (ψ : B →⋆ₙₐ[ℂ] C)
    (h : ∀ a b, Commute (φ a) (ψ b)) (x : A ⊗[ℂ] B) :
    ‖Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x‖ ≤ maxTensorNorm A B x := by
  obtain ⟨K, _, _, _, σ, hσ, -⟩ := CStarAlgebra.exists_faithful_nondegenerate_representation C
  let p : CommutingRepresentationPair A B :=
    { H := K
      left := σ.comp φ
      right := σ.comp ψ
      commute a b := (h a b).map σ }
  have hpx : p.tensorHom x = σ (Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [CommutingRepresentationPair.tensorHom_tmul,
        Algebra.TensorProduct.liftNonUnitalStarAlgHom_tmul, map_mul]
      simp [p]
  rw [← NonUnitalStarAlgHom.norm_map σ hσ, ← hpx]
  exact norm_tensorHom_le_maxTensorNorm p x

end TauCeti

namespace NonUnitalStarAlgHom

section NonUnital

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The square of `star a * a` is at most `‖a‖ ^ 2` times it. -/
private theorem star_mul_self_mul_self_le [PartialOrder A] [StarOrderedRing A] (a : A) :
    star a * a * (star a * a) ≤ ‖a‖ ^ 2 • (star a * a) := by
  have h := CStarAlgebra.star_left_conjugate_le_norm_smul a (a * star a) (.mul_star_self a)
  rw [CStarRing.norm_self_mul_star, ← sq] at h
  simpa only [mul_assoc] using h

/-- A star homomorphism sends the tensor of two nonnegative elements to a nonnegative element. -/
private theorem map_tmul_nonneg {C : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) {a : A} {b : B} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ Φ (a ⊗ₜ b) := by
  obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
  rw [← Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.star_tmul, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- `NonUnitalStarAlgHom.norm_apply_tmul_le` for star homomorphisms into a C*-algebra. -/
private theorem norm_apply_tmul_le_aux {C : Type*} [NonUnitalCStarAlgebra C]
    (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) (a : A) (b : B) : ‖Φ (a ⊗ₜ b)‖ ≤ ‖a‖ * ‖b‖ := by
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  let := CStarAlgebra.spectralOrder C
  have := CStarAlgebra.spectralOrderedRing C
  set p := star a * a
  set q := star b * b
  have hp₀ : 0 ≤ p := star_mul_self_nonneg a
  have hq₀ : 0 ≤ q := star_mul_self_nonneg b
  have hT : star (Φ (a ⊗ₜ b)) * Φ (a ⊗ₜ b) = Φ (p ⊗ₜ q) := by
    rw [← map_star, ← map_mul, TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  have hT₀ : 0 ≤ Φ (p ⊗ₜ q) := map_tmul_nonneg Φ hp₀ hq₀
  have h₁ : Φ (p ⊗ₜ q) * Φ (p ⊗ₜ q) ≤ ‖a‖ ^ 2 • Φ (p ⊗ₜ (q * q)) := by
    have h := map_tmul_nonneg Φ (sub_nonneg.2 (star_mul_self_mul_self_le a))
      ((IsSelfAdjoint.of_nonneg hq₀).mul_self_nonneg)
    rw [sub_tmul, map_sub, sub_nonneg] at h
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    refine h.trans_eq ?_
    rw [← Complex.coe_smul, ← smul_tmul', map_smul, Complex.coe_smul]
  have h₂ : Φ (p ⊗ₜ (q * q)) ≤ ‖b‖ ^ 2 • Φ (p ⊗ₜ q) := by
    have h := map_tmul_nonneg Φ hp₀ (sub_nonneg.2 (star_mul_self_mul_self_le b))
    rw [tmul_sub, map_sub, sub_nonneg] at h
    refine h.trans_eq ?_
    rw [← Complex.coe_smul, tmul_smul, map_smul, Complex.coe_smul]
  have h₃ : ‖Φ (p ⊗ₜ q)‖ * ‖Φ (p ⊗ₜ q)‖ ≤ (‖a‖ * ‖b‖) ^ 2 * ‖Φ (p ⊗ₜ q)‖ := by
    have hsa := IsSelfAdjoint.of_nonneg hT₀
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (h₁.trans (smul_le_smul_of_nonneg_left h₂ (sq_nonneg ‖a‖))) hsa.mul_self_nonneg
    rwa [hsa.norm_mul_self, sq, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      ← mul_pow] at h
  have h₄ : ‖Φ (a ⊗ₜ b)‖ ^ 2 = ‖Φ (p ⊗ₜ q)‖ := by rw [← hT, CStarRing.norm_star_mul_self, sq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h₄]
  rcases (norm_nonneg (Φ (p ⊗ₜ q))).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right h₃ h

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℂ D]

/-- A star homomorphism `Φ` from `A ⊗[ℂ] B` into a normed star algebra with the C*-identity has the
same seminorm `x ↦ ‖Φ x‖` as one into a C*-algebra in the universe `max u v`, the completion of
`A ⊗[ℂ] B` in this seminorm. -/
private theorem exists_nonUnitalCStarAlgebra_norm_apply_eq (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) :
    ∃ (C : Type (max u v)) (_ : NonUnitalCStarAlgebra C) (Φ' : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C),
      ∀ x, ‖Φ' x‖ = ‖Φ x‖ := by
  let := NonUnitalSeminormedRing.induced (A ⊗[ℂ] B) D Φ
  let := NormedSpace.induced ℂ (A ⊗[ℂ] B) D Φ
  have : NormedStarGroup (A ⊗[ℂ] B) :=
    ⟨fun y ↦ (congrArg norm (map_star Φ y)).trans_le (norm_star (Φ y)).le⟩
  let : CStarRing (Completion (A ⊗[ℂ] B)) := Completion.cstarRing fun y ↦
    (CStarRing.norm_star_mul_self (x := Φ y)).ge.trans_eq
      (by rw [map_mul, map_star] : ‖star (Φ y) * Φ y‖ = ‖Φ (star y * y)‖)
  refine ⟨Completion (A ⊗[ℂ] B), {}, Completion.coeNonUnitalStarAlgHom ℂ, fun x ↦ ?_⟩
  rw [Completion.coe_coeNonUnitalStarAlgHom, Completion.norm_coe]
  -- `‖x‖` is `‖Φ x‖` by definition of the induced seminorm.
  rfl

/-- **C*-seminorms on `A ⊗[ℂ] B` are subcross.** For possibly nonunital C*-algebras `A` and `B` and
a star homomorphism `Φ` from `A ⊗[ℂ] B` into a normed star algebra satisfying the C*-identity,
`‖Φ (a ⊗ b)‖ ≤ ‖a‖ ‖b‖`. -/
theorem norm_apply_tmul_le (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (a : A) (b : B) :
    ‖Φ (a ⊗ₜ b)‖ ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨C, _, Φ', hΦ'⟩ := exists_nonUnitalCStarAlgebra_norm_apply_eq Φ
  rw [← hΦ']
  exact norm_apply_tmul_le_aux Φ' a b

/-- For unital `B`, a star homomorphism `Φ` from `A ⊗[ℂ] B` into a normed star algebra satisfying
the C*-identity has `‖Φ (a ⊗ 1)‖ ≤ ‖a‖`. -/
theorem norm_apply_tmul_one_le {B : Type v} [CStarAlgebra B] (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (a : A) :
    ‖Φ (a ⊗ₜ 1)‖ ≤ ‖a‖ :=
  (Φ.norm_apply_tmul_le a 1).trans (mul_le_of_le_one_right (norm_nonneg a) CStarRing.norm_one_le)

end NonUnital

variable {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]

open Algebra.TensorProduct in
/-- A star homomorphism from `A ⊗[ℂ] B` into a C*-algebra in the universe `max u v` is bounded by
the maximal norm. -/
private theorem norm_apply_le_maxTensorNorm_of_nonUnitalCStarAlgebra {C : Type (max u v)}
    [NonUnitalCStarAlgebra C] (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) (x : A ⊗[ℂ] B) :
    ‖Φ x‖ ≤ maxTensorNorm A B x := by
  have h := norm_liftNonUnitalStarAlgHom_le_maxTensorNorm_aux _ _
    (commute_comp_includeLeftNonUnitalStarAlgHom_includeRightNonUnitalStarAlgHom Φ) x
  rwa [liftNonUnitalStarAlgHom_unique]
    at h

variable {D : Type*} [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℂ D]

/-- **C*-seminorms on `A ⊗[ℂ] B` are bounded by the maximal norm.** For unital C*-algebras `A`
and `B` and a star homomorphism `Φ` from `A ⊗[ℂ] B` into a normed star algebra satisfying the
C*-identity, `‖Φ x‖ ≤ ‖x‖_max`. -/
theorem norm_apply_le_maxTensorNorm (Φ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (x : A ⊗[ℂ] B) :
    ‖Φ x‖ ≤ maxTensorNorm A B x := by
  obtain ⟨C, _, Φ', hΦ'⟩ := exists_nonUnitalCStarAlgebra_norm_apply_eq Φ
  rw [← hΦ']
  exact norm_apply_le_maxTensorNorm_of_nonUnitalCStarAlgebra Φ' x

end NonUnitalStarAlgHom

namespace TauCeti

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Universal bound.** Commuting star homomorphisms `φ : A → D` and `ψ : B → D` into a
C*-algebra `D`, in any universe, integrate to a star homomorphism `A ⊗[ℂ] B → D` bounded by the
maximal norm. -/
theorem norm_liftNonUnitalStarAlgHom_le_maxTensorNorm {D : Type*} [NonUnitalCStarAlgebra D]
    (φ : A →⋆ₙₐ[ℂ] D) (ψ : B →⋆ₙₐ[ℂ] D) (h : ∀ a b, Commute (φ a) (ψ b)) (x : A ⊗[ℂ] B) :
    ‖Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x‖ ≤ maxTensorNorm A B x := by
  let ι := Unitization.inrNonUnitalStarAlgHom ℂ D
  let φ' : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ D := Unitization.starLift (ι.comp φ)
  let ψ' : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ D := Unitization.starLift (ι.comp ψ)
  have h' (a : Unitization ℂ A) (b : Unitization ℂ B) :
      Commute (φ'.toNonUnitalStarAlgHom a) (ψ'.toNonUnitalStarAlgHom b) := by
    induction a using Unitization.ind with
    | inl_add_inr c a =>
      induction b using Unitization.ind with
      | inl_add_inr d b =>
        have hc : Commute (algebraMap ℂ (Unitization ℂ D) c + ι (φ a))
            (algebraMap ℂ (Unitization ℂ D) d + ι (ψ b)) :=
          ((Algebra.commute_algebraMap_left _ _).add_right (Algebra.commute_algebraMap_left _ _))
            |>.add_left ((Algebra.commute_algebraMap_right _ _).add_right ((h a b).map ι))
        simpa [φ', ψ', Unitization.starLift_apply_apply] using hc
  let Φ := Algebra.TensorProduct.liftNonUnitalStarAlgHom φ'.toNonUnitalStarAlgHom
    ψ'.toNonUnitalStarAlgHom h'
  have hx : ι (Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x) =
      Φ (Algebra.TensorProduct.mapNonUnitalStarAlgHom (Unitization.inrNonUnitalStarAlgHom ℂ A)
        (Unitization.inrNonUnitalStarAlgHom ℂ B) x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [Φ, φ', ψ', ι, Unitization.starLift_apply_apply]
  have hι : ‖Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x‖ =
      ‖ι (Algebra.TensorProduct.liftNonUnitalStarAlgHom φ ψ h x)‖ :=
    (Unitization.norm_inr _).symm
  rw [hι, hx]
  exact (Φ.norm_apply_le_maxTensorNorm _).trans (maxTensorNorm_mapNonUnitalStarAlgHom_le _ _ x)

end TauCeti
