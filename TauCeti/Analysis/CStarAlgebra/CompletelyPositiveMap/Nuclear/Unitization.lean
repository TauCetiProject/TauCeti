/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear.Commutative
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Unitization
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Algebra.Algebra.Unitization

/-!
# Unitization of nuclear completely positive contractions

The unital extension `λ + a ↦ λ + φ a` of a completely positive contraction `φ : A → B`
(`CompletelyPositiveMap.unitization`) is a unital completely positive map `A⁺¹ → B⁺¹`, hence a
contraction (`CompletelyPositiveMap.norm_unitization_apply_le`). If `φ` is a nuclear contraction,
so is its unital extension (`CompletelyPositiveMap.IsNuclearContraction.unitization`): for an
approximate factorization `φ ≈ β ∘ α` through `M_n`, the unital extensions give
`φ⁺ ≈ β⁺ ∘ α⁺` through `M_n⁺`, with the same error, and `M_n⁺ ≅ M_n × ℂ` is nuclear, being a finite
direct sum of matrix algebras. In particular the unitization of a nuclear C⋆-algebra is nuclear
(`TauCeti.CStarAlgebra.isNuclear_unitization`).

Conversely, a C⋆-algebra with nuclear unitization is nuclear
(`TauCeti.CStarAlgebra.IsNuclear.of_unitization`). For `e ∈ A`, the compression `x ↦ e⋆ x e`
maps `A⁺¹` into the ideal `A` and is completely positive
(`CompletelyPositiveMap.unitizationCompression`), and a contraction when `e` is. Along an
increasing approximate unit, the composites `A → A⁺¹ → A` of the inclusion, a nuclear
approximation of the identity of `A⁺¹` and the compression are nuclear contractions converging
pointwise to the identity of `A`. Since the unitization of a commutative C⋆-algebra is commutative
and unital, every commutative C⋆-algebra, unital or not, is nuclear
(`TauCeti.CStarAlgebra.isNuclear_of_nonUnitalCommCStarAlgebra`).

## Main declarations

* `CompletelyPositiveMap.IsNuclearContraction.unitization`: the unital extension of a nuclear
  contraction is a nuclear contraction.
* `TauCeti.CStarAlgebra.isNuclear_unitization`: `A⁺¹` is nuclear when `A` is.
* `CompletelyPositiveMap.unitizationCompression`: the compression `x ↦ e⋆ x e` of `A⁺¹` into `A`.
* `TauCeti.CStarAlgebra.IsNuclear.of_unitization`, `TauCeti.CStarAlgebra.isNuclear_unitization_iff`:
  `A` is nuclear iff `A⁺¹` is.
* `TauCeti.CStarAlgebra.isNuclear_of_nonUnitalCommCStarAlgebra`: commutative C⋆-algebras are
  nuclear.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.1.4.
-/

public section

open scoped CStarAlgebra ComplexOrder

namespace TauCeti.CStarAlgebra

/-- `M_n × ℂ` as the finite direct sum `Π i : Fin 2, M_{k i}` with `k = ![n, 1]`. -/
private noncomputable def prodComplexStarAlgEquiv (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ × ℂ ≃⋆ₐ[ℂ]
      ∀ i : Fin 2, CStarMatrix (Fin (![n, 1] i)) (Fin (![n, 1] i)) ℂ where
  toFun p := Fin.cons p.1 (Fin.cons (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ p.2) finZeroElim)
  invFun x := (x 0, (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm (x 1))
  left_inv p := Prod.ext rfl ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm_apply_apply p.2)
  right_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).apply_symm_apply (x 1)
  map_mul' p q := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_mul (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) p.2 q.2
  map_add' p q := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_add (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) p.2 q.2
  map_star' p := funext fun i ↦ by
    fin_cases i
    · rfl
    · -- the goal's `star` lives on `M_{![n, 1] 1}`, which is `M_1` only after unfolding, so
      -- restate it at `M_1`; `map_star` still finds no `StarHomClass` instance for `toOneByOne`
      -- there, so use the structure field directly
      change CStarMatrix.toOneByOne (Fin 1) ℂ ℂ (star p.2) =
        star (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ p.2)
      exact (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).map_star' p.2
  map_smul' c p := funext fun i ↦ by
    fin_cases i
    · rfl
    · exact map_smul (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ) c p.2

/-- The unitization `M_n⁺¹ ≅ M_n × ℂ` of a full matrix algebra is nuclear. -/
private theorem isNuclear_unitization_cstarMatrix (n : ℕ) :
    IsNuclear (CStarMatrix (Fin n) (Fin n) ℂ)⁺¹ :=
  .of_starAlgEquiv ((Unitization.prodStarAlgEquiv ℂ _).trans (prodComplexStarAlgEquiv n))

end TauCeti.CStarAlgebra

namespace CompletelyPositiveMap

variable {A B : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Unitization of nuclear contractions.** The unital extension `λ + a ↦ λ + φ a` of a nuclear
contraction `φ` is a nuclear contraction. -/
theorem IsNuclearContraction.unitization {φ : A →CP B} (h : φ.IsNuclearContraction) :
    (φ.unitization h.norm_apply_le).IsNuclearContraction := by
  classical
  refine IsNuclearContraction.of_forall_exists fun F ε hε ↦ ?_
  obtain ⟨n, α, β, hα, hβ, hF⟩ :=
    isNuclearContraction_iff.1 h (F.image fun x : A⁺¹ ↦ x.snd) ε hε
  have hid := (TauCeti.CStarAlgebra.isNuclear_unitization_cstarMatrix n).isNuclearContraction_id
  refine ⟨(β.unitization hβ).comp (α.unitization hα), ?_, fun x hx ↦ ?_⟩
  · simpa using (hid.comp_right _ (norm_unitization_apply_le α hα)).comp_left _
      (norm_unitization_apply_le β hβ)
  · have hx' : ((β (α x.snd) - φ x.snd : B) : B⁺¹) =
        ((β.unitization hβ).comp (α.unitization hα)) x - φ.unitization h.norm_apply_le x := by
      ext <;> simp
    rw [← hx', Unitization.norm_inr]
    exact hF _ (Finset.mem_image_of_mem _ hx)

/-- An element of the unitization with zero scalar part is the image of its `A`-part. -/
private theorem inr_snd_of_fst_eq_zero {R A : Type*} [Zero R] {x : Unitization R A}
    (hx : x.fst = 0) : (x.snd : Unitization R A) = x := by
  ext <;> simp [hx]

section Compression

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

open Unitization

/-- For `e ∈ A`, the compression `x ↦ e⋆ x e` of the unitization `A⁺¹` into `A`, as a completely
positive map: the products `e⋆ x e` lie in the ideal `A` of `A⁺¹`, and compressing a positive
matrix over `A⁺¹` gives a positive matrix over `A`
(`CStarMatrix.star_left_conjugate_unitization_nonneg`). -/
noncomputable def unitizationCompression (e : A) : A⁺¹ →CP A where
  toLinearMap := sndHom ℂ ℂ A ∘ₗ LinearMap.mulLeftRight ℂ (star (e : A⁺¹), (e : A⁺¹))
  map_cstarMatrix_nonneg' k M hM := by
    convert CStarMatrix.star_left_conjugate_unitization_nonneg hM e using 1
    ext i j
    simp [add_mul, smul_mul_assoc, add_comm]

@[simp]
theorem unitizationCompression_apply (e : A) (x : A⁺¹) :
    unitizationCompression e x = (star (e : A⁺¹) * x * e).snd :=
  (rfl)

theorem unitizationCompression_apply_inr (e a : A) :
    unitizationCompression e (a : A⁺¹) = star e * a * e := by
  simp [← inr_star, ← inr_mul]

/-- For a contraction `e`, the compression `x ↦ e⋆ x e` is a contraction. -/
theorem norm_unitizationCompression_apply_le {e : A} (he : ‖e‖ ≤ 1) (x : A⁺¹) :
    ‖unitizationCompression e x‖ ≤ ‖x‖ := by
  rw [← norm_inr (𝕜 := ℂ), unitizationCompression_apply, inr_snd_of_fst_eq_zero (by simp)]
  calc ‖star (e : A⁺¹) * x * e‖ ≤ ‖star (e : A⁺¹)‖ * ‖x‖ * ‖(e : A⁺¹)‖ := norm_mul₃_le
    _ ≤ 1 * ‖x‖ * 1 := by
      gcongr <;> simpa [norm_star, norm_inr] using he
    _ = ‖x‖ := by ring

end Compression

end CompletelyPositiveMap

namespace TauCeti.CStarAlgebra

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **The unitization of a nuclear C⋆-algebra is nuclear.** The unital extension of the identity
of `A` is the identity of `A⁺¹`. -/
instance isNuclear_unitization [IsNuclear A] : IsNuclear A⁺¹ :=
  ⟨by simpa using (IsNuclear.isNuclearContraction_id (A := A)).unitization⟩

open CompletelyPositiveMap in
/-- **A C⋆-algebra with nuclear unitization is nuclear.** For `e` in an increasing approximate
unit, the composite `A → A⁺¹ → A` of the inclusion and the compression `x ↦ e x e` is a nuclear
contraction, since the identity of `A⁺¹` is, and it converges pointwise to the identity of `A`. -/
theorem IsNuclear.of_unitization [IsNuclear A⁺¹] : IsNuclear A := by
  refine ⟨IsNuclearContraction.of_forall_exists fun F ε hε ↦ ?_⟩
  have hl := _root_.CStarAlgebra.increasingApproximateUnit A
  have := hl.neBot
  have hF : ∀ᶠ e in _root_.CStarAlgebra.approximateUnit A, ∀ a ∈ F, dist (e * a * e) a < ε :=
    (Filter.eventually_all_finset F).2 fun a _ ↦
      (hl.tendsto_mul_self a).eventually (Metric.ball_mem_nhds a hε)
  obtain ⟨e, he0, he1, hF⟩ := (hl.eventually_nonneg.and (hl.eventually_norm.and hF)).exists
  let ι : A →CP A⁺¹ := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
    (Unitization.inrNonUnitalStarAlgHom ℂ A)
  refine ⟨(unitizationCompression e).comp ((CompletelyPositiveMap.id A⁺¹).comp ι), ?_,
    fun a ha ↦ ?_⟩
  · exact (IsNuclear.isNuclearContraction_id.comp_right ι fun a ↦
      (Unitization.norm_inr (𝕜 := ℂ) a).le).comp_left _
      (norm_unitizationCompression_apply_le he1)
  · have h := hF a ha
    rw [dist_eq_norm] at h
    simpa [ι, (IsSelfAdjoint.of_nonneg he0).star_eq] using h

/-- A C⋆-algebra is nuclear iff its unitization is. -/
theorem isNuclear_unitization_iff : IsNuclear A⁺¹ ↔ IsNuclear A :=
  ⟨fun _ ↦ .of_unitization, fun _ ↦ inferInstance⟩

/-- **Commutative C⋆-algebras are nuclear**, unital or not: the unitization of a commutative
C⋆-algebra is commutative and unital (`TauCeti.CStarAlgebra.isNuclear_of_commCStarAlgebra`). -/
instance isNuclear_of_nonUnitalCommCStarAlgebra (B : Type*) [NonUnitalCommCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] : IsNuclear B := by
  have : IsNuclear B⁺¹ := isNuclear_of_commCStarAlgebra B⁺¹
  exact .of_unitization

end TauCeti.CStarAlgebra
