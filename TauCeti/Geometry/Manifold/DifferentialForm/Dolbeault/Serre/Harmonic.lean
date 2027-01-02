/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Vanishing

/-!
# Scalar Dolbeault harmonic forms in every bidegree

Use closedness of the conjugate Hodge star as the co-closedness condition. This includes
antiholomorphic degree zero, where it is automatic for a Hermitian metric. The conjugate
star exchanges the two closedness conditions, with square the usual Hodge sign.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {n p q p' q' l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)))

local notation "J" => ofComplexManifold E M

variable (hJ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
  ⟪ofComplexManifold E M x u, v⟫ = -⟪u, ofComplexManifold E M x v⟫)

namespace Dolbeault

/-- Scalar harmonic forms of type `(p,q)`, described by the two closedness equations.
The parameter `l` is the complementary total degree. -/
def harmonicForms (hkl : p + q + l = 2 * n) :
    Submodule ℂ ((J).typeForms (F := ℂ) p q) :=
  closedForms E M ℂ p q ⊓ LinearMap.ker
    ((J).delBar.comp ((barHodgeStar o hkl).comp ((J).typeForms (F := ℂ) p q).subtype))

/-- The two closedness equations defining harmonicity. -/
theorem mem_harmonicForms (hkl : p + q + l = 2 * n) (β : (J).typeForms (F := ℂ) p q) :
    β ∈ harmonicForms o hkl ↔ (J).delBar β.val = 0 ∧ (J).delBar (barHodgeStar o hkl β.val) = 0 := by
  rw [harmonicForms, Submodule.mem_inf, mem_closedForms, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.comp_apply, Submodule.subtype_apply]

/-- Every harmonic form is closed. -/
theorem harmonicForms_le_closedForms (hkl : p + q + l = 2 * n) :
    harmonicForms o hkl ≤ closedForms E M ℂ p q := by
  rw [harmonicForms]
  exact inf_le_left

include hJ in
/-- In antiholomorphic degree zero the second equation is automatic, since the conjugate
Hodge star has top antiholomorphic degree. This includes complex dimension zero. -/
theorem harmonicForms_zero (hkl : p + 0 + l = 2 * n) :
    harmonicForms o hkl = closedForms E M ℂ p 0 := by
  refine le_antisymm (harmonicForms_le_closedForms o hkl) fun β hβ ↦ ?_
  refine (mem_harmonicForms o hkl β).mpr ⟨(mem_closedForms p 0 β).mp hβ, ?_⟩
  have ht := ((J).mem_typeForms p 0 _).mp β.property
  have hd := o.card_eq.symm.trans (Fintype.card_fin _)
  by_cases hp : p ≤ n
  · exact (ht.barHodgeStar o hkl hJ hp (Nat.zero_le n)).delBar.eq_zero_of_finrank_lt_two_mul_right
      (by omega)
  · rw [ht.eq_zero_of_finrank_lt_two_mul_left (by omega), map_zero, map_zero]

include hJ in
/-- The conjugate Hodge star carries harmonic forms to harmonic forms of complementary type. -/
theorem typeFormsBarHodgeStarEquiv_mem_harmonicForms (hp : p + p' = n) (hq : q + q' = n)
    (β : (J).typeForms (F := ℂ) p q)
    (hβ : β ∈ harmonicForms (l := p' + q') o (by omega)) :
    (J).typeFormsBarHodgeStarEquiv o hJ hp hq β ∈ harmonicForms (l := p + q) o (by omega) := by
  rw [mem_harmonicForms] at hβ ⊢
  rw [coe_typeFormsBarHodgeStarEquiv_apply, barHodgeStar_barHodgeStar,
    neg_one_pow_smul_eq_neg_one_pow_smul ℂ (S := ℝ), map_smul, hβ.1, smul_zero]
  exact ⟨hβ.2, rfl⟩

/-- The conjugate Hodge star as a conjugate-linear equivalence of harmonic forms, including
both edges of the Hodge diamond. -/
def harmonicBarHodgeStarEquiv (hp : p + p' = n) (hq : q + q' = n) :
    harmonicForms (p := p) (q := q) (l := p' + q') o (by omega) ≃ₗ⋆[ℂ]
      harmonicForms (p := p') (q := q') (l := p + q) o (by omega) :=
  ((J).typeFormsBarHodgeStarEquiv o hJ hp hq).ofSubmodules _ _ <| le_antisymm
    (Submodule.map_le_iff_le_comap.2 (typeFormsBarHodgeStarEquiv_mem_harmonicForms o hJ hp hq))
    fun γ hγ ↦ Submodule.mem_map.2
      ⟨((J).typeFormsBarHodgeStarEquiv o hJ hp hq).symm γ, by
        rw [typeFormsBarHodgeStarEquiv_symm_apply]
        exact Submodule.smul_mem _ _ (typeFormsBarHodgeStarEquiv_mem_harmonicForms o hJ
          (by omega) (by omega) γ hγ), LinearEquiv.apply_symm_apply _ _⟩

/-- On underlying forms this equivalence is the conjugate Hodge star. -/
@[simp]
theorem coe_harmonicBarHodgeStarEquiv_apply (hp : p + p' = n) (hq : q + q' = n)
    (β : harmonicForms (p := p) (q := q) (l := p' + q') o (by omega)) :
    (harmonicBarHodgeStarEquiv o hJ hp hq β).val =
      (J).typeFormsBarHodgeStarEquiv o hJ hp hq β.val := by
  rw [harmonicBarHodgeStarEquiv, LinearEquiv.ofSubmodules_apply]

/-- The inverse on harmonic forms is the signed conjugate star in the opposite direction. -/
@[simp]
theorem harmonicBarHodgeStarEquiv_symm_apply (hp : p + p' = n) (hq : q + q' = n)
    (γ : harmonicForms (p := p') (q := q') (l := p + q) o (by omega)) :
    (harmonicBarHodgeStarEquiv o hJ hp hq).symm γ =
      (-1 : ℂ) ^ ((p + q) * (p' + q')) •
        harmonicBarHodgeStarEquiv o hJ (by omega) (by omega) γ := by
  apply Subtype.ext
  rw [Submodule.coe_smul, coe_harmonicBarHodgeStarEquiv_apply, harmonicBarHodgeStarEquiv,
    LinearEquiv.ofSubmodules_symm_apply, typeFormsBarHodgeStarEquiv_symm_apply]

/-- The sign of the square on harmonic forms in complementary bidegrees. -/
@[simp]
theorem harmonicBarHodgeStarEquiv_harmonicBarHodgeStarEquiv
    (hp : p + p' = n) (hq : q + q' = n)
    (β : harmonicForms (p := p) (q := q) (l := p' + q') o (by omega)) :
    harmonicBarHodgeStarEquiv o hJ (by omega) (by omega)
        (harmonicBarHodgeStarEquiv o hJ hp hq β) =
      (-1 : ℂ) ^ ((p + q) * (p' + q')) • β := by
  apply Subtype.ext
  rw [coe_harmonicBarHodgeStarEquiv_apply, coe_harmonicBarHodgeStarEquiv_apply,
    typeFormsBarHodgeStarEquiv_typeFormsBarHodgeStarEquiv, Submodule.coe_smul]

end Dolbeault

end TauCeti
