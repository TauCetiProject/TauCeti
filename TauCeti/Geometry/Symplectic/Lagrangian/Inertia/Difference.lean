/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Inertia of two graphs over a common subspace

Fix a vertical isotropic subspace `F`. Each complement of `F` determines a Leray graph
form on the same reference subspace `H`. For two complements `A` and `C`, the displacement
from `A` to `C` is the difference of their vertical displacements from `H`. This gives
a signature formula for the inertia index of `(F, A, C)` on `H`, even when the reference
subspace meets the vertical.
-/

public section

open LinearMap Submodule

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)
  {F A C H : Submodule ℝ V}

/-- Evaluating the Leray form at the lift to the first graph subtracts its contribution
from that of the second graph. Only the vertical must be isotropic. -/
theorem lerayGraphForm_add_lerayGraphMap (hF : σ.IsIsotropic F)
    (ha : IsCompl F A) (hc : IsCompl F C) (x : H) :
    σ.toBilinForm.lerayGraphForm hc A
        ⟨(x : V) + lerayGraphMap ha H x, add_lerayGraphMap_mem ha H x⟩ =
      σ.toBilinForm.lerayGraphForm hc H x - σ.toBilinForm.lerayGraphForm ha H x := by
  let y : A := ⟨(x : V) + lerayGraphMap ha H x, add_lerayGraphMap_mem ha H x⟩
  let a := lerayGraphMap ha H x
  let c := lerayGraphMap hc H x
  have he : (lerayGraphMap hc A y : V) = (c : V) - a := by
    apply lerayGraphMap_eq_of_mem (F.sub_mem c.property a.property)
    change (x : V) + a + ((c : V) - a) ∈ C
    rw [add_assoc, add_sub_cancel]
    exact add_lerayGraphMap_mem hc H x
  simp only [BilinForm.lerayGraphForm_apply]
  change ⅟(2 : ℝ) * σ.toBilinForm y (lerayGraphMap hc A y) =
    ⅟(2 : ℝ) * σ.toBilinForm x c - ⅟(2 : ℝ) * σ.toBilinForm x a
  rw [he, show (y : V) = (x : V) + a from rfl, map_add, LinearMap.add_apply,
    show σ.toBilinForm a ((c : V) - a) = 0 from
      isIsotropic_iff.mp hF _ a.property _ (F.sub_mem c.property a.property),
    add_zero, map_sub, mul_sub]

/-- A finite-dimensional supplement to an isotropic subspace forces finite dimension.
The vertical embeds in the dual of the supplement by the symplectic pairing. -/
theorem finiteDimensional_of_isIsotropic_of_codisjoint [FiniteDimensional ℝ H]
    (hF : σ.IsIsotropic F) (hH : Codisjoint F H) : FiniteDimensional ℝ V := by
  let b := σ.toBilinForm.compl₁₂ F.subtype H.subtype
  have hb : Function.Injective b := by
    refine (injective_iff_map_eq_zero b).mpr fun x hx ↦ Subtype.ext ?_
    apply σ.nondegenerate.1
    intro v
    obtain ⟨u, w, hu, hw, rfl⟩ := codisjoint_iff_exists_add_eq.mp hH v
    rw [map_add, show σ.toBilinForm x u = 0 from isIsotropic_iff.mp hF _ x.property _ hu,
      zero_add]
    exact LinearMap.congr_fun hx ⟨w, hw⟩
  have := FiniteDimensional.of_injective b hb
  have h : FiniteDimensional ℝ ↥(F ⊔ H) := inferInstance
  rw [hH.eq_top] at h
  exact FiniteDimensional.of_surjective (Submodule.topEquiv (R := ℝ) (M := V)).toLinearMap
    (Submodule.topEquiv (R := ℝ) (M := V)).surjective

/-- The inertia of two graphs is the signature of the difference of their Leray forms
on any subspace spanning the ambient space together with the vertical. -/
theorem inertiaIndex_eq_signature_sub (hF : σ.IsIsotropic F)
    (hC : σ.IsIsotropic C) (ha : IsCompl F A) (hc : IsCompl F C) (hH : Codisjoint F H) :
    let Q := σ.toBilinForm.lerayGraphForm hc H - σ.toBilinForm.lerayGraphForm ha H
    σ.inertiaIndex F A C = (sigPos Q : ℤ) - sigNeg Q := by
  by_cases hV : FiniteDimensional ℝ V
  case neg =>
    have hn : ¬Module.Finite ℝ H :=
      fun _ ↦ hV (σ.finiteDimensional_of_isIsotropic_of_codisjoint hF hH)
    have hp : ¬Module.Finite ℝ (F × A × C) := by
      intro h
      let g := (LinearMap.fst ℝ A C) ∘ₗ (LinearMap.snd ℝ F (A × C))
      have := FiniteDimensional.of_surjective g (fun a ↦ ⟨(0, a, 0), rfl⟩)
      exact hV (σ.finiteDimensional_of_isIsotropic_of_codisjoint hF ha.codisjoint)
    simp only [inertiaIndex_def, QuadraticForm.sigPos_eq_zero_of_not_finite _ hn,
      QuadraticForm.sigNeg_eq_zero_of_not_finite _ hn,
      QuadraticForm.sigPos_eq_zero_of_not_finite _ hp,
      QuadraticForm.sigNeg_eq_zero_of_not_finite _ hp]
  let f : H →ₗ[ℝ] A := (H.subtype + F.subtype ∘ₗ lerayGraphMap ha H).codRestrict A
    (add_lerayGraphMap_mem ha H)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (mem_iff_exists_add_lerayGraphMap (h := ha) hH).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  have he : (σ.toBilinForm.lerayGraphForm hc A).comp f =
      σ.toBilinForm.lerayGraphForm hc H - σ.toBilinForm.lerayGraphForm ha H := by
    ext x
    exact σ.lerayGraphForm_add_lerayGraphMap hF ha hc x
  dsimp only
  rw [σ.inertiaIndex_eq_signature_lerayGraphForm hF hC hc, ← he,
    QuadraticForm.sigPos_comp_of_surjective _ hf, QuadraticForm.sigNeg_comp_of_surjective _ hf]

end TauCeti.SymplecticForm
