/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.StrictlyTriangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.ModulusChar

/-!
# The principal series of `GL₂(F)` as normalized parabolic induction

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `r` be a unit of
the coefficient ring with `r² = q`.

For characters `χ₁`, `χ₂` of `Fˣ`, the vectors of the normalized induction of `χ₁ ⊗ χ₂` from the
upper triangular subgroup satisfy `f ((a b; 0 d) g) = χ₁(a) χ₂(d) |a / d|^{1/2} f(g)`.
-/

public section

open CategoryTheory Matrix Representation ValuativeRel

namespace TauCeti.SmoothRep

variable {A : Type} [CommRing A] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **The principal series of `GL₂(F)`.** Let `χ` be the character `diag(a, d) ↦ χ₁(a) χ₂(d)` of the
diagonal matrices. A vector `f` of its normalized induction satisfies
`f ((a b; 0 d) g) = χ₁(a) χ₂(d) |a / d|^{1/2} f(g)`. Here `|a / d| = q ^ (v(d) - v(a))`, so its
square root is `r ^ (v(d) - v(a))`. -/
example (r : Aˣ) (χ₁ χ₂ : Fˣ →* Aˣ) {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ}
    (hχ : IsSmoothCharacter χ)
    (h : ∀ (t : leviSubgroup (id : Fin 2 → Fin 2) F) (a d : Fˣ), (t : GL (Fin 2) F).val 0 0 = a →
      (t : GL (Fin 2) F).val 1 1 = d → χ t = χ₁ a * χ₂ d)
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} A id r).obj
      ((twist χ hχ).obj (of (trivial A _ A)))).obj)
    (p : upperTriangularGroup (Fin 2) F) (a d : Fˣ) (ha : (p : GL (Fin 2) F).val 0 0 = a)
    (hd : (p : GL (Fin 2) F).val 1 1 = d) (g : GL (Fin 2) F) :
    f.val.val (p * g) = (χ₁ a * χ₂ d) •
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) • f.val.val g := by
  let p' : blockTriangularGroup F (id : Fin 2 → Fin 2) :=
    Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p
  have hδ : blockModulusChar F id r p' =
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) := by
    have hs : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun x ↦ x.fst < x.snd) = {(0, 1)} := by
      decide
    have h₀ : UpperTriangularGroup.diag p 0 = a := Units.ext (by simp [ha])
    have h₁ : UpperTriangularGroup.diag p 1 = d := Units.ext (by simp [hd])
    rw [Units.blockModulusChar_id, borelModulusChar_apply, hs, Finset.prod_singleton, h₀, h₁]
    simp [_root_.zpow_sub, mul_comm]
  have hχp : χ (leviProjection id F p') = χ₁ a * χ₂ d :=
    h _ a d (by simp [p', ha]) (by simp [p', hd])
  have h₁ := normalizedParabolicIndGL_obj_apply_mul.{0, 0, 0, 0} r _ f p' g
  have h₂ := twist_obj_obj_ρ_apply χ hχ (of (trivial A _ A)) (leviProjection id F p') (f.val.val g)
  rw [hχp] at h₂
  exact h₁.trans ((congrArg₂ (fun (s : Aˣ) (y : A) ↦ s • y) hδ h₂).trans
    (smul_comm (α := A) _ _ _))

end TauCeti.SmoothRep
