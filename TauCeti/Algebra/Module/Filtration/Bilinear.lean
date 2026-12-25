/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import TauCeti.Algebra.Module.Filtration.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Bilinear maps on graded pieces

A bilinear map `f : M × N → P` which respects increasing filtrations of the three modules, that is
`f (F p, G q) ⊆ H (p + q)`, induces bilinear maps `gr_p F × gr_q G → gr_(p + q) H` on the graded
pieces. For `f` the universal bilinear map to `M ⊗ N` and `H` the tensor product filtration, these
are the maps `gr_p F ⊗ gr_q G → gr_(p + q) (M ⊗ N)`.

## Main definitions

* `TauCeti.GradedPiece.map₂`: the bilinear map on graded pieces induced by a filtered bilinear map.
-/

public section

namespace TauCeti

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {F : ℤ → Submodule R M} {G : ℤ → Submodule R N}
  {H : ℤ → Submodule R P}

/-- The bilinear map `gr_p F × gr_q G → gr_r H`, for `p + q = r`, induced by a bilinear map which
respects the filtrations. -/
noncomputable def GradedPiece.map₂ (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ p q, Submodule.map₂ f (F p) (G q) ≤ H (p + q)) {p q r : ℤ} (h : p + q = r) :
    GradedPiece F p →ₗ[R] GradedPiece G q →ₗ[R] GradedPiece H r :=
  have hmem {a b c : ℤ} (hab : a + b = c) {x : M} (hx : x ∈ F a) {y : N} (hy : y ∈ G b) :
      f x y ∈ H c := hab ▸ hf a b (Submodule.apply_mem_map₂ f hx hy)
  (LinearMap.mk₂ R (fun (x : F p) (y : G q) ↦
      (Submodule.Quotient.mk ⟨f x y, hmem h x.property y.property⟩ : GradedPiece H r))
    (fun x₁ x₂ y ↦ by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (f.map_add₂ x₁ x₂ y)))
    (fun c x y ↦ by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (f.map_smul₂ c x y)))
    (fun x y₁ y₂ ↦ by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext ((f x).map_add y₁ y₂)))
    (fun c x y ↦ by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext ((f x).map_smul c y)))).liftQ₂ _ _
    (fun _ hx ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun y ↦
      (Submodule.Subquotient.mk_eq_zero_iff _).2 (hmem (by omega) hx y.property))
    (fun _ hy ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun x ↦
      (Submodule.Subquotient.mk_eq_zero_iff _).2 (hmem (by omega) x.property hy))

/-- The induced map sends the classes of `x` and `y` to the class of `f x y`. -/
@[simp]
theorem GradedPiece.map₂_mk_mk (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ p q, Submodule.map₂ f (F p) (G q) ≤ H (p + q)) {p q r : ℤ} (h : p + q = r)
    (x : F p) (y : G q) :
    GradedPiece.map₂ f hf h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨f x y, h ▸ hf p q (Submodule.apply_mem_map₂ f x.property y.property)⟩ := by
  rw [GradedPiece.map₂, LinearMap.liftQ₂_mk, LinearMap.mk₂_apply]

end TauCeti
