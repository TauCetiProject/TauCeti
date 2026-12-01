/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Exact.Split
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic

/-!
# The wedge product along a submodule does not depend on the section

Let `F` be a finitely generated submodule of a module `M` over a domain `R`, of rank at most `p`,
and let `s` be a section of the quotient map `M → M ⧸ F`. Through the splitting
`F × M ⧸ F ≃ M`, `(x, y) ↦ x + s y` (`Submodule.prodEquivOfSection`), the wedge product
`TauCeti.exteriorPower.wedgeTensor` gives a map `⋀ᵖ F ⊗ ⋀^q (M ⧸ F) → ⋀ⁿ M`, `p + q = n`,

`(x₁ ∧ ⋯ ∧ x_p) ⊗ (y₁ ∧ ⋯ ∧ y_q) ↦ x₁ ∧ ⋯ ∧ x_p ∧ s y₁ ∧ ⋯ ∧ s y_q`.

When `⋀ⁿ M` is torsion-free, this map does not depend on `s`: two sections differ by a map into
`F`, and an exterior product with more than `rank F` factors in `F` vanishes
(`Submodule.ιMulti_eq_of_sub_mem`).

## Main results

* `TauCeti.exteriorPower.prodEquivOfSection_wedgeTensor_eq`: the map is the same for any two
  sections.
-/

public section

namespace TauCeti

namespace exteriorPower

open _root_.exteriorPower
open scoped TensorProduct

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  (F : Submodule R M) [Module.Finite R F] {s s' : M ⧸ F →ₗ[R] M}

/-- **Independence of the section**: for a finitely generated submodule `F` of rank at most `p`
and sections `s, s'` of `M → M ⧸ F`, the maps `x ⊗ y ↦ x ∧ s y` and `x ⊗ y ↦ x ∧ s' y`,
`⋀ᵖ F ⊗ ⋀^q (M ⧸ F) → ⋀ⁿ M`, agree when `⋀ⁿ M` is torsion-free. -/
theorem prodEquivOfSection_wedgeTensor_eq (hs : F.mkQ ∘ₗ s = LinearMap.id)
    (hs' : F.mkQ ∘ₗ s' = LinearMap.id) {p q n : ℕ} [Module.IsTorsionFree R (⋀[R]^n M)]
    (hp : Module.finrank R F ≤ p) (hpq : p + q = n) (t : ⋀[R]^p F ⊗[R] ⋀[R]^q (M ⧸ F)) :
    (F.prodEquivOfSection s hs).exteriorPower n (wedgeTensor R F (M ⧸ F) p q n hpq t) =
      (F.prodEquivOfSection s' hs').exteriorPower n (wedgeTensor R F (M ⧸ F) p q n hpq t) := by
  classical
  subst hpq
  suffices H : ((F.prodEquivOfSection s hs).exteriorPower (p + q)).toLinearMap ∘ₗ
      wedgeTensor R F (M ⧸ F) p q (p + q) rfl =
      ((F.prodEquivOfSection s' hs').exteriorPower (p + q)).toLinearMap ∘ₗ
      wedgeTensor R F (M ⧸ F) p q (p + q) rfl from LinearMap.congr_fun H t
  refine TensorProduct.ext (linearMap_ext (AlternatingMap.ext fun u ↦
    linearMap_ext (AlternatingMap.ext fun v ↦ ?_)))
  change (F.prodEquivOfSection s hs).exteriorPower (p + q)
      (wedgeTensor R F (M ⧸ F) p q (p + q) rfl (ιMulti R p u ⊗ₜ ιMulti R q v)) =
    (F.prodEquivOfSection s' hs').exteriorPower (p + q)
      (wedgeTensor R F (M ⧸ F) p q (p + q) rfl (ιMulti R p u ⊗ₜ ιMulti R q v))
  simp only [wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id,
    LinearEquiv.exteriorPower_apply_ιMulti]
  -- The first `p` factors are those of `u`, in `F`; the others differ by `s (v j) - s' (v j)`.
  refine F.ιMulti_eq_of_sub_mem (Finset.univ.map (Fin.castAddEmb q)) (by simpa using hp)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    simp [Submodule.prodEquivOfSection_apply]
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    simp [Submodule.prodEquivOfSection_apply]
  · obtain ⟨j, rfl⟩ : ∃ j, i = Fin.natAdd p j := by
      induction i using Fin.addCases with
      | left j => exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ j)) hi
      | right j => exact ⟨j, rfl⟩
    have h₁ := LinearMap.congr_fun hs (v j)
    have h₂ := LinearMap.congr_fun hs' (v j)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply] at h₁ h₂
    simp [Submodule.prodEquivOfSection_apply, ← Submodule.Quotient.mk_eq_zero, h₁, h₂]

end exteriorPower

end TauCeti
