/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer

/-!
# Cartan subalgebras, equivalences and ideals

An equivalence of Lie algebras `e : L ≃ₗ⁅R⁆ L'` carries the normalizer of a Lie subalgebra `H` to
the normalizer of its image (`LieSubalgebra.normalizer_map_lieEquiv`), and `H` to an isomorphic
Lie algebra. Hence `H` is a Cartan subalgebra exactly when its image is
(`LieSubalgebra.isCartanSubalgebra_map_lieEquiv_iff`).

An automorphism of a Lie algebra over a field that maps a finite-dimensional subalgebra `H` into
itself maps `H` onto itself (`LieSubalgebra.map_eq_self_of_forall_mem`), and hence also the
normalizer of `H` (`LieSubalgebra.map_normalizer_eq_self_of_forall_mem`).

A Cartan subalgebra `H` also detects the direct factors of `L`: if `L` is the direct sum of two
ideals `J` and `J'` and `J` meets `H` trivially, then `J` is zero
(`LieIdeal.eq_bot_of_isCompl_of_disjoint_cartan`). Indeed the projection to `J` commutes with the
action of `H`, so it maps `H` into itself, hence to zero. So `H` lies in `J'`, and `J` centralizes
`H` and is contained in it.
-/

public section

namespace LieSubalgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (H : LieSubalgebra R L)

/-- An equivalence of Lie algebras carries the normalizer of a Lie subalgebra to the normalizer of
its image. -/
theorem normalizer_map_lieEquiv :
    (H.map (e : L →ₗ⁅R⁆ L')).normalizer = H.normalizer.map (e : L →ₗ⁅R⁆ L') := by
  ext x
  rw [mem_map_submodule, Submodule.mem_map_equiv, mem_toSubmodule,
    mem_normalizer_iff, mem_normalizer_iff]
  have hsymm (y : L') : e.toLinearEquiv.symm y = e.symm y := rfl
  simp only [mem_map_submodule, Submodule.mem_map_equiv, mem_toSubmodule, hsymm]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [LieEquiv.map_lie] using h (e y) (by simpa using hy)
  · simpa [LieEquiv.map_lie] using h _ hy

section Automorphism

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {φ : L ≃ₗ⁅K⁆ L}
  {U : LieSubalgebra K L} [FiniteDimensional K U]

/-- An automorphism that maps a finite-dimensional Lie subalgebra into itself maps it onto
itself. -/
theorem map_eq_self_of_forall_mem (h : ∀ u ∈ U, φ u ∈ U) : U.map (φ : L →ₗ⁅K⁆ L) = U :=
  toSubmodule_injective
    (φ.toLinearEquiv.map_eq_self_of_map_le (Submodule.map_le_iff_le_comap.mpr h))

/-- An automorphism that maps a finite-dimensional Lie subalgebra into itself maps its normalizer
onto itself. -/
theorem map_normalizer_eq_self_of_forall_mem (h : ∀ u ∈ U, φ u ∈ U) :
    U.normalizer.map (φ : L →ₗ⁅K⁆ L) = U.normalizer := by
  rw [← normalizer_map_lieEquiv, map_eq_self_of_forall_mem h]

end Automorphism

/-- **Cartan subalgebras are preserved by Lie algebra equivalences.** The image of a Lie subalgebra
`H` under an equivalence of Lie algebras is a Cartan subalgebra exactly when `H` is. -/
theorem isCartanSubalgebra_map_lieEquiv_iff :
    (H.map (e : L →ₗ⁅R⁆ L')).IsCartanSubalgebra ↔ H.IsCartanSubalgebra := by
  have hnil : LieRing.IsNilpotent (H.map (e : L →ₗ⁅R⁆ L')) ↔ LieRing.IsNilpotent H :=
    (e.lieSubalgebraMap H).nilpotent_iff_equiv_nilpotent.symm
  have hnorm : (H.map (e : L →ₗ⁅R⁆ L')).normalizer = H.map (e : L →ₗ⁅R⁆ L') ↔
      H.normalizer = H := by
    rw [normalizer_map_lieEquiv]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    ext x
    simpa [mem_map_submodule, Submodule.mem_map_equiv] using SetLike.ext_iff.1 h (e x)
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨hnil.1 h₁, hnorm.1 h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨hnil.2 h₁, hnorm.2 h₂⟩⟩

end LieSubalgebra

/-- An ideal that has a complementary ideal and meets a Cartan subalgebra trivially is zero. -/
theorem LieIdeal.eq_bot_of_isCompl_of_disjoint_cartan {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {H : LieSubalgebra R L} [H.IsCartanSubalgebra] {J J' : LieIdeal R L}
    (hcompl : IsCompl J J') (hJ : Disjoint J.toSubmodule H.toSubmodule) : J = ⊥ := by
  have hself {x : L} (hx : ∀ w ∈ H, ⁅w, x⁆ ∈ H) : x ∈ H := by
    rwa [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff']
  -- By induction along the upper central series of `H`, the components in `J` lie in `H`.
  have hucs (k : ℕ) : ∀ x ∈ (⊥ : LieSubmodule R H H).ucs k,
      ∀ y ∈ J, ∀ z ∈ J', y + z = x → y ∈ H := by
    induction k with
    | zero =>
      intro x hx y hy z hz h
      have hyz : y = -z := eq_neg_of_add_eq_zero_left (by simp_all)
      have hy0 : y ∈ J ⊓ J' := ⟨hy, hyz ▸ neg_mem hz⟩
      rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hy0
      exact hy0 ▸ H.zero_mem
    | succ k ih =>
      intro x hx y hy z hz h
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer] at hx
      exact hself fun w hw ↦ ih _ (hx ⟨w, hw⟩) _ (lie_mem_right R L J w y hy) _
        (lie_mem_right R L J' w z hz) (by rw [← lie_add, h, LieSubalgebra.coe_bracket])
  obtain ⟨k, hk⟩ :=
    (LieModule.isNilpotent_iff_exists_ucs_eq_top R (L := H) (M := H)).1 inferInstance
  have hle {x : L} (hx : x ∈ H) : x ∈ J' := by
    obtain ⟨y, hy, z, hz, rfl⟩ :=
      (LieSubmodule.mem_sup _ _ x).1 (hcompl.sup_eq_top ▸ LieSubmodule.mem_top x)
    have hyH : y ∈ H := hucs k ⟨_, hx⟩ (hk ▸ LieSubmodule.mem_top _) y hy z hz rfl
    rwa [Submodule.disjoint_def.1 hJ y hy hyH, zero_add]
  refine (LieSubmodule.eq_bot_iff J).2 fun x hx ↦
    Submodule.disjoint_def.1 hJ x hx (hself fun w hw ↦ ?_)
  rw [lie_eq_zero_of_disjoint hcompl.disjoint.symm (hle hw) hx]
  exact H.zero_mem
