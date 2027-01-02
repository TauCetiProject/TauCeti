/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.CartanSubalgebra
import TauCeti.Algebra.Lie.Basic

/-!
# Cartan subalgebras, equivalences and ideals

An equivalence of Lie algebras `e : L ≃ₗ⁅R⁆ L'` carries the normalizer of a Lie subalgebra `H` to
the normalizer of its image (`LieSubalgebra.normalizer_map_lieEquiv`), and `H` to an isomorphic
Lie algebra. Hence `H` is a Cartan subalgebra exactly when its image is
(`LieSubalgebra.isCartanSubalgebra_map_lieEquiv_iff`).

A Cartan subalgebra of `L` is also a Cartan subalgebra of every subalgebra of `L` which contains it
(`LieSubalgebra.isCartanSubalgebra_comap_incl`).

The image of a Cartan subalgebra under a surjective homomorphism with central kernel is a Cartan
subalgebra (`LieSubalgebra.isCartanSubalgebra_map_of_ker_le_center`), of which it is the preimage
(`LieSubalgebra.comap_map_eq_self_of_ker_le_center`).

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

variable {H} in
/-- **A Cartan subalgebra is a Cartan subalgebra of every intermediate subalgebra.** -/
theorem isCartanSubalgebra_comap_incl [H.IsCartanSubalgebra] {S : LieSubalgebra R L} (hS : H ≤ S) :
    (H.comap S.incl).IsCartanSubalgebra where
  nilpotent := by
    rw [← ofLe_eq_comap_incl hS]
    exact (equivOfLe hS).nilpotent_iff_equiv_nilpotent.1 inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx ↦ ?_) (le_normalizer _)
    rw [mem_comap, ← IsCartanSubalgebra.self_normalizing (H := H), mem_normalizer_iff]
    exact fun y hy ↦ (mem_normalizer_iff _ x).1 hx ⟨y, hS hy⟩ hy

/-- A self-normalizing subalgebra, such as a Cartan subalgebra, contains the centre, so it is the
preimage of its image under every homomorphism with central kernel. -/
theorem comap_map_eq_self_of_ker_le_center (hH : H.normalizer = H) {f : L →ₗ⁅R⁆ L'}
    (hf : f.ker ≤ LieAlgebra.center R L) : (H.map f).comap f = H := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hcx⟩ := hx
  have hz : x - c ∈ LieAlgebra.center R L :=
    hf (by rw [LieHom.mem_ker, map_sub, sub_eq_zero]; exact hcx.symm)
  have hzH : x - c ∈ H := by
    rw [← hH, mem_normalizer_iff]
    intro y _
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).1 hz y, neg_zero]
    exact zero_mem H
  simpa using add_mem hzH hc

/-- **Cartan subalgebras of central quotients.** The image of a Cartan subalgebra under a surjective
homomorphism with central kernel is a Cartan subalgebra. By
`LieSubalgebra.comap_map_eq_self_of_ker_le_center`, the Cartan subalgebra is its preimage. -/
theorem isCartanSubalgebra_map_of_ker_le_center [H.IsCartanSubalgebra] {f : L →ₗ⁅R⁆ L'}
    (hf : f.ker ≤ LieAlgebra.center R L) (hsurj : Function.Surjective f) :
    (H.map f).IsCartanSubalgebra where
  nilpotent := by
    have h : H.map f = (f.comp H.incl).range := by
      ext x
      simp
    rw [h]
    exact LieHom.isNilpotent_range _
  self_normalizing := by
    have hH := IsCartanSubalgebra.self_normalizing (H := H)
    refine le_antisymm (fun d hd ↦ ?_) (le_normalizer _)
    obtain ⟨x, rfl⟩ := hsurj d
    rw [← mem_comap, comap_map_eq_self_of_ker_le_center H hH hf,
      ← hH, mem_normalizer_iff]
    intro y hy
    rw [← comap_map_eq_self_of_ker_le_center H hH hf, mem_comap, LieHom.map_lie]
    exact (mem_normalizer_iff _ _).1 hd _ ⟨y, hy, rfl⟩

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
