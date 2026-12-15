/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Scalar
public import TauCeti.RepresentationTheory.Stabilizer

/-!
# Fixed spaces at the GL₂ congruence levels

Over a commutative local ring `A`, a vector is fixed by `K₀(I)` precisely when it is fixed
by `K₁(I)` and by all scalar units. Thus the two fixed submodules agree whenever the scalar
units act trivially. This applies to restrictions of representations of `GL₂(F)` to the
valuation ring and lets one use last-row fixed-space dimensions at the lower-left level.

The scalar hypothesis is essential: over a coefficient field, if one scalar unit acts by a
coefficient different from one, the `K₀(I)` fixed space vanishes. No admissibility or irreducibility
assumption is needed for these comparisons, and the level-zero ideal `I = ⊤` is included.
-/

public section

namespace Representation

open Matrix TauCeti

variable {A R V : Type*} [CommRing A] [CommRing R] [AddCommGroup V] [Module R V]

/-- Over a local ring, the `K₀(I)` fixed space is the intersection of the `K₁(I)` fixed
space with the scalar-unit fixed space. -/
theorem invariants_GL2K0_eq_inf [IsLocalRing A]
    (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) ⊓
        invariants (ρ.comp (GeneralLinearGroup.scalar (Fin 2))) := by
  ext v
  rw [Submodule.mem_inf, mem_invariants_comp_subtype_iff,
    mem_invariants_comp_subtype_iff, GL2K0.eq_sup_range_scalar_of_isLocalRing, sup_le_iff]
  constructor
  · rintro ⟨hk, hz⟩
    exact ⟨hk, fun u ↦ mem_stabilizer.mp (hz (MonoidHom.mem_range.mpr ⟨u, rfl⟩))⟩
  · rintro ⟨hk, hz⟩
    refine ⟨hk, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact mem_stabilizer.mpr (hz u)

/-- If scalar units act trivially, the `K₀(I)` and `K₁(I)` fixed submodules coincide over
a local ring, at every level. -/
theorem invariants_GL2K0_eq_GL2K1 [IsLocalRing A]
    (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A)
    (hscalar : ∀ (u : Aˣ) (v : V), ρ (GeneralLinearGroup.scalar (Fin 2) u) v = v) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) := by
  rw [invariants_GL2K0_eq_inf ρ I]
  have hz : invariants (ρ.comp (GeneralLinearGroup.scalar (Fin 2))) = ⊤ := by
    exact eq_top_iff.mpr fun v _ u ↦ hscalar u v
  rw [hz, inf_top_eq]

section Field

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- If a scalar unit acts by a coefficient different from one, the `K₀(I)` fixed space
vanishes. This obstruction holds over any commutative base ring `A`. -/
theorem invariants_GL2K0_eq_bot_of_scalar
    (ρ : Representation K (GL (Fin 2) A) W) (I : Ideal A) (u : Aˣ) {a : K}
    (ha : a ≠ 1)
    (hscalar : ∀ v : W, ρ (GeneralLinearGroup.scalar (Fin 2) u) v = a • v) :
    invariants (ρ.comp (GL2K0 I).subtype) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hfix := hv ⟨GeneralLinearGroup.scalar (Fin 2) u, GL2K0.scalar_mem I u⟩
  have hs : a • v = v := (hscalar v).symm.trans hfix
  have hz : (a - 1) • v = 0 := by rw [sub_smul, one_smul, hs, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

end Field

end Representation
