/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Scalar
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Fixed spaces at the GL₂ congruence levels

If units lift modulo an ideal `I` of a commutative ring `A`, a vector is fixed by `K₀(I)`
precisely when it is fixed by `K₁(I)` and by all scalar units. Thus the two fixed submodules
agree whenever the scalar units act trivially. Units lift modulo every ideal of a semilocal ring,
such as a local ring. This applies to restrictions of representations of `GL₂(F)` to the
valuation ring and lets one use last-row fixed-space dimensions at the lower-left level.

The scalar hypothesis is essential: for a torsion-free representation over a coefficient domain,
if one scalar unit acts by a coefficient different from one, the `K₀(I)` fixed space vanishes.
No admissibility or irreducibility assumption is needed for these comparisons, and the
level-zero ideal `I = ⊤` is included.
-/

public section

namespace Representation

open Matrix TauCeti

variable {A R V : Type*} [CommRing A] [CommRing R] [AddCommGroup V] [Module R V]

/-- If units lift modulo `I`, the `K₀(I)` fixed space is the intersection of the `K₁(I)` fixed
space with the scalar-unit fixed space. -/
theorem invariants_GL2K0_eq_inf (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A)
    (hI : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom)) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) ⊓
        invariants (ρ.comp (GeneralLinearGroup.scalar (Fin 2))) := by
  ext v
  rw [Submodule.mem_inf, mem_invariants_comp_subtype_iff,
    mem_invariants_comp_subtype_iff, GL2K0.eq_sup_range_scalar I hI, sup_le_iff,
    MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, top_le_iff, ← stabilizer_comp,
    stabilizer_eq_top_iff_mem_invariants]

/-- Over a semilocal ring, such as a local ring, the `K₀(I)` fixed space is the intersection of
the `K₁(I)` fixed space with the scalar-unit fixed space. -/
theorem invariants_GL2K0_eq_inf_of_finite_maximalSpectrum [Finite (MaximalSpectrum A)]
    (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) ⊓
        invariants (ρ.comp (GeneralLinearGroup.scalar (Fin 2))) :=
  invariants_GL2K0_eq_inf ρ I <|
    RingHom.surjective_units_map_of_surjective _ Ideal.Quotient.mk_surjective

/-- If units lift modulo `I` and scalar units act trivially, the `K₀(I)` and `K₁(I)` fixed
submodules coincide. -/
theorem invariants_GL2K0_eq_GL2K1 (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A)
    (hI : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom))
    (hscalar : ∀ (u : Aˣ) (v : V), ρ (GeneralLinearGroup.scalar (Fin 2) u) v = v) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) := by
  rw [invariants_GL2K0_eq_inf ρ I hI]
  have hz : invariants (ρ.comp (GeneralLinearGroup.scalar (Fin 2))) = ⊤ := by
    exact eq_top_iff.mpr fun v _ u ↦ hscalar u v
  rw [hz, inf_top_eq]

/-- If scalar units act trivially, the `K₀(I)` and `K₁(I)` fixed submodules coincide over a
semilocal ring, such as a local ring, at every level. -/
theorem invariants_GL2K0_eq_GL2K1_of_finite_maximalSpectrum [Finite (MaximalSpectrum A)]
    (ρ : Representation R (GL (Fin 2) A) V) (I : Ideal A)
    (hscalar : ∀ (u : Aˣ) (v : V), ρ (GeneralLinearGroup.scalar (Fin 2) u) v = v) :
    invariants (ρ.comp (GL2K0 I).subtype) =
      invariants (ρ.comp (GL2K1 I).subtype) :=
  invariants_GL2K0_eq_GL2K1 ρ I
    (RingHom.surjective_units_map_of_surjective _ Ideal.Quotient.mk_surjective) hscalar

section Domain

variable {K W : Type*} [CommRing K] [IsDomain K] [AddCommGroup W] [Module K W]
  [Module.IsTorsionFree K W]

/-- If a scalar unit acts by a coefficient different from one on a torsion-free representation
over a domain, the `K₀(I)` fixed space vanishes. This obstruction holds over any commutative base
ring `A`. -/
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

end Domain

end Representation
