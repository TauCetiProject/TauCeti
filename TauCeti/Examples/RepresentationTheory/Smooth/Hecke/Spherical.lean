/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Complex.Cardinality
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.GeneralLinear
public import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Examples for the spherical line of `GL_n`

Let `F` be a nonarchimedean local field. The `GL_n(𝒪[F])`-invariants of an irreducible smooth
representation of `GL_n(F)` over `ℂ` have dimension at most one. When they are finite-dimensional,
each nonzero invariant vector spans them, and the Hecke algebra of level `GL_n(𝒪[F])` acts on them,
if they are nonzero, through a unique character. The trivial representation has a
line of invariants, and a one-dimensional representation that is nontrivial on `GL_n(𝒪[F])` has
none.
-/

public section

open HeckeRing.GLn Matrix Representation TauCeti ValuativeRel

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

-- The invariants of an irreducible admissible representation have dimension at most one.
example {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin n) F) V) [ρ.IsIrreducible] [IsAdmissible ρ] :
    Module.finrank k (invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype)) ≤ 1 :=
  ρ.finrank_spherical_le_one

-- Complex coefficients need no admissibility hypothesis.
example {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) F) V)
    [ρ.IsIrreducible] [IsSmooth ρ] :
    Module.rank ℂ (invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype)) ≤ 1 :=
  ρ.rank_spherical_le_one_of_uncountable

section Line

variable {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
  (ρ : Representation k (GL (Fin n) F) V) [ρ.IsIrreducible] [IsSmooth ρ]
  [Module.Finite k (invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype))]

-- A nonzero spherical vector spans the invariants.
example {v : V} (hv : v ∈ invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype)) (hv0 : v ≠ 0) :
    invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype) = Submodule.span k {v} :=
  HeckeAlgebraLevel.invariants_eq_span_singleton (isOpen_integralGL_integer F (Fin n))
    (hasUnitProOrder_of_algebra ℚ) hv hv0

-- The Hecke algebra acts on nonzero invariants through a unique character.
example [Nontrivial (invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype))] :
    ∃! χ : (HeckeAlgebraLevel (GL (Fin n) F) (integralGL 𝒪[F] F (Fin n)) k)ᵐᵒᵖ →ₐ[k] k,
      ∀ (h : (HeckeAlgebraLevel (GL (Fin n) F) (integralGL 𝒪[F] F (Fin n)) k)ᵐᵒᵖ)
        (v : invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype)), h • v = χ h • v :=
  HeckeAlgebraLevel.existsUnique_algHom_smul_invariants (isOpen_integralGL_integer F (Fin n))
    (hasUnitProOrder_of_algebra ℚ)

end Line

-- The trivial representation has a spherical line.
example : Module.finrank ℂ (invariants ((trivial ℂ (GL (Fin n) F) ℂ).comp
    (integralGL 𝒪[F] F (Fin n)).subtype)) = 1 := by
  have h : invariants ((trivial ℂ (GL (Fin n) F) ℂ).comp
      (integralGL 𝒪[F] F (Fin n)).subtype) = ⊤ :=
    eq_top_iff.2 fun v _ _ ↦ by simp
  rw [h, finrank_top, Module.finrank_self]

-- A one-dimensional representation that is nontrivial on `GL_n(𝒪[F])` has no spherical vector.
example (ρ : Representation ℂ (GL (Fin n) F) ℂ) {g : GL (Fin n) F}
    (hg : g ∈ integralGL 𝒪[F] F (Fin n)) (hρ : ρ g ≠ 1) :
    invariants (ρ.comp (integralGL 𝒪[F] F (Fin n)).subtype) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ by_contra fun hv0 ↦ hρ (LinearMap.ext_ring ?_)
  have hgv : ρ g v = v := hv ⟨g, hg⟩
  rw [← mul_one v, ← smul_eq_mul, map_smul] at hgv
  exact smul_right_injective ℂ hv0 hgv
