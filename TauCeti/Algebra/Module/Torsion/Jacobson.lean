/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Module.Torsion.Finite

/-!
# Freeness of a scalar kernel over a coefficient PID

Let `S` be an algebra over an infinite PID `R` with finite quotients by nonzero ideals.
If `a` belongs to the Jacobson radical of `S` and its kernel on an `S`-module is finitely generated
over `R`, the kernel is `R`-free exactly when the ambient module has no nonzero finite
`S`-submodule. This applies to the kernels of cyclotomic elements on Iwasawa modules.
-/

public section

open scoped Pointwise nonZeroDivisors

namespace TauCeti

/-- If the kernel of a Jacobson radical element is torsion-free over an infinite coefficient
domain, every finite submodule of the ambient module is zero. -/
theorem forall_finite_eq_bot_of_isTorsionFree_torsionBy {R S M : Type*}
    [CommRing R] [IsDomain R] [Infinite R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {a : S} (ha : a ∈ Ring.jacobson S)
    [Module.IsTorsionFree R (Submodule.torsionBy S M a)] :
    ∀ N : Submodule S M, Finite N → N = ⊥ := by
  intro N hN
  let K := Submodule.torsionBy S M a
  -- A nonzero element of the kernel in `N` would embed the infinite ring `R` into `N`.
  have hzero (x : N) (hx : a • x = 0) : x = 0 := by
    let y : K := ⟨x, (Submodule.mem_torsionBy_iff _ _).2 (congrArg Subtype.val hx)⟩
    by_contra hne
    have hy : y ≠ 0 := fun h ↦ hne (Subtype.ext (congrArg (fun z : K ↦ (z : M)) h))
    have hinj : Function.Injective (fun r : R ↦ r • y) := smul_left_injective R hy
    refine not_injective_infinite_finite (fun r : R ↦ r • x) ?_
    intro r s hrs
    exact hinj (Subtype.ext (congrArg (fun z : N ↦ (z : M)) hrs))
  let f := LinearMap.lsmul S N a
  have hinj : Function.Injective f := f.ker_eq_bot.mp (f.ker_eq_bot'.mpr hzero)
  have : Module.Finite S N := Module.Finite.of_finite
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {a}) N
    Submodule.FG.of_finite ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [Submodule.ideal_span_singleton_smul]
  intro x hx
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- The kernel of a Jacobson radical element, if finitely generated over an infinite coefficient
PID with finite quotients, is free over the coefficient ring exactly when the ambient module
has no nonzero finite submodules over the algebra. -/
theorem free_torsionBy_iff_forall_finite_eq_bot {R S M : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Infinite R] [Ring.HasFiniteQuotients R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] {a : S} (ha : a ∈ Ring.jacobson S)
    [Module.Finite R (Submodule.torsionBy S M a)] :
    Module.Free R (Submodule.torsionBy S M a) ↔
      ∀ N : Submodule S M, Finite N → N = ⊥ := by
  let K := Submodule.torsionBy S M a
  constructor
  · intro hfree
    exact forall_finite_eq_bot_of_isTorsionFree_torsionBy (R := R) ha
  · intro h
    -- Taking the coefficient torsion as an `S`-submodule makes its image eligible for `h`.
    let T := Submodule.torsion' S K R⁰
    have hT : Module.IsTorsion R T := Submodule.torsion'_isTorsion' R⁰
    have : Module.Finite R T := inferInstanceAs (Module.Finite R (T.restrictScalars R))
    have : Finite T := hT.finite
    have himage : T.map K.subtype = ⊥ :=
      h _ (Set.finite_coe_iff.mp ((Set.toFinite (T : Set K)).image K.subtype))
    rw [Module.free_iff_isTorsionFree, Submodule.isTorsionFree_iff_torsion_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hx' : (x : M) ∈ T.map K.subtype := ⟨x, hx, rfl⟩
    rw [himage, Submodule.mem_bot] at hx'
    exact Subtype.ext hx'

end TauCeti
