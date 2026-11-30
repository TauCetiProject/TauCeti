/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import Mathlib.RingTheory.LocalRing.Defs
import TauCeti.Algebra.Homology.ModuleCat.ExactFiber
import TauCeti.Algebra.Homology.ModuleCat.FlatCokernel
import Mathlib.RingTheory.LocalRing.Module

/-!
# Degree-zero cohomology after closed-fibre vanishing

Over a Noetherian local base, vanishing of the first cohomology on the closed fibre implies
projectivity of global sections and yields a degree-zero base-change equivalence for every
coefficient algebra. The argument applies to local bases with nilpotents.

## References

* Hartshorne, *Algebraic Geometry*, III, Theorem 12.11, cohomology and base change.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Module TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

/-- A quasi-coherent module flat over a Noetherian local base with finite cohomology
has finite projective degree-zero cohomology if its first cohomology on the closed fibre
vanishes. Its degree-zero cohomology after any base change is equivalent to the scalar
extension of the original cohomology. -/
theorem projective_cohomology_zero_and_tensor_of_subsingleton_cohomology_one_residueField
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n))
    (h : Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (IsLocalRing.ResidueField R)))))).obj M) 1)) :
    Module.Projective R (Cohomology M 0) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
        {g : Y ⟶ X}, IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
        Nonempty (S ⊗[R] Cohomology M 0 ≃ₗ[S]
          Cohomology ((Scheme.Modules.pullback g).obj M) 0) := by
  obtain ⟨P, hP₀, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  let κ := IsLocalRing.ResidueField R
  obtain ⟨eκ⟩ := hPY κ (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R κ)))) _ (IsPullback.of_hasPullback _ _) 1
  have hκ := eκ.injective.subsingleton
  have := (hP 0).2
  have := (hP 1).1
  have := (hP 1).2
  have := (hP 2).2
  have := P.free_quotient_range_d_of_subsingleton_residueField_homology
    (i := 0) (j := 1) (k := 2) (by simp) (by simp [CochainComplex.next]) hκ
  obtain ⟨e⟩ := hPX 0
  refine ⟨?_, fun S _ _ Y _ g H ↦ ?_⟩
  · have hd : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
    have := P.flat_homology_of_flat_quotient_range
      (j := 0) (k := 1) (CochainComplex.prev ℤ 0) (by simp [CochainComplex.next]) hd
    have := Module.Flat.of_linearEquiv e.symm
    have := hfin 0
    have := Module.free_of_flat_of_isLocalRing (R := R) (P := Cohomology M 0)
    infer_instance
  · obtain ⟨e'⟩ := hPY S Y g H 0
    obtain ⟨e''⟩ :=
      P.nonempty_linearEquiv_tensor_homology_of_flat_quotient_range
        (j := 0) (k := 1) (CochainComplex.prev ℤ 0) (by simp [CochainComplex.next]) S
    exact ⟨(LinearEquiv.baseChange R S _ _ e).symm ≪≫ₗ e'' ≪≫ₗ e'⟩

end TauCeti.AlgebraicGeometry
