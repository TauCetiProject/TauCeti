/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Module.Finite.Projective
import TauCeti.Topology.Algebra.Module.Span

/-!
# Vanishing of lim¹ for finite projective modules over varying rings

Suppose the restriction maps of a tower of complete normed rings are continuous with dense
image. For finite projective modules over these rings, semilinear restrictions whose images
generate the target give a tower with vanishing first derived limit. No norms on the modules
are part of the data. A splitting into a finite free module supplies a complete norm at each
stage, and the module topology makes all the restrictions continuous.

For nested compact relative annuli, use the continuity and density of
`RamifiedWittVector.intervalRingRestrict`. The generation condition holds whenever restriction
identifies the smaller annulus module with the scalar extension of the larger one. This is the
tower step of the quasi-Stein argument, not a comparison with sheaf cohomology.

## References

* R. Kiehl, *Theorem A und Theorem B in der nichtarchimedischen Funktionentheorie*,
  Invent. Math. 2 (1967), 256–273, proof of Satz 2.4.
-/

public section

namespace TauCeti.CompactCoefficients.Tower

/-- Semilinear restrictions between finite projective modules over a tower of complete normed
rings have vanishing `lim¹` if ring restrictions are continuous with dense range and each
module restriction has image spanning the target over the target ring `R n`. -/
theorem subsingleton_limOne_of_finite_projective
    {R : ℕ → Type*} {M : ℕ → Type*} [∀ n, NormedRing (R n)] [∀ n, CompleteSpace (R n)]
    [∀ n, AddCommGroup (M n)] [∀ n, Module (R n) (M n)]
    [∀ n, Module.Finite (R n) (M n)] [∀ n, Module.Projective (R n) (M n)]
    {σ : ∀ n, R (n + 1) →+* R n} (t : ∀ n, M (n + 1) →ₛₗ[σ n] M n)
    (hc : ∀ n, Continuous (σ n)) (hd : ∀ n, DenseRange (σ n))
    (hspan : ∀ n, Submodule.span (R n) (Set.range (t n)) = ⊤) :
    Subsingleton (Tower.mk M (fun n ↦ (t n).toAddMonoidHom)).limOne := by
  choose p hp using fun n ↦ TauCeti.exists_norm_of_finite_projective (R n) (M n)
  let : ∀ n, NormedAddCommGroup (M n) := fun n ↦ (p n).toNormedAddCommGroup
  have : ∀ n, IsModuleTopology (R n) (M n) := hp
  have : ∀ n, CompleteSpace (M n) :=
    fun n ↦ Module.Finite.completeSpace_of_isModuleTopology (R n) (M n)
  refine subsingleton_limOne_of_denseRange (V := M) (fun n ↦ (t n).toAddMonoidHom)
    (fun n ↦ IsModuleTopology.continuous_of_linearMapₛₗ (hc n) (t n)) ?_
  intro n
  have h : Dense (Submodule.span (R n) (Set.range (t n)) : Set (M n)) := by
    rw [hspan, Submodule.top_coe]
    exact dense_univ
  -- The underlying additive map is definitionally the same, but hides semilinearity.
  change DenseRange (t n)
  apply ((hd n).finset_sum_smul h).mono
  rintro _ ⟨s, rfl⟩
  exact ⟨∑ x ∈ s, x.2 • x.1, by simp only [map_sum, map_smulₛₗ]⟩

end TauCeti.CompactCoefficients.Tower
