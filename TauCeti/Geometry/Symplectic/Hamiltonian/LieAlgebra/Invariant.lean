/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra

import TauCeti.Geometry.Symplectic.Hamiltonian.CanonicalTransformation

/-!
# The Lie algebra of invariant functions

Let a group `G` with a manifold structure act smoothly on a finite-dimensional manifold `M` by
symplectomorphisms of a symplectic form `σ`, that is `(a • ·)^* σ = σ` for every `a : G`. This
file shows that the `G`-invariant functions are closed under the Poisson bracket:

* the Poisson bracket of two `G`-invariant functions is `G`-invariant
  (`TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`), because each `a • ·` is a
  symplectomorphism through which both functions factor, so the naturality of the bracket
  (`TauCeti.SmoothTwoForm.IsSymplectomorphism.poissonBracket_comp`) applies;
* hence the `G`-invariant smooth functions form a Lie subalgebra
  (`TauCeti.SmoothTwoForm.invariantPoissonLieSubalgebra`) of the Poisson Lie algebra of `(M, σ)`.

No moment map is involved. This Lie subalgebra is the starting point of singular symplectic
reduction (`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson`).

## Main definitions

* `TauCeti.SmoothTwoForm.invariantPoissonLieSubalgebra`: the Lie subalgebra of the Poisson Lie
  algebra formed by the `G`-invariant smooth functions.

## Main results

* `TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`: for an action by symplectomorphisms, the
  Poisson bracket of invariant functions is invariant.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M}

/-- **The bracket of invariant functions is invariant.** If `G` acts by symplectomorphisms of a
two-form `σ`, the Poisson bracket of two `G`-invariant functions is `G`-invariant. -/
theorem poissonBracket_smul_invariant
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {f g : M → ℝ} (hfG : ∀ (a : G) x, f (a • x) = f x) (hgG : ∀ (a : G) x, g (a • x) = g x)
    (a : G) (x : M) :
    σ.poissonBracket f g (a • x) = σ.poissonBracket f g x := by
  -- The diffeomorphism `x ↦ a • x` is a symplectomorphism through which `f` and `g` factor.
  let φ : M ≃ₘ⟮I', I'⟯ M := Diffeomorph.smul I I' ∞ a
  have hφ : σ.IsSymplectomorphism σ φ := isSymplectomorphism_iff_mpullback_eq.2 (hσG a)
  have hfφ : f ∘ φ = f := funext (hfG a)
  have hgφ : g ∘ φ = g := funext (hgG a)
  simpa [hfφ, hgφ, φ, Diffeomorph.smul_apply] using (hφ.poissonBracket_comp (by simp) f g x).symm

variable [FiniteDimensional ℝ E']

variable (I G) in
/-- The **invariant Poisson Lie subalgebra**: the `G`-invariant smooth functions, a Lie subalgebra
of the Poisson Lie algebra of `(M, σ)` when `G` acts by symplectomorphisms. -/
def invariantPoissonLieSubalgebra (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    LieSubalgebra ℝ (σ.PoissonLieAlgebra hσ) where
  carrier :=
    {f | ∀ (a : G) x, σ.poissonLieAlgebraEquiv hσ f (a • x) = σ.poissonLieAlgebraEquiv hσ f x}
  add_mem' hf hg a x := by simp [hf a x, hg a x]
  zero_mem' a x := by simp
  smul_mem' c f hf a x := by simp [hf a x]
  lie_mem' {f g} hf hg a x := by
    rw [poissonLieAlgebraEquiv_lie_apply, poissonLieAlgebraEquiv_lie_apply]
    exact poissonBracket_smul_invariant (I := I) hσG hf hg a x

/-- Membership in the invariant Poisson Lie subalgebra is `G`-invariance. -/
@[simp]
theorem mem_invariantPoissonLieSubalgebra_iff {hσ : σ.IsSymplectic}
    {hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ} {f : σ.PoissonLieAlgebra hσ} :
    f ∈ invariantPoissonLieSubalgebra I G hσ hσG ↔
      ∀ (a : G) x, σ.poissonLieAlgebraEquiv hσ f (a • x) = σ.poissonLieAlgebraEquiv hσ f x :=
  Iff.rfl

end SmoothTwoForm

end TauCeti
