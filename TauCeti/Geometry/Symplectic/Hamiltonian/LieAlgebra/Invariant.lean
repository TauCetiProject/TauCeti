/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Symplectic.Hamiltonian.LieAlgebra

import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction

/-!
# The Lie algebra of invariant functions

Let a group `G` with a manifold structure act smoothly on a finite-dimensional manifold `M` by
symplectomorphisms of a symplectic form `σ`, that is `(a • ·)^* σ = σ` for every `a : G`. This
file shows that the `G`-invariant functions are closed under the Poisson bracket:

* the Poisson bracket of two differentiable `G`-invariant functions is `G`-invariant
  (`TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`), because each `a • ·` is a
  symplectomorphism through which both functions factor, so the naturality of the bracket
  (`TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_eq_of_mpullback_eq`) applies;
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
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M}

/-- **The bracket of invariant functions is invariant.** If `G` acts by symplectomorphisms of a
nondegenerate two-form `σ`, the Poisson bracket of two differentiable `G`-invariant functions is
`G`-invariant. -/
theorem poissonBracket_smul_invariant (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {f g : M → ℝ} (hf : MDifferentiable I' 𝓘(ℝ) f) (hg : MDifferentiable I' 𝓘(ℝ) g)
    (hfG : ∀ (a : G) x, f (a • x) = f x) (hgG : ∀ (a : G) x, g (a • x) = g x) (a : G) (x : M) :
    σ.poissonBracket f g (a • x) = σ.poissonBracket f g x := by
  -- The diffeomorphism `x ↦ a • x` is a symplectomorphism through which `f` and `g` factor, so
  -- the reduction of brackets along `(id, a • ·)` applies, with surjective differential.
  let φ : M ≃ₘ⟮I', I'⟯ M := Diffeomorph.smul I I' ∞ a
  have hφ : ⇑φ = fun y ↦ a • y := funext fun y ↦ Diffeomorph.smul_apply a y
  have hsurj : ∀ y, Function.Surjective (mfderiv I' I' (fun y : M ↦ a • y) y) := fun y ↦ by
    rw [← hφ]
    exact (φ.isInvertible_mfderiv (x := y) (by simp)).surjective
  have hpi : SmoothForm.mpullback (fun y : M ↦ a • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ =
        SmoothForm.mpullback id contMDiff_id σ := by
    rw [hσG, SmoothForm.mpullback_id, LinearMap.id_apply]
  refine hσ.poissonBracket_eq_of_mpullback_eq contMDiff_id
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) hpi hσ (funext fun y ↦ (hfG a y).symm)
    (funext fun y ↦ (hgG a y).symm) (hf x) (hf _) (hg x) (hg _) (hsurj x) ?_
  rw [mfderiv_id]
  exact ⟨_, rfl⟩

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
    exact poissonBracket_smul_invariant (I := I) hσ.isNondegenerate hσG
      ((σ.poissonLieAlgebraEquiv hσ f).contMDiff.mdifferentiable (by simp))
      ((σ.poissonLieAlgebraEquiv hσ g).contMDiff.mdifferentiable (by simp)) hf hg a x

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
