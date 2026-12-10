/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ScalarQuotient
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Lifting cohomology classes, with the obstruction detected by pullbacks

Let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a short exact sequence of sheaves of modules on a scheme `X`.
A class `x ∈ Hⁿ(X, M₃)` comes from `Hⁿ(X, M₂)` exactly when its obstruction `δ x ∈ Hⁿ⁺¹(X, M₁)`
vanishes. This file records the following way of showing that it does. Suppose a family of
morphisms `gᵢ : Yᵢ ⟶ X` is given, each with a morphism from the pullback of the sequence to a
short exact sequence on `Yᵢ`, and suppose that these maps detect classes in `Hⁿ⁺¹(X, M₁)`. If
the image of `x` on every `Yᵢ` lifts, then `x` lifts
(`TauCeti.AlgebraicGeometry.Scheme.Modules.mem_range_cohomologyMap_of_cohomologyPullback`). The
input is the compatibility of pullback with connecting maps,
`AlgebraicGeometry.Scheme.Hom.cohomologyMap_cohomologyPullback_cohomologyδ`, which needs no
exactness of the pulled-back sequence.

The main case is the reduction `M ⟶ M/fM` by a global function `f`. On `Yᵢ` the sequence is
compared with the reduction of `gᵢ^* M` by `gᵢ^♯ f`
(`AlgebraicGeometry.Scheme.Modules.pullbackScalarQuotientKernelSequenceHom`). If the reduction is
surjective on global sections of every `gᵢ^* M` and the obstruction group `H¹(X, fM)` is detected
on the `Yᵢ`, every global section of `M/fM` lifts to `M`
(`AlgebraicGeometry.Scheme.Modules.surjective_app_top_cokernel_π_of_cohomologyPullback`).

This is the deformation step in the proof of the theorem of the cube: for a line bundle on a
product `U × V` over an Artinian ring which is trivial on the two coordinate faces and modulo a
function `f` killed by the maximal ideal, the obstruction to extending a trivialization lies in
`H¹(U × V, 𝒪)`. That group is detected on the faces by the Künneth formula.

## References

* D. Mumford, *Abelian varieties*, §10, proof of the theorem of the cube.
* The Stacks Project, Lemma 0BF3 and Theorem 0BF4.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A class `x ∈ Hⁿ(X, M₃)` lifts to `Hⁿ(X, M₂)` along a short exact sequence `S` if its images
on a family of morphisms `gᵢ : Yᵢ ⟶ X` lift along short exact sequences `S'ᵢ` receiving
morphisms `αᵢ` from the pullbacks of `S`, provided that the maps `Hⁿ⁺¹(X, M₁) ⟶ Hⁿ⁺¹(Yᵢ, S'ᵢ.X₁)`
jointly detect zero. -/
theorem mem_range_cohomologyMap_of_cohomologyPullback {S : ShortComplex X.Modules}
    (hS : S.ShortExact) {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ i, Y i ⟶ X)
    {S' : ∀ i, ShortComplex (Y i).Modules} (hS' : ∀ i, (S' i).ShortExact)
    (α : ∀ i, S.map (_root_.AlgebraicGeometry.Scheme.Modules.pullback (g i)) ⟶ S' i) (n : ℕ)
    (hinj : ∀ c : Cohomology S.X₁ (n + 1),
      (∀ i, cohomologyMap (α i).τ₁ (n + 1) ((g i).cohomologyPullback S.X₁ (n + 1) c) = 0) →
        c = 0)
    (x : Cohomology S.X₃ n)
    (hx : ∀ i, cohomologyMap (α i).τ₃ n ((g i).cohomologyPullback S.X₃ n x) ∈
      Set.range (cohomologyMap (S' i).g n)) :
    x ∈ Set.range (cohomologyMap S.g n) := by
  refine (exact_cohomologyMap_cohomologyδ hS n (n + 1) rfl x).1 (hinj _ fun i ↦ ?_)
  obtain ⟨y, hy⟩ := hx i
  rw [(g i).cohomologyMap_cohomologyPullback_cohomologyδ hS (hS' i) (α i), ← hy]
  exact (exact_cohomologyMap_cohomologyδ (hS' i) n (n + 1) rfl).apply_apply_eq_zero y

end TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Let `f` be a global function on `X` and `gᵢ : Yᵢ ⟶ X` a family of morphisms. If every
global section of `gᵢ^* M / (gᵢ^♯ f)` lifts to `gᵢ^* M`, and the pullbacks jointly detect classes
in `H¹(X, fM)`, the first cohomology of the kernel of `M ⟶ M/fM`, then every global section of
`M/fM` lifts to `M`. -/
theorem surjective_app_top_cokernel_π_of_cohomologyPullback (M : X.Modules) (f : Γ(X, ⊤))
    {ι : Type*} {Y : ι → Scheme.{u}} (g : ∀ i, Y i ⟶ X)
    (hY : ∀ i, Function.Surjective
      ((cokernel.π (((pullback (g i)).obj M).globalSectionsSmul ((g i).appTop f))).app ⊤))
    (hinj : ∀ c : Cohomology (kernel (cokernel.π (M.globalSectionsSmul f))) 1,
      (∀ i, cohomologyMap (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₁ 1
        ((g i).cohomologyPullback _ 1 c) = 0) → c = 0) :
    Function.Surjective ((cokernel.π (M.globalSectionsSmul f)).app ⊤) := by
  intro s
  have hx (i : ι) : cohomologyMap (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₃ 0
      ((g i).cohomologyPullback _ 0 ((cohomologyZeroEquiv _).symm s)) ∈
        Set.range (cohomologyMap (cokernel.π (((pullback (g i)).obj M).globalSectionsSmul
          ((g i).appTop f))) 0) := by
    obtain ⟨t, ht⟩ := hY i (cohomologyZeroEquiv _ (cohomologyMap
      (M.pullbackScalarQuotientKernelSequenceHom (g i) f).τ₃ 0
        ((g i).cohomologyPullback _ 0 ((cohomologyZeroEquiv _).symm s))))
    refine ⟨(cohomologyZeroEquiv _).symm t, (cohomologyZeroEquiv _).injective ?_⟩
    rw [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
    exact ht
  obtain ⟨y, hy⟩ := mem_range_cohomologyMap_of_cohomologyPullback
    (TauCeti.kernelSequence_shortExact _) g (fun _ ↦ TauCeti.kernelSequence_shortExact _)
    (fun i ↦ M.pullbackScalarQuotientKernelSequenceHom (g i) f) 0 hinj _ hx
  have hs := cohomologyZeroEquiv_cohomologyMap
    (ShortComplex.kernelSequence (cokernel.π (M.globalSectionsSmul f))).g y
  rw [hy] at hs
  exact ⟨cohomologyZeroEquiv _ y, (hs.symm.trans (AddEquiv.apply_symm_apply _ s))⟩

end AlgebraicGeometry.Scheme.Modules
