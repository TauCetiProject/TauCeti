/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Length

/-!
# The degree of the dual of a vector bundle on a curve

On a proper scheme `X` of dimension at most one over a field `k`, possibly singular, reducible or
nonreduced, the dual `E^∨ = 𝓗om(E, 𝒪_X)` of a vector bundle `E` of constant rank `r` has degree

  `deg E^∨ = -deg E`,

where `deg E = χ(X, E) - r · χ(X, 𝒪_X)` is `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree`.

The dual commutes with restriction to a closed subscheme (`FiniteLocallyFreeSheaf.pullbackDualIso`),
and degrees on `X` are determined on its integral closed curves
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_mul_of_forall_isCurveOver`), so it suffices
to treat a proper integral curve `X`. There the proof compares both sides along monomorphisms.
Let `φ : E ⟶ F` be a monomorphism of vector bundles of the same rank. Its dual
`φ^∨ : F^∨ ⟶ E^∨` is again a monomorphism (`FiniteLocallyFreeSheaf.mono_pre_hom_app`), and when the
cokernel of `φ` has finite support the cokernels of `φ` and `φ^∨` have the same Euler characteristic
(`FiniteLocallyFreeSheaf.eulerCharBelow_cokernel_pre_hom_app`, proved in
`TauCeti.AlgebraicGeometry.VectorBundle.Dual.Length` by comparing the stalk of `φ^∨` with the
transpose of the stalk of `φ`). So along `φ` the degree of `E` rises by as much as the degree of
`E^∨` falls. On a curve every such cokernel has finite support
(`FiniteLocallyFreeSheaf.finite_setOf_nontrivial_stalk_cokernel`), so `deg E^∨ + deg E` is
unchanged along monomorphisms. It therefore takes its value on the trivial bundle `𝒪_X^r`
(`FiniteLocallyFreeSheaf.FixedRank.apply_eq_apply_free_of_forall_mono`), which is self-dual of
degree zero.

## Main declarations

* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_dual_eq_add_eulerCharBelow_cokernel`: on a
  proper integral curve, `deg E^∨ = deg F^∨ + χ(X, F ⧸ E)` for a monomorphism `E ⟶ F` of vector
  bundles of the same rank;
* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_dual`: `deg E^∨ = -deg E` on a proper
  integral curve;
* `FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_dual_of_topologicalKrullDim_le_one`:
  `deg E^∨ = -deg E` on a proper scheme of dimension at most one.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYQ),
  Definition 0AYR.
* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u

namespace FiniteLocallyFreeSheaf.FixedRank

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}

/-- **The degree of the dual under a modification.** On a proper integral curve over `k`, possibly
singular, let `φ : E ⟶ F` be a monomorphism of vector bundles of constant rank `r`. Then
`deg E^∨ = deg F^∨ + χ(X, F ⧸ E)`: the dual `φ^∨ : F^∨ ⟶ E^∨` is again a monomorphism, and its
cokernel has the same Euler characteristic as the cokernel of `φ`. -/
theorem vectorBundleDegree_dual_eq_add_eulerCharBelow_cokernel [X.IsCurveOver k]
    {E F : FixedRank X r} (φ : E ⟶ F) [Mono φ.hom.hom] :
    vectorBundleDegree k E.dual =
      vectorBundleDegree k F.dual + eulerCharBelow k X (cokernel φ.hom.hom) 2 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hr (x : X) : E.obj.rank x = F.obj.rank x := (E.rank_apply x).trans (F.rank_apply x).symm
  -- The dual `φ^∨`, between the underlying sheaves of `F^∨` and `E^∨`.
  have hF : F.dual.obj.obj = (ihom F.obj.obj).obj (𝟙_ X.Modules) := by
    rw [dual_obj, FiniteLocallyFreeSheaf.dual_obj]
  have hE : (ihom E.obj.obj).obj (𝟙_ X.Modules) = E.dual.obj.obj := by
    rw [dual_obj, FiniteLocallyFreeSheaf.dual_obj]
  have := mono_pre_hom_app φ.hom hr
  rw [vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
    (TauCeti.cokernelSequence_shortExact
      (eqToHom hF ≫ (pre φ.hom.hom).app (𝟙_ X.Modules) ≫ eqToHom hE))]
  -- Composing with transports along equalities of objects does not change a cokernel.
  have hcongr {A A' B B' : X.Modules} (h₁ : A' = A) (h₂ : B = B') (f : A ⟶ B) :
      eulerCharBelow k X (cokernel (eqToHom h₁ ≫ f ≫ eqToHom h₂)) 2 =
        eulerCharBelow k X (cokernel f) 2 := by
    subst h₁ h₂
    simp
  rw [hcongr]
  exact congrArg _ (eulerCharBelow_cokernel_pre_hom_app k
    (Scheme.IsCurveOver.coheight_le_one (k := k)) φ.hom hr
    (finite_setOf_nontrivial_stalk_cokernel (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
      φ.hom (hr _)) 1)

/-- **The degree of the dual of a vector bundle.** On a proper integral curve over `k`, possibly
singular, the dual `E^∨ = 𝓗om(E, 𝒪_X)` of a vector bundle `E` of constant rank has degree
`deg E^∨ = -deg E`. -/
theorem vectorBundleDegree_dual [X.IsCurveOver k] (E : FixedRank X r) :
    vectorBundleDegree k E.dual = -vectorBundleDegree k E := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  -- Along a monomorphism `E ⟶ F`, `deg E^∨` falls by `χ(X, F ⧸ E)` as `deg E` rises by it, so
  -- `deg E^∨ + deg E` takes its value on the self-dual trivial bundle `𝒪_X^r`.
  have h := apply_eq_apply_free_of_forall_mono (Scheme.IsCurveOver.coheight_le_one (k := k))
    (fun E ↦ vectorBundleDegree k E.dual + vectorBundleDegree k E) (fun E F φ _ ↦ by
      rw [vectorBundleDegree_dual_eq_add_eulerCharBelow_cokernel k φ,
        vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k
          (TauCeti.cokernelSequence_shortExact φ.hom.hom)]
      ring) E
  -- The trivial bundle is self-dual.
  have e : (free X r).dual.obj.obj ≅ (free X r).obj.obj :=
    eqToIso (by rw [dual_obj, free_obj]; rfl) ≪≫
      ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        (FiniteLocallyFreeSheaf.freeIsoDual X (ULift.{u} (Fin r)))).symm ≪≫
      eqToIso (by rw [free_obj]; rfl)
  rw [vectorBundleDegree_free, vectorBundleDegree_congr k e, vectorBundleDegree_free,
    add_zero] at h
  linear_combination h

/-- **The degree of the dual of a vector bundle** on a proper scheme `X` of dimension at most one
over `k`, possibly reducible or nonreduced: `deg E^∨ = -deg E` for a vector bundle `E` of constant
rank. The dual commutes with restriction to an integral closed curve `C ⟶ X`
(`FiniteLocallyFreeSheaf.pullbackDualIso`), where the formula is
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_dual`, and degrees on `X` are determined on its
integral closed curves
(`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_eq_mul_of_forall_isCurveOver`). -/
theorem vectorBundleDegree_dual_of_topologicalKrullDim_le_one [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (E : FixedRank X r) :
    vectorBundleDegree k E.dual = -vectorBundleDegree k E := by
  rw [neg_eq_neg_one_mul]
  refine vectorBundleDegree_eq_mul_of_forall_isCurveOver k hX E.dual E (-1) fun C _ _ i _ _ ↦ ?_
  rw [← neg_eq_neg_one_mul, ← vectorBundleDegree_dual k ((pullback i).obj E)]
  -- `i^* (E^∨) ≅ (i^* E)^∨`.
  exact vectorBundleDegree_congr k (eqToIso (by simp) ≪≫
    (Scheme.Modules.isFiniteLocallyFree C).ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso i E.obj) ≪≫ eqToIso (by simp))

end FiniteLocallyFreeSheaf.FixedRank

end AlgebraicGeometry

end TauCeti
