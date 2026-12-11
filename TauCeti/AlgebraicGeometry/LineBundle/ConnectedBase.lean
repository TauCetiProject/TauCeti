/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit
public import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Line bundles over a connected base

Let `π : X ⟶ S` be a proper flat morphism with geometrically integral fibres over a locally
Noetherian scheme `S`, and `c` a line-bundle class on `X`. Consider the two sets of points
`s ∈ S` at which `c` is trivial

* on the fibre `X_s = X ×_S Spec κ(s)`, a closed set
  (`TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one`);
* over the local scheme `X ×_S Spec 𝒪_{S,s}`, an open set
  (`AlgebraicGeometry.Scheme.Hom.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq`).

The second set is contained in the first, since the fibre lies over the local scheme. When
they coincide, that is when every fibre on which `c` is trivial has a trivialization of `c` over
its local scheme, the set is open and closed. Over a connected base it is then empty or all of
`S`. In the second case `c` is trivial over the preimages of an open cover of `S`; if moreover
`π_* 𝒪_X = 𝒪_S` and `π` has a section `e`, these trivializations glue, and `c` is pulled back
from `S`, namely `c = π^* e^* c`.

This is the connectedness argument in the proof of the theorem of the cube (Stacks, Tag 0BF4;
Mumford, *Abelian Varieties*, §10): for a line bundle on `U ×_K V ×_K W` with `W` connected, the
deformation-theoretic input is that triviality on a fibre `U × V × {w}` propagates to
`U × V × Spec 𝒪_{W,w}`, and the theorem then follows from triviality on the single fibre over the
base point of `W` and along the section through the base points of `U` and `V`. Over a field `K`
and a scheme `X` proper and geometrically integral over `K` with a rational point, the hypothesis
`π_* 𝒪 = 𝒪` holds for the projection `S ×_K X ⟶ S`, which gives the form
`TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_fst_of_pullback_fiberι_eq_one`.

Without the propagation hypothesis, triviality on one fibre over a connected base says nothing
about the other fibres: for an elliptic curve `E`, identified with its dual, the Poincaré bundle
on `E × E` is trivial on the fibre `E × {0}` and on no fibre `E × {a}` with `a ≠ 0`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_eq_one_of_pullback_fromSpecStalk`:
  a class trivial over the local scheme at `s` is trivial on the fibre at `s`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isClopen_setOf_pullback_fiberι_eq_one`: if
  triviality on each fibre propagates to the local scheme, the fibrewise trivial locus is open and
  closed.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_of_pullback_fiberι_eq_one`: over a
  connected base, with a section `e` and `π_* 𝒪_X = 𝒪_S`, such a class trivial on one fibre is
  `π^* e^* c`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_fst_of_pullback_fiberι_eq_one`: the
  same for the projection `S ×_K X ⟶ S`, with `X` proper and geometrically integral over a field
  `K` with a rational point.

## References

* [Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4) (the theorem of the cube).
* D. Mumford, *Abelian Varieties*, §10, the theorem of the cube.
* J. S. Milne, *Abelian Varieties* (2008), I, Theorem 5.1.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- **The fibre lies over the local scheme.** A line-bundle class trivial over the local scheme
`X ×_S Spec 𝒪_{S,s}` is trivial on the fibre `X_s`. -/
theorem pullback_fiberι_eq_one_of_pullback_fromSpecStalk (π : X ⟶ S) (s : S)
    {c : LineBundleClass X} (h : pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1) :
    pullback (π.fiberι s) c = 1 := by
  -- `Spec κ(s) ⟶ S` factors through `Spec 𝒪_{S,s}`, so the fibre maps to the local scheme.
  have h' := congrArg (pullback (Limits.pullback.lift
    (Limits.pullback.fst π (S.fromSpecResidueField s))
    (Limits.pullback.snd π (S.fromSpecResidueField s) ≫ Spec.map (S.residue s))
    (by rw [Limits.pullback.condition, Category.assoc, Scheme.fromSpecResidueField]))) h
  rwa [pullback_comp, Limits.pullback.lift_fst, pullback_one] at h'

variable [IsLocallyNoetherian S] (π : X ⟶ S) [IsProper π] [Flat π] [GeometricallyIntegral π]

/-- **The fibrewise trivial locus is open and closed** when triviality propagates from fibres to
local schemes. Let `π` be proper and flat with geometrically integral fibres over a locally
Noetherian scheme, and `c` a line-bundle class on its source such that `c` is trivial over the local
scheme `X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the fibre `X_s`. Then the set of points over
which `c` is trivial on the fibre is open and closed. -/
theorem isClopen_setOf_pullback_fiberι_eq_one (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1) :
    IsClopen {s : S | pullback (π.fiberι s) c = 1} := by
  refine ⟨isClosed_setOf_pullback_fiberι_eq_one c π, ?_⟩
  -- Under `hloc`, the fibrewise trivial locus is the open locus of triviality over local schemes.
  have hset : {s : S | pullback (π.fiberι s) c = 1} =
      {s : S | pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c =
        pullback (Limits.pullback.fst π (S.fromSpecStalk s)) 1} := by
    ext s
    simp only [Set.mem_ofPred_eq, pullback_one]
    exact ⟨hloc s, pullback_fiberι_eq_one_of_pullback_fromSpecStalk π s⟩
  rw [hset]
  exact π.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq c 1

variable [PreconnectedSpace S]

/-- **Triviality on one fibre over a connected base.** Let `π` be proper and flat with
geometrically integral fibres over a connected locally Noetherian scheme, with a section `e` and
with `π_* 𝒪_X = 𝒪_S` in the form that every `π.app V` is surjective. Let `c` be a line-bundle class
on `X` that is trivial over the local scheme `X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the
fibre `X_s`. If `c` is trivial along `e` and on one fibre, then `c` is trivial. -/
theorem eq_one_of_pullback_fiberι_eq_one {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (hπ : ∀ V, Function.Surjective (π.app V)) (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1)
    {s₀ : S} (hs₀ : pullback (π.fiberι s₀) c = 1) (hec : pullback e c = 1) : c = 1 := by
  -- The fibrewise trivial locus is open, closed and nonempty, hence everything.
  have hall : ∀ s, pullback (π.fiberι s) c = 1 := Set.eq_univ_iff_forall.mp
    ((isClopen_setOf_pullback_fiberι_eq_one π c hloc).eq_univ ⟨s₀, hs₀⟩)
  -- Each point has an affine open neighbourhood over whose preimage `c` is trivial.
  choose U _ hsU hU using fun s ↦ π.exists_isAffineOpen_lineBundleClass_pullback_ι_eq s
    (a := c) (b := 1) (by rw [hloc s (hall s), pullback_one])
  refine eq_one_of_pullback_ι_eq_one he hπ c U
    (top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hsU s⟩) (fun s ↦ ?_) hec
  rw [hU s, pullback_one]

/-- **The seesaw principle over a connected base.** Let `π` be proper and flat with geometrically
integral fibres over a connected locally Noetherian scheme, with a section `e` and with
`π_* 𝒪_X = 𝒪_S` in the form that every `π.app V` is surjective. Let `c` be a line-bundle class
on `X` that is trivial over the local scheme `X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the
fibre `X_s`. If `c` is trivial on one fibre, then `c = π^* e^* c`. -/
theorem eq_pullback_of_pullback_fiberι_eq_one {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (hπ : ∀ V, Function.Surjective (π.app V)) (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1)
    {s₀ : S} (hs₀ : pullback (π.fiberι s₀) c = 1) :
    c = pullback π (pullback e c) := by
  -- Apply the trivial case to `d = c / π^* e^* c`, which has the same fibres and local schemes.
  set d := c / pullback π (pullback e c)
  have hfib (s : S) : pullback (π.fiberι s) d = pullback (π.fiberι s) c := by
    have h1 : pullback (π.fiberι s) (pullback π (pullback e c)) = 1 :=
      pullback_fst_pullback_eq_one π _ _
    simp only [d, div_eq_mul_inv, pullback_mul, pullback_inv, h1, inv_one, mul_one]
  have hstalk (s : S) : pullback (Limits.pullback.fst π (S.fromSpecStalk s)) d =
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c := by
    -- The Picard group of `Spec 𝒪_{S,s}` is trivial; the instance is stated for `Spec (.of R)`,
    -- a form in which instance search does not see the stalk.
    have h1 :
        pullback (Limits.pullback.fst π (S.fromSpecStalk s)) (pullback π (pullback e c)) = 1 :=
      @pullback_fst_pullback_eq_one _ _ _ (subsingleton_spec_of_isLocalRing (S.presheaf.stalk s))
        π _ _
    simp only [d, div_eq_mul_inv, pullback_mul, pullback_inv, h1, inv_one, mul_one]
  refine div_eq_one.mp (eq_one_of_pullback_fiberι_eq_one π he hπ d (fun s hs ↦ ?_)
    ((hfib s₀).trans hs₀) (pullback_div_pullback_pullback_eq_one he c))
  rw [hstalk]
  exact hloc s ((hfib s).symm.trans hs)

variable {K : Type u} [Field K] [X.Over (Spec (.of K))] [S.Over (Spec (.of K))]

/-- **The seesaw principle over a connected base, for a product over a field.** Let `X` be proper
and geometrically integral over a field `K` with a rational point `x₀`, and `S` a connected locally
Noetherian scheme over `K`. Let `c` be a line-bundle class on `S ×_K X` that is trivial over
`Spec 𝒪_{S,s} ×_K X` whenever it is trivial on the fibre over `s`. If `c` is trivial on one fibre
of the projection to `S`, then `c` is pulled back from `S`, namely from its restriction along the
section `s ↦ (s, x₀)`. -/
theorem eq_pullback_fst_of_pullback_fiberι_eq_one
    [IsProper (X ↘ Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))]
    {x₀ : Spec (.of K) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (c : LineBundleClass (Limits.pullback (S ↘ Spec (.of K)) (X ↘ Spec (.of K))))
    (hloc : ∀ s, pullback ((Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))).fiberι s)
        c = 1 → pullback (Limits.pullback.fst
          (Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))) (S.fromSpecStalk s)) c = 1)
    {s₀ : S}
    (hs₀ : pullback ((Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K))).fiberι s₀) c = 1) :
    c = pullback (Limits.pullback.fst (S ↘ Spec (.of K)) (X ↘ Spec (.of K)))
      (pullback (Limits.pullback.lift (𝟙 S) ((S ↘ Spec (.of K)) ≫ x₀)
        (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) c) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  -- `π_* 𝒪 = 𝒪` for the projection, from the rational point of `X`.
  refine eq_pullback_of_pullback_fiberι_eq_one _ (Limits.pullback.lift_fst _ _ _)
    (fun V ↦ ((ConcreteCategory.isIso_iff_bijective _).mp
      (isIso_app_pullback_fst_of_section (X ↘ Spec (.of K)) hx₀ (S ↘ Spec (.of K)) V)).surjective)
    c hloc hs₀

end TauCeti.AlgebraicGeometry.LineBundleClass
