/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.TrivialLocus.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.LineBundle.AlongSection
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Line bundles over a connected base

Let `π : X ⟶ S` be a proper flat morphism with geometrically integral fibres over a locally
Noetherian scheme `S`, or more generally any base change of such a morphism, over a scheme `S`
which need not be Noetherian, and let `c` be a line-bundle class on `X`. Consider the two sets of
points `s ∈ S` at which `c` is trivial

* on the fibre `X_s = X ×_S Spec κ(s)`, a closed set
  (`TauCeti.AlgebraicGeometry.LineBundleClass.isClosed_setOf_pullback_fiberι_eq_one_of_isPullback`);
* over the local scheme `X ×_S Spec 𝒪_{S,s}`, an open set
  (`AlgebraicGeometry.Scheme.Hom.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq`).

The second set is contained in the first, since the fibre lies over the local scheme
(`TauCeti.AlgebraicGeometry.LineBundleClass.pullback_fiberι_eq_one_of_pullback_fromSpecStalk`). When
they coincide, that is when every fibre on which `c` is trivial has a trivialization of `c` over
its local scheme, the set is open and closed. Over a connected base it is then empty or all of
`S`. In the second case `c` is trivial over the preimages of an open cover of `S`. Suppose that `π`
has a section `e`. The normalized class `c / π^* e^* c` is trivial over the preimages of an open
cover as well, and also along `e`. Since `π_* 𝒪_X = 𝒪_S`, its local trivializations can be chosen
to agree along `e`, hence to agree on overlaps, and they glue. So `c = π^* e^* c`, but `c` itself is
trivial only if `e^* c` is. Over an arbitrary base it is enough that `c` is trivial on one fibre
over each connected component.

This is the connectedness argument in the proof of the theorem of the cube (Stacks, Tag 0BF4;
Mumford, *Abelian Varieties*, §10): for a line bundle on `U ×_K V ×_K W` with `W` connected, the
main input is that triviality on a fibre `U × V × {w}` propagates to
`U × V × Spec 𝒪_{W,w}`, and the theorem then follows from triviality on the single fibre over the
base point of `W` and along the section through the base points of `U` and `V`.

Without the propagation hypothesis, triviality on one fibre over a connected base says nothing
about the other fibres: for an elliptic curve `E`, identified with its dual, the Poincaré bundle
on `E × E` is trivial on the fibre `E × {0}` and on no fibre `E × {a}` with `a ≠ 0`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.isClopen_setOf_pullback_fiberι_eq_one`: if
  triviality on each fibre propagates to the local scheme, the fibrewise trivial locus is open and
  closed.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eq_pullback_of_pullback_fiberι_eq_one`: if `π` has a
  section `e`, such a class trivial on one fibre over each connected component of the base is
  `π^* e^* c`.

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

variable {X S X₀ S₀ : Scheme.{u}} [IsLocallyNoetherian S₀] {f : X₀ ⟶ S₀} [IsProper f] [Flat f]
  [GeometricallyIntegral f] {g : S ⟶ S₀} {i : X ⟶ X₀} {π : X ⟶ S}

/-- **The fibrewise trivial locus is open and closed** when triviality propagates from fibres to
local schemes. Let `π` be a base change of a proper flat morphism with geometrically integral
fibres over a locally Noetherian scheme, and `c` a line-bundle class on its source such that `c` is
trivial over the local scheme `X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the fibre `X_s`. Then
the set of points over which `c` is trivial on the fibre is open and closed. -/
theorem isClopen_setOf_pullback_fiberι_eq_one (H : IsPullback i π f g) (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1) :
    IsClopen {s : S | pullback (π.fiberι s) c = 1} := by
  have : IsProper π := MorphismProperty.of_isPullback H ‹_›
  refine ⟨isClosed_setOf_pullback_fiberι_eq_one_of_isPullback H c, ?_⟩
  -- Under `hloc`, the fibrewise trivial locus is the open locus of triviality over local schemes.
  have hset : {s : S | pullback (π.fiberι s) c = 1} =
      {s : S | pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c =
        pullback (Limits.pullback.fst π (S.fromSpecStalk s)) 1} := by
    ext s
    simp only [Set.mem_ofPred_eq, pullback_one]
    exact ⟨hloc s, pullback_fiberι_eq_one_of_pullback_fromSpecStalk π s⟩
  rw [hset]
  exact π.isOpen_setOf_lineBundleClass_pullback_fromSpecStalk_eq c 1

/-- Let `π : X ⟶ S` be quasi-compact and quasi-separated, with a section `e`, and suppose every
`π.app V` is surjective. A line-bundle class on `X` that is trivial along `e` and over
`X ×_S Spec 𝒪_{S,s}` for every `s` is trivial. No connectedness of `S` is assumed. -/
theorem eq_one_of_forall_pullback_fromSpecStalk_eq_one [QuasiCompact π] [QuasiSeparated π]
    {e : S ⟶ X}
    (he : e ≫ π = 𝟙 S) (hπ : ∀ V, Function.Surjective (π.app V)) (c : LineBundleClass X)
    (hloc : ∀ s, pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1)
    (hec : pullback e c = 1) : c = 1 := by
  choose U _ hsU hU using fun s ↦ π.exists_isAffineOpen_lineBundleClass_pullback_ι_eq s
    (a := c) (b := 1) (by rw [hloc s, pullback_one])
  refine eq_one_of_pullback_ι_eq_one he hπ c U
    (top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hsU s⟩) (fun s ↦ ?_) hec
  rw [hU s, pullback_one]

/-- **Triviality on one fibre over each connected component.** Let `π : X ⟶ S` be a base change of a
proper flat morphism with geometrically integral fibres over a locally Noetherian scheme, with a
section `e`. Let `c` be a line-bundle class on `X` that is trivial over the local scheme
`X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the fibre `X_s`. If `c` is trivial along `e` and, for
every connected component of `S`, on the fibre over one of its points, then `c` is trivial. -/
theorem eq_one_of_pullback_fiberι_eq_one (H : IsPullback i π f g) {e : S ⟶ X} (he : e ≫ π = 𝟙 S)
    (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1)
    (hc : ∀ s, ∃ s₀ ∈ connectedComponent s, pullback (π.fiberι s₀) c = 1)
    (hec : pullback e c = 1) : c = 1 := by
  have : IsProper π := MorphismProperty.of_isPullback H ‹_›
  have hπ (V) : Function.Surjective (π.app V) :=
    have :=
      Scheme.Hom.isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected H V
    (ConcreteCategory.bijective_of_isIso (π.app V)).2
  refine eq_one_of_forall_pullback_fromSpecStalk_eq_one he hπ c (fun s ↦ hloc s ?_) hec
  -- The fibrewise trivial locus is open and closed, so it contains the connected component of `s`.
  obtain ⟨s₀, hs₀, h⟩ := hc s
  exact (isClopen_setOf_pullback_fiberι_eq_one H c hloc).connectedComponent_subset h
    (connectedComponent_eq hs₀ ▸ mem_connectedComponent (x := s))

/-- **The seesaw principle for one fibre over each connected component.** Let `π : X ⟶ S` be a base
change of a proper flat morphism with geometrically integral fibres over a locally Noetherian
scheme, with a section `e`. Let `c` be a line-bundle class on `X` that is trivial over the local
scheme `X ×_S Spec 𝒪_{S,s}` whenever it is trivial on the fibre `X_s`. If, for every connected
component of `S`, `c` is trivial on the fibre over one of its points, then `c = π^* e^* c`. -/
theorem eq_pullback_of_pullback_fiberι_eq_one (H : IsPullback i π f g) {e : S ⟶ X}
    (he : e ≫ π = 𝟙 S) (c : LineBundleClass X)
    (hloc : ∀ s, pullback (π.fiberι s) c = 1 →
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c = 1)
    (hc : ∀ s, ∃ s₀ ∈ connectedComponent s, pullback (π.fiberι s₀) c = 1) :
    c = pullback π (pullback e c) := by
  -- Apply the trivial case to `d = c / π^* e^* c`, which has the same fibres and local schemes.
  set d := c / pullback π (pullback e c)
  -- `π^* e^* c` is trivial on `X ×_S T` whenever `T` has trivial Picard group.
  have key (T : Scheme.{u}) [Subsingleton (LineBundleClass T)] (t : T ⟶ S) :
      pullback (Limits.pullback.fst π t) d = pullback (Limits.pullback.fst π t) c := by
    simp only [d, div_eq_mul_inv, pullback_mul, pullback_inv, pullback_fst_pullback_eq_one,
      inv_one, mul_one]
  -- The fibre `π.fiberι s` is by definition `pullback.fst π (S.fromSpecResidueField s)`.
  have hfib (s : S) : pullback (π.fiberι s) d = pullback (π.fiberι s) c := by
    rw [Scheme.Hom.fiberι]
    exact key _ _
  have hstalk (s : S) : pullback (Limits.pullback.fst π (S.fromSpecStalk s)) d =
      pullback (Limits.pullback.fst π (S.fromSpecStalk s)) c :=
    -- The Picard group of `Spec 𝒪_{S,s}` is trivial; the instance is stated for `Spec (.of R)`,
    -- a form in which instance search does not see the stalk.
    @key _ (subsingleton_spec_of_isLocalRing (S.presheaf.stalk s)) _
  refine div_eq_one.mp (eq_one_of_pullback_fiberι_eq_one H he d (fun s hs ↦ ?_)
    (fun s ↦ (hc s).imp fun s₀ hs₀ ↦ ⟨hs₀.1, (hfib s₀).trans hs₀.2⟩)
    (pullback_div_pullback_pullback_eq_one he c))
  rw [hstalk]
  exact hloc s ((hfib s).symm.trans hs)

end TauCeti.AlgebraicGeometry.LineBundleClass
