/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance

/-!
# The simple root homomorphisms of a pinned group

Let `G` be a split reductive group with a pinning, and let a root model realize a based root datum
`(P, b)` on its torus `T`. For a simple root `α_i` the pinning contains a generator `X_i` of the
root space of `α_i`. The corresponding homomorphism `x_i : 𝔾ₐ → G` is the one with
`t x_i(a) t⁻¹ = x_i(α_i(t) a)` for the points `t` of `T`, and with differential `X_i` at `1`.

This file shows that these two conditions determine `x_i`, over every base ring with connected
spectrum, and that pinned isomorphisms permute the `x_i`. So if `q` acts on `G` by a lift of a based
action `a`, then `q · x_i(c) = x_{a(q) i}(c)` for every `c` in an algebra over the base: the action
preserves the simple root groups together with their parametrizations.

The uniqueness holds in every characteristic, since the multiples `n α_i` with `n ≥ 2` are not
weights of `T` on `Lie G`. The existence of `x_i` is not proved in general, but only for a system of
root groups with the root vectors of the pinning
(`TauCeti.SplitMaximalTorus.RootGroups.isSimpleRootHom_rootHom`).

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.IsSimpleRootHom`: the homomorphism `x_i : 𝔾ₐ → G` of a
  simple root, normalized by the pinning.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.IsSimpleRootHom.eq`: uniqueness of `x_i`.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.isSimpleRootHom_comp`: pinned isomorphisms match
  the simple root homomorphisms.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_simpleRootHom`: **a lift of a based
  action permutes the simple root homomorphisms.**
* `TauCeti.SplitMaximalTorus.RootModel.isSimpleRootHom_map_iff`: the transport of a root model along
  an isomorphism of based root data has the same simple root homomorphisms.
* `TauCeti.SplitMaximalTorus.RootGroups.isSimpleRootHom_rootHom`: the root groups of the simple
  roots are the simple root homomorphisms, if they have the root vectors of the pinning.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Example 7.1.10.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus

universe u

namespace RootModel

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {H H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Algebra.Smooth k H] [Algebra.Smooth k H'] {r : ℕ} {p : Pinning k H r} {p' : Pinning k H' r}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')

/-- **The homomorphism `x_i : 𝔾ₐ → G` of a simple root of a pinned group**, on coordinate rings: the
torus acts on it through the root `α_i`, and its differential at `1` is the simple root vector `X_i`
of the pinning. The second condition says that the value of `X_i` at a function `f` on `G` is the
linear coefficient of the polynomial `f ∘ x_i`. -/
structure IsSimpleRootHom (i : b.support) (x : H ⟶ AdditiveGroup.coordinateHopfAlgebra k) :
    Prop where
  /-- The torus acts through the root: `t x_i(a) t⁻¹ = x_i(α_i(t) a)`. -/
  hasConjugationWeight : x.hom.HasConjugationWeight p.torus.coordinateMap.hom
    (.ofAdd (M.characterEquiv (P.root i)))
  /-- The differential at `1` is the simple root vector. -/
  coeff_one : ∀ f, AdditiveGroup.coeff k 1 (x.hom f) =
    M.simpleRootVector i (Bialgebra.cotangentMap k H f)

variable {M M'} {i : b.support} {x y : H ⟶ AdditiveGroup.coordinateHopfAlgebra k}

/-- **A simple root has at most one homomorphism `x_i`**, in every characteristic. -/
theorem IsSimpleRootHom.eq (hx : M.IsSimpleRootHom i x) (hy : M.IsSimpleRootHom i y) : x = y :=
  CommHopfAlgCat.hom_ext <| hx.hasConjugationWeight.eq_of_coeff_one hy.hasConjugationWeight
    (fun _ hn ↦ M.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn)
    fun f ↦ (hx.coeff_one f).trans (hy.coeff_one f).symm

/-- **Pinned isomorphisms match the simple root homomorphisms.** If `e` is pinned over `g`, then the
isomorphism of groups given by `e` takes `x'_{g i}` to `x_i`. -/
theorem IsPinnedIso.isSimpleRootHom_comp {g : P.Equiv P'} {e : H ≅ H'} (h : M.IsPinnedIso M' g e)
    {j : b'.support} (hij : g.indexEquiv i = j) {x : H' ⟶ AdditiveGroup.coordinateHopfAlgebra k}
    (hx : M'.IsSimpleRootHom j x) : M.IsSimpleRootHom i (e.hom ≫ x) where
  hasConjugationWeight := by
    -- On characters of the tori `e` is the isomorphism `φ` given by `g`, which is injective.
    let φ := (M.characterCongr M' g).toMultiplicative
    have hφ : (MonoidAlgebra.mapDomainBialgHom k φ.toMonoidHom).comp p.torus.coordinateMap.hom =
        p'.torus.coordinateMap.hom.comp e.hom.hom := by
      rw [← CommHopfAlgCat.hom_comp, h.hom_comp_coordinateMap, CommHopfAlgCat.hom_comp,
        SplitTorus.hom_characterCoordinateRingIso_hom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    have hα : φ.toMonoidHom (.ofAdd (M.characterEquiv (P.root i))) =
        .ofAdd (M'.characterEquiv (P'.root j)) := by
      simp [φ, -characterCongr_characterEquiv, characterCongr_characterEquiv_root, hij]
    rw [CommHopfAlgCat.hom_comp]
    refine (BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff (p := φ.toMonoidHom)
      φ.injective).mp ?_
    -- The codomain of the coordinate map is the group algebra of `SplitTorus.characterGroup`, which
    -- is the character lattice only by definition. So `hα` cannot be used in `rw`.
    exact (congrArg₂ (x.hom.comp e.hom.hom).HasConjugationWeight hφ hα).mpr
      (hx.hasConjugationWeight.comp e.hom.hom)
  coeff_one f := by
    rw [← h.dualCotangentMap_simpleRootVector i j hij,
      Derivation.dualCotangentMap_apply_cotangentMap, CommHopfAlgCat.comp_apply]
    exact hx.coeff_one _

variable (M) in
/-- The transport of a root model along an isomorphism of based root data has the same simple root
homomorphisms. -/
theorem isSimpleRootHom_map_iff (g : P.Equiv P') (h : b.map g = b') {j : b'.support}
    (hij : g.indexEquiv i = j) : (M.map g h).IsSimpleRootHom j x ↔ M.IsSimpleRootHom i x :=
  ⟨fun hx ↦ by simpa using (M.isPinnedIso_map g h).isSimpleRootHom_comp hij hx, fun hx ↦ by
    simpa using (M.isPinnedIso_map g h).symm.isSimpleRootHom_comp (i := j) (j := i)
      (by simp [← hij]) hx⟩

section PinnedAction

variable {Q : Type*} [Monoid Q] {a : Q →* b.basedAut}

/-- **A lift of a based action permutes the simple root homomorphisms**, on coordinate rings. -/
theorem PinnedAction.coordinate_inv_comp_simpleRootHom (L : M.PinnedAction a) (q : Q)
    (hx : M.IsSimpleRootHom i x) (hy : M.IsSimpleRootHom (b.basedAutSupportPerm (a q) i) y) :
    (L.coordinate q).asIso.inv ≫ x = y :=
  ((L.isPinnedIso_coordinate q).symm.isSimpleRootHom_comp (j := i) (by simp) hx).eq hy

/-- **A lift of a based action `a` permutes the simple root groups with their parametrizations**:
`q · x_i(c) = x_{a(q) i}(c)` for every point `c` of `𝔾ₐ` with values in a commutative algebra. -/
theorem PinnedAction.pointsAction_simpleRootHom (L : M.PinnedAction a) (q : Q)
    (hx : M.IsSimpleRootHom i x) (hy : M.IsSimpleRootHom (b.basedAutSupportPerm (a q) i) y)
    {A : Type*} [CommRing A] [Algebra k A]
    (c : WithConv (AdditiveGroup.coordinateHopfAlgebra k →ₐ[k] A)) :
    CommHopfAlgCat.pointsAction L.coordinate A q (x.hom.mapDomain c) = y.hom.mapDomain c := by
  rw [CommHopfAlgCat.pointsAction_apply, ← L.coordinate_inv_comp_simpleRootHom q hx hy,
    CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply, Aut.inv_asIso,
    Iso.symm_hom]

end PinnedAction

end RootModel

/-- **A system of root groups gives the simple root homomorphisms** of a pinning on the same torus,
if the root groups of the simple roots have the root vectors of the pinning as differentials. -/
theorem RootGroups.isSimpleRootHom_rootHom {ι X Y ι' Y' : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Y'] {P : RootDatum ι X Y} {b : P.Base} {k : Type u} [CommRing k]
    [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] {r : ℕ} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}
    {P' : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} (D : p.torus.RootGroups P') {i : b.support}
    {j : ι'} (hD : Derivation.cotangentLinearEquiv.symm (D.rootVector j) = M.simpleRootVector i) :
    M.IsSimpleRootHom i (D.rootHom j) where
  hasConjugationWeight := by
    -- The weight spaces of `α_i` and of the `j`-th root share the nonzero vector `X_i`.
    let := Derivation.adjointComodule (R := k) (H := H)
    have hij := DiagonalizableGroup.eq_of_mem_weightSpace (M.simpleRootVector_ne_zero i)
      ((Derivation.adjointWeightSpace_eq_weightSpace _ _).le
        (hD ▸ D.cotangentLinearEquiv_symm_rootVector_mem j))
      ((Derivation.adjointWeightSpace_eq_weightSpace _ _).le (M.simpleRootVector_mem i))
    exact hij ▸ D.hasConjugationWeight j
  coeff_one f := by rw [← hD, D.cotangentLinearEquiv_symm_rootVector_apply_cotangentMap]

end TauCeti.SplitMaximalTorus
