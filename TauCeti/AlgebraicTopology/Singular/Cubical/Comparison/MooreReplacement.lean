/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
public import TauCeti.Topology.PathSpace.Moore.Replacement.Identity

/-!
# Cubical chains of the Moore-path replacement

For a map `p : E → B`, the projection `E' → E` from the total space of the Moore-path replacement
is a homotopy inverse of the inclusion `e ↦ (e, const)` (`TauCeti.MooreReplacement.homotopyEquiv`),
so it induces a quasi-isomorphism of normalized cubical chains.

On the base change `Y ×_X E'` along `g : Y → X` of the Moore-path replacement `E'` of the identity
of `X`, the map `(y, (e, γ)) ↦ e` is homotopic to `g ∘ fst`
(`TauCeti.MooreReplacement.homotopic_proj_comp_pullbackSnd`), and `fst` is a homotopy equivalence
(`TauCeti.MooreReplacement.pullbackIdHomotopyEquiv`). So `(y, (e, γ)) ↦ e` is injective on cubical
homology exactly when `g` is.

The homotopy pullbacks of `p` along two homotopic maps are homotopy equivalent, by appending the
tracks of the homotopy (`TauCeti.MooreOverMap.replacementPullbackMap`), so this map induces a
quasi-isomorphism as well.

## Main results

* `TauCeti.quasiIso_normalizedCubicalChainComplex_map_proj`: the projection from the total space of
  the Moore-path replacement induces a quasi-isomorphism of normalized cubical chains.
* `TauCeti.MooreReplacement.injective_homologyMap_proj_comp_pullbackSnd_iff`: on the base change
  along `g` of the Moore-path replacement of the identity, `(y, (e, γ)) ↦ e` is injective on
  cubical homology if and only if `g` is.
* `TauCeti.MooreOverMap.quasiIso_normalizedCubicalChainComplex_map_replacementPullbackMap_ofTrack`:
  appending the tracks of a homotopy induces a quasi-isomorphism between the normalized cubical
  chains of homotopy pullbacks.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (R : Type u) [Ring R]

/-- **The total space of the Moore-path replacement has the chains of the source**: for every map
`p : E → B`, the projection `E' → E` from the total space of the Moore-path replacement, a
homotopy inverse of the inclusion (`TauCeti.MooreReplacement.homotopyEquiv`), induces a
quasi-isomorphism of normalized cubical chains. -/
theorem quasiIso_normalizedCubicalChainComplex_map_proj (p : C(E, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map (TopCat.ofHom (MooreReplacement.proj p))) := by
  have hproj : (MooreReplacement.homotopyEquiv p).symm.toFun = MooreReplacement.proj p :=
    ContinuousMap.ext fun x ↦ congrFun (MooreReplacement.coe_homotopyEquiv_symm p) x
  rw [← hproj]
  exact (MooreReplacement.homotopyEquiv p).symm.quasiIso_normalizedCubicalChainComplex_map

namespace MooreReplacement

/-- **On the base change of the replacement of the identity, `e` is injective on homology exactly
when `g` is**: on the base change `Y ×_X E'` along `g : Y → X` of the Moore-path replacement `E'`
of the identity of `X`, the map `(y, (e, γ)) ↦ e` to `X` is injective on cubical homology if and
only if `g` is. It is homotopic to `g ∘ fst`, and the projection `fst` to `Y` is a homotopy
equivalence. -/
theorem injective_homologyMap_proj_comp_pullbackSnd_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(Y, X)) (n : ℕ) :
    Function.Injective (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom ((proj (ContinuousMap.id X)).comp
        (TopCat.pullbackSnd (TopCat.ofHom g)
          (TopCat.ofHom (endpoint (ContinuousMap.id X)))).hom))) n).hom ↔
      Function.Injective (HomologicalComplex.homologyMap
        ((normalizedCubicalChainComplex R).map (TopCat.ofHom g)) n).hom := by
  set q := ContinuousMap.id X
  -- The carrier of `TopCat.pullback (ofHom g) (ofHom (endpoint q))` is by definition the subtype
  -- `{p : Y × MooreReplacement q // g p.1 = endpoint q p.2}`, which is also the definition of the
  -- fibre product `MooreReplacementPullback q g`; so its projections are those of the fibre
  -- product.
  set fst := TopCat.pullbackFst (TopCat.ofHom g) (TopCat.ofHom (endpoint q))
  set snd := TopCat.pullbackSnd (TopCat.ofHom g) (TopCat.ofHom (endpoint q))
  -- the homology map of a continuous map, and its functoriality and homotopy invariance
  let hm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f)) n
  have hm_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) : hm (g.comp f) = hm f ≫ hm g := by
    simp only [hm, TopCat.ofHom_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  have hm_homotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
      (h : f.Homotopic g) : hm f = hm g :=
    TopCat.Homotopy.congr_homologyMap_normalizedCubicalChainComplex (f := TopCat.ofHom f)
      (g := TopCat.ofHom g) h.some n
  have hfst : fst.hom = ContinuousMap.pullbackFst ⇑g ⇑(endpoint q) :=
    ContinuousMap.ext fun z ↦ (congrFun (ContinuousMap.coe_pullbackFst _ _) z).symm
  have hsnd : snd.hom = ContinuousMap.pullbackSnd ⇑g ⇑(endpoint q) :=
    ContinuousMap.ext fun z ↦ (congrFun (ContinuousMap.coe_pullbackSnd _ _) z).symm
  -- `(y, (e, γ)) ↦ e` is homotopic to `g ∘ fst`
  have h : hm ((proj q).comp snd.hom) = hm fst.hom ≫ hm g := by
    rw [← hm_comp]
    apply hm_homotopic
    rw [hfst, hsnd]
    exact homotopic_proj_comp_pullbackSnd g
  -- `fst` is the homotopy equivalence `pullbackIdHomotopyEquiv g`, hence an isomorphism on
  -- homology
  have := (pullbackIdHomotopyEquiv g).quasiIso_normalizedCubicalChainComplex_map (k := R)
  have : IsIso (hm fst.hom) := by
    rw [show fst.hom = (pullbackIdHomotopyEquiv g).toFun from
      ContinuousMap.ext fun z ↦ (pullbackIdHomotopyEquiv_apply g z).symm]
    infer_instance
  change Function.Injective (hm _).hom ↔ Function.Injective (hm g).hom
  rw [← ModuleCat.mono_iff_injective, ← ModuleCat.mono_iff_injective, h, mono_comp_iff_of_isIso]

end MooreReplacement

/-- **Following the tracks of a homotopy is a quasi-isomorphism** on the normalized cubical chains
of homotopy pullbacks: for a homotopy `H` from `θ` to `θ'` and a map `p : E → B`, the map
`(d, (e, γ)) ↦ (d, (e, γ ⋆ H_d))` from the homotopy pullback along `θ` to the one along `θ'` has a
homotopy inverse, which follows the tracks backwards. -/
theorem MooreOverMap.quasiIso_normalizedCubicalChainComplex_map_replacementPullbackMap_ofTrack
    {D : Type u} [TopologicalSpace D] {θ θ' : C(D, B)} (H : θ.Homotopy θ') (p : C(E, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom ((ofTrack H).replacementPullbackMap p))) := by
  have h := ((ofTrack H).replacementPullbackHomotopyEquiv (.ofTrack H.symm)
    (homotopic_ofTrack_symm_comp_ofTrack H)
    (by simpa using homotopic_ofTrack_symm_comp_ofTrack H.symm)
    p).quasiIso_normalizedCubicalChainComplex_map (k := R)
  rwa [replacementPullbackHomotopyEquiv_toFun] at h

end TauCeti

end
