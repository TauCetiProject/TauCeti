/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# Functoriality of relative cohomology with values in a local system

A map of topological pairs `f : (X, A) ⟶ (Y, B)` and a local coefficient system `L` on `Y` induce
maps from the relative cochains and cohomology of `(Y, B)` with values in `L` to those of `(X, A)`
with values in the pullback `f*L` (`TopPair.directCochainComplexMap`,
`TopPair.directCohomologyMap`): since `f` sends `A` into `B`, a cochain of `Y` vanishing on the
simplices of `B` pulls back to a cochain of `X` vanishing on the simplices of `A`. This is the
cohomological counterpart of `TopPair.twistedChainComplexMap`, with values in `L` itself rather
than in its dual.

On the subspaces, pulling back along `A ⟶ B` gives cochains with values in the pullback of `L|B`,
which is canonically the restriction of `f*L` to `A` (`TopPair.subspaceSystemPullbackIso`); this is
`TopPair.directSubspaceCochainComplexMap`. With the pullback of cochains of the ambient spaces, it
makes a morphism between the short exact cochain sequences of the two pairs
(`TopPair.directCochainComplexShortComplexMap`). Consequently:

* the long exact sequence of a pair is natural in maps of pairs
  (`TopPair.directCohomologyπ_naturality`, `TopPair.directCohomologyδ_naturality`);
* by the five lemma, a map of pairs inducing isomorphisms on the cohomology of the ambient spaces
  and of the subspaces induces isomorphisms on relative cohomology
  (`TopPair.quasiIso_directCochainComplexMap_of_quasiIso`,
  `TopPair.isIso_directCohomologyMap_of_isIso`).

The maps respect identities and composites, up to the canonical identifications of pulled-back
coefficient systems, and changes of coefficients. A map of pairs whose ambient map lands in `B`
induces zero (`TopPair.directCohomologyMap_eq_zero_of_fac`).
The map `TopPair.directCochainComplexPullbackMap` combines pullback along a map of pairs
with a change of coefficients.

The cellular cochains with values in a local system (`TauCeti.directCellularCochainComplex`) are
relative cohomology groups of skeletal pairs `(Xⁿ, Xⁿ⁻¹)`; the characteristic maps of the cells are
maps of pairs `(Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)`, and these are the maps along which the cellular cochain
groups are compared with the cohomology of the cells.

## Main declarations

* `TopPair.directCochainComplexPullbackMap` pulls back relative cochains and changes coefficients.

* `TopPair.directCochainComplexMap`: the map of relative cochains induced by a map of pairs.
* `TopPair.directCohomologyMap`: the induced map `Hⁿ(Y, B; L) ⟶ Hⁿ(X, A; f*L)`.
* `TopPair.directCohomologyπ_naturality`, `TopPair.directCohomologyδ_naturality`: naturality of
  the long exact sequence of a pair.
* `TopPair.directCohomologyMap_id`, `TopPair.directCohomologyMap_comp`: functoriality, and
  `TopPair.directCohomologyMap_congr` for two maps with the same ambient component.
* `TopPair.isIso_directCohomologyMap_of_isIso`: the five lemma.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem
open CategoryTheory.Limits hiding pullback
universe u v w

namespace TopPair

variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- The pullback of cochains of the subspaces along a map of pairs `f : (X, A) ⟶ (Y, B)`: cochains
of `B` with values in `L|B` are pulled back along `A ⟶ B`, and their values are then read in the
restriction to `A` of `f*L`. -/
def directSubspaceCochainComplexMap :
    (Q.subspaceSystem L).cochainComplex ⟶
      (P.subspaceSystem ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)).cochainComplex :=
  cochainComplexPullbackMap (Hom.snd f) (subspaceSystemPullbackIso f L).inv

/-- The pullback of cochains of the subspaces is pullback along `A ⟶ B` followed by the
identification of the coefficient systems. -/
lemma directSubspaceCochainComplexMap_def :
    directSubspaceCochainComplexMap f L =
      cochainComplexPullbackMap (Hom.snd f) (subspaceSystemPullbackIso f L).inv := (rfl)

/-- Restricting to `B` and pulling back along `A ⟶ B` is pulling back along `X ⟶ Y` and
restricting to `A`. -/
@[reassoc]
lemma cochainComplexPullback_comp_directSubspaceCochainComplexMap :
    cochainComplexPullback Q.map L ≫ directSubspaceCochainComplexMap f L =
      cochainComplexPullback (Hom.fst f) L ≫
        cochainComplexPullback P.map ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) := by
  have h := cochainComplexPullback_comp_cochainComplexPullbackMap_pullbackSquareMap
    (Hom.w f) (𝟙 ((pullback (Hom.fst f).hom).obj L))
  rw [pullbackSquareMap_id, cochainComplexPullbackMap_id_right] at h
  rw [directSubspaceCochainComplexMap_def, subspaceSystemPullbackIso_def]
  exact h

/-- The map on relative cochains with values in a local system induced by a map of pairs
`f : (X, A) ⟶ (Y, B)`: a cochain of `Y` with values in `L` vanishing on `B` pulls back to a cochain
of `X` with values in `f*L` vanishing on `A`. -/
def directCochainComplexMap :
    Q.directCochainComplex L ⟶
      P.directCochainComplex ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) :=
  (KernelFork.IsLimit.lift' (P.isLimitKernelForkDirectCochainComplexι _)
    (Q.directCochainComplexι L ≫ cochainComplexPullback (Hom.fst f) L) (by
      rw [Category.assoc, ← cochainComplexPullback_comp_directSubspaceCochainComplexMap,
        directCochainComplexι_comp_cochainComplexPullback_assoc, zero_comp])).val

/-- The relative cochain map of a map of pairs is the pullback of cochains of the ambient spaces. -/
@[reassoc (attr := simp)]
lemma directCochainComplexMap_comp_directCochainComplexι :
    directCochainComplexMap f L ≫ P.directCochainComplexι _ =
      Q.directCochainComplexι L ≫ cochainComplexPullback (Hom.fst f) L :=
  (KernelFork.IsLimit.lift' (P.isLimitKernelForkDirectCochainComplexι _) _ _).property

/-- In each degree, inclusion into ambient cochains commutes with pullback along a map of pairs. -/
@[reassoc, elementwise (attr := simp)]
lemma directCochainComplexMap_f_comp_directCochainComplexι_f (n : ℕ) :
    (directCochainComplexMap f L).f n ≫
        (P.directCochainComplexι ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)).f n =
      (Q.directCochainComplexι L).f n ≫ (cochainComplexPullback (Hom.fst f) L).f n :=
  HomologicalComplex.congr_hom (directCochainComplexMap_comp_directCochainComplexι f L) n

/-- The morphism between the cochain sequences of two pairs induced by a map of pairs. -/
def directCochainComplexShortComplexMap :
    Q.directCochainComplexShortComplex L ⟶
      P.directCochainComplexShortComplex ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L)
    where
  τ₁ := directCochainComplexMap f L
  τ₂ := cochainComplexPullback (Hom.fst f) L
  τ₃ := directSubspaceCochainComplexMap f L
  comm₁₂ := directCochainComplexMap_comp_directCochainComplexι f L
  comm₂₃ := (cochainComplexPullback_comp_directSubspaceCochainComplexMap f L).symm

/-- The first component of the morphism of cochain sequences induced by a map of pairs is the map
of relative cochains. -/
@[simp]
lemma directCochainComplexShortComplexMap_τ₁ :
    (directCochainComplexShortComplexMap f L).τ₁ = directCochainComplexMap f L := (rfl)

/-- The second component of the morphism of cochain sequences induced by a map of pairs is the
pullback of cochains of the ambient spaces. -/
@[simp]
lemma directCochainComplexShortComplexMap_τ₂ :
    (directCochainComplexShortComplexMap f L).τ₂ = cochainComplexPullback (Hom.fst f) L := (rfl)

/-- The third component of the morphism of cochain sequences induced by a map of pairs is the
pullback of cochains of the subspaces. -/
@[simp]
lemma directCochainComplexShortComplexMap_τ₃ :
    (directCochainComplexShortComplexMap f L).τ₃ = directSubspaceCochainComplexMap f L := (rfl)

/-- The map `Hⁿ(Y, B; L) ⟶ Hⁿ(X, A; f*L)` on relative cohomology with values in a local system
induced by a map of pairs `f : (X, A) ⟶ (Y, B)`. -/
abbrev directCohomologyMap (n : ℕ) :
    Q.directCohomology L n ⟶
      P.directCohomology ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) n :=
  HomologicalComplex.homologyMap (directCochainComplexMap f L) n

/-- The map from relative to absolute cohomology is natural in maps of pairs. -/
@[reassoc (attr := simp)]
lemma directCohomologyπ_naturality (n : ℕ) :
    directCohomologyMap f L n ≫ P.directCohomologyπ _ n =
      Q.directCohomologyπ L n ≫ cohomologyPullback (Hom.fst f) L n := by
  rw [cohomologyPullback_eq, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, directCochainComplexMap_comp_directCochainComplexι]

/-- On cohomology, the pullback of cochains of the subspaces is the pullback along `A ⟶ B`
followed by the identification of the coefficient systems. -/
lemma homologyMap_directSubspaceCochainComplexMap (n : ℕ) :
    HomologicalComplex.homologyMap (directSubspaceCochainComplexMap f L) n =
      cohomologyPullback (Hom.snd f) (Q.subspaceSystem L) n ≫
        cohomologyCoefficientMap (subspaceSystemPullbackIso f L).inv n := by
  rw [directSubspaceCochainComplexMap_def, homologyMap_cochainComplexPullbackMap]

/-- The connecting morphism of the long exact sequence of a pair is natural in maps of pairs. -/
@[reassoc]
lemma directCohomologyδ_naturality (n m : ℕ) (h : n + 1 = m := by lia) :
    Q.directCohomologyδ L n m h ≫ directCohomologyMap f L m =
      (cohomologyPullback (Hom.snd f) (Q.subspaceSystem L) n ≫
          cohomologyCoefficientMap (subspaceSystemPullbackIso f L).inv n) ≫
        P.directCohomologyδ _ n m h := by
  rw [← homologyMap_directSubspaceCochainComplexMap]
  exact HomologicalComplex.HomologySequence.δ_naturality (directCochainComplexShortComplexMap f L)
    (Q.shortExact_directCochainComplexShortComplex L)
    (P.shortExact_directCochainComplexShortComplex _) n m (by simpa)

/-- The relative cochain map of a map of pairs commutes with a change of coefficients on the target
pair. -/
@[reassoc]
lemma directCochainComplexMap_naturality {K : LocalCoefficientSystem.{u, v, max v w} R Q.fst}
    (η : L ⟶ K) :
    Q.directCochainComplexCoefficientMap η ≫ directCochainComplexMap f K =
      directCochainComplexMap f L ≫
        P.directCochainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).map η) := by
  rw [← cancel_mono (P.directCochainComplexι _)]
  simp only [Category.assoc, directCochainComplexMap_comp_directCochainComplexι,
    directCochainComplexCoefficientMap_comp_directCochainComplexι,
    directCochainComplexMap_comp_directCochainComplexι_assoc,
    directCochainComplexCoefficientMap_comp_directCochainComplexι_assoc,
    cochainComplexPullback_coefficient_naturality]

/-- The relative cohomology map of a map of pairs commutes with a change of coefficients on the
target pair. -/
@[reassoc]
lemma directCohomologyMap_naturality {K : LocalCoefficientSystem.{u, v, max v w} R Q.fst}
    (η : L ⟶ K) (n : ℕ) :
    Q.directCohomologyCoefficientMap η n ≫ directCohomologyMap f K n =
      directCohomologyMap f L n ≫
        P.directCohomologyCoefficientMap
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).map η) n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexMap_naturality]

/-- The identity map of a pair induces the coefficient map of the canonical identification of a
system with its pullback along the identity. -/
@[simp]
lemma directCochainComplexMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    directCochainComplexMap (𝟙 P) L =
      P.directCochainComplexCoefficientMap (fstPullbackIdIso P L).inv := by
  rw [← cancel_mono (P.directCochainComplexι _), directCochainComplexMap_comp_directCochainComplexι,
    directCochainComplexCoefficientMap_comp_directCochainComplexι]
  congr 1
  refine (cochainComplexPullback_id L).trans ?_
  congr 1
  ext x : 2
  exact (pullbackIdIso_inv_app_app _ L x).trans (fstPullbackIdIso_inv_app P L x).symm

/-- The identity map of a pair induces on relative cohomology the coefficient map of the canonical
identification of a system with its pullback along the identity. -/
@[simp]
lemma directCohomologyMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) (n : ℕ) :
    directCohomologyMap (𝟙 P) L n =
      P.directCohomologyCoefficientMap (fstPullbackIdIso P L).inv n := by
  rw [directCohomologyMap, directCochainComplexMap_id]

variable {S : TopPair.{v}} (g : Q ⟶ S) (K : LocalCoefficientSystem.{u, v, max v w} R S.fst)

/-- The relative cochain map of a composite of maps of pairs is the composite of their relative
cochain maps, after the canonical comparison between pullback along a composite and iterated
pullback. -/
@[simp, reassoc]
lemma directCochainComplexMap_comp :
    directCochainComplexMap (f ≫ g) K =
      directCochainComplexMap g K ≫
        directCochainComplexMap f ((LocalCoefficientSystem.pullback (Hom.fst g).hom).obj K) ≫
          P.directCochainComplexCoefficientMap (fstPullbackCompIso f g K).inv := by
  rw [← cancel_mono (P.directCochainComplexι _)]
  simp only [Category.assoc, directCochainComplexCoefficientMap_comp_directCochainComplexι,
    directCochainComplexMap_comp_directCochainComplexι,
    directCochainComplexMap_comp_directCochainComplexι_assoc]
  congr 1
  rw [← cancel_mono (cochainComplexCoefficientMap (fstPullbackCompIso f g K).hom),
    Category.assoc, Category.assoc, ← cochainComplexCoefficientMap_comp, Iso.inv_hom_id,
    cochainComplexCoefficientMap_id, Category.comp_id, fstPullbackCompIso_hom]
  exact cochainComplexPullback_comp (Hom.fst f) (Hom.fst g) K

/-- The relative cohomology map of a composite of maps of pairs is the composite of their relative
cohomology maps, after the canonical comparison between pullback along a composite and iterated
pullback. -/
@[simp, reassoc]
lemma directCohomologyMap_comp (n : ℕ) :
    directCohomologyMap (f ≫ g) K n =
      directCohomologyMap g K n ≫
        directCohomologyMap f ((LocalCoefficientSystem.pullback (Hom.fst g).hom).obj K) n ≫
          P.directCohomologyCoefficientMap (fstPullbackCompIso f g K).inv n := by
  rw [directCohomologyMap, directCochainComplexMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]

variable {f} in
/-- Two maps of pairs with the same ambient component induce the same map on relative cohomology
with values in a local system, after the canonical identification of their pulled-back systems.
This is the cohomological counterpart of `TopPair.twistedHomologyMap_congr`. -/
lemma directCohomologyMap_congr {f' : P ⟶ Q} (h : Hom.fst f = Hom.fst f') (n : ℕ) :
    directCohomologyMap f L n =
      directCohomologyMap f' L n ≫
        P.directCohomologyCoefficientMap
          (eqToHom (congrArg (fun g : P.fst ⟶ Q.fst ↦
            (LocalCoefficientSystem.pullback g.hom).obj L) h.symm)) n := by
  obtain rfl : f = f' := hom_ext_of_fst f h
  rw [eqToHom_refl, directCohomologyCoefficientMap_id, Category.comp_id]

/-- **Five lemma for relative cochains with values in a local system.** A map of pairs whose
pullbacks of cochains of the ambient spaces and of the subspaces are quasi-isomorphisms induces a
quasi-isomorphism of relative cochains. -/
lemma quasiIso_directCochainComplexMap_of_quasiIso
    [QuasiIso (cochainComplexPullback (Hom.fst f) L)]
    [QuasiIso (cochainComplexPullback (Hom.snd f) (Q.subspaceSystem L))] :
    QuasiIso (directCochainComplexMap f L) := by
  have : QuasiIso (directSubspaceCochainComplexMap f L) := by
    rw [directSubspaceCochainComplexMap_def]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₁ (directCochainComplexShortComplexMap f L)
    (Q.shortExact_directCochainComplexShortComplex L)
    (P.shortExact_directCochainComplexShortComplex _)
    (by rw [directCochainComplexShortComplexMap_τ₂]; infer_instance)
    (by rw [directCochainComplexShortComplexMap_τ₃]; infer_instance)

/-- **Five lemma for relative cohomology with values in a local system.** A map of pairs inducing
isomorphisms on the cohomology of the ambient spaces and of the subspaces, with values in `L` and
its restriction, induces isomorphisms on relative cohomology. -/
lemma isIso_directCohomologyMap_of_isIso
    (h₁ : ∀ n, IsIso (cohomologyPullback (Hom.fst f) L n))
    (h₂ : ∀ n, IsIso (cohomologyPullback (Hom.snd f) (Q.subspaceSystem L) n)) (n : ℕ) :
    IsIso (directCohomologyMap f L n) := by
  have := quasiIso_cochainComplexPullback_of_isIso _ _ h₁
  have := quasiIso_cochainComplexPullback_of_isIso _ _ h₂
  have := quasiIso_directCochainComplexMap_of_quasiIso f L
  infer_instance

/-- **A map of pairs whose ambient map lands in the target subspace is zero on relative cochains
with values in a local system.** If the ambient map `X ⟶ Y` of `f : (X, A) ⟶ (Y, B)` factors
through `B`, then a cochain of `Y` vanishing on `B` pulls back to zero. -/
theorem directCochainComplexMap_eq_zero_of_fac (g : P.fst ⟶ Q.snd) (hg : g ≫ Q.map = Hom.fst f) :
    directCochainComplexMap f L = 0 := by
  rw [← cancel_mono (P.directCochainComplexι _), zero_comp,
    directCochainComplexMap_comp_directCochainComplexι]
  generalize Hom.fst f = φ at hg ⊢
  subst hg
  rw [← cancel_mono (cochainComplexCoefficientMap ((pullbackCompIso g.hom Q.map.hom).hom.app L)),
    Category.assoc, cochainComplexPullback_comp,
    directCochainComplexι_comp_cochainComplexPullback_assoc, zero_comp, zero_comp]

/-- **A map of pairs whose ambient map lands in the target subspace is zero on relative cohomology
with values in a local system.** If the ambient map `X ⟶ Y` of `f : (X, A) ⟶ (Y, B)` factors
through `B`, then `f` induces the zero map `Hⁿ(Y, B; L) ⟶ Hⁿ(X, A; f*L)`. -/
theorem directCohomologyMap_eq_zero_of_fac (g : P.fst ⟶ Q.snd) (hg : g ≫ Q.map = Hom.fst f)
    (n : ℕ) : directCohomologyMap f L n = 0 := by
  rw [directCohomologyMap, directCochainComplexMap_eq_zero_of_fac f L g hg,
    HomologicalComplex.homologyMap_zero]

end TopPair

namespace TopPair


variable {R : Type u} [Ring R] {P Q : TopPair.{v}} (f : P ⟶ Q)
  {K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
  {L : LocalCoefficientSystem.{u, v, max v w} R Q.fst}

/-- The map `C*(Y, B; L) ⟶ C*(X, A; K)` of relative cochains with local coefficients induced by a
map of pairs `f : (X, A) ⟶ (Y, B)` and a morphism `η : f*L ⟶ K` of local systems on `X`. -/
def directCochainComplexPullbackMap (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    Q.directCochainComplex L ⟶ P.directCochainComplex K :=
  directCochainComplexMap f L ≫ P.directCochainComplexCoefficientMap η

/-- The map of relative cochains over `f` and `η` is `TopPair.directCochainComplexMap` followed by
the change of coefficients along `η`. -/
lemma directCochainComplexPullbackMap_def (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap f η =
      directCochainComplexMap f L ≫ P.directCochainComplexCoefficientMap η :=
  (rfl)

/-- On relative cohomology, pullback along a map of pairs precedes change of coefficients. -/
@[reassoc]
lemma homologyMap_directCochainComplexPullbackMap
    (η : (pullback (Hom.fst f).hom).obj L ⟶ K) (n : ℕ) :
    HomologicalComplex.homologyMap (directCochainComplexPullbackMap f η) n =
      directCohomologyMap f L n ≫ P.directCohomologyCoefficientMap η n := by
  rw [directCochainComplexPullbackMap_def, HomologicalComplex.homologyMap_comp]

/-- Changing coefficients after pullback composes the maps of local systems. -/
@[reassoc]
lemma directCochainComplexPullbackMap_comp_directCochainComplexCoefficientMap
    {J : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (η : (pullback (Hom.fst f).hom).obj L ⟶ K) (θ : K ⟶ J) :
    directCochainComplexPullbackMap f η ≫ P.directCochainComplexCoefficientMap θ =
      directCochainComplexPullbackMap f (η ≫ θ) := by
  rw [directCochainComplexPullbackMap_def, directCochainComplexPullbackMap_def,
    Category.assoc, directCochainComplexCoefficientMap_comp]

/-- Changing coefficients before relative pullback pulls back the coefficient map. -/
@[reassoc]
lemma directCochainComplexCoefficientMap_comp_directCochainComplexPullbackMap
    {N : LocalCoefficientSystem.{u, v, max v w} R Q.fst}
    (θ : N ⟶ L) (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    Q.directCochainComplexCoefficientMap θ ≫ directCochainComplexPullbackMap f η =
      directCochainComplexPullbackMap f ((pullback (Hom.fst f).hom).map θ ≫ η) := by
  rw [directCochainComplexPullbackMap_def, directCochainComplexPullbackMap_def,
    directCochainComplexMap_naturality_assoc, directCochainComplexCoefficientMap_comp]

/-- Relative pullback is natural in a commuting square of coefficient maps. -/
@[reassoc]
lemma directCochainComplexPullbackMap_naturality
    {J : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    {N : LocalCoefficientSystem.{u, v, max v w} R Q.fst} {θ : N ⟶ L} {θ' : J ⟶ K}
    {η : (pullback (Hom.fst f).hom).obj L ⟶ K} {ζ : (pullback (Hom.fst f).hom).obj N ⟶ J}
    (h : (pullback (Hom.fst f).hom).map θ ≫ η = ζ ≫ θ') :
    Q.directCochainComplexCoefficientMap θ ≫ directCochainComplexPullbackMap f η =
      directCochainComplexPullbackMap f ζ ≫ P.directCochainComplexCoefficientMap θ' := by
  rw [directCochainComplexCoefficientMap_comp_directCochainComplexPullbackMap,
    directCochainComplexPullbackMap_comp_directCochainComplexCoefficientMap, h]

variable {f} in
/-- Equal maps of pairs give the same relative pullback with coefficients restricted along
the corresponding commuting squares. -/
lemma directCochainComplexPullbackMap_congr {f' : P ⟶ Q} (e : f = f')
    {Y Y' : TopCat.{v}} {i : P.fst ⟶ Y} {i' : Q.fst ⟶ Y'} {g : Y ⟶ Y'}
    {J : LocalCoefficientSystem.{u, v, max v w} R Y}
    {N : LocalCoefficientSystem.{u, v, max v w} R Y'}
    (w : Hom.fst f ≫ i' = i ≫ g) (w' : Hom.fst f' ≫ i' = i ≫ g)
    (η : (pullback g.hom).obj N ⟶ J) :
    directCochainComplexPullbackMap f (pullbackSquareMap w η) =
      directCochainComplexPullbackMap f' (pullbackSquareMap w' η) := by
  subst f'
  rfl

/-- The map of relative cochains is the restriction of the map of cochains of the ambient
spaces. -/
@[reassoc (attr := simp)]
lemma directCochainComplexPullbackMap_comp_directCochainComplexι
    (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap f η ≫ P.directCochainComplexι K =
      Q.directCochainComplexι L ≫ cochainComplexPullbackMap (Hom.fst f) η := by
  simp [directCochainComplexPullbackMap_def, cochainComplexPullbackMap_def]

/-- If pullback of relative cochains along `f` is a quasi-isomorphism and `η` is an isomorphism, the
map of relative cochains over `f` and `η` is a quasi-isomorphism. -/
instance [QuasiIso (directCochainComplexMap f L)] (η : (pullback (Hom.fst f).hom).obj L ⟶ K)
    [IsIso η] : QuasiIso (directCochainComplexPullbackMap f η) := by
  rw [directCochainComplexPullbackMap_def]
  infer_instance


/-- The identity coefficient map gives the relative pullback. -/
@[simp]
lemma directCochainComplexPullbackMap_id_right :
    directCochainComplexPullbackMap f (𝟙 ((pullback (Hom.fst f).hom).obj L)) =
      directCochainComplexMap f L := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  simp

/-- Over the identity of pairs the map is the change of coefficients. -/
@[simp]
lemma directCochainComplexPullbackMap_id_left
    {J : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : K ⟶ J) :
    directCochainComplexPullbackMap (𝟙 P) ((pullbackIdIso P.fst).hom.app K ≫ η) =
      P.directCochainComplexCoefficientMap η := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  simp only [Functor.id_obj, directCochainComplexPullbackMap_comp_directCochainComplexι,
    directCochainComplexCoefficientMap_comp_directCochainComplexι]
  -- The pullback over Hom.fst (𝟙 P) reduces to that over 𝟙 P.fst in the type of η.
  exact congrArg (P.directCochainComplexι K ≫ ·) (cochainComplexPullbackMap_id_left η)

/-- The identity of pairs with its canonical coefficient identification acts as the identity. -/
@[simp]
lemma directCochainComplexPullbackMap_id :
    directCochainComplexPullbackMap (𝟙 P) ((pullbackIdIso P.fst).hom.app K) = 𝟙 _ := by
  have h := directCochainComplexPullbackMap_id_left (P := P) (𝟙 K)
  -- The target of the pullback identification reduces to K.
  erw [Category.comp_id, directCochainComplexCoefficientMap_id] at h
  exact h

/-- Pullback along a composite uses the coefficient map given by `pullbackCompIso`, then
`f*θ`, then `η`. -/
@[reassoc]
lemma directCochainComplexPullbackMap_comp {S : TopPair.{v}} (g : Q ⟶ S)
    {M : LocalCoefficientSystem.{u, v, max v w} R S.fst}
    (θ : (pullback (Hom.fst g).hom).obj M ⟶ L) (η : (pullback (Hom.fst f).hom).obj L ⟶ K) :
    directCochainComplexPullbackMap g θ ≫ directCochainComplexPullbackMap f η =
      directCochainComplexPullbackMap (f ≫ g)
        ((pullbackCompIso (Hom.fst f).hom (Hom.fst g).hom).hom.app M ≫
          (pullback (Hom.fst f).hom).map θ ≫ η) := by
  apply (cancel_mono (P.directCochainComplexι _)).mp
  -- The dependent coefficient map lies over Hom.fst (f ≫ g), definitionally the composite
  -- Hom.fst f ≫ Hom.fst g. Rewriting just the base map would change its type.
  simp only [Category.assoc, directCochainComplexPullbackMap_comp_directCochainComplexι,
    directCochainComplexPullbackMap_comp_directCochainComplexι_assoc]
  exact congrArg (S.directCochainComplexι M ≫ ·)
    (cochainComplexPullbackMap_comp (Hom.fst f) (Hom.fst g) θ η)

end TopPair
