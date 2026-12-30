/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.EquivariantMap
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.RepresentationTheory.Rep.LeftRegularTensor

/-!
# Homology isomorphisms of quotient covers and local coefficients

Let `p : E ⟶ B` and `q : F ⟶ C` be quotient covering maps of actions of the same group `G`, let
`f : E ⟶ F` be `G`-equivariant, and let `b : B ⟶ C` be the map it induces on the bases. For a
commutative ring `k`, this file compares the homology of the covers with the homology of the bases
with coefficients in the local systems `L_D` on `C` associated to representations `D` of `G`
(`IsQuotientCoveringMap.associatedLocalSystem`).

* If `f` induces an isomorphism `H_*(E; k) ≅ H_*(F; k)`, then `b` induces an isomorphism
  `H_*(B; b^* L_D) ≅ H_*(C; L_D)` for every `D`
  (`IsQuotientCoveringMap.quasiIso_twistedChainComplexMap`).
* Conversely, it is enough that `b` induces an isomorphism for the regular representation
  `D = k[G]` (`IsQuotientCoveringMap.quasiIso_singularChains_map`).

Both follow from the identification `C(B; L_D) ≅ (D ⊗ C(E; k))_G`
(`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`), natural in the cover. For
`D = k[G]` the right-hand side is `C(E; k)` (`Rep.coinvariantsTensorLeftRegularIso`).

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Sections I.0 and III.1.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

open CategoryTheory TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace IsQuotientCoveringMap

variable {E B F C : TopCat.{u}} {p : E ⟶ B} {q : F ⟶ C} {G : Type u} [Group G] [MulAction G E]
  [MulAction G F] (hG : IsQuotientCoveringMap p G) (hH : IsQuotientCoveringMap q G)
  (k : Type u) [CommRing k] (f : E ⟶ F) (hf : ∀ (g : G) x, f (g • x) = g • f x)
  (b : B ⟶ C) (hb : p ≫ b = f ≫ q) (D : Rep.{u} k G)
include hG hf hb

/-- **Twisted chains of the base are tensor coinvariants, on maps.** The map induced by `b` on
chains twisted by the local system associated to `D` is a quasi-isomorphism exactly when the tensor
coinvariants with `D` of the equivariant chain map of `f` are. -/
theorem quasiIso_twistedChainComplexMap_iff :
    haveI := hG.toContinuousConstSMul
    haveI := hH.toContinuousConstSMul
    QuasiIso (twistedChainComplexMap.{u, u, u} b (hH.associatedLocalSystem k D)) ↔
      QuasiIso ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (singularChainsRepMap k G f hf)) := by
  have := hG.toContinuousConstSMul
  have := hH.toContinuousConstSMul
  -- The naturality of the identification of twisted chains with tensor coinvariants.
  have h := hG.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over hH k
    (φ := MonoidHom.id G) f hf b hb (𝟙 D)
  have : IsIso (hG.associatedLocalSystemMapOver k hH (φ := MonoidHom.id G) f hf b hb (𝟙 D)) :=
    hG.isIso_associatedLocalSystemMapOver_id k hH f hf b hb D
  rw [associatedTwistedChainMap_def, ← singularChainsRepMap_def,
    MonoidHom.coinvariantsTensorChainMap_id] at h
  rw [← quasiIso_iff_comp_left (twistedChainComplexCoefficientMap
      (hG.associatedLocalSystemMapOver k hH (φ := MonoidHom.id G) f hf b hb (𝟙 D))),
    ← quasiIso_iff_comp_left (hG.coinvariantsTensorSingularChainsRepIsoTwisted k D).hom, ← h,
    quasiIso_iff_comp_right]

/-- **A map of quotient covers which is a homology isomorphism upstairs is one downstairs, with
coefficients in every associated local system.** If `f` induces a quasi-isomorphism on singular
chains over `k`, then `b` induces one on the chains twisted by the local system associated to `D`,
for every representation `D` of `G` over `k`. -/
theorem quasiIso_twistedChainComplexMap (h : QuasiIso ((singularChains k).map f)) :
    QuasiIso (twistedChainComplexMap.{u, u, u} b (hH.associatedLocalSystem k D)) := by
  have := hG.toContinuousConstSMul
  have := hH.toContinuousConstSMul
  have := hG.isCancelSMul
  have := hH.isCancelSMul
  rw [hG.quasiIso_twistedChainComplexMap_iff hH k f hf b hb D]
  -- The equivariant chain map of `f` is a quasi-isomorphism between complexes of projective
  -- representations, hence a chain homotopy equivalence, which tensor coinvariants preserve.
  have h' := (quasiIso_singularChainsRepMap_iff k f hf).2 h
  exact homotopyEquivalences_le_quasiIso _ _ _
    (Functor.homotopyEquivalences_mapHomologicalComplex_map _ _
      ((ChainComplex.quasiIso_iff_of_projective _).1 h'))

/-- **Homology with coefficients in the group ring detects homology isomorphisms upstairs.** If `b`
induces a quasi-isomorphism on chains twisted by the local system associated to the regular
representation `k[G]`, then `f` induces one on the singular chains of the covers. -/
theorem quasiIso_singularChains_map
    (h : QuasiIso (twistedChainComplexMap.{u, u, u} b
      (hH.associatedLocalSystem k (Rep.leftRegular k G)))) :
    QuasiIso ((singularChains k).map f) := by
  have := hG.toContinuousConstSMul
  have := hH.toContinuousConstSMul
  rw [hG.quasiIso_twistedChainComplexMap_iff hH k f hf b hb] at h
  rw [← quasiIso_singularChainsRepMap_iff k f hf,
    ← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ _ (ModuleCat k))]
  -- Tensor coinvariants with the regular representation are the underlying complex.
  let e := NatIso.mapHomologicalComplex (Rep.coinvariantsTensorLeftRegularIso k G)
    (ComplexShape.down ℕ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app _) (e.app _) (e.hom.naturality _).symm)).1 h

end IsQuotientCoveringMap
