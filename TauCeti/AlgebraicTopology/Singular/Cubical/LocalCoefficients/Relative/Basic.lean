/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Comparison.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Constant
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
import TauCeti.CategoryTheory.ConcreteCategory.Basic

/-!
# Relative cubical chains with local coefficients and their comparison with simplicial chains

Let `(X, A)` be a topological pair and `L` a local coefficient system on `X`. The normalized
cubical chains of `A` with coefficients in the restriction of `L` push forward injectively to those
of `X` (`TauCeti.LocalCoefficientSystem.mono_normalizedTwistedCubicalChainComplexMap`), and the
**relative normalized cubical chain complex with local coefficients**
`P.twistedCubicalChainComplex L` is the cokernel. It sits in the short exact sequence
`C^□_*(A; L|_A) → C^□_*(X; L) → C^□_*(X, A; L)`
(`TopPair.shortExact_twistedCubicalChainComplexShortComplex`), whose connecting morphism is
`TopPair.twistedCubicalHomologyδ`. This is the relative form of the cubical chains with local
coefficients on which Serre built the spectral sequence of a fibration, and the local-coefficient
form of the relative cubical chains `TopPair.cubicalChainComplex`.

The comparison `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularMap` of cubical with
simplicial chains with local coefficients is natural in the space, so it carries the chains of `A`
into those of `A` and descends to a map of relative chain complexes
(`TopPair.twistedCubicalToSingularRel`) into the relative twisted singular chains
`TopPair.twistedChainComplex`. It is a quasi-isomorphism on the chains of `A` and of `X`, so by the
five lemma, applied to the long exact homology sequences of the two short exact sequences, it is a
quasi-isomorphism on relative chains (`TopPair.quasiIso_twistedCubicalToSingularRel`): relative
cubical homology with local coefficients is relative singular homology with local coefficients
(`TopPair.twistedCubicalSingularHomologyIso`). The identification is compatible with the maps from
absolute to relative homology
(`TopPair.twistedCubicalHomologyπ_comp_twistedCubicalSingularHomologyIso_hom`), with the connecting
morphisms (`TopPair.twistedCubicalHomologyδ_comp_homologyMap_twistedCubicalToSingularMap`), with
morphisms of local systems (`TopPair.twistedCubicalSingularHomologyIso_hom_naturality`) and with
maps of pairs (`TopPair.twistedCubicalSingularHomologyIso_hom_naturality_map`). The construction
follows the untwisted relative comparison `TopPair.cubicalToSingularRel`, with
`TopPair.cubicalToSingularShortComplex` and `TopPair.quasiIso_cubicalToSingularRel`, in
`TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Basic.lean`. A map of pairs
`f : (X, A) → (Y, B)` induces a chain map `TopPair.twistedCubicalChainComplexMap f L` of relative
cubical chains, from the coefficients `f⁎L` to `L`, because the maps it induces on the cubical
chains of the subspaces and of the ambient spaces form a commutative square
(`TopPair.normalizedTwistedCubicalChainComplexMap_naturality_pair`).

So a cubical chain of `X` with coefficients in `L` whose boundary lies over `A`, such as a singular
cube sending the boundary of the cube into `A` with a coefficient at its origin, has a class in
relative singular homology with local coefficients, the homology in which the cellular chains with
local coefficients `TauCeti.twistedCellularChainGroup` are defined, and pushing such a cube forward
along a map of pairs, for instance along the characteristic map of a cell, pushes its class forward.
A singular cube sending the boundary of the cube into `A`, with a coefficient at its origin, is the
relative cycle `TopPair.twistedCubicalCycleOfCube`; the chain maps induced by morphisms of local
systems and by maps of pairs act on it through the coefficient and the cube
(`TopPair.cyclesMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalCycleOfCube`,
`TopPair.cyclesMap_twistedCubicalChainComplexMap_twistedCubicalCycleOfCube`).

With coefficients in the constant system with fibre a ring `k`, the relative cubical chains are the
ordinary relative cubical chains `TopPair.cubicalChainComplex` over `k`
(`TopPair.twistedCubicalChainComplexConstantIso`): both are the cokernel of the inclusion of the
chains of the subspace, identified by
`TauCeti.LocalCoefficientSystem.normalizedTwistedCubicalChainComplexConstantIso`. This
identification sends the relative cycle of a cube with coefficient `1` to the ordinary relative
cycle of the cube
(`TopPair.cyclesMap_twistedCubicalChainComplexConstantIso_hom_twistedCubicalCycleOfCube`).

## Main definitions

* `TopPair.twistedCubicalChainComplex P L`: the relative normalized cubical chain complex with
  coefficients in `L`, with the quotient map `TopPair.twistedCubicalChainComplexπ`.
* `TopPair.twistedCubicalChainComplexCoefficientMap`: the chain map induced by a morphism of local
  systems.
* `TopPair.twistedCubicalChainComplexMap f L`: the chain map induced by a map of pairs.
* `TopPair.twistedCubicalChainOfCube L c a`, `TopPair.twistedCubicalCycleOfCube c hc a`: the
  relative chain of a singular cube `c` with a coefficient `a` at its origin, and its relative cycle
  when `c` sends the boundary of the cube into the subspace.
* `TopPair.twistedCubicalHomology P L n`, `TopPair.twistedCubicalHomologyπ` and
  `TopPair.twistedCubicalHomologyδ`: relative cubical homology with local coefficients, the map
  from absolute homology and the connecting morphism.
* `TopPair.twistedCubicalToSingularRel P L`: the relative comparison map to the relative twisted
  singular chains.
* `TopPair.twistedCubicalSingularHomologyIso P L n`: relative cubical homology with local
  coefficients is relative singular homology with local coefficients.
* `TopPair.twistedCubicalChainComplexConstantIso k P`: relative cubical chains with coefficients
  in the constant system with fibre `k` are the ordinary relative cubical chains.

## Main results

* `TopPair.shortExact_twistedCubicalChainComplexShortComplex`: the chains of the subspace, of the
  ambient space and of the pair form a short exact sequence.
* `TopPair.twistedCubicalChainComplexCoefficientMap_comp`,
  `TopPair.twistedCubicalChainComplexMap_id`, `TopPair.twistedCubicalChainComplexMap_comp`,
  `TopPair.twistedCubicalChainComplexMap_naturality`: functoriality of relative cubical chains in
  the local system and in maps of pairs, and their compatibility.
* `TopPair.quasiIso_twistedCubicalToSingularRel`: the relative comparison map is a
  quasi-isomorphism.
* `TopPair.twistedCubicalToSingularRel_naturality`,
  `TopPair.twistedCubicalToSingularRel_naturality_map`: it is natural in the local system and in
  maps of pairs.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II (cubical chains with local coefficients).
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII (the
  comparison of cubical and simplicial chains).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-! ### Relative cubical chains with local coefficients -/

/-- The cubical chains of the subspace of a pair, with coefficients in the restriction of `L`, form
a subcomplex of those of the ambient space. -/
instance mono_normalizedTwistedCubicalChainComplexMap_map :
    Mono (normalizedTwistedCubicalChainComplexMap P.map.hom L) :=
  mono_normalizedTwistedCubicalChainComplexMap P.isEmbedding_map.injective L

/-- The **relative normalized cubical chain complex with local coefficients** of a pair `(X, A)`:
the quotient of the normalized cubical chains of `X` with coefficients in `L` by those of `A` with
coefficients in the restriction of `L`. -/
def twistedCubicalChainComplex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  cokernel (normalizedTwistedCubicalChainComplexMap P.map.hom L)

/-- The quotient map from the cubical chains of the ambient space onto the relative cubical
chains of the pair. -/
def twistedCubicalChainComplexπ :
    L.normalizedTwistedCubicalChainComplex ⟶ P.twistedCubicalChainComplex L :=
  cokernel.π _

instance epi_twistedCubicalChainComplexπ : Epi (P.twistedCubicalChainComplexπ L) :=
  coequalizer.π_epi

/-- The chains of the subspace vanish in the relative chains. -/
@[reassoc (attr := simp)]
lemma normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ :
    normalizedTwistedCubicalChainComplexMap P.map.hom L ≫ P.twistedCubicalChainComplexπ L = 0 :=
  cokernel.condition _

/-- The relative cubical chains are the cokernel of the inclusion of the cubical chains of the
subspace, with the quotient map as the cokernel map. -/
def isColimitCokernelCoforkTwistedCubicalChainComplex :
    IsColimit (CokernelCofork.ofπ _
      (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ L)) :=
  cokernelIsCokernel _

/-- Two chain maps out of the relative cubical chains agree when they agree on the chains of the
ambient space. -/
@[ext]
lemma twistedCubicalChainComplex_hom_ext {K : ChainComplex (ModuleCat.{max v w} R) ℕ}
    {f g : P.twistedCubicalChainComplex L ⟶ K}
    (h : P.twistedCubicalChainComplexπ L ≫ f = P.twistedCubicalChainComplexπ L ≫ g) : f = g :=
  (cancel_epi _).1 h

/-- The cubical chain sequence of a pair with local coefficients: the chains of the subspace, of
the ambient space, and of the pair. -/
abbrev twistedCubicalChainComplexShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ L)

/-- **The cubical chain sequence of a pair with local coefficients is short exact.** -/
lemma shortExact_twistedCubicalChainComplexShortComplex :
    (P.twistedCubicalChainComplexShortComplex L).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _
    (P.isColimitCokernelCoforkTwistedCubicalChainComplex L)

/-! ### Change of coefficients -/

section Coefficients

variable {L} {K J : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K)

/-- The chain map of relative cubical chains induced by a morphism of local systems. -/
def twistedCubicalChainComplexCoefficientMap :
    P.twistedCubicalChainComplex L ⟶ P.twistedCubicalChainComplex K :=
  cokernel.map _ _ (normalizedTwistedCubicalChainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback P.map.hom).map η))
    (normalizedTwistedCubicalChainComplexCoefficientMap η)
    (normalizedTwistedCubicalChainComplexMap_naturality P.map.hom η).symm

/-- The relative change of coefficients is characterized by compatibility with the quotient
maps. -/
@[reassoc (attr := simp)]
lemma twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexCoefficientMap :
    P.twistedCubicalChainComplexπ L ≫ P.twistedCubicalChainComplexCoefficientMap η =
      normalizedTwistedCubicalChainComplexCoefficientMap η ≫ P.twistedCubicalChainComplexπ K :=
  cokernel.π_desc _ _ _

variable (L) in
/-- The identity of a local system induces the identity on relative cubical chains. -/
@[simp]
lemma twistedCubicalChainComplexCoefficientMap_id :
    P.twistedCubicalChainComplexCoefficientMap (𝟙 L) = 𝟙 (P.twistedCubicalChainComplex L) :=
  P.twistedCubicalChainComplex_hom_ext L (by simp)

/-- Relative cubical chain maps respect composition of morphisms of local systems. -/
@[simp, reassoc]
lemma twistedCubicalChainComplexCoefficientMap_comp (θ : K ⟶ J) :
    P.twistedCubicalChainComplexCoefficientMap (η ≫ θ) =
      P.twistedCubicalChainComplexCoefficientMap η ≫
        P.twistedCubicalChainComplexCoefficientMap θ :=
  P.twistedCubicalChainComplex_hom_ext L
    (by simp [normalizedTwistedCubicalChainComplexCoefficientMap_comp])

end Coefficients

/-! ### Relative cubical homology with local coefficients -/

section Homology

/-- **Relative cubical homology with local coefficients** of a pair. -/
abbrev twistedCubicalHomology (n : ℕ) : ModuleCat.{max v w} R :=
  (P.twistedCubicalChainComplex L).homology n

/-- The map from the cubical homology of the ambient space to the relative cubical homology. -/
abbrev twistedCubicalHomologyπ (n : ℕ) :
    L.normalizedTwistedCubicalChainComplex.homology n ⟶ P.twistedCubicalHomology L n :=
  HomologicalComplex.homologyMap (P.twistedCubicalChainComplexπ L) n

/-- The connecting morphism from relative cubical homology with local coefficients to the cubical
homology of the subspace, with coefficients in the restriction of `L`. -/
abbrev twistedCubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    P.twistedCubicalHomology L n ⟶
      (P.subspaceSystem L).normalizedTwistedCubicalChainComplex.homology m :=
  (P.shortExact_twistedCubicalChainComplexShortComplex L).δ n m (by simpa)

end Homology

/-! ### The comparison with relative simplicial chains -/

section Comparison

-- As in the absolute case, the comparison with simplicial chains is only available for
-- coefficients in the universe of the space.
variable (L : LocalCoefficientSystem.{u, v, v} R P.fst)

/-- The cubical chains of the subspace, compared with simplicial chains in the ambient space,
vanish in the relative simplicial chains. -/
private lemma normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalToSingularMap_comp :
    normalizedTwistedCubicalChainComplexMap P.map.hom L ≫ twistedCubicalToSingularMap L ≫
        P.twistedChainComplexπ.{u, v, v} L = 0 := by
  simp [reassoc_of% twistedCubicalToSingularMap_naturality P.map L]

/-- The **relative comparison map** from relative cubical to relative simplicial chains with local
coefficients, induced by `TauCeti.LocalCoefficientSystem.twistedCubicalToSingularMap`. -/
def twistedCubicalToSingularRel :
    P.twistedCubicalChainComplex L ⟶ P.twistedChainComplex.{u, v, v} L :=
  cokernel.desc _ (twistedCubicalToSingularMap L ≫ P.twistedChainComplexπ.{u, v, v} L)
    (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalToSingularMap_comp L)

/-- The relative comparison map is induced by the comparison map of the ambient space. -/
@[reassoc (attr := simp)]
lemma twistedCubicalChainComplexπ_comp_twistedCubicalToSingularRel :
    P.twistedCubicalChainComplexπ L ≫ P.twistedCubicalToSingularRel L =
      twistedCubicalToSingularMap L ≫ P.twistedChainComplexπ.{u, v, v} L :=
  cokernel.π_desc _ _ _

/-- The comparison maps as a morphism from the cubical chain sequence of a pair to the simplicial
one, with local coefficients. -/
def twistedCubicalToSingularShortComplex :
    P.twistedCubicalChainComplexShortComplex L ⟶
      P.twistedChainComplexShortComplex.{u, v, v} L where
  τ₁ := twistedCubicalToSingularMap (P.subspaceSystem L)
  τ₂ := twistedCubicalToSingularMap L
  τ₃ := P.twistedCubicalToSingularRel L
  comm₁₂ := (twistedCubicalToSingularMap_naturality P.map L).symm
  comm₂₃ := (P.twistedCubicalChainComplexπ_comp_twistedCubicalToSingularRel L).symm

@[simp]
lemma twistedCubicalToSingularShortComplex_τ₁ :
    (P.twistedCubicalToSingularShortComplex L).τ₁ =
      twistedCubicalToSingularMap (P.subspaceSystem L) :=
  (rfl)

@[simp]
lemma twistedCubicalToSingularShortComplex_τ₂ :
    (P.twistedCubicalToSingularShortComplex L).τ₂ = twistedCubicalToSingularMap L :=
  (rfl)

@[simp]
lemma twistedCubicalToSingularShortComplex_τ₃ :
    (P.twistedCubicalToSingularShortComplex L).τ₃ = P.twistedCubicalToSingularRel L :=
  (rfl)

/-- **The relative comparison map with local coefficients is a quasi-isomorphism.** -/
instance quasiIso_twistedCubicalToSingularRel : QuasiIso (P.twistedCubicalToSingularRel L) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (P.twistedCubicalToSingularShortComplex L)
    (P.shortExact_twistedCubicalChainComplexShortComplex L)
    (P.shortExact_twistedChainComplexShortComplex L)
    (inferInstanceAs (QuasiIso (twistedCubicalToSingularMap (P.subspaceSystem L))))
    (inferInstanceAs (QuasiIso (twistedCubicalToSingularMap L)))

/-- **Relative cubical homology with local coefficients is relative singular homology with local
coefficients**, through the relative comparison map. -/
def twistedCubicalSingularHomologyIso (n : ℕ) :
    P.twistedCubicalHomology L n ≅ P.twistedHomology.{u, v, v} L n :=
  asIso (HomologicalComplex.homologyMap (P.twistedCubicalToSingularRel L) n)

@[simp]
lemma twistedCubicalSingularHomologyIso_hom (n : ℕ) :
    (P.twistedCubicalSingularHomologyIso L n).hom =
      HomologicalComplex.homologyMap (P.twistedCubicalToSingularRel L) n :=
  (rfl)

/-- The comparison isomorphisms of absolute and relative homology commute with the maps from
absolute to relative homology. -/
@[reassoc]
lemma twistedCubicalHomologyπ_comp_twistedCubicalSingularHomologyIso_hom (n : ℕ) :
    P.twistedCubicalHomologyπ L n ≫ (P.twistedCubicalSingularHomologyIso L n).hom =
      HomologicalComplex.homologyMap (twistedCubicalToSingularMap L) n ≫
        P.twistedHomologyπ.{u, v, v} L n := by
  rw [twistedCubicalSingularHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    twistedCubicalChainComplexπ_comp_twistedCubicalToSingularRel,
    HomologicalComplex.homologyMap_comp]

/-- The comparison isomorphisms commute with the connecting morphisms of the cubical and of the
simplicial chain sequences of a pair. -/
@[reassoc]
lemma twistedCubicalHomologyδ_comp_homologyMap_twistedCubicalToSingularMap (n m : ℕ)
    (h : m + 1 = n) :
    P.twistedCubicalHomologyδ L n m h ≫
        HomologicalComplex.homologyMap (twistedCubicalToSingularMap (P.subspaceSystem L)) m =
      (P.twistedCubicalSingularHomologyIso L n).hom ≫ P.twistedHomologyδ.{u, v, v} L n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (P.twistedCubicalToSingularShortComplex L)
    (P.shortExact_twistedCubicalChainComplexShortComplex L)
    (P.shortExact_twistedChainComplexShortComplex L) n m (by simpa)

/-- The relative comparison map is natural in the local system. -/
@[reassoc]
lemma twistedCubicalToSingularRel_naturality {K : LocalCoefficientSystem.{u, v, v} R P.fst}
    (η : L ⟶ K) :
    P.twistedCubicalChainComplexCoefficientMap η ≫ P.twistedCubicalToSingularRel K =
      P.twistedCubicalToSingularRel L ≫ P.twistedChainComplexCoefficientMap.{u, v, v} η := by
  refine P.twistedCubicalChainComplex_hom_ext L ?_
  simp [reassoc_of% twistedCubicalToSingularMap_coefficientMap_naturality η]

/-- The comparison isomorphism on relative homology is natural in the local system. -/
@[reassoc]
lemma twistedCubicalSingularHomologyIso_hom_naturality
    {K : LocalCoefficientSystem.{u, v, v} R P.fst} (η : L ⟶ K) (n : ℕ) :
    HomologicalComplex.homologyMap (P.twistedCubicalChainComplexCoefficientMap η) n ≫
        (P.twistedCubicalSingularHomologyIso K n).hom =
      (P.twistedCubicalSingularHomologyIso L n).hom ≫
        P.twistedHomologyCoefficientMap.{u, v, v} η n := by
  simp only [twistedCubicalSingularHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    twistedCubicalToSingularRel_naturality]

end Comparison

/-! ### Maps of pairs -/

section Map

variable {P} {Q : TopPair.{v}} (f : P ⟶ Q)

section

variable (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- The map on cubical chains of the subspaces induced by a map of pairs. Its source is first
identified with the pullback of the target subspace system
(`TopPair.subspaceSystemPullbackIso`). -/
def twistedSubspaceCubicalChainComplexMap :
    (P.subspaceSystem ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj
        L)).normalizedTwistedCubicalChainComplex ⟶
      (Q.subspaceSystem L).normalizedTwistedCubicalChainComplex :=
  normalizedTwistedCubicalChainComplexCoefficientMap (subspaceSystemPullbackIso.{u, v, w} f L).hom ≫
    normalizedTwistedCubicalChainComplexMap (Hom.snd f).hom (Q.subspaceSystem L)

/-- The subspace chain map is the change of coefficients along the restriction-pullback
comparison, followed by the chain map of the subspace component. -/
lemma twistedSubspaceCubicalChainComplexMap_def :
    twistedSubspaceCubicalChainComplexMap f L =
      normalizedTwistedCubicalChainComplexCoefficientMap
          (subspaceSystemPullbackIso.{u, v, w} f L).hom ≫
        normalizedTwistedCubicalChainComplexMap (Hom.snd f).hom (Q.subspaceSystem L) :=
  (rfl)

/-- The maps induced by a map of pairs on the cubical chains of the subspaces and of the ambient
spaces form a commutative square. -/
@[reassoc]
lemma normalizedTwistedCubicalChainComplexMap_naturality_pair :
    normalizedTwistedCubicalChainComplexMap P.map.hom
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) ≫
        normalizedTwistedCubicalChainComplexMap (Hom.fst f).hom L =
      twistedSubspaceCubicalChainComplexMap f L ≫
        normalizedTwistedCubicalChainComplexMap Q.map.hom L := by
  ext n : 1
  refine ModuleCat.hom_ext
    (NormalizedTwistedCubicalChain.hom_ext fun c ↦ LinearMap.ext fun a ↦ ?_)
  simp only [twistedSubspaceCubicalChainComplexMap_def, HomologicalComplex.comp_f,
    normalizedTwistedCubicalChainComplexMap_f, normalizedTwistedCubicalChainComplexCoefficientMap_f]
  -- Evaluate the composites at the cube. This needs `change`: the composites are of morphisms
  -- between the objects of the chain complexes, which are the modules of normalized chains only up
  -- to unfolding, so the goal is not type-correct at the transparency at which
  -- `rw [ModuleCat.hom_comp, LinearMap.comp_apply]` or `simp` work.
  change NormalizedTwistedCubicalChain.map (Hom.fst f).hom L n
      (NormalizedTwistedCubicalChain.map P.map.hom _ n
        (NormalizedTwistedCubicalChain.ofCube _ c a)) =
    NormalizedTwistedCubicalChain.map Q.map.hom L n
      (NormalizedTwistedCubicalChain.map (Hom.snd f).hom _ n
        (NormalizedTwistedCubicalChain.coefficientMap (subspaceSystemPullbackIso.{u, v, w} f L).hom
          n (NormalizedTwistedCubicalChain.ofCube _ c a)))
  rw [NormalizedTwistedCubicalChain.map_ofCube, NormalizedTwistedCubicalChain.coefficientMap_ofCube,
    NormalizedTwistedCubicalChain.map_ofCube, subspaceSystemPullbackIso_hom_app]
  -- The coefficients live in fibres of iterated pullbacks, which are the fibres of the pullbacks
  -- along `Hom.fst f` and `Q.map` only up to unfolding, so the push-forwards along these maps are
  -- applied as terms rather than by rewriting.
  refine (NormalizedTwistedCubicalChain.map_ofCube (f := (Hom.fst f).hom) (L := L)
    (P.map.hom.comp c) a).trans
    (Eq.trans ?_ (NormalizedTwistedCubicalChain.map_ofCube (f := Q.map.hom) (L := L) _ _).symm)
  -- Both sides are the same cube of `Q.fst`, read through the two sides of the square of the map
  -- of pairs, with the coefficient transported along the equality of its origins.
  have hc : (Hom.fst f).hom.comp (P.map.hom.comp c) = Q.map.hom.comp ((Hom.snd f).hom.comp c) :=
    ContinuousMap.ext fun t ↦ (Hom.w_apply f (c t)).symm
  exact NormalizedTwistedCubicalChain.ofCube_congr hc (eqToHom_apply_heq _ a).symm

/-- The **chain map of relative cubical chains with local coefficients** induced by a map of
pairs `f : (X, A) → (Y, B)`, from the coefficients `f⁎L` to the coefficients `L`. -/
def twistedCubicalChainComplexMap :
    P.twistedCubicalChainComplex ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) ⟶
      Q.twistedCubicalChainComplex L :=
  cokernel.map _ _ (twistedSubspaceCubicalChainComplexMap f L)
    (normalizedTwistedCubicalChainComplexMap (Hom.fst f).hom L)
    (normalizedTwistedCubicalChainComplexMap_naturality_pair f L).symm

/-- The relative chain map of a map of pairs is characterized by compatibility with the quotient
maps from the chains of the ambient spaces. -/
@[reassoc (attr := simp)]
lemma twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap :
    P.twistedCubicalChainComplexπ ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) ≫
        twistedCubicalChainComplexMap f L =
      normalizedTwistedCubicalChainComplexMap (Hom.fst f).hom L ≫ Q.twistedCubicalChainComplexπ L :=
  cokernel.π_desc _ _ _

/-- Relative cubical chain maps of maps of pairs commute with a change of coefficients on the target
pair. -/
@[reassoc]
lemma twistedCubicalChainComplexMap_naturality
    {K : LocalCoefficientSystem.{u, v, max v w} R Q.fst} (η : L ⟶ K) :
    twistedCubicalChainComplexMap f L ≫ Q.twistedCubicalChainComplexCoefficientMap η =
      P.twistedCubicalChainComplexCoefficientMap
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).map η) ≫
        twistedCubicalChainComplexMap f K := by
  ext : 1
  simp [reassoc_of% normalizedTwistedCubicalChainComplexMap_naturality (Hom.fst f).hom η]

/-- The identity map of a pair induces the change of coefficients along the identification of a
system with its pullback along the identity. -/
@[simp]
lemma twistedCubicalChainComplexMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    twistedCubicalChainComplexMap (𝟙 P) L =
      P.twistedCubicalChainComplexCoefficientMap (fstPullbackIdIso P L).hom := by
  refine P.twistedCubicalChainComplex_hom_ext _ ?_
  rw [twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexCoefficientMap]
  congr 1
  -- The ambient component of the identity map of pairs is the identity by definition.
  refine (normalizedTwistedCubicalChainComplexMap_id L).trans (congrArg _ ?_)
  ext x : 2
  -- Both components are identities of fibres that agree by definition.
  simp only [LocalCoefficientSystem.pullbackIdIso_hom_app_app, fstPullbackIdIso_hom_app]
  rfl

variable {S : TopPair.{v}} (g : Q ⟶ S) (K : LocalCoefficientSystem.{u, v, max v w} R S.fst)

/-- Maps of relative cubical chain complexes respect composition of maps of pairs, after the
canonical comparison between pullback along a composite and iterated pullback. -/
@[simp, reassoc]
lemma twistedCubicalChainComplexMap_comp :
    twistedCubicalChainComplexMap (f ≫ g) K =
      P.twistedCubicalChainComplexCoefficientMap (fstPullbackCompIso f g K).hom ≫
        twistedCubicalChainComplexMap f
          ((LocalCoefficientSystem.pullback (Hom.fst g).hom).obj K) ≫
        twistedCubicalChainComplexMap g K := by
  refine P.twistedCubicalChainComplex_hom_ext _ ?_
  rw [twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexCoefficientMap_assoc,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap_assoc,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap]
  simp only [← Category.assoc]
  congr 1
  -- The ambient component of a composite of maps of pairs is the composite by definition.
  refine (normalizedTwistedCubicalChainComplexMap_comp (Hom.fst f).hom (Hom.fst g).hom K).trans
    ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) (congrArg _ ?_))
  ext x : 2
  -- Both components are identities of fibres that agree by definition.
  simp only [LocalCoefficientSystem.pullbackCompIso_hom_app_app, fstPullbackCompIso_hom_app]
  rfl

/-- Two composable maps of pairs induce on relative cubical chains the map induced by any map
equal to their composite, after the canonical identifications of the pulled-back coefficient
systems. -/
@[reassoc]
lemma twistedCubicalChainComplexMap_comp_of_comp_eq {φ : P ⟶ S} (hφ : f ≫ g = φ) :
    twistedCubicalChainComplexMap f ((LocalCoefficientSystem.pullback (Hom.fst g).hom).obj K) ≫
        twistedCubicalChainComplexMap g K =
      P.twistedCubicalChainComplexCoefficientMap
          ((fstPullbackCompIso f g K).inv ≫
            eqToHom (congrArg (fun h : P ⟶ S ↦
              (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj K) hφ)) ≫
        twistedCubicalChainComplexMap φ K := by
  subst hφ
  simp only [twistedCubicalChainComplexMap_comp, eqToHom_refl, Category.comp_id,
    ← twistedCubicalChainComplexCoefficientMap_comp_assoc, Iso.inv_hom_id,
    twistedCubicalChainComplexCoefficientMap_id, Category.id_comp]

end

section Comparison

-- As in the absolute case, the comparison with simplicial chains is only available for
-- coefficients in the universe of the space.
variable (L : LocalCoefficientSystem.{u, v, v} R Q.fst)

/-- The relative comparison map is natural in maps of pairs. -/
@[reassoc]
lemma twistedCubicalToSingularRel_naturality_map :
    twistedCubicalChainComplexMap f L ≫ Q.twistedCubicalToSingularRel L =
      P.twistedCubicalToSingularRel ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) ≫
        TopPair.twistedChainComplexMap.{u, v, v} f L := by
  refine P.twistedCubicalChainComplex_hom_ext _ ?_
  simp [reassoc_of% twistedCubicalToSingularMap_naturality (Hom.fst f) L]

/-- The comparison isomorphism on relative homology is natural in maps of pairs: on relative
cubical homology with local coefficients, a map of pairs induces its relative singular homology
map. -/
@[reassoc]
lemma twistedCubicalSingularHomologyIso_hom_naturality_map (n : ℕ) :
    HomologicalComplex.homologyMap (twistedCubicalChainComplexMap f L) n ≫
        (Q.twistedCubicalSingularHomologyIso L n).hom =
      (P.twistedCubicalSingularHomologyIso
          ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L) n).hom ≫
        TopPair.twistedHomologyMap.{u, v, v} f L n := by
  simp only [twistedCubicalSingularHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    twistedCubicalToSingularRel_naturality_map]

end Comparison

end Map

/-! ### The relative cycle of a cube with a coefficient -/

section Cube

variable {P}

/-- The **relative chain of a singular cube with a coefficient** `a` in the fibre of `L` at the
origin of the cube: the image of the cube with coefficient `a` in the relative cubical chains with
coefficients in `L`. -/
def twistedCubicalChainOfCube {m : ℕ} (c : SingularCube P.fst m)
    (a : L.obj (FundamentalGroupoid.mk (c 0))) : (P.twistedCubicalChainComplex L).X m :=
  (P.twistedCubicalChainComplexπ L).f m (NormalizedTwistedCubicalChain.ofCube L c a)

/-- The relative chain of a cube with a coefficient is the projection to the relative chains of
the normalized chain of the cube with that coefficient. -/
theorem twistedCubicalChainOfCube_def {m : ℕ} (c : SingularCube P.fst m)
    (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    twistedCubicalChainOfCube L c a =
      (P.twistedCubicalChainComplexπ L).f m (NormalizedTwistedCubicalChain.ofCube L c a) :=
  (rfl)

variable {L}

/-- A singular cube of the subspace, with any coefficient, vanishes in the relative chains. -/
theorem twistedCubicalChainOfCube_eq_zero {m : ℕ} {c : SingularCube P.fst m}
    (hc : ∀ x, c x ∈ Set.range P.map) (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    twistedCubicalChainOfCube L c a = 0 := by
  have hcc : c = P.map.hom.comp (P.liftSnd c hc) :=
    ContinuousMap.ext fun x ↦ (P.map_liftSnd c hc x).symm
  -- The cube, read in the subspace, is pushed forward from the chains of the subspace.
  have h : NormalizedTwistedCubicalChain.ofCube L c a =
      NormalizedTwistedCubicalChain.map P.map.hom L m
        (NormalizedTwistedCubicalChain.ofCube _ (P.liftSnd c hc)
          (eqToHom (congrArg (fun c : SingularCube P.fst m ↦ L.obj (FundamentalGroupoid.mk (c 0)))
            hcc) a)) :=
    (NormalizedTwistedCubicalChain.ofCube_congr hcc (eqToHom_apply_heq _ a).symm).trans
      (NormalizedTwistedCubicalChain.map_ofCube _ _).symm
  have hπ := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f m)
    (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ L))
  simp only [HomologicalComplex.comp_f, normalizedTwistedCubicalChainComplexMap_f,
    HomologicalComplex.zero_f] at hπ
  rw [twistedCubicalChainOfCube_def, h]
  exact hπ _

/-- A singular cube sending the boundary of the cube into the subspace is, with any coefficient, a
relative cycle. -/
theorem d_twistedCubicalChainOfCube {m : ℕ} {c : SingularCube P.fst (m + 1)}
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    (P.twistedCubicalChainComplex L).d (m + 1) m (twistedCubicalChainOfCube L c a) = 0 := by
  -- The relative boundary of the cube is the image of its boundary, a signed sum of faces, each of
  -- which lies in the subspace.
  refine (HomologicalComplex.Hom.comm_apply (P.twistedCubicalChainComplexπ L) (m + 1) m
    (NormalizedTwistedCubicalChain.ofCube L c a)).trans ?_
  refine (congrArg (fun x ↦ (P.twistedCubicalChainComplexπ L).f m x)
    ((normalizedTwistedCubicalChainComplex_d_apply L m _).trans
      (NormalizedTwistedCubicalChain.boundary_ofCube c a))).trans ?_
  -- The quotient map, read on the normalized chains themselves, is additive.
  let φ : L.NormalizedTwistedCubicalChain m →ₗ[R] (P.twistedCubicalChainComplex L).X m :=
    ((P.twistedCubicalChainComplexπ L).f m).hom
  refine (map_sum φ _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hface (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      ∀ x, (c.comp (SingularCube.face i t (ContinuousMap.id _))) x ∈ Set.range P.map := fun x ↦
    hc ⟨i, by rcases ht with rfl | rfl <;> simp⟩
  rw [map_zsmul, map_sub]
  exact (congrArg₂ (fun x y ↦ (-1 : ℤ) ^ (i : ℕ) • (x - y))
    (twistedCubicalChainOfCube_eq_zero (hface 0 (.inl rfl)) _)
    (twistedCubicalChainOfCube_eq_zero (hface 1 (.inr rfl)) _)).trans (by simp)

/-- A singular cube sending the boundary of the cube into the subspace, with a coefficient at its
origin, as a relative cycle of the cubical chains with coefficients in `L`. -/
def twistedCubicalCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (a : L.obj (FundamentalGroupoid.mk (c 0))) : (P.twistedCubicalChainComplex L).cycles (m + 1) :=
  HomologicalComplex.moduleCatCyclesMk _ (twistedCubicalChainOfCube L c a) m (by simp)
    (d_twistedCubicalChainOfCube hc a)

/-- The underlying relative chain of the relative cycle of a cube is its relative chain. -/
@[simp]
theorem iCycles_twistedCubicalCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    (P.twistedCubicalChainComplex L).iCycles (m + 1) (twistedCubicalCycleOfCube c hc a) =
      twistedCubicalChainOfCube L c a :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

/-- The relative cycles of equal cubes agree on heterogeneously equal coefficients. -/
theorem twistedCubicalCycleOfCube_congr {m : ℕ} {c c' : SingularCube P.fst (m + 1)} (h : c = c')
    {hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)}
    {hc' : Set.MapsTo c' (Cube.boundary (Fin (m + 1))) (Set.range P.map)}
    {a : L.obj (FundamentalGroupoid.mk (c 0))} {a' : L.obj (FundamentalGroupoid.mk (c' 0))}
    (ha : a ≍ a') : twistedCubicalCycleOfCube c hc a = twistedCubicalCycleOfCube c' hc' a' := by
  subst h
  rw [eq_of_heq ha]

variable {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (η : L ⟶ K)

/-- A morphism of local systems sends the relative chain of a cube with coefficient `a` to that of
the same cube with coefficient `η a`. -/
@[simp]
theorem twistedCubicalChainComplexCoefficientMap_f_twistedCubicalChainOfCube {m : ℕ}
    (c : SingularCube P.fst m) (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    (P.twistedCubicalChainComplexCoefficientMap η).f m (twistedCubicalChainOfCube L c a) =
      twistedCubicalChainOfCube K c (η.app _ a) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f m)
    (P.twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexCoefficientMap η))
  simp only [HomologicalComplex.comp_f, normalizedTwistedCubicalChainComplexCoefficientMap_f] at h
  exact (h _).trans (congrArg (fun x ↦ (P.twistedCubicalChainComplexπ K).f m x)
    (NormalizedTwistedCubicalChain.coefficientMap_ofCube η c a))

/-- A morphism of local systems sends the relative cycle of a cube with coefficient `a` to that of
the same cube with coefficient `η a`. -/
@[simp]
theorem cyclesMap_twistedCubicalChainComplexCoefficientMap_twistedCubicalCycleOfCube {m : ℕ}
    (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (a : L.obj (FundamentalGroupoid.mk (c 0))) :
    HomologicalComplex.cyclesMap (P.twistedCubicalChainComplexCoefficientMap η) (m + 1)
        (twistedCubicalCycleOfCube c hc a) =
      twistedCubicalCycleOfCube c hc (η.app _ a) := by
  apply (P.twistedCubicalChainComplex K).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_twistedCubicalCycleOfCube,
    iCycles_twistedCubicalCycleOfCube,
    twistedCubicalChainComplexCoefficientMap_f_twistedCubicalChainOfCube]

variable {Q : TopPair.{v}} (f : P ⟶ Q) (L' : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- The chain map induced by a map of pairs `f` sends the relative chain of a cube `c` with
coefficient `a` to that of `f ∘ c` with the same coefficient. -/
@[simp]
theorem twistedCubicalChainComplexMap_f_twistedCubicalChainOfCube {m : ℕ}
    (c : SingularCube P.fst m)
    (a : ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L').obj
      (FundamentalGroupoid.mk (c 0))) :
    (twistedCubicalChainComplexMap f L').f m (twistedCubicalChainOfCube _ c a) =
      twistedCubicalChainOfCube L' ((Hom.fst f).hom.comp c) a := by
  have h := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f m)
    (twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexMap f L'))
  simp only [HomologicalComplex.comp_f, normalizedTwistedCubicalChainComplexMap_f] at h
  exact (h _).trans (congrArg (fun x ↦ (Q.twistedCubicalChainComplexπ L').f m x)
    (NormalizedTwistedCubicalChain.map_ofCube c a))

/-- The map on cycles induced by a map of pairs `f` sends the relative cycle of a cube `c` with
coefficient `a` to that of `f ∘ c` with the same coefficient. -/
theorem cyclesMap_twistedCubicalChainComplexMap_twistedCubicalCycleOfCube {m : ℕ}
    (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (hfc : Set.MapsTo ((Hom.fst f).hom.comp c) (Cube.boundary (Fin (m + 1))) (Set.range Q.map))
    (a : ((LocalCoefficientSystem.pullback (Hom.fst f).hom).obj L').obj
      (FundamentalGroupoid.mk (c 0))) :
    HomologicalComplex.cyclesMap (twistedCubicalChainComplexMap f L') (m + 1)
        (twistedCubicalCycleOfCube c hc a) =
      twistedCubicalCycleOfCube (L := L') ((Hom.fst f).hom.comp c) hfc a := by
  apply (Q.twistedCubicalChainComplex L').moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_twistedCubicalCycleOfCube,
    twistedCubicalChainComplexMap_f_twistedCubicalChainOfCube]
  -- The coefficient `a` lies in the fibre of the pulled-back system at `c 0`, which is the fibre
  -- of `L'` at `f (c 0)` by definition.
  exact (iCycles_twistedCubicalCycleOfCube _ hfc a).symm

end Cube

end TopPair

/-! ### Constant coefficients -/

namespace TopPair

section Constant

variable (k : Type u) [Ring k] (P : TopPair.{u})

/-- The identification of the restriction of a constant system with the constant system on the
subspace, on cubical chains. -/
private def subspaceConstantCubicalChainComplexIso :
    (P.subspaceSystem ((constantFunctor P.fst).obj (ModuleCat.of k k))
      ).normalizedTwistedCubicalChainComplex ≅
      (normalizedCubicalChainComplex.{u} k).obj P.snd :=
  normalizedTwistedCubicalChainComplexCoefficientIso
      (pullbackConstantIso P.map.hom (ModuleCat.of k k)) ≪≫
    normalizedTwistedCubicalChainComplexConstantIso k P.snd

/-- **Relative cubical chains with constant coefficients are ordinary relative cubical chains**:
the relative cubical chain complex of a pair with coefficients in the constant system with fibre
`k` is the relative normalized cubical chain complex over `k`. Both are the cokernel of the
inclusion of the chains of the subspace, identified by
`TauCeti.LocalCoefficientSystem.normalizedTwistedCubicalChainComplexConstantIso`. -/
def twistedCubicalChainComplexConstantIso :
    P.twistedCubicalChainComplex ((constantFunctor P.fst).obj (ModuleCat.of k k)) ≅
      P.cubicalChainComplex k :=
  -- The source cocone is given explicitly: in this file `twistedCubicalChainComplex` unfolds to a
  -- colimit, so unifying with the expected type alone would pick `colimit.cocone` instead.
  IsColimit.coconePointsIsoOfNatIso
    (s := CokernelCofork.ofπ _
      (P.normalizedTwistedCubicalChainComplexMap_comp_twistedCubicalChainComplexπ _))
    (P.isColimitCokernelCoforkTwistedCubicalChainComplex _) (colimit.isColimit _)
    (parallelPair.ext (subspaceConstantCubicalChainComplexIso k P)
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst)
      (by
        rw [subspaceConstantCubicalChainComplexIso, Iso.trans_hom,
          normalizedTwistedCubicalChainComplexCoefficientIso_hom, Category.assoc]
        exact normalizedTwistedCubicalChainComplexConstantIso_hom_naturality (R := k) P.map)
      -- Both composites are with the zero map of the `parallelPair`, hence zero.
      (zero_comp.trans comp_zero.symm))

/-- The identification of relative cubical chains with constant coefficients is compatible with
the quotient maps from the chains of the ambient space. -/
@[reassoc (attr := simp)]
theorem twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexConstantIso_hom :
    P.twistedCubicalChainComplexπ ((constantFunctor P.fst).obj (ModuleCat.of k k)) ≫
        (P.twistedCubicalChainComplexConstantIso k).hom =
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst).hom ≫ cokernel.π _ :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (P.isColimitCokernelCoforkTwistedCubicalChainComplex _) (colimit.isColimit _) _
    WalkingParallelPair.one

/-- The inverse identification of relative cubical chains with constant coefficients is compatible
with the quotient maps from the chains of the ambient space. -/
@[reassoc]
theorem cokernel_π_comp_twistedCubicalChainComplexConstantIso_inv :
    cokernel.π ((normalizedCubicalChainComplex k).map P.map) ≫
        (P.twistedCubicalChainComplexConstantIso k).inv =
      (normalizedTwistedCubicalChainComplexConstantIso k P.fst).inv ≫
        P.twistedCubicalChainComplexπ ((constantFunctor P.fst).obj (ModuleCat.of k k)) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexConstantIso_hom,
    Iso.inv_hom_id_assoc]

/-- On the constant system, the relative chain of a cube with coefficient `1` is the ordinary
relative chain of the cube. -/
theorem twistedCubicalChainComplexConstantIso_hom_f_twistedCubicalChainOfCube {m : ℕ}
    (c : SingularCube P.fst m) :
    (P.twistedCubicalChainComplexConstantIso k).hom.f m
        (twistedCubicalChainOfCube ((constantFunctor P.fst).obj (ModuleCat.of k k)) c
          ((eqToIso (constantFunctor_obj_obj P.fst (ModuleCat.of k k)
            (FundamentalGroupoid.mk (c 0)))).inv (1 : k))) =
      cubicalChainOfCube k c := by
  refine (ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f m)
    (P.twistedCubicalChainComplexπ_comp_twistedCubicalChainComplexConstantIso_hom k)) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [normalizedTwistedCubicalChainComplexConstantIso_hom_f]
  refine (congrArg (fun x ↦ (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f m x)
    ((normalizedTwistedCubicalChainConstantEquiv_ofCube c _).trans ?_)).trans
      (cubicalChainOfCube_def k c).symm
  rw [Iso.inv_hom_id_apply, NormalizedCubicalChain.ofCube_def,
    normalizedCubicalChainComplexXEquiv_symm_apply]

/-- On the constant system, the relative cycle of a cube with coefficient `1` is the ordinary
relative cycle of the cube. -/
theorem cyclesMap_twistedCubicalChainComplexConstantIso_hom_twistedCubicalCycleOfCube {m : ℕ}
    (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    HomologicalComplex.cyclesMap (P.twistedCubicalChainComplexConstantIso k).hom (m + 1)
        (twistedCubicalCycleOfCube c hc
          ((eqToIso (constantFunctor_obj_obj P.fst (ModuleCat.of k k)
            (FundamentalGroupoid.mk (c 0)))).inv (1 : k))) =
      cubicalCycleOfCube k c hc := by
  apply (P.cubicalChainComplex k).moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, iCycles_twistedCubicalCycleOfCube,
    twistedCubicalChainComplexConstantIso_hom_f_twistedCubicalChainOfCube,
    iCycles_cubicalCycleOfCube]

end Constant

end TopPair
