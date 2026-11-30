/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Relative singular chains and homology with local coefficients

Let `(X, A)` be a topological pair and let `L` be a local coefficient system on `X`.  Restricting
`L` along the inclusion of `A` twists the singular chains of `A`, and because the singular
simplices of `A` inject into those of `X` the resulting map into the twisted chains of `X` is a
monomorphism in every degree.  Its cokernel is the relative twisted chain complex of the pair,
whose homology is relative singular homology with coefficients in `L`.

This file constructs that complex, records the short exact sequence of chain complexes it sits
in, and derives from it the long exact sequence relating the twisted homology of `A`, of `X`, and
of the pair.  For a constant system the relative complex is the ordinary relative singular chain
complex, compatibly with the quotient maps from the chains of the ambient space, and the same
comparison in homology identifies relative twisted homology with ordinary relative homology.

Relative homology with local coefficients is the form in which cap products against the
orientation system express manifold duality, which is what makes the relative theory, and not
only the absolute one of `TauCeti.AlgebraicTopology.Singular.Twisted.Basic`, necessary.

## Main declarations

* `TopPair.twistedChainComplex`: the relative twisted singular chain complex of a pair, presented
  as a cokernel by `TopPair.isColimitCokernelCoforkTwistedChainComplex`.
* `TopPair.twistedChainComplexCoeff`: the coefficient of a relative chain on a simplex whose image
  does not lie in the subspace, with `TopPair.twistedChainComplex_ext_coeff` stating that these
  coefficients determine the relative chain.
* `TopPair.twistedChainComplexCoefficientMap`: change of local coefficients on relative chains,
  with the corresponding `TopPair.twistedHomologyCoefficientMap`.
* `TopPair.shortExact_twistedChainComplexShortComplex`: the twisted chains of the subspace, of the
  ambient space and of the pair form a short exact sequence of chain complexes.
* `TopPair.twistedChainComplexXSplitting`, `TopPair.twistedChainComplexXRetract`: that sequence is
  split in each degree, so the relative twisted chains are a retract of the ambient ones, and are
  projective when the fibres of the system are (`TopPair.projective_twistedChainComplex_X`).
* `TopPair.twistedHomology`, `TopPair.twistedHomologyπ` and `TopPair.twistedHomologyδ`, with the
  three exactness statements `TopPair.twistedHomology_exact_subspace`,
  `TopPair.twistedHomology_exact_space` and `TopPair.twistedHomology_exact_relative`.
* `TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_isEmpty`: the twisted homology of an
  empty space vanishes.
* `TopPair.isIso_twistedHomologyπ_of_isEmpty`, `TopPair.isZero_twistedHomology_of_isIso`: read off
  the long exact sequence, relative twisted homology is that of the ambient space when the subspace
  is empty, and vanishes when the inclusion of the subspace is an isomorphism on twisted homology.
* `TopPair.twistedHomologyConstantIso`: for a constant system, relative twisted homology is
  ordinary relative singular homology.

The cokernel presentation, the short exact sequence and the shape of the three exactness
statements follow Mathlib's relative simplicial homology
(`Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative`, by Joël Riou and Andrew Yang), of
which this is the twisted analogue; `TauCeti.AlgebraicTopology.Singular.Relative` is its untwisted
topological specialization.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapters VII--VIII.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

/-- The twisted homology of an empty space vanishes. -/
theorem isZero_twistedHomology_of_isEmpty {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) [IsEmpty X] (k : ℕ) :
    IsZero (L.twistedHomology k) := by
  have : Subsingleton ((twistedChainComplex L).X k) :=
    ⟨fun _ _ ↦ twistedChainComplex_ext_coeff L fun ρ ↦ isEmptyElim (initialVertex ρ).as⟩
  exact ((twistedChainComplex L).sc k).isZero_homology_of_isZero_X₂
    (ModuleCat.isZero_of_subsingleton ((twistedChainComplex L).X k))

end TauCeti.LocalCoefficientSystem

namespace TopPair

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- The restriction to the subspace of a topological pair of a local coefficient system on its
ambient space, that is, the pullback of the system along the inclusion. -/
abbrev subspaceSystem : LocalCoefficientSystem.{u, v, max v w} R P.snd :=
  (LocalCoefficientSystem.pullback P.map.hom).obj L

/-- The relative twisted singular chain complex of a topological pair `(X, A)` with coefficients
in a local coefficient system `L` on `X`: the quotient of the twisted chains of `X` by the
twisted chains of `A`. -/
def twistedChainComplex : ChainComplex (ModuleCat.{max v w} R) ℕ :=
  cokernel (LocalCoefficientSystem.twistedChainComplexMap P.map L)

/-- The quotient map from the twisted chains of the ambient space onto the relative twisted
chains of the pair. -/
def twistedChainComplexπ :
    L.twistedChainComplex ⟶ P.twistedChainComplex L :=
  cokernel.π _

instance epi_twistedChainComplexπ : Epi (P.twistedChainComplexπ L) := coequalizer.π_epi

@[reassoc (attr := simp)]
lemma twistedChainComplexMap_comp_twistedChainComplexπ :
    LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ P.twistedChainComplexπ L = 0 :=
  cokernel.condition _

/-- The cokernel cofork presenting the relative twisted chain complex of a pair as the quotient
of the ambient twisted chains by the twisted chains of the subspace. -/
def cokernelCoforkTwistedChainComplex :
    CokernelCofork (LocalCoefficientSystem.twistedChainComplexMap P.map L) :=
  CokernelCofork.ofπ _ (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- The cokernel cofork is the cofork of the ambient-to-relative quotient map. -/
lemma cokernelCoforkTwistedChainComplex_def :
    P.cokernelCoforkTwistedChainComplex L =
      CokernelCofork.ofπ (P.twistedChainComplexπ L)
        (P.twistedChainComplexMap_comp_twistedChainComplexπ L) := (rfl)

/-- The relative twisted chain complex of a pair is the cokernel of the inclusion of the twisted
chains of its subspace. -/
def isColimitCokernelCoforkTwistedChainComplex :
    IsColimit (P.cokernelCoforkTwistedChainComplex L) :=
  cokernelIsCokernel _

/-- The relative twisted chain complex of a pair is the cokernel of the inclusion of the twisted
chains of its subspace, with the relative quotient map as the cokernel map. -/
def isColimitCokernelCoforkTwistedChainComplexπ :
    IsColimit (CokernelCofork.ofπ (P.twistedChainComplexπ L)
      (P.twistedChainComplexMap_comp_twistedChainComplexπ L)) :=
  P.cokernelCoforkTwistedChainComplex_def L ▸ P.isColimitCokernelCoforkTwistedChainComplex L

/-- In every degree the subspace inclusion followed by the relative quotient is zero. -/
@[reassoc (attr := simp)]
lemma twistedChainComplex_condition_f (i : ℕ) :
    (LocalCoefficientSystem.twistedChainComplexMap P.map L).f i ≫
      (P.twistedChainComplexπ L).f i = 0 := by
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
    congrArg (fun k ↦ k.f i) (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- The summand of a simplex coming from the subspace vanishes in relative twisted chains. -/
@[reassoc (attr := simp)]
lemma ιTwistedChainComplex_twistedChainComplexπ_f (n : ℕ)
    (σ : (TopCat.toSSet.obj P.snd) _⦋n⦌) :
    LocalCoefficientSystem.ιTwistedChainComplex L n ((TopCat.toSSet.map P.map).app _ σ) ≫
      (P.twistedChainComplexπ L).f n = 0 := by
  have h := congrArg (fun k ↦
    LocalCoefficientSystem.ιTwistedChainComplex (P.subspaceSystem L) n σ ≫ k)
    (P.twistedChainComplex_condition_f L n)
  rw [← Category.assoc,
    LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexMap_f] at h
  -- The pullback fibre at σ is definitionally the fibre of L at the image initial vertex.
  exact h.trans (comp_zero)

/-- The relative twisted chains in each degree are the cokernel of the subspace chains. -/
def isColimitCokernelCoforkTwistedChainComplexX (i : ℕ) :
    IsColimit (CokernelCofork.ofπ ((P.twistedChainComplexπ L).f i)
      (P.twistedChainComplex_condition_f L i)) :=
  CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkTwistedChainComplex L)
    (HomologicalComplex.eval _ _ i)

/-- The degree-`i` part `0 ⟶ Cᵢ(A; L|A) ⟶ Cᵢ(X; L) ⟶ Cᵢ(X, A; L) ⟶ 0` of the twisted chain
sequence of a pair is split: it is exact since the relative chains are the cokernel of the
subspace chains, and its first map is a split monomorphism, induced by the injection of the
singular simplices of `A` into those of `X`. -/
def twistedChainComplexXSplitting (i : ℕ) :
    (ShortComplex.mk _ _ (P.twistedChainComplex_condition_f L i)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    (ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkTwistedChainComplexX L i))
    (retraction ((LocalCoefficientSystem.twistedChainComplexMap P.map L).f i))
    (IsSplitMono.id _) (epi_of_isColimit_cofork (P.isColimitCokernelCoforkTwistedChainComplexX L i))

/-- The relative twisted chains `Cᵢ(X, A; L)` of a pair are a retract of the ambient twisted
chains `Cᵢ(X; L)`: the degree-`i` twisted chain sequence of the pair is split
(`TopPair.twistedChainComplexXSplitting`), so the quotient map to the relative chains has a
section. -/
def twistedChainComplexXRetract (i : ℕ) :
    Retract ((P.twistedChainComplex L).X i) (L.twistedChainComplex.X i) :=
  ⟨(P.twistedChainComplexXSplitting L i).s, (P.twistedChainComplexπ L).f i,
    (P.twistedChainComplexXSplitting L i).s_g⟩

/-- If every fibre of `L` is projective, then so is every degree of the relative twisted chain
complex of a pair, a retract of the ambient twisted chains. -/
instance projective_twistedChainComplex_X [∀ x, Projective (L.obj x)] (i : ℕ) :
    Projective ((P.twistedChainComplex L).X i) :=
  (P.twistedChainComplexXRetract L i).projective

/-- Descend a map out of the ambient twisted chains to the relative twisted chain complex when it
vanishes on the chains of the subspace. -/
def twistedChainComplexDesc {K : ChainComplex (ModuleCat.{max v w} R) ℕ}
    (k : L.twistedChainComplex ⟶ K)
    (hk : LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ k = 0) :
    P.twistedChainComplex L ⟶ K :=
  cokernel.desc _ k hk

/-- The map descended to relative twisted chains agrees with the original map after the quotient
map from the ambient twisted chains. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_twistedChainComplexDesc
    {K : ChainComplex (ModuleCat.{max v w} R) ℕ} (k : L.twistedChainComplex ⟶ K)
    (hk : LocalCoefficientSystem.twistedChainComplexMap P.map L ≫ k = 0) :
    P.twistedChainComplexπ L ≫ P.twistedChainComplexDesc L k hk = k :=
  cokernel.π_desc _ _ _

/-- Two maps out of a relative twisted chain complex agree if they agree after the quotient map
from ambient twisted chains. -/
@[ext]
lemma twistedChainComplex_hom_ext {K : ChainComplex (ModuleCat.{max v w} R) ℕ}
    {f g : P.twistedChainComplex L ⟶ K}
    (h : P.twistedChainComplexπ L ≫ f = P.twistedChainComplexπ L ≫ g) : f = g :=
  (cancel_epi (P.twistedChainComplexπ L)).1 h

section Coeff

variable {k : ℕ}

/-- Every relative twisted chain is the class of an ambient twisted chain. -/
lemma twistedChainComplexπ_f_surjective :
    Function.Surjective ((P.twistedChainComplexπ L).f k).hom :=
  (ModuleCat.epi_iff_surjective _).1
    (epi_of_isColimit_cofork (P.isColimitCokernelCoforkTwistedChainComplexX L k))

/-- A singular simplex of the ambient space of a pair comes from the subspace exactly when its
image lies in the subspace. -/
lemma mem_range_toSSet_map_app_iff_range_simplexMap_subset
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) :
    σ ∈ Set.range ((TopCat.toSSet.map P.map).app _) ↔
      Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map := by
  rw [P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff]
  -- `TopCat.simplexMap σ` is `P.fst.toSSetObjEquiv _ σ` precomposed with `ULift.down`.
  constructor <;> rintro h _ ⟨p, rfl⟩
  · exact h ⟨p.down, rfl⟩
  · exact h ⟨⟨p⟩, rfl⟩

/-- A singular simplex of `X` meets a set `A` exactly when its image does not lie in the subspace
of the pair `(X, X \ A)`. -/
lemma not_range_simplexMap_subset_range_ofSubset_compl_map_iff {X : TopCat.{v}} {A : Set X}
    {σ : (TopCat.toSSet.obj X) _⦋k⦌} :
    ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range (ofSubset Aᶜ).map ↔
      (Set.range (TopCat.simplexMap σ) ∩ A).Nonempty := by
  -- The range of the pair's map lives in `(ofSubset Aᶜ).fst`, which is only definitionally `X`.
  rw [show (Set.range (ofSubset Aᶜ).map : Set X) = Aᶜ from range_ofSubset_map,
    Set.subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- The summand of a simplex whose image lies in the subspace vanishes in relative twisted
chains. -/
lemma ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) (hσ : Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    LocalCoefficientSystem.ιTwistedChainComplex L k σ ≫ (P.twistedChainComplexπ L).f k = 0 := by
  obtain ⟨τ, rfl⟩ := (P.mem_range_toSSet_map_app_iff_range_simplexMap_subset σ).2 hσ
  exact P.ιTwistedChainComplex_twistedChainComplexπ_f L k τ

/-- The coefficient of a relative twisted chain on a singular simplex of the ambient space whose
image does not lie in the subspace: the coefficient on that simplex of any ambient twisted chain
representing it. -/
def twistedChainComplexCoeff (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    (P.twistedChainComplex L).X k ⟶ L.obj (LocalCoefficientSystem.initialVertex σ) :=
  (P.isColimitCokernelCoforkTwistedChainComplexX L k).desc
    (CokernelCofork.ofπ (LocalCoefficientSystem.twistedChainComplexCoeff L σ) (by
      refine LocalCoefficientSystem.twistedChainComplex_hom_ext _ fun τ ↦ ?_
      rw [LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexMap_f_assoc, comp_zero]
      exact LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexCoeff_of_ne L
        fun h ↦ hσ ((P.mem_range_toSSet_map_app_iff_range_simplexMap_subset σ).1 ⟨τ, h⟩)))

/-- The coefficient of the class of an ambient twisted chain is its coefficient. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_f_twistedChainComplexCoeff (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    (P.twistedChainComplexπ L).f k ≫ P.twistedChainComplexCoeff L σ hσ =
      LocalCoefficientSystem.twistedChainComplexCoeff L σ :=
  (P.isColimitCokernelCoforkTwistedChainComplexX L k).fac _ WalkingParallelPair.one

/-- The coefficient of the class of an ambient twisted chain is its coefficient. -/
@[simp]
lemma twistedChainComplexCoeff_twistedChainComplexπ_f_apply (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) (y : L.twistedChainComplex.X k) :
    (P.twistedChainComplexCoeff L σ hσ).hom (((P.twistedChainComplexπ L).f k).hom y) =
      (LocalCoefficientSystem.twistedChainComplexCoeff L σ).hom y :=
  congrArg (fun f ↦ f.hom y) (P.twistedChainComplexπ_f_twistedChainComplexCoeff L σ hσ)

/-- A relative twisted chain is determined by its coefficients on the simplices whose image does
not lie in the subspace. -/
lemma twistedChainComplex_ext_coeff {y y' : (P.twistedChainComplex L).X k}
    (h : ∀ σ hσ, (P.twistedChainComplexCoeff L σ hσ).hom y =
      (P.twistedChainComplexCoeff L σ hσ).hom y') : y = y' := by
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective L y
  obtain ⟨a', rfl⟩ := P.twistedChainComplexπ_f_surjective L y'
  rw [← sub_eq_zero, ← map_sub]
  have ha (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌)
      (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
      (LocalCoefficientSystem.twistedChainComplexCoeff L σ).hom (a - a') = 0 := by
    simpa [sub_eq_zero] using h σ hσ
  -- Expand `a - a'` along its finitely many nonzero coefficients.
  rw [← LocalCoefficientSystem.sum_ιTwistedChainComplex_twistedChainComplexCoeff L (a - a')
    (s := (LocalCoefficientSystem.finite_support_twistedChainComplexCoeff L
      (a - a')).toFinset) fun ρ hρ ↦ by simpa using hρ, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hσ : Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map
  · rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      P.ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset L σ hσ, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  · rw [ha σ hσ, map_zero, map_zero]

end Coeff

section Coefficients

variable {L K J : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- A morphism of local coefficient systems induces a map of relative twisted chain complexes. -/
def twistedChainComplexCoefficientMap (η : L ⟶ K) :
    P.twistedChainComplex L ⟶ P.twistedChainComplex K :=
  P.twistedChainComplexDesc L
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap η ≫
      P.twistedChainComplexπ K)
    (by rw [LocalCoefficientSystem.twistedChainComplexMap_naturality_assoc,
      P.twistedChainComplexMap_comp_twistedChainComplexπ, comp_zero])

/-- The relative coefficient map commutes with the quotient maps from ambient twisted chains. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_twistedChainComplexCoefficientMap (η : L ⟶ K) :
    P.twistedChainComplexπ L ≫ P.twistedChainComplexCoefficientMap η =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap η ≫
        P.twistedChainComplexπ K :=
  P.twistedChainComplexπ_comp_twistedChainComplexDesc _ _ _

/-- The quotient maps on twisted chains commute with the coefficient map in each degree. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f (η : L ⟶ K) (n : ℕ) :
    (P.twistedChainComplexπ L).f n ≫ (P.twistedChainComplexCoefficientMap η).f n =
      (LocalCoefficientSystem.twistedChainComplexCoefficientMap η).f n ≫
        (P.twistedChainComplexπ K).f n :=
  HomologicalComplex.congr_hom (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap η) n

/-- A morphism of local coefficient systems acts on the relative coefficient at a simplex `σ`
meeting the complement of the subspace through its component at the initial vertex of `σ`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexCoefficientMap_f_comp_twistedChainComplexCoeff (η : L ⟶ K) {k : ℕ}
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map) :
    (P.twistedChainComplexCoefficientMap η).f k ≫ P.twistedChainComplexCoeff K σ hσ =
      P.twistedChainComplexCoeff L σ hσ ≫ η.app (LocalCoefficientSystem.initialVertex σ) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective L y
  have hπ := congrArg (fun g ↦ (g.f k).hom a)
    (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap η)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hπ ⊢
  simp [hπ]

@[simp]
lemma twistedChainComplexCoeff_twistedChainComplexCoefficientMap_f_apply (η : L ⟶ K) {k : ℕ}
    (σ : (TopCat.toSSet.obj P.fst) _⦋k⦌) (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range P.map)
    (y : (P.twistedChainComplex L).X k) :
    (P.twistedChainComplexCoeff K σ hσ).hom (((P.twistedChainComplexCoefficientMap η).f k).hom y) =
      (η.app (LocalCoefficientSystem.initialVertex σ)).hom
        ((P.twistedChainComplexCoeff L σ hσ).hom y) :=
  congrArg (·.hom y) (P.twistedChainComplexCoefficientMap_f_comp_twistedChainComplexCoeff η σ hσ)

/-- The identity of a coefficient system induces the identity on relative twisted chains. -/
@[simp]
lemma twistedChainComplexCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    P.twistedChainComplexCoefficientMap (𝟙 L) = 𝟙 (P.twistedChainComplex L) := by
  apply (cancel_epi (P.twistedChainComplexπ L)).1
  simp

/-- Relative twisted chain maps respect composition of coefficient morphisms. -/
@[simp, reassoc]
lemma twistedChainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    P.twistedChainComplexCoefficientMap (η ≫ θ) =
      P.twistedChainComplexCoefficientMap η ≫ P.twistedChainComplexCoefficientMap θ := by
  apply (cancel_epi (P.twistedChainComplexπ L)).1
  simp

/-- An isomorphism of coefficient systems induces an isomorphism of relative twisted chain
complexes. -/
def twistedChainComplexCoefficientIso (e : L ≅ K) :
    P.twistedChainComplex L ≅ P.twistedChainComplex K where
  hom := P.twistedChainComplexCoefficientMap e.hom
  inv := P.twistedChainComplexCoefficientMap e.inv
  hom_inv_id := by rw [← twistedChainComplexCoefficientMap_comp, e.hom_inv_id]; simp
  inv_hom_id := by rw [← twistedChainComplexCoefficientMap_comp, e.inv_hom_id]; simp

@[simp]
lemma twistedChainComplexCoefficientIso_hom (e : L ≅ K) :
    (P.twistedChainComplexCoefficientIso e).hom =
      P.twistedChainComplexCoefficientMap e.hom :=
  (rfl)

@[simp]
lemma twistedChainComplexCoefficientIso_inv (e : L ≅ K) :
    (P.twistedChainComplexCoefficientIso e).inv =
      P.twistedChainComplexCoefficientMap e.inv :=
  (rfl)

end Coefficients

/-- The twisted chain sequence of a topological pair: the twisted chains of the subspace, of the
ambient space, and of the pair. -/
abbrev twistedChainComplexShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (P.twistedChainComplexMap_comp_twistedChainComplexπ L)

/-- A coefficient morphism gives a morphism of the short exact twisted chain sequences of a
pair. -/
def twistedChainComplexShortComplexCoefficientMap
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    P.twistedChainComplexShortComplex L ⟶ P.twistedChainComplexShortComplex K :=
  ShortComplex.homMk
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback P.map.hom).map f))
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap f)
    (P.twistedChainComplexCoefficientMap f)
    (LocalCoefficientSystem.twistedChainComplexMap_naturality P.map f).symm
    (P.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap f).symm

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₁
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₁ =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback P.map.hom).map f) :=
  (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₂
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₂ =
      LocalCoefficientSystem.twistedChainComplexCoefficientMap f :=
  (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₃
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) :
    (P.twistedChainComplexShortComplexCoefficientMap f).τ₃ =
      P.twistedChainComplexCoefficientMap f :=
  (rfl)

/-- The twisted chain sequence of a topological pair is short exact. -/
lemma shortExact_twistedChainComplexShortComplex :
    (P.twistedChainComplexShortComplex L).ShortExact where
  exact :=
    ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkTwistedChainComplex L)

section Homology

/-- The relative singular homology of a topological pair in degree `k`, with coefficients in a
local coefficient system on the ambient space. -/
abbrev twistedHomology (k : ℕ) : ModuleCat.{max v w} R := (P.twistedChainComplex L).homology k

/-- The map from the twisted homology of the ambient space of a pair to the relative twisted
homology of the pair. -/
abbrev twistedHomologyπ (k : ℕ) : L.twistedHomology k ⟶ P.twistedHomology L k :=
  HomologicalComplex.homologyMap (P.twistedChainComplexπ L) k

/-- A morphism of local coefficient systems induces a map on relative twisted homology. -/
abbrev twistedHomologyCoefficientMap
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) (k : ℕ) :
    P.twistedHomology L k ⟶ P.twistedHomology K k :=
  HomologicalComplex.homologyMap (P.twistedChainComplexCoefficientMap f) k

/-- Relative coefficient maps commute with the quotient maps from ambient to relative twisted
homology. -/
@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_twistedHomologyCoefficientMap
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) (k : ℕ) :
    P.twistedHomologyπ L k ≫ P.twistedHomologyCoefficientMap f k =
      LocalCoefficientSystem.twistedHomologyCoefficientMap f k ≫ P.twistedHomologyπ K k := by
  simp [← HomologicalComplex.homologyMap_comp]

/-- The identity coefficient morphism induces the identity on relative twisted homology. -/
@[simp]
lemma twistedHomologyCoefficientMap_id (k : ℕ) :
    P.twistedHomologyCoefficientMap (𝟙 L) k = 𝟙 (P.twistedHomology L k) := by
  rw [← HomologicalComplex.homologyMap_id]
  exact congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
    (P.twistedChainComplexCoefficientMap_id L)

/-- Relative twisted homology maps respect composition of coefficient morphisms. -/
@[simp, reassoc]
lemma twistedHomologyCoefficientMap_comp
    {K J : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K) (g : K ⟶ J)
    (k : ℕ) :
    P.twistedHomologyCoefficientMap (f ≫ g) k =
      P.twistedHomologyCoefficientMap f k ≫ P.twistedHomologyCoefficientMap g k :=
  (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
      (P.twistedChainComplexCoefficientMap_comp f g)).trans
    (HomologicalComplex.homologyMap_comp _ _ _)

variable {L} in
/-- Relative twisted homology maps send a commuting square of coefficient morphisms to a
commuting square. -/
@[reassoc]
lemma twistedHomologyCoefficientMap_comp_eq_of_comp_eq
    {K K' J : LocalCoefficientSystem.{u, v, max v w} R P.fst} {f : L ⟶ K} {g : K ⟶ J}
    {f' : L ⟶ K'} {g' : K' ⟶ J} (h : f ≫ g = f' ≫ g') (k : ℕ) :
    P.twistedHomologyCoefficientMap f k ≫ P.twistedHomologyCoefficientMap g k =
      P.twistedHomologyCoefficientMap f' k ≫ P.twistedHomologyCoefficientMap g' k := by
  rw [← twistedHomologyCoefficientMap_comp, h, twistedHomologyCoefficientMap_comp]

/-- An isomorphism of local coefficient systems induces isomorphisms on relative twisted
homology. -/
instance isIso_twistedHomologyCoefficientMap {K : LocalCoefficientSystem.{u, v, max v w} R P.fst}
    (f : L ⟶ K) [IsIso f] (k : ℕ) : IsIso (P.twistedHomologyCoefficientMap f k) :=
  ⟨P.twistedHomologyCoefficientMap (inv f) k, by
    rw [← twistedHomologyCoefficientMap_comp, IsIso.hom_inv_id, twistedHomologyCoefficientMap_id],
    by rw [← twistedHomologyCoefficientMap_comp, IsIso.inv_hom_id,
      twistedHomologyCoefficientMap_id]⟩

variable {L} in
/-- The relative twisted homology maps of an isomorphism of local coefficient systems and of its
inverse compose to the identity. -/
@[reassoc (attr := simp)]
lemma twistedHomologyCoefficientMap_hom_inv_id
    {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (e : L ≅ K) (k : ℕ) :
    P.twistedHomologyCoefficientMap e.hom k ≫ P.twistedHomologyCoefficientMap e.inv k = 𝟙 _ := by
  rw [← twistedHomologyCoefficientMap_comp, e.hom_inv_id, twistedHomologyCoefficientMap_id]

variable {L} in
/-- The relative twisted homology maps of the inverse of an isomorphism of local coefficient
systems and of the isomorphism compose to the identity. -/
@[reassoc (attr := simp)]
lemma twistedHomologyCoefficientMap_inv_hom_id
    {K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (e : L ≅ K) (k : ℕ) :
    P.twistedHomologyCoefficientMap e.inv k ≫ P.twistedHomologyCoefficientMap e.hom k = 𝟙 _ := by
  rw [← twistedHomologyCoefficientMap_comp, e.inv_hom_id, twistedHomologyCoefficientMap_id]

@[reassoc (attr := simp)]
lemma twistedHomologyMap_comp_twistedHomologyπ (k : ℕ) :
    LocalCoefficientSystem.twistedHomologyMap P.map L k ≫ P.twistedHomologyπ L k = 0 := by
  simp [← HomologicalComplex.homologyMap_comp]

/-- The map from ambient twisted homology to relative twisted homology is an epimorphism in
degree zero. -/
instance : Epi (P.twistedHomologyπ L 0) :=
  HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ _ (by simp)

/-- The connecting morphism from the relative twisted homology of a pair in degree `n` to the
twisted homology of its subspace in degree `m`, where `m + 1 = n`. -/
abbrev twistedHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    P.twistedHomology L n ⟶ (P.subspaceSystem L).twistedHomology m :=
  (P.shortExact_twistedChainComplexShortComplex L).δ n m (by simpa)

/-- The connecting morphism in relative twisted homology commutes with change of local
coefficients. -/
@[reassoc]
lemma twistedHomologyδ_naturality_coefficient
    {L K : LocalCoefficientSystem.{u, v, max v w} R P.fst} (f : L ⟶ K)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    P.twistedHomologyδ L n m h ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback P.map.hom).map f) m =
      P.twistedHomologyCoefficientMap f n ≫ P.twistedHomologyδ K n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (P.twistedChainComplexShortComplexCoefficientMap f)
    (P.shortExact_twistedChainComplexShortComplex L)
    (P.shortExact_twistedChainComplexShortComplex K) n m (by simpa)

@[reassoc (attr := simp)]
lemma twistedHomologyδ_comp (n m : ℕ) (h : m + 1 = n := by lia) :
    P.twistedHomologyδ L n m h ≫ LocalCoefficientSystem.twistedHomologyMap P.map L m = 0 :=
  (P.shortExact_twistedChainComplexShortComplex L).δ_comp n m (by simpa)

@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_twistedHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    P.twistedHomologyπ L n ≫ P.twistedHomologyδ L n m h = 0 :=
  (P.shortExact_twistedChainComplexShortComplex L).comp_δ n m (by simpa)

/-- Exactness at the twisted homology of the subspace in the long exact sequence of a pair. -/
lemma twistedHomology_exact_subspace (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (P.twistedHomologyδ_comp L n m h)).Exact :=
  (P.shortExact_twistedChainComplexShortComplex L).homology_exact₁ n m (by simpa)

/-- Exactness at the twisted homology of the ambient space in the long exact sequence of a
pair. -/
lemma twistedHomology_exact_space (k : ℕ) :
    (ShortComplex.mk _ _ (P.twistedHomologyMap_comp_twistedHomologyπ L k)).Exact :=
  (P.shortExact_twistedChainComplexShortComplex L).homology_exact₂ k

/-- Exactness at the relative twisted homology in the long exact sequence of a pair. -/
lemma twistedHomology_exact_relative (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (P.twistedHomologyπ_comp_twistedHomologyδ L n m h)).Exact :=
  (P.shortExact_twistedChainComplexShortComplex L).homology_exact₃ n m (by simpa)

/-- For a pair with empty subspace, relative twisted homology is the twisted homology of the
ambient space. -/
instance isIso_twistedHomologyπ_of_isEmpty [IsEmpty P.snd] (k : ℕ) :
    IsIso (P.twistedHomologyπ L k) := by
  have hA (j : ℕ) :=
    LocalCoefficientSystem.isZero_twistedHomology_of_isEmpty (P.subspaceSystem L) j
  have : Mono (P.twistedHomologyπ L k) :=
    (P.twistedHomology_exact_space L k).mono_g ((hA k).eq_of_src _ _)
  cases k with
  | zero => exact isIso_of_mono_of_epi _
  | succ j =>
    have : Epi (P.twistedHomologyπ L (j + 1)) :=
      (P.twistedHomology_exact_relative L (j + 1) j).epi_f ((hA j).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

/-- If the inclusion of the subspace induces isomorphisms on twisted homology in every degree, the
relative twisted homology of the pair vanishes. -/
theorem isZero_twistedHomology_of_isIso
    (h : ∀ k, IsIso (LocalCoefficientSystem.twistedHomologyMap P.map L k)) (n : ℕ) :
    IsZero (P.twistedHomology L n) := by
  -- The map `Hₖ(A) ⟶ Hₖ(X)` is onto, so the quotient map `Hₖ(X) ⟶ Hₖ(X, A)` vanishes.
  have hπ (k : ℕ) : P.twistedHomologyπ L k = 0 :=
    (P.twistedHomology_exact_space L k).epi_f_iff.1 (by dsimp; infer_instance)
  cases n with
  | zero => exact IsZero.of_epi_eq_zero _ (hπ 0)
  | succ m =>
    -- The connecting map out of `Hₘ₊₁(X, A)` is then injective, and it vanishes since
    -- `Hₘ(A) ⟶ Hₘ(X)` is injective.
    have : Mono (P.twistedHomologyδ L (m + 1) m) :=
      (P.twistedHomology_exact_relative L (m + 1) m).mono_g (hπ (m + 1))
    exact IsZero.of_mono_eq_zero _
      ((P.twistedHomology_exact_subspace L (m + 1) m).mono_g_iff.1 (by dsimp; infer_instance))

end Homology

section Constant

variable (M : ModuleCat.{max v w} R)

/-- For a constant local coefficient system, the relative twisted chain complex of a pair is the
ordinary relative singular chain complex with the same coefficient module: both are the cokernel
of the same inclusion of subspace chains, once the restriction of a constant system is identified
with the constant system. -/
def twistedChainComplexConstantIso :
    P.twistedChainComplex ((LocalCoefficientSystem.constantFunctor P.fst).obj M) ≅
      P.singularChainComplex M :=
  IsColimit.coconePointsIsoOfNatIso
    (P.isColimitCokernelCoforkTwistedChainComplex _)
    (P.isColimitCokernelCoforkSingularChainComplex M)
    (parallelPair.ext
      (LocalCoefficientSystem.twistedChainComplexCoefficientIso
          (LocalCoefficientSystem.pullbackConstantIso P.map.hom M) ≪≫
        LocalCoefficientSystem.twistedChainComplexConstantIso P.snd M)
      (LocalCoefficientSystem.twistedChainComplexConstantIso P.fst M)
      -- The commutation condition for `left` is stated through `(parallelPair _ _).map`, whose
      -- reduction to the map itself is definitional but is not visible to `rw`.  It is therefore
      -- proved below in its reduced form, which leaves exactly two definitional identifications
      -- for the final `exact`s: the `parallelPair` reduction itself, and the identification of
      -- `((AlgebraicTopology.singularChainComplexFunctor _).obj M).map P.map` with
      -- `SSet.chainComplexMap (toSSetPair.obj P).hom M`, the singular chain complex functor being
      -- the simplicial one precomposed with `TopCat.toSSet`.
      (by
        have h : LocalCoefficientSystem.twistedChainComplexMap P.map
                ((LocalCoefficientSystem.constantFunctor P.fst).obj M) ≫
              (LocalCoefficientSystem.twistedChainComplexConstantIso P.fst M).hom =
            (LocalCoefficientSystem.twistedChainComplexCoefficientIso
                  (LocalCoefficientSystem.pullbackConstantIso P.map.hom M) ≪≫
                LocalCoefficientSystem.twistedChainComplexConstantIso P.snd M).hom ≫
              SSet.chainComplexMap (toSSetPair.obj P).hom M := by
          rw [Iso.trans_hom, LocalCoefficientSystem.twistedChainComplexCoefficientIso_hom]
          exact (LocalCoefficientSystem.twistedChainComplexConstantIso_hom_space_naturality
            P.map M).trans (Category.assoc _ _ _).symm
        exact h)
      -- Both composites are with the zero map of the `parallelPair`, hence zero.
      (zero_comp.trans comp_zero.symm))

/-- The comparison of relative twisted chains with ordinary relative singular chains is
compatible with the quotient maps from the chains of the ambient space. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom :
    P.twistedChainComplexπ ((LocalCoefficientSystem.constantFunctor P.fst).obj M) ≫
        (P.twistedChainComplexConstantIso M).hom =
      (LocalCoefficientSystem.twistedChainComplexConstantIso P.fst M).hom ≫
        P.singularChainComplexπ M :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (P.isColimitCokernelCoforkTwistedChainComplex _)
    (P.isColimitCokernelCoforkSingularChainComplex M) _ WalkingParallelPair.one

/-- The inverse of the comparison of relative twisted chains with ordinary relative singular chains
sends the class of the summand of a simplex `σ` of the ambient space to the class of the twisted
summand of `σ`. -/
-- No `reassoc`: the domain of `singularChainComplexπ` is the ambient chain complex only up to
-- unfolding `toSSetPair`, so the reassociated lemma would come out unassociated.
lemma ιChainComplex_singularChainComplexπ_f_twistedChainComplexConstantIso_inv_f (n : ℕ)
    (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌) :
    (toSSetPair.obj P).right.ιChainComplex σ ≫ (P.singularChainComplexπ M).f n ≫
        (P.twistedChainComplexConstantIso M).inv.f n =
      LocalCoefficientSystem.ιTwistedChainComplex
          ((LocalCoefficientSystem.constantFunctor P.fst).obj M) n σ ≫
        (P.twistedChainComplexπ _).f n := by
  have h := LocalCoefficientSystem.ιTwistedChainComplex
      ((LocalCoefficientSystem.constantFunctor P.fst).obj M) n σ ≫=
    congrArg (·.f n) (P.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom_assoc M
      (P.twistedChainComplexConstantIso M).inv)
  simp only [HomologicalComplex.comp_f, Iso.hom_inv_id, Category.comp_id] at h
  -- `erw`: the absolute comparison lands in the singular chains of `P.fst`, which are the source
  -- of the quotient map only up to unfolding the singular chain complex functor
  erw [HomologicalComplex.comp_f, Category.assoc,
    LocalCoefficientSystem.ιTwistedChainComplex_twistedChainComplexConstantIso_hom_f_assoc] at h
  exact h.symm

/-- For a constant local coefficient system, relative twisted homology is ordinary relative
singular homology. -/
def twistedHomologyConstantIso (k : ℕ) :
    P.twistedHomology ((LocalCoefficientSystem.constantFunctor P.fst).obj M) k ≅
      P.singularHomology M k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (P.twistedChainComplexConstantIso M)

-- Not `simp` lemmas, as for the absolute comparison in
-- `TauCeti.AlgebraicTopology.Singular.Twisted.Basic`: the comparison isomorphism is the simp
-- normal form, so that `twistedHomologyπ_comp_twistedHomologyConstantIso_hom` below can be `simp`.
/-- The comparison of relative twisted homology with ordinary relative singular homology is the
map induced on homology by the comparison of the relative chain complexes. -/
lemma twistedHomologyConstantIso_hom (k : ℕ) :
    (P.twistedHomologyConstantIso M k).hom =
      HomologicalComplex.homologyMap (P.twistedChainComplexConstantIso M).hom k :=
  (rfl)

/-- The inverse of the comparison of relative twisted homology with ordinary relative singular
homology is the map induced on homology by the inverse comparison of the relative chain
complexes. -/
lemma twistedHomologyConstantIso_inv (k : ℕ) :
    (P.twistedHomologyConstantIso M k).inv =
      HomologicalComplex.homologyMap (P.twistedChainComplexConstantIso M).inv k :=
  (rfl)

/-- The comparison of relative twisted homology with ordinary relative singular homology is
compatible with the maps from the homology of the ambient space. -/
@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_twistedHomologyConstantIso_hom (k : ℕ) :
    P.twistedHomologyπ ((LocalCoefficientSystem.constantFunctor P.fst).obj M) k ≫
        (P.twistedHomologyConstantIso M k).hom =
      (LocalCoefficientSystem.twistedHomologyConstantIso P.fst M k).hom ≫
        P.singularHomologyπ M k := by
  rw [twistedHomologyConstantIso_hom, LocalCoefficientSystem.twistedHomologyConstantIso_hom,
    ← HomologicalComplex.homologyMap_comp,
    P.twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom M]
  -- `P.singularHomologyπ M k` is `HomologicalComplex.homologyMap (P.singularChainComplexπ M) k`,
  -- but only after unfolding the relative singular homology abbreviations, so the last step is
  -- an `exact` rather than a further rewrite.
  exact HomologicalComplex.homologyMap_comp _ _ k

end Constant

end TopPair
