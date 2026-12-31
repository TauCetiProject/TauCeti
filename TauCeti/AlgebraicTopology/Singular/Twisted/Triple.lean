/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.CategoryTheory.Abelian.DiagramLemmas.CokernelComp
public import TauCeti.Topology.Category.TopTriple
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The triple sequence with local coefficients

For a triple `B ⊆ A ⊆ X` and a module-valued local system `L` on `X`, the native
relative twisted chain complexes form a short exact sequence
`0 ⟶ C(A,B;L|A) ⟶ C(X,B;L) ⟶ C(X,A;L) ⟶ 0`.
Its homology sequence is the long exact sequence of the triple, natural under
morphisms of the coefficient system. The connecting map factors through the connecting
map of `(X,A)` and the map `Hₘ(A;L|A) ⟶ Hₘ(A,B;L|A)`, as needed
for successive connecting maps in a filtered space. When `(X,A)` has vanishing twisted
homology in two adjacent degrees, the inclusion `(A,B) ⟶ (X,B)` is an isomorphism in the
lower one (`TauCeti.TopTriple.isIso_twistedHomologyMap_innerToTotal_of_isZero`).

The construction follows `TauCeti.TopTriple.shortExact_singularChainComplexShortComplex`
and the cokernel presentations in `TopPair.twistedChainComplex`. Pullback along a
composite inclusion is compared explicitly with iterated pullback; no triviality
or freeness of the coefficient system is required.

## References

* A. Hatcher, *Algebraic Topology*, Sections 2.1 and 3.H.
* A. Dold, *Lectures on Algebraic Topology*, Chapters VII–VIII.
-/

public section

noncomputable section

open CategoryTheory Limits
open TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w

namespace TauCeti.TopTriple

variable {R : Type u} [Ring R] (T : TopTriple.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R T.fst)

-- The pair API uses pair projections and restricted systems; `erw` unfolds those wrappers
-- when matching them with the triple's maps and iterated restrictions.
private lemma composite_comp_twistedChainComplexπ :
    (twistedChainComplexMap T.innerMap ((outerPair.obj T).subspaceSystem L) ≫
        twistedChainComplexMap T.outerMap L) ≫
      (totalPair.obj T).twistedChainComplexπ L = 0 := by
  erw [TopPair.twistedChainComplexMap_naturality_pair (innerToTotal.app T) L,
    Category.assoc, TopPair.twistedChainComplexMap_comp_twistedChainComplexπ, comp_zero]

private def isColimitCompositeCokernel :
    IsColimit (CokernelCofork.ofπ ((totalPair.obj T).twistedChainComplexπ L)
      (T.composite_comp_twistedChainComplexπ L)) := by
  have ht := (totalPair.obj T).isColimitCokernelCoforkTwistedChainComplexπ L
  have : IsIso (TopPair.twistedSubspaceChainComplexMap (innerToTotal.app T) L) := by
    rw [TopPair.twistedSubspaceChainComplexMap_def]
    have hid : IsIso (twistedChainComplexMap (𝟙 T.thd)
        ((totalPair.obj T).subspaceSystem L)) := by
      rw [twistedChainComplexMap_id]
      infer_instance
    exact IsIso.comp_isIso'
      (inferInstanceAs (IsIso (twistedChainComplexCoefficientMap
        (TopPair.subspaceSystemPullbackIso (innerToTotal.app T) L).hom))) hid
  exact isCokernelOfComp
    (inv (TopPair.twistedSubspaceChainComplexMap (innerToTotal.app T) L))
    (twistedChainComplexMap T.totalMap L) ht
    (T.composite_comp_twistedChainComplexπ L) (by
      -- By `innerToTotal_app_fst`, `erw` reduces the ambient pair component to
      -- `T.outerMap` inside the pullback types, and the source pair map to `T.innerMap`.
      erw [TopPair.twistedChainComplexMap_naturality_pair (innerToTotal.app T) L,
        IsIso.inv_hom_id_assoc])

/-- The quotient map `C(X,B;L) ⟶ C(X,A;L)` induced by the identity on ambient chains. -/
def twistedChainComplexTotalToOuter :
    (totalPair.obj T).twistedChainComplex L ⟶ (outerPair.obj T).twistedChainComplex L :=
  (totalPair.obj T).twistedChainComplexCoefficientMap ((pullbackIdIso T.fst).inv.app L) ≫
    TopPair.twistedChainComplexMap (totalToOuter.app T) L

/-- The quotient from `(X,B)` to `(X,A)` is induced by the identity of `C(X;L)`. -/
@[reassoc (attr := simp)]
lemma twistedChainComplexπ_comp_totalToOuter :
    dsimp% ((totalPair.obj T).twistedChainComplexπ L ≫ T.twistedChainComplexTotalToOuter L =
      (outerPair.obj T).twistedChainComplexπ L) := by
  dsimp only [twistedChainComplexTotalToOuter]
  -- By `totalToOuter_app_fst`, `erw` reduces the ambient pair component to the
  -- identity on `T.fst` inside the dependent coefficient pullback.
  erw [TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexMap]
  erw [twistedChainComplexMap_id, ← twistedChainComplexCoefficientMap_comp_assoc]
  simp only [Iso.inv_hom_id_app, Functor.id_obj,
    LocalCoefficientSystem.twistedChainComplexCoefficientMap_id,
    Category.id_comp]

/-- On a simplex whose image does not lie in `A`, the quotient from `(X,B)` to `(X,A)` preserves
the coefficient. -/
@[simp]
lemma twistedChainComplexCoeff_twistedChainComplexTotalToOuter_f_apply {k : ℕ}
    (σ : (TopCat.toSSet.obj T.fst) _⦋k⦌)
    (hσ : ¬Set.range (TopCat.simplexMap σ) ⊆ Set.range T.outerMap)
    (y : ((totalPair.obj T).twistedChainComplex L).X k) :
    ((outerPair.obj T).twistedChainComplexCoeff L σ hσ).hom
        (((T.twistedChainComplexTotalToOuter L).f k).hom y) =
      ((totalPair.obj T).twistedChainComplexCoeff L σ
        fun h ↦ hσ (h.trans T.range_totalMap_subset_range_outerMap)).hom y := by
  obtain ⟨a, rfl⟩ := (totalPair.obj T).twistedChainComplexπ_f_surjective L y
  have h := congrArg (fun g ↦ (g.f k).hom a) (T.twistedChainComplexπ_comp_totalToOuter L)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply,
    TopPair.twistedChainComplexCoeff_twistedChainComplexπ_f_apply]

@[reassoc (attr := simp)]
lemma twistedChainComplexMap_innerToTotal_comp_totalToOuter :
    TopPair.twistedChainComplexMap (innerToTotal.app T) L ≫
      T.twistedChainComplexTotalToOuter L = 0 := by
  apply (cancel_epi ((innerPair.obj T).twistedChainComplexπ
    ((outerPair.obj T).subspaceSystem L))).1
  -- By `innerToTotal_app_fst`, `erw` identifies the pair map's coefficient pullback
  -- with restriction along `T.outerMap` in the quotient's source.
  erw [← Category.assoc, TopPair.twistedChainComplexπ_comp_twistedChainComplexMap, Category.assoc,
    T.twistedChainComplexπ_comp_totalToOuter L, comp_zero]
  exact (outerPair.obj T).twistedChainComplexMap_comp_twistedChainComplexπ L

/-- The relative twisted chain sequence of a triple. -/
abbrev twistedChainComplexShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (T.twistedChainComplexMap_innerToTotal_comp_totalToOuter L)

/-- The relative twisted chain sequence of a triple is short exact. -/
lemma shortExact_twistedChainComplexShortComplex :
    (T.twistedChainComplexShortComplex L).ShortExact := by
  exact shortExact_of_isColimit_cokernelCofork rfl
    (by
      have : Mono T.outerMap := (TopCat.mono_iff_injective _).2 T.isEmbedding_outerMap.injective
      infer_instance)
    ((innerPair.obj T).isColimitCokernelCoforkTwistedChainComplexπ
      ((outerPair.obj T).subspaceSystem L))
    (T.isColimitCompositeCokernel L)
    ((outerPair.obj T).isColimitCokernelCoforkTwistedChainComplexπ L)
    (TopPair.twistedChainComplexπ_comp_twistedChainComplexMap (innerToTotal.app T) L)
    (T.twistedChainComplexπ_comp_totalToOuter L)

section Coefficients

variable {L} {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K)

/-- The quotient between relative twisted chains commutes with coefficient morphisms. -/
@[reassoc]
lemma twistedChainComplexTotalToOuter_naturality :
    T.twistedChainComplexTotalToOuter L ≫ (outerPair.obj T).twistedChainComplexCoefficientMap η =
      (totalPair.obj T).twistedChainComplexCoefficientMap η ≫
        T.twistedChainComplexTotalToOuter K := by
  dsimp only [twistedChainComplexTotalToOuter]
  -- By `totalToOuter_app_fst`, `erw` identifies the pair naturality equation's
  -- coefficient pullback with the identity used by `pullbackIdIso`.
  erw [Category.assoc, TopPair.twistedChainComplexMap_naturality,
    ← TopPair.twistedChainComplexCoefficientMap_comp_assoc,
    ← TopPair.twistedChainComplexCoefficientMap_comp_assoc]
  congr 1
  exact congrArg (fun φ ↦ (totalPair.obj T).twistedChainComplexCoefficientMap φ)
    ((pullbackIdIso T.fst).inv.naturality η).symm

/-- A coefficient morphism induces a morphism of the short exact triple sequences. -/
def twistedChainComplexShortComplexCoefficientMap :
    T.twistedChainComplexShortComplex L ⟶ T.twistedChainComplexShortComplex K :=
  ShortComplex.homMk
    ((innerPair.obj T).twistedChainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback T.outerMap.hom).map η))
    ((totalPair.obj T).twistedChainComplexCoefficientMap η)
    ((outerPair.obj T).twistedChainComplexCoefficientMap η)
    (TopPair.twistedChainComplexMap_naturality (innerToTotal.app T) L η).symm
    (T.twistedChainComplexTotalToOuter_naturality η).symm

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₁ :
    (T.twistedChainComplexShortComplexCoefficientMap η).τ₁ =
      (innerPair.obj T).twistedChainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback T.outerMap.hom).map η) := (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₂ :
    (T.twistedChainComplexShortComplexCoefficientMap η).τ₂ =
      (totalPair.obj T).twistedChainComplexCoefficientMap η := (rfl)

@[simp]
lemma twistedChainComplexShortComplexCoefficientMap_τ₃ :
    (T.twistedChainComplexShortComplexCoefficientMap η).τ₃ =
      (outerPair.obj T).twistedChainComplexCoefficientMap η := (rfl)

end Coefficients

instance : Epi (T.twistedChainComplexTotalToOuter L) :=
  (T.shortExact_twistedChainComplexShortComplex L).epi_g

/-- The map `Hₖ(X,B;L) ⟶ Hₖ(X,A;L)` induced by the quotient map of chain complexes
`C(X,B;L) ⟶ C(X,A;L)`. It need not be an epimorphism for `k > 0`. -/
abbrev twistedHomologyTotalToOuter (k : ℕ) :=
  HomologicalComplex.homologyMap (T.twistedChainComplexTotalToOuter L) k

/-- The map `Hₖ(X,B;L) ⟶ Hₖ(X,A;L)` commutes with the maps from the twisted homology of `X` to the
two relative groups. -/
@[reassoc (attr := simp)]
lemma twistedHomologyπ_comp_totalToOuter (k : ℕ) :
    dsimp% ((totalPair.obj T).twistedHomologyπ L k ≫ T.twistedHomologyTotalToOuter L k =
      (outerPair.obj T).twistedHomologyπ L k) :=
  (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    (congrArg (HomologicalComplex.homologyMap · k) (T.twistedChainComplexπ_comp_totalToOuter L))

/-- The map `Hₖ(X,B;L) ⟶ Hₖ(X,A;L)` of relative twisted homology commutes with change of
coefficients.
For the inner inclusion, use `TopPair.twistedHomologyMap_naturality`. -/
@[reassoc]
lemma twistedHomologyTotalToOuter_naturality_coefficient
    {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K) (k : ℕ) :
    T.twistedHomologyTotalToOuter L k ≫
        (outerPair.obj T).twistedHomologyCoefficientMap η k =
      (totalPair.obj T).twistedHomologyCoefficientMap η k ≫
        T.twistedHomologyTotalToOuter K k :=
  ((HomologicalComplex.homologyMap_comp _ _ _).symm).trans
    ((congrArg (fun φ ↦ HomologicalComplex.homologyMap φ k)
      (T.twistedChainComplexTotalToOuter_naturality η)).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The quotient `C(X,B;L) ⟶ C(X,A;L)` commutes with maps of the total and outer pairs
with the same ambient component and compatible coefficient morphisms. -/
@[reassoc]
lemma twistedChainComplexTotalToOuter_naturality_of_fst_eq {T' : TopTriple.{v}}
    {S : LocalCoefficientSystem.{u, v, max v w} R T'.fst}
    (g : outerPair.obj T ⟶ outerPair.obj T') (g' : totalPair.obj T ⟶ totalPair.obj T')
    (hg : TopPair.Hom.fst g' = TopPair.Hom.fst g)
    (a : L ⟶ (LocalCoefficientSystem.pullback (TopPair.Hom.fst g).hom).obj S)
    (a' : L ⟶ (LocalCoefficientSystem.pullback (TopPair.Hom.fst g').hom).obj S)
    (ha : a' ≫ eqToHom (congrArg (fun t : T.fst ⟶ T'.fst ↦
      (LocalCoefficientSystem.pullback t.hom).obj S) hg) = a) :
    T.twistedChainComplexTotalToOuter L ≫ (outerPair.obj T).twistedChainComplexCoefficientMap a ≫
        TopPair.twistedChainComplexMap g S =
      (totalPair.obj T).twistedChainComplexCoefficientMap a' ≫
        TopPair.twistedChainComplexMap g' S ≫ T'.twistedChainComplexTotalToOuter S := by
  apply (cancel_epi ((totalPair.obj T).twistedChainComplexπ L)).1
  rw [twistedChainComplexπ_comp_totalToOuter_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexMap,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    TopPair.twistedChainComplexπ_comp_twistedChainComplexMap_assoc,
    twistedChainComplexπ_comp_totalToOuter, twistedChainComplexMap_congr _ S hg, ← ha,
    twistedChainComplexCoefficientMap_comp_assoc, eqToIso.hom, Category.assoc]

/-- The map `Hₖ(X,B;L) ⟶ Hₖ(X,A;L)` commutes with maps of the total and outer pairs
with the same ambient component and compatible coefficient morphisms. -/
@[reassoc]
lemma twistedHomologyTotalToOuter_naturality_of_fst_eq {T' : TopTriple.{v}}
    {S : LocalCoefficientSystem.{u, v, max v w} R T'.fst}
    (g : outerPair.obj T ⟶ outerPair.obj T') (g' : totalPair.obj T ⟶ totalPair.obj T')
    (hg : TopPair.Hom.fst g' = TopPair.Hom.fst g)
    (a : L ⟶ (LocalCoefficientSystem.pullback (TopPair.Hom.fst g).hom).obj S)
    (a' : L ⟶ (LocalCoefficientSystem.pullback (TopPair.Hom.fst g').hom).obj S)
    (ha : a' ≫ eqToHom (congrArg (fun t : T.fst ⟶ T'.fst ↦
      (LocalCoefficientSystem.pullback t.hom).obj S) hg) = a)
    (k : ℕ) :
    T.twistedHomologyTotalToOuter L k ≫ (outerPair.obj T).twistedHomologyCoefficientMap a k ≫
        TopPair.twistedHomologyMap g S k =
      (totalPair.obj T).twistedHomologyCoefficientMap a' k ≫
        TopPair.twistedHomologyMap g' S k ≫ T'.twistedHomologyTotalToOuter S k := by
  simp only [twistedHomologyTotalToOuter, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f ↦ HomologicalComplex.homologyMap f k)
    (T.twistedChainComplexTotalToOuter_naturality_of_fst_eq L g g' hg a a' ha)

/-- The triple sequence ends with a surjection on degree-zero relative homology. -/
instance epi_twistedHomologyTotalToOuter_zero : Epi (T.twistedHomologyTotalToOuter L 0) :=
  HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ _ (by simp)

/-- The connecting map `Hₙ(X,A;L) ⟶ Hₘ(A,B;L|A)` of the triple, for `m+1=n`. -/
def twistedHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (outerPair.obj T).twistedHomology L n ⟶
      (innerPair.obj T).twistedHomology ((outerPair.obj T).subspaceSystem L) m :=
  (T.shortExact_twistedChainComplexShortComplex L).δ n m (by simpa)

/-- The triple connecting map is the connecting map of its short exact chain sequence. -/
lemma twistedHomologyδ_def (n m : ℕ) (h : m + 1 = n := by lia) :
    T.twistedHomologyδ L n m h =
      (T.shortExact_twistedChainComplexShortComplex L).δ n m (by simpa) := (rfl)

@[reassoc (attr := simp)]
lemma twistedHomologyMap_innerToTotal_comp_totalToOuter (k : ℕ) :
    TopPair.twistedHomologyMap (innerToTotal.app T) L k ≫
      T.twistedHomologyTotalToOuter L k = 0 := by
  rw [← HomologicalComplex.homologyMap_comp,
    T.twistedChainComplexMap_innerToTotal_comp_totalToOuter L, HomologicalComplex.homologyMap_zero]

@[simp]
lemma twistedHomologyδ_comp (n m : ℕ) (h : m + 1 = n := by lia) :
    T.twistedHomologyδ L n m h ≫ TopPair.twistedHomologyMap (innerToTotal.app T) L m = 0 :=
  (T.shortExact_twistedChainComplexShortComplex L).δ_comp n m (by simpa)

-- The pair map's coefficient pullback needs semireducible unfolding, so `reassoc` does not
-- normalize this composite. State the right-associated form explicitly for `simp`.
@[simp]
lemma twistedHomologyδ_comp_assoc (n m : ℕ) (h : m + 1 = n)
    {M : ModuleCat.{max v w} R} (f : (totalPair.obj T).twistedHomology L m ⟶ M) :
    T.twistedHomologyδ L n m h ≫
      TopPair.twistedHomologyMap (innerToTotal.app T) L m ≫ f = 0 := by
  erw [← Category.assoc, T.twistedHomologyδ_comp L n m h, zero_comp]

@[reassoc (attr := simp)]
lemma comp_twistedHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    T.twistedHomologyTotalToOuter L n ≫ T.twistedHomologyδ L n m h = 0 :=
  (T.shortExact_twistedChainComplexShortComplex L).comp_δ n m (by simpa)

/-- Exactness at `Hₘ(A,B;L|A)` in the triple sequence. -/
lemma twistedHomology_exact_inner (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (T.twistedHomologyδ_comp L n m h)).Exact :=
  (T.shortExact_twistedChainComplexShortComplex L).homology_exact₁ n m (by simpa)

/-- Exactness at `Hₙ(X,B;L)` in the triple sequence. -/
lemma twistedHomology_exact_total (n : ℕ) :
    (ShortComplex.mk _ _ (T.twistedHomologyMap_innerToTotal_comp_totalToOuter L n)).Exact :=
  (T.shortExact_twistedChainComplexShortComplex L).homology_exact₂ n

/-- Exactness at `Hₙ(X,A;L)` in the triple sequence. -/
lemma twistedHomology_exact_outer (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (T.comp_twistedHomologyδ L n m h)).Exact :=
  (T.shortExact_twistedChainComplexShortComplex L).homology_exact₃ n m (by simpa)

/-- The morphism from the pair sequence to the triple sequence given by quotienting by `B`. -/
@[simps! τ₁ τ₂ τ₃]
private def outerPairToTwistedShortComplexMap :
    (outerPair.obj T).twistedChainComplexShortComplex L ⟶ T.twistedChainComplexShortComplex L :=
  ShortComplex.homMk
    ((innerPair.obj T).twistedChainComplexπ ((outerPair.obj T).subspaceSystem L))
    ((totalPair.obj T).twistedChainComplexπ L) (𝟙 _)
    (TopPair.twistedChainComplexπ_comp_twistedChainComplexMap (innerToTotal.app T) L)
    (by simpa only [Category.comp_id] using T.twistedChainComplexπ_comp_totalToOuter L)

/-- The triple boundary is the connecting map of the pair `(X,A)` followed by the map
`Hₘ(A;L|A) ⟶ Hₘ(A,B;L|A)`. -/
@[reassoc]
lemma twistedHomologyδ_eq_comp_twistedHomologyπ (n m : ℕ) (h : m + 1 = n := by lia) :
    T.twistedHomologyδ L n m h =
      (outerPair.obj T).twistedHomologyδ L n m h ≫
        (innerPair.obj T).twistedHomologyπ ((outerPair.obj T).subspaceSystem L) m := by
  have key := HomologicalComplex.HomologySequence.δ_naturality
    (T.outerPairToTwistedShortComplexMap L)
    ((outerPair.obj T).shortExact_twistedChainComplexShortComplex L)
    (T.shortExact_twistedChainComplexShortComplex L) n m (by simpa)
  simp only [outerPairToTwistedShortComplexMap_τ₁, outerPairToTwistedShortComplexMap_τ₃,
    HomologicalComplex.homologyMap_id, Category.id_comp] at key
  exact key.symm

/-- The triple connecting map is natural under morphisms of local coefficient systems. -/
@[reassoc]
lemma twistedHomologyδ_naturality_coefficient
    {K : LocalCoefficientSystem.{u, v, max v w} R T.fst} (η : L ⟶ K)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    T.twistedHomologyδ L n m h ≫
        (innerPair.obj T).twistedHomologyCoefficientMap
          ((LocalCoefficientSystem.pullback T.outerMap.hom).map η) m =
      (outerPair.obj T).twistedHomologyCoefficientMap η n ≫ T.twistedHomologyδ K n m h := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (T.twistedChainComplexShortComplexCoefficientMap η)
    (T.shortExact_twistedChainComplexShortComplex L)
    (T.shortExact_twistedChainComplexShortComplex K) n m (by simpa)

/-- The triple boundary is an isomorphism when the two adjacent total relative groups vanish. -/
theorem isIso_twistedHomologyδ_of_isZero (n m : ℕ)
    (hn : IsZero ((totalPair.obj T).twistedHomology L n))
    (hm : IsZero ((totalPair.obj T).twistedHomology L m)) (h : m + 1 = n := by lia) :
    IsIso (T.twistedHomologyδ L n m h) :=
  (T.shortExact_twistedChainComplexShortComplex L).isIso_δ n m (by simpa) hn hm

/-- The inclusion `(A,B) ⟶ (X,B)` is an isomorphism in degree `n` when the outer pair `(X,A)` has
vanishing twisted homology in degrees `n` and `n + 1`. -/
theorem isIso_twistedHomologyMap_innerToTotal_of_isZero (n : ℕ)
    (hn : IsZero ((outerPair.obj T).twistedHomology L n))
    (hn₁ : IsZero ((outerPair.obj T).twistedHomology L (n + 1))) :
    IsIso (TopPair.twistedHomologyMap (innerToTotal.app T) L n) := by
  -- The maps are named explicitly: unifying them with the exact sequences runs out of time.
  have : Mono (TopPair.twistedHomologyMap (P := innerPair.obj T) (Q := totalPair.obj T)
      (innerToTotal.app T) L n) :=
    (T.twistedHomology_exact_inner L (n + 1) n).mono_g (hn₁.eq_of_src _ _)
  have : Epi (TopPair.twistedHomologyMap (P := innerPair.obj T) (Q := totalPair.obj T)
      (innerToTotal.app T) L n) :=
    (T.twistedHomology_exact_total L n).epi_f (hn.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The map `Hₖ(X,B;L) ⟶ Hₖ(X,A;L)` is an isomorphism when the inner relative groups
`Hₖ(A,B;L|A)` and, for `k > 0`, `Hₖ₋₁(A,B;L|A)` vanish. -/
theorem isIso_twistedHomologyTotalToOuter_of_isZero (k : ℕ)
    (hk : IsZero ((innerPair.obj T).twistedHomology ((outerPair.obj T).subspaceSystem L) k))
    (hk' : ∀ m, m + 1 = k →
      IsZero ((innerPair.obj T).twistedHomology ((outerPair.obj T).subspaceSystem L) m)) :
    IsIso (T.twistedHomologyTotalToOuter L k) := by
  have : Mono (T.twistedHomologyTotalToOuter L k) :=
    (T.twistedHomology_exact_total L k).mono_g (hk.eq_of_src _ _)
  have : Epi (T.twistedHomologyTotalToOuter L k) := by
    cases k with
    | zero => infer_instance
    | succ m => exact (T.twistedHomology_exact_outer L (m + 1) m).epi_f ((hk' m rfl).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- For nested subsets `C ⊆ B ⊆ A` of `X`, the quotients `C(X,C;L) ⟶ C(X,B;L) ⟶ C(X,A;L)` compose
to the quotient `C(X,C;L) ⟶ C(X,A;L)`. -/
@[simp, reassoc]
lemma twistedChainComplexTotalToOuter_ofSubset_comp {X : TopCat.{v}} {A B C : Set X}
    (hCB : C ⊆ B) (hBA : B ⊆ A) (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    (ofSubset hCB).twistedChainComplexTotalToOuter L ≫
        (ofSubset hBA).twistedChainComplexTotalToOuter L =
      (ofSubset (hCB.trans hBA)).twistedChainComplexTotalToOuter L := by
  refine (totalPair.obj (ofSubset hCB)).twistedChainComplex_hom_ext L ?_
  -- All three quotients are induced by the identity of `C(X;L)`, but their pairs agree with
  -- `TopPair.ofSubset` only up to unfolding, so `rw` cannot match them and `erw` is needed.
  erw [twistedChainComplexπ_comp_totalToOuter_assoc,
    (ofSubset hBA).twistedChainComplexπ_comp_totalToOuter L,
    (ofSubset (hCB.trans hBA)).twistedChainComplexπ_comp_totalToOuter L]
  rfl

/-- For nested subsets `C ⊆ B ⊆ A` of `X`, the maps `Hₖ(X,C;L) ⟶ Hₖ(X,B;L) ⟶ Hₖ(X,A;L)`
compose to the map `Hₖ(X,C;L) ⟶ Hₖ(X,A;L)`. -/
@[simp, reassoc]
lemma twistedHomologyTotalToOuter_ofSubset_comp {X : TopCat.{v}} {A B C : Set X}
    (hCB : C ⊆ B) (hBA : B ⊆ A) (L : LocalCoefficientSystem.{u, v, max v w} R X) (k : ℕ) :
    (ofSubset hCB).twistedHomologyTotalToOuter L k ≫
        (ofSubset hBA).twistedHomologyTotalToOuter L k =
      (ofSubset (hCB.trans hBA)).twistedHomologyTotalToOuter L k :=
  (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    (congrArg (HomologicalComplex.homologyMap · k)
      (twistedChainComplexTotalToOuter_ofSubset_comp hCB hBA L))

end TauCeti.TopTriple
