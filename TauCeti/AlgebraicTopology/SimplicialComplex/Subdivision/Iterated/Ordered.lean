/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.LastVertex.Approximation
import TauCeti.LinearAlgebra.Finsupp.Supported

/-!
# Iterated barycentric subdivisions with ordered vertices

Let `K` be a simplicial complex with linearly ordered vertices. Its barycentric subdivision with
the vertices ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`) again has linearly ordered vertices, so
the construction can be repeated. The `r`-th **ordered iterated barycentric subdivision**
`sd^r K` (`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivision`) carries a linear order
on its vertices at every level, which is what the ordered chain complexes of all the levels
need. It comes with

* the canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`
  (`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivisionRealizationHomeomorph`), the
  `r`-fold composite of the one-step homeomorphisms
  `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`;
* the composite last-vertex map `λ_r : sd^r K → K`
  (`AbstractSimplicialComplex.iteratedLastVertexMap`), a simplicial approximation of `b_r`
  (`AbstractSimplicialComplex.isSimplicialApproximation_iteratedLastVertexMap`): the last-vertex
  map of each level is a simplicial approximation of that level's homeomorphism, and simplicial
  approximations compose;
* the iterated subdivision chain map `Sd^r : C(K) → C(sd^r K)` on ordered chains, as a chain
  homotopy equivalence with homotopy inverse `λ_r#`
  (`TauCeti.iteratedSubdivisionHomotopyEquiv` and
  `TauCeti.iteratedSubdivisionHomotopyEquiv_inv`), composed from the one-step
  equivalences `TauCeti.subdivisionHomotopyEquiv`; on one side the composite is the identity on
  the nose, `λ_r# ∘ Sd^r = 1`:
`iteratedSubdivisionHomotopyEquiv_hom_comp_orderedSimplicialChainComplexMap_iteratedLastVertexMap`.

In degree `n` the chain map `Sd^r` is the iterated subdivision operator on ordered `n`-chains
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision`,
`TauCeti.iteratedSubdivisionHomotopyEquiv_hom_f`). It stays in the closed simplices: `b_r` maps
the closed simplex of every cell `d` occurring in `Sd^r c` into the closed simplex of the cell `c`
(`TauCeti.OrderedSimplicialChain.support_subset_of_mem_support_iteratedSubdivision`), since one
subdivision step replaces a cell by cells spanned by barycenters of its faces.

The unordered iterated subdivision `AbstractSimplicialComplex.iteratedBarycentricSubdivision` has
the same faces level by level: the relabelling
`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivisionRelabel` is an injective simplicial
map `sd^r K → sd^r K` to the unordered tower, and the canonical homeomorphisms correspond under it
(`AbstractSimplicialComplex.`
`iteratedBarycentricSubdivisionRealizationHomeomorph_orderedIteratedBarycentricSubdivisionRelabel`).
Transporting the simplicial approximation theorem along this relabelling gives it
for the ordered tower: for a complex `K` with finitely many faces and a continuous map
`φ : |K| → |L|`, the map `φ ∘ b_r` has a simplicial approximation `sd^r K → L` for all large `r`
(`AbstractSimplicialComplex.eventually_exists_isSimplicialApproximation_orderedIterated`).
Transported in the same way, the open vertex stars of the ordered `sd^r K` refine every open cover
of `|K|` for all large `r`
(`eventually_forall_exists_image_openStarRealization_subset_orderedIterated`, in the namespace
`AbstractSimplicialComplex`).

These are the chain-level ingredients of the proof of the Lefschetz fixed point theorem: for a
simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`, the chain endomorphism `a_# ∘ Sd^r` of
`C(K)` induces `φ_*` on homology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, Theorem 2C.1
  and the proof of Theorem 2C.3, pp. 177–180.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §15–§17 and §22.
-/

public section

noncomputable section

open CategoryTheory Filter TauCeti

universe u v

namespace AbstractSimplicialComplex

variable {α : Type u} [LinearOrder α]

/-- The **ordered iterated barycentric subdivision** `sd^r K`, as its linearly ordered vertex type
together with the complex on it: `sd^0 K = K`, and `sd^(r + 1) K` is the barycentric subdivision of
`sd^r K` with its vertices, the faces of `sd^r K`, ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`). -/
@[expose] def orderedIteratedBarycentricSubdivision (K : AbstractSimplicialComplex α) :
    ℕ → Σ κ : LinOrd.{u}, AbstractSimplicialComplex κ
  | 0 => ⟨LinOrd.of α, K⟩
  | r + 1 =>
    ⟨LinOrd.of (LinearExtension (TauCeti.SetLike.Face
        (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex)),
      orderedBarycentricSubdivision (K.orderedIteratedBarycentricSubdivision r).2⟩

variable (K : AbstractSimplicialComplex α)

@[simp]
theorem orderedIteratedBarycentricSubdivision_zero :
    K.orderedIteratedBarycentricSubdivision 0 = ⟨LinOrd.of α, K⟩ :=
  (rfl)

theorem orderedIteratedBarycentricSubdivision_succ (r : ℕ) :
    K.orderedIteratedBarycentricSubdivision (r + 1) =
      ⟨LinOrd.of (LinearExtension (TauCeti.SetLike.Face
          (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex)),
        orderedBarycentricSubdivision (K.orderedIteratedBarycentricSubdivision r).2⟩ :=
  (rfl)

/-! ### The canonical homeomorphism and the last-vertex map -/

/-- The canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`, the composite of the homeomorphisms
`orderedBarycentricSubdivisionRealizationHomeomorph` of the successive subdivisions. -/
def orderedIteratedBarycentricSubdivisionRealizationHomeomorph :
    (r : ℕ) → Realization (K.orderedIteratedBarycentricSubdivision r).2 ≃ₜ Realization K
  | 0 => Homeomorph.refl _
  | r + 1 => (orderedBarycentricSubdivisionRealizationHomeomorph
      (K.orderedIteratedBarycentricSubdivision r).2).trans
        (orderedIteratedBarycentricSubdivisionRealizationHomeomorph r)

@[simp]
theorem orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply
    (x : Realization K) :
    K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0 x = x :=
  (rfl)

@[simp]
theorem orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply (r : ℕ)
    (x : Realization (K.orderedIteratedBarycentricSubdivision (r + 1)).2) :
    K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph (r + 1) x =
      K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (orderedBarycentricSubdivisionRealizationHomeomorph
          (K.orderedIteratedBarycentricSubdivision r).2 x) :=
  (rfl)

/-- The **iterated last-vertex map** `λ_r : sd^r K → K`, the composite of the last-vertex maps
`lastVertexMap` of the successive subdivisions: it sends a vertex of `sd^(r + 1) K`, a face of
`sd^r K`, to the image under `λ_r` of the largest vertex of that face. -/
def iteratedLastVertexMap :
    (r : ℕ) → PreAbstractSimplicialComplex.SimplicialMap
      (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex
  | 0 => PreAbstractSimplicialComplex.SimplicialMap.id _
  | r + 1 => (iteratedLastVertexMap r).comp
      (lastVertexMap (K.orderedIteratedBarycentricSubdivision r).2)

@[simp]
theorem iteratedLastVertexMap_zero_apply (v : α) : K.iteratedLastVertexMap 0 v = v :=
  PreAbstractSimplicialComplex.SimplicialMap.id_apply v

@[simp]
theorem iteratedLastVertexMap_succ_apply (r : ℕ)
    (p : (K.orderedIteratedBarycentricSubdivision (r + 1)).1) :
    K.iteratedLastVertexMap (r + 1) p =
      K.iteratedLastVertexMap r (lastVertexMap (K.orderedIteratedBarycentricSubdivision r).2 p) :=
  PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ p

/-- **The iterated last-vertex map is a simplicial approximation of the iterated subdivision
homeomorphism** `b_r : |sd^r K| ≃ₜ |K|`. -/
theorem isSimplicialApproximation_iteratedLastVertexMap (r : ℕ) :
    (K.iteratedLastVertexMap r).IsSimplicialApproximation
      (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r) := by
  induction r with
  | zero =>
    refine PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_iff.2
      fun x v hv ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    -- The vertex `w` of `sd^0 K` lies in `α` only up to unfolding the tower, so neither `rw` nor
    -- `simp` matches `iteratedLastVertexMap_zero_apply` against it; the lemma is stated at `w`.
    rw [show K.iteratedLastVertexMap 0 w = w from iteratedLastVertexMap_zero_apply K w]
    exact hw
  | succ r ih =>
    exact ih.comp (isSimplicialApproximation_lastVertexMap _)

/-! ### Comparison with the unordered tower and simplicial approximation -/

/-- Decidable equality on the vertices of the unordered iterated subdivision, built level by level
from that of `α`, so that it agrees with the one the subdivision maps produce. It is a local
instance here, used by `orderedIteratedBarycentricSubdivisionRelabel`. -/
@[instance_reducible]
def iteratedBarycentricSubdivisionDecidableEq :
    (r : ℕ) → DecidableEq (K.iteratedBarycentricSubdivision r).1
  | 0 => inferInstanceAs (DecidableEq α)
  | r + 1 =>
    letI := iteratedBarycentricSubdivisionDecidableEq r
    inferInstanceAs (DecidableEq (TauCeti.SetLike.Face
      (K.iteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex))

attribute [local instance] iteratedBarycentricSubdivisionDecidableEq

/-- The **relabelling of the ordered iterated subdivision as the unordered one**
(`AbstractSimplicialComplex.iteratedBarycentricSubdivision`): the two have the same faces at every
level, and a vertex of `sd^(r + 1) K`, a face of `sd^r K`, is sent to the image of that face under
the relabelling of `sd^r K`. -/
def orderedIteratedBarycentricSubdivisionRelabel :
    (r : ℕ) → PreAbstractSimplicialComplex.SimplicialMap
      (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
      (K.iteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
  | 0 => PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex
  | r + 1 => (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
      (orderedIteratedBarycentricSubdivisionRelabel r)).comp
        (orderedBarycentricSubdivisionRelabel (K.orderedIteratedBarycentricSubdivision r).2)

@[simp]
theorem orderedIteratedBarycentricSubdivisionRelabel_zero_apply (v : α) :
    orderedIteratedBarycentricSubdivisionRelabel K 0 v = v :=
  PreAbstractSimplicialComplex.SimplicialMap.id_apply v

/-- The relabelling sends a vertex of `sd^(r + 1) K`, a face of `sd^r K`, to the image of that face
under the relabelling of `sd^r K`. -/
@[simp]
theorem coe_orderedIteratedBarycentricSubdivisionRelabel_succ_apply (r : ℕ)
    (p : (K.orderedIteratedBarycentricSubdivision (r + 1)).1) :
    (@Subtype.val _ _ (orderedIteratedBarycentricSubdivisionRelabel K (r + 1) p) :
        Finset (K.iteratedBarycentricSubdivision r).1) =
      (ofSubdivisionVertex _ p).val.image (orderedIteratedBarycentricSubdivisionRelabel K r) :=
  (congrArg Subtype.val (PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ p)).trans <|
    (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap_apply
      _ _).trans <|
        congrArg (fun σ ↦ σ.val.image (orderedIteratedBarycentricSubdivisionRelabel K r))
          (orderedBarycentricSubdivisionRelabel_apply _ p)

/-- The relabelling of the ordered iterated subdivision as the unordered one is injective. -/
theorem orderedIteratedBarycentricSubdivisionRelabel_injective (r : ℕ) :
    Function.Injective (orderedIteratedBarycentricSubdivisionRelabel K r) := by
  induction r with
  | zero =>
    intro v w h
    rwa [orderedIteratedBarycentricSubdivisionRelabel_zero_apply K v,
      orderedIteratedBarycentricSubdivisionRelabel_zero_apply K w] at h
  | succ r ih =>
    intro p q hpq
    have h := congrArg Subtype.val hpq
    rw [coe_orderedIteratedBarycentricSubdivisionRelabel_succ_apply,
      coe_orderedIteratedBarycentricSubdivisionRelabel_succ_apply] at h
    rw [← toLinearExtension_ofSubdivisionVertex _ p, ← toLinearExtension_ofSubdivisionVertex _ q,
      Subtype.ext (Finset.image_injective ih h)]

/-- The relabelling of the ordered iterated subdivision as the unordered one intertwines the two
canonical homeomorphisms to `|K|`. -/
@[simp]
theorem
    iteratedBarycentricSubdivisionRealizationHomeomorph_orderedIteratedBarycentricSubdivisionRelabel
    (r : ℕ) (x : Realization (K.orderedIteratedBarycentricSubdivision r).2) :
    K.iteratedBarycentricSubdivisionRealizationHomeomorph r
        ((orderedIteratedBarycentricSubdivisionRelabel K r).realizationMap x) =
      K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r x := by
  induction r with
  | zero =>
    have h : (orderedIteratedBarycentricSubdivisionRelabel K 0).realizationMap x = x :=
      Subtype.ext <| (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x).trans <|
        (congrArg (Finsupp.mapDomain · x.val)
          (funext (orderedIteratedBarycentricSubdivisionRelabel_zero_apply K))).trans
            Finsupp.mapDomain_id
    exact (iteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply K _).trans
      (h.trans (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply K x).symm)
  | succ r ih =>
    -- One subdivision step: both sides are the combination, with the weights of `x`, of the
    -- barycenters of the images of the faces of `sd^r K` carrying weight in `x`.
    -- `key` is stated on the unfolded relabelling of `sd^(r + 1) K`: on the folded one, whose
    -- vertex type is the unordered tower's, rewriting under `barycentricSubdivisionRealizationMap`
    -- gives motives that are not type-correct at instance transparency.
    have key (x : Realization (orderedBarycentricSubdivision
        (K.orderedIteratedBarycentricSubdivision r).2)) :
        barycentricSubdivisionRealizationMap (K.iteratedBarycentricSubdivision r).2
          (((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
            (orderedIteratedBarycentricSubdivisionRelabel K r)).comp
              (orderedBarycentricSubdivisionRelabel
                (K.orderedIteratedBarycentricSubdivision r).2)).realizationMap x) =
        (orderedIteratedBarycentricSubdivisionRelabel K r).realizationMap
          (orderedBarycentricSubdivisionRealizationHomeomorph
            (K.orderedIteratedBarycentricSubdivision r).2 x) := by
      apply Subtype.ext
      rw [barycentricSubdivisionRealizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        orderedBarycentricSubdivisionRealizationHomeomorph_apply,
        barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_mapDomain,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.mapDomain_finsetSum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finsupp.mapDomain_smul, Function.comp_apply,
        mapDomain_faceBarycenter _ (ofSubdivisionVertex _ p)
          (((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
            (orderedIteratedBarycentricSubdivisionRelabel K r)).comp
              (orderedBarycentricSubdivisionRelabel
                (K.orderedIteratedBarycentricSubdivision r).2)) p)
          (orderedIteratedBarycentricSubdivisionRelabel_injective K r).injOn
          (coe_orderedIteratedBarycentricSubdivisionRelabel_succ_apply K r p)]
    rw [iteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply,
      orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply, ← ih]
    exact congrArg _ (key x)

/-- **The simplicial approximation theorem for the ordered iterated subdivision.** Let `K` be a
simplicial complex with linearly ordered vertices and finitely many faces, and `φ : |K| → |L|` a
continuous map. For all large `r`, the map `φ ∘ b_r : |sd^r K| → |L|`, with
`b_r : |sd^r K| ≃ₜ |K|` the canonical homeomorphism, has a simplicial approximation
`sd^r K → L`. -/
theorem eventually_exists_isSimplicialApproximation_orderedIterated (hfin : K.faces.Finite)
    {κ : Type*} [DecidableEq κ] {L : AbstractSimplicialComplex κ}
    {φ : Realization K → Realization L} (hφ : Continuous φ) :
    ∀ᶠ r in atTop, ∃ f : PreAbstractSimplicialComplex.SimplicialMap
        (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex,
      f.IsSimplicialApproximation
        (φ ∘ K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r) := by
  filter_upwards [eventually_exists_isSimplicialApproximation hfin hφ] with r ⟨f, hf⟩
  refine ⟨f.comp (orderedIteratedBarycentricSubdivisionRelabel K r), ?_⟩
  have h := hf.comp
    ((PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_realizationMap_iff
      (f := orderedIteratedBarycentricSubdivisionRelabel K r)
      (g := orderedIteratedBarycentricSubdivisionRelabel K r)).2 rfl)
  convert h using 1
  funext x
  simp

/-- **The open vertex stars of the ordered `sd^r K` refine every open cover of `|K|`** for all
large `r`, when `K` has finitely many faces: the image under `b_r : |sd^r K| ≃ₜ |K|` of the open
star of every vertex of `sd^r K` lies in a member of the cover. -/
theorem eventually_forall_exists_image_openStarRealization_subset_orderedIterated
    (hfin : K.faces.Finite) {ι : Sort*} {U : ι → Set (Realization K)} (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = Set.univ) :
    ∀ᶠ r in atTop, ∀ w, ∃ i, K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r ''
      (K.orderedIteratedBarycentricSubdivision r).2.openStarRealization w ⊆ U i := by
  filter_upwards [eventually_forall_exists_image_openStarRealization_subset hfin hU hcov]
    with r hr w
  obtain ⟨i, hi⟩ := hr (orderedIteratedBarycentricSubdivisionRelabel K r w)
  refine ⟨i, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  -- The relabelling intertwines the canonical homeomorphisms of the two towers.
  refine hi ⟨(orderedIteratedBarycentricSubdivisionRelabel K r).realizationMap x, ?_, by simp⟩
  rw [mem_openStarRealization_iff_mem_support,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
  exact Finset.mem_image_of_mem _ ((mem_openStarRealization_iff_mem_support _).1 hx)

/-- The ordered iterated subdivisions of a complex with finitely many vertices have finitely many
vertices: the relabelling embeds them into the unordered ones. -/
instance finite_orderedIteratedBarycentricSubdivision_fst [Finite α] (r : ℕ) :
    Finite (K.orderedIteratedBarycentricSubdivision r).1 :=
  Finite.of_injective _ (orderedIteratedBarycentricSubdivisionRelabel_injective K r)

/-- The ordered iterated subdivisions of a complex with finitely many faces have finitely many
faces. -/
instance finite_face_orderedIteratedBarycentricSubdivision [Finite (TauCeti.SetLike.Face K)]
    (r : ℕ) : Finite (TauCeti.SetLike.Face (K.orderedIteratedBarycentricSubdivision r).2) := by
  have := K.finite_of_finite_face
  have := Fintype.ofFinite (K.orderedIteratedBarycentricSubdivision r).1
  exact Subtype.finite

end AbstractSimplicialComplex

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {α : Type u} [LinearOrder α] (K : _root_.AbstractSimplicialComplex α) (R : Type v) [Ring R]

/-! ### The iterated subdivision chain map -/

/-- The **iterated subdivision chain map** `Sd^r : C(K) → C(sd^r K)` of ordered chains, the
composite of the barycentric subdivision operators of the successive subdivisions, as a chain
homotopy equivalence with homotopy inverse `λ_r#`
(`TauCeti.iteratedSubdivisionHomotopyEquiv_inv`). It is the composite of the
one-step equivalences `TauCeti.subdivisionHomotopyEquiv`. -/
def iteratedSubdivisionHomotopyEquiv :
    (r : ℕ) → HomotopyEquiv (orderedSimplicialChainComplex K R)
      (orderedSimplicialChainComplex (K.orderedIteratedBarycentricSubdivision r).2 R)
  | 0 => HomotopyEquiv.refl _
  | r + 1 => (iteratedSubdivisionHomotopyEquiv r).trans
      (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R)

@[simp]
theorem iteratedSubdivisionHomotopyEquiv_zero :
    iteratedSubdivisionHomotopyEquiv K R 0 = HomotopyEquiv.refl _ :=
  (rfl)

theorem iteratedSubdivisionHomotopyEquiv_succ (r : ℕ) :
    iteratedSubdivisionHomotopyEquiv K R (r + 1) =
      (iteratedSubdivisionHomotopyEquiv K R r).trans
        (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R) :=
  (rfl)

/-- `Sd^(r + 1)` is `Sd^r` followed by the subdivision chain map of `sd^r K`. -/
theorem iteratedSubdivisionHomotopyEquiv_succ_hom (r : ℕ) :
    (iteratedSubdivisionHomotopyEquiv K R (r + 1)).hom =
      (iteratedSubdivisionHomotopyEquiv K R r).hom ≫
        subdivisionChainMap R
          (strictMono_subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2)
          (insert_subdivisionBarycenter_mem_orderedBarycentricSubdivision
            (K.orderedIteratedBarycentricSubdivision r).2) := by
  -- State the step on the unfolded complexes, where the rewrites typecheck.
  have h : ((iteratedSubdivisionHomotopyEquiv K R r).trans
      (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R)).hom =
      (iteratedSubdivisionHomotopyEquiv K R r).hom ≫
        subdivisionChainMap R
          (strictMono_subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2)
          (insert_subdivisionBarycenter_mem_orderedBarycentricSubdivision
            (K.orderedIteratedBarycentricSubdivision r).2) := by
    rw [HomotopyEquiv.trans_hom, subdivisionHomotopyEquiv_hom]
  exact h

/-- The homotopy inverse of the iterated subdivision chain map is the chain map `λ_r#` induced by
the iterated last-vertex map. -/
@[simp]
theorem iteratedSubdivisionHomotopyEquiv_inv (r : ℕ) :
    (iteratedSubdivisionHomotopyEquiv K R r).inv =
      orderedSimplicialChainComplexMap R (iteratedLastVertexMap K r) := by
  induction r with
  | zero => exact (orderedSimplicialChainComplexMap_id R).symm
  | succ r ih =>
    -- State the step on the unfolded complexes, where the rewrites typecheck.
    have h : ((iteratedSubdivisionHomotopyEquiv K R r).trans
        (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R)).inv =
        orderedSimplicialChainComplexMap R ((iteratedLastVertexMap K r).comp
          (lastVertexMap (K.orderedIteratedBarycentricSubdivision r).2)) := by
      rw [HomotopyEquiv.trans_inv, ih, subdivisionHomotopyEquiv_inv,
        orderedSimplicialChainComplexMap_comp]
    exact h

/-- The iterated subdivision chain map is inverted on the left by `λ_r#` on the nose:
`λ_r# ∘ Sd^r = 1`. -/
@[reassoc (attr := simp)]
theorem
    iteratedSubdivisionHomotopyEquiv_hom_comp_orderedSimplicialChainComplexMap_iteratedLastVertexMap
    (r : ℕ) :
    (iteratedSubdivisionHomotopyEquiv K R r).hom ≫
        orderedSimplicialChainComplexMap R (iteratedLastVertexMap K r) =
      𝟙 _ := by
  rw [← iteratedSubdivisionHomotopyEquiv_inv]
  induction r with
  | zero => exact Category.comp_id _
  | succ r ih =>
    -- State the step on the unfolded complexes, where the rewrites typecheck.
    have h : ((iteratedSubdivisionHomotopyEquiv K R r).trans
        (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R)).hom ≫
        ((iteratedSubdivisionHomotopyEquiv K R r).trans
          (subdivisionHomotopyEquiv (K.orderedIteratedBarycentricSubdivision r).2 R)).inv =
        𝟙 _ := by
      rw [HomotopyEquiv.trans_hom, HomotopyEquiv.trans_inv, Category.assoc,
        subdivisionHomotopyEquiv_hom_comp_inv_assoc, ih]
    exact h

/-! ### The iterated subdivision operator on chains -/

namespace OrderedSimplicialChain

/-- The **iterated subdivision operator** `Sd^r` on ordered `n`-chains, from `K` to its ordered
iterated barycentric subdivision `sd^r K`: the composite of the subdivision operators of the
successive subdivisions. It is the degree-`n` part of the iterated subdivision chain map
(`TauCeti.iteratedSubdivisionHomotopyEquiv_hom_f`). -/
def iteratedSubdivision : (r n : ℕ) →
    OrderedSimplicialChain K R n →ₗ[R]
      OrderedSimplicialChain (K.orderedIteratedBarycentricSubdivision r).2 R n
  | 0, _ => LinearMap.id
  | r + 1, n => subdivision R (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2)
      n ∘ₗ iteratedSubdivision r n

/-- `Sd^0` is the identity. -/
@[simp]
theorem iteratedSubdivision_zero (n : ℕ) : iteratedSubdivision K R 0 n = LinearMap.id :=
  (rfl)

/-- `Sd^(r + 1)` is `Sd^r` followed by the subdivision operator of `sd^r K`. -/
@[simp]
theorem iteratedSubdivision_succ (r n : ℕ) :
    iteratedSubdivision K R (r + 1) n =
      subdivision R (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n ∘ₗ
        iteratedSubdivision K R r n :=
  (rfl)

variable {K R}

/-- **One subdivision step stays in the closed simplex.** The canonical homeomorphism
`|sd L| ≃ₜ |L|` maps the closed simplex of every cell `d` in the support of the subdivision `Sd e`
of a cell `e` into the closed simplex of `e`. -/
theorem support_orderedBarycentricSubdivisionRealizationHomeomorph_subset {ι : Type*}
    [LinearOrder ι] {L : _root_.AbstractSimplicialComplex ι} {n : ℕ} {e : RealizationCell L n}
    {d : RealizationCell (orderedBarycentricSubdivision L) n}
    (hd : d ∈ (subdivision R (subdivisionBarycenter L) n (Finsupp.single e 1)).support)
    {y : Realization (orderedBarycentricSubdivision L)} (hy : y.val.support ⊆ d.val.val) :
    (orderedBarycentricSubdivisionRealizationHomeomorph L y).val.support ⊆ e.val.val := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := (mem_support_orderedBarycentricSubdivisionRealizationHomeomorph L y).1 hv
  obtain ⟨τ, hτ, rfl⟩ := exists_le_eq_of_mem_support_subdivision e hd (hy hp)
  rw [subdivisionFace_subdivisionBarycenter] at hvp
  exact hτ hvp

/-- **The iterated subdivision stays in the closed simplex.** The canonical homeomorphism
`b_r : |sd^r K| ≃ₜ |K|` maps the closed simplex of every cell `d` in the support of `Sd^r c` into
the closed simplex of the cell `c`: the support of the image of a point supported in `d` lies
in `c`. -/
theorem support_subset_of_mem_support_iteratedSubdivision {r n : ℕ} {c : RealizationCell K n}
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n}
    (hd : d ∈ (iteratedSubdivision K R r n (Finsupp.single c 1)).support)
    {y : Realization (K.orderedIteratedBarycentricSubdivision r).2}
    (hy : y.val.support ⊆ d.val.val) :
    (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r y).val.support ⊆
      c.val.val := by
  induction r with
  | zero =>
    -- `Sd^0` is the identity and `b_0` is the identity of `|K|`. The complex `sd^0 K` is `K` only
    -- up to unfolding, so `rw [iteratedSubdivision_zero] at hd` does not typecheck, and `hd` is
    -- read as a statement about `K` through `iteratedSubdivision_zero`, which holds by `rfl`.
    have hd' : d ∈ (Finsupp.single c (1 : R)).support := hd
    have hdc : d.val.val = c.val.val :=
      congrArg (fun d ↦ d.val.val) (Finset.mem_singleton.mp (Finsupp.support_single_subset hd'))
    have hb : K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0 y = y :=
      orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply K y
    exact (congrArg (fun z : Realization K ↦ z.val.support) hb).subset.trans (hdc ▸ hy)
  | succ r ih =>
    -- `Sd^(r + 1)` is `Sd^r` followed by one subdivision step, and `b_(r + 1)` is that step's
    -- homeomorphism followed by `b_r`.
    obtain ⟨e, he, hde⟩ := Finsupp.exists_mem_support_of_mem_support_map R
      (subdivision R (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n)
      (v := iteratedSubdivision K R r n (Finsupp.single c 1)) hd
    rw [orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply]
    exact ih he (support_orderedBarycentricSubdivisionRealizationHomeomorph_subset hde hy)

end OrderedSimplicialChain

/-- In each degree, the iterated subdivision chain map is the iterated subdivision operator. -/
@[simp]
theorem iteratedSubdivisionHomotopyEquiv_hom_f (r n : ℕ) :
    (iteratedSubdivisionHomotopyEquiv K R r).hom.f n =
      orderedSimplicialChainComplexXHomOfLinearMap R
        (OrderedSimplicialChain.iteratedSubdivision K R r n) := by
  induction r with
  | zero =>
    -- State the step on the unfolded complexes, where the rewrites typecheck.
    have h : (HomotopyEquiv.refl (orderedSimplicialChainComplex K R)).hom.f n =
        orderedSimplicialChainComplexXHomOfLinearMap R
          (LinearMap.id : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain K R n) := by
      rw [orderedSimplicialChainComplexXHomOfLinearMap_def, ModuleCat.ofHom_id, Category.id_comp,
        eqToHom_trans, eqToHom_refl, HomotopyEquiv.refl, HomologicalComplex.id_f]
    rw [iteratedSubdivisionHomotopyEquiv_zero]
    exact h
  | succ r ih =>
    -- State the step on the unfolded complexes, where the rewrites typecheck.
    have h : ((iteratedSubdivisionHomotopyEquiv K R r).hom ≫
        subdivisionChainMap R
          (strictMono_subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2)
          (insert_subdivisionBarycenter_mem_orderedBarycentricSubdivision
            (K.orderedIteratedBarycentricSubdivision r).2)).f n =
        orderedSimplicialChainComplexXHomOfLinearMap R
          (OrderedSimplicialChain.subdivision R
            (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n ∘ₗ
              OrderedSimplicialChain.iteratedSubdivision K R r n) := by
      rw [HomologicalComplex.comp_f, ih, subdivisionChainMap_f,
        ← orderedSimplicialChainComplexXHomOfLinearMap_def,
        orderedSimplicialChainComplexXHomOfLinearMap_comp]
    rw [iteratedSubdivisionHomotopyEquiv_succ_hom]
    exact h

end TauCeti
