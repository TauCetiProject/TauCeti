/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.LastVertex.Approximation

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
  `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`, which is linear
  in barycentric coordinates
  (`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply`);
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
  In degree `n` it is the iterated subdivision operator of ordered chains
  (`TauCeti.OrderedSimplicialChain.iteratedSubdivision`), which is carried by `b_r`: every cell
  occurring in `Sd^r c` is mapped by `b_r` into the closed simplex of `c`
  (`AbstractSimplicialComplex.`
  `support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset`). The vertices of `K`
  carrying weight in the image of a point are those carrying weight in the images of the vertices
  of its support (`AbstractSimplicialComplex.`
  `mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph`),
  and `b_r` does not lower dimension: the images of the vertices of a face of `sd^r K` carry weight
  on at least as many vertices of `K` (`AbstractSimplicialComplex.`
  `card_le_card_biUnion_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph`).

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

/-- **The canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|` is linear in barycentric coordinates.**
The coordinates of the image of a point `x` are the combination, with the weights of `x`, of the
coordinates of the images of the vertices of `sd^r K`. In particular `b_r` is affine on every
closed simplex of `sd^r K`. -/
theorem orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply (r : ℕ)
    (x : Realization (K.orderedIteratedBarycentricSubdivision r).2) :
    (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r x : α →₀ ℝ) =
      Finsupp.linearCombination ℝ (fun p ↦
        (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r (vertex _ p) : α →₀ ℝ))
          x.val := by
  induction r with
  | zero =>
    -- `b_0` is the identity, and every point is the combination of the vertices with its weights.
    have h : ∀ f : α →₀ ℝ, Finsupp.linearCombination ℝ (fun p ↦ (vertex K p : α →₀ ℝ)) f = f :=
      fun f ↦ by simp [Finsupp.linearCombination_apply]
    exact (h x.val).symm
  | succ r ih =>
    set L := (K.orderedIteratedBarycentricSubdivision r).2
    -- The one-step homeomorphism is linear, and linear combinations compose.
    have h₁ : ∀ y : Realization (orderedBarycentricSubdivision L),
        (orderedBarycentricSubdivisionRealizationHomeomorph L y :
          (K.orderedIteratedBarycentricSubdivision r).1 →₀ ℝ) =
          Finsupp.linearCombination ℝ (fun p ↦ (orderedBarycentricSubdivisionRealizationHomeomorph
            L (vertex _ p) : (K.orderedIteratedBarycentricSubdivision r).1 →₀ ℝ)) y.val := by
      intro y
      rw [orderedBarycentricSubdivisionRealizationHomeomorph_apply,
        Finsupp.linearCombination_apply, Finsupp.sum]
      simp
    have h₂ := ih (orderedBarycentricSubdivisionRealizationHomeomorph L x)
    rw [h₁ x, Finsupp.linearCombination_linearCombination] at h₂
    refine h₂.trans (congrArg (Finsupp.linearCombination ℝ · x.val) (funext fun p ↦ ?_))
    exact (ih _).symm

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

/-- The **iterated subdivision operator** `Sd^r` on ordered `n`-chains: the identity for `r = 0`,
and `Sd^r` followed by the subdivision operator of `sd^r K` for `r + 1`. It is the `n`-th component
of the iterated subdivision chain map (`TauCeti.iteratedSubdivisionHomotopyEquiv_hom_f`). -/
def OrderedSimplicialChain.iteratedSubdivision (n : ℕ) :
    (r : ℕ) → OrderedSimplicialChain K R n →ₗ[R]
      OrderedSimplicialChain (K.orderedIteratedBarycentricSubdivision r).2 R n
  | 0 => LinearMap.id
  | r + 1 => OrderedSimplicialChain.subdivision R
      (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n ∘ₗ
        iteratedSubdivision n r

@[simp]
theorem OrderedSimplicialChain.iteratedSubdivision_zero (n : ℕ) :
    OrderedSimplicialChain.iteratedSubdivision K R n 0 = LinearMap.id :=
  (rfl)

theorem OrderedSimplicialChain.iteratedSubdivision_succ (n r : ℕ) :
    OrderedSimplicialChain.iteratedSubdivision K R n (r + 1) =
      OrderedSimplicialChain.subdivision R
        (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n ∘ₗ
          OrderedSimplicialChain.iteratedSubdivision K R n r :=
  (rfl)

theorem OrderedSimplicialChain.iteratedSubdivision_zero_apply (n : ℕ)
    (z : OrderedSimplicialChain K R n) :
    OrderedSimplicialChain.iteratedSubdivision K R n 0 z = z :=
  (rfl)

theorem OrderedSimplicialChain.iteratedSubdivision_succ_apply (n r : ℕ)
    (z : OrderedSimplicialChain K R n) :
    OrderedSimplicialChain.iteratedSubdivision K R n (r + 1) z =
      OrderedSimplicialChain.subdivision R
        (subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2) n
          (OrderedSimplicialChain.iteratedSubdivision K R n r z) :=
  (rfl)

/-- The degreewise iterated subdivision chain map is the iterated subdivision operator. -/
@[simp]
theorem iteratedSubdivisionHomotopyEquiv_hom_f (r n : ℕ) :
    (iteratedSubdivisionHomotopyEquiv K R r).hom.f n =
      eqToHom (orderedSimplicialChainComplex_X R n) ≫
        ModuleCat.ofHom (OrderedSimplicialChain.iteratedSubdivision K R n r) ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm := by
  induction r with
  | zero =>
    rw [iteratedSubdivisionHomotopyEquiv_zero, HomotopyEquiv.refl_hom, HomologicalComplex.id_f,
      OrderedSimplicialChain.iteratedSubdivision_zero]
    -- `sd^0 K` is `K` by definition (`orderedIteratedBarycentricSubdivision_zero`), so this
    -- `LinearMap.id` is the identity of `C_n(K)`; say so, for `ModuleCat.ofHom_id` to apply.
    change _ = eqToHom (orderedSimplicialChainComplex_X R n) ≫
      ModuleCat.ofHom (LinearMap.id : OrderedSimplicialChain K R n →ₗ[R] _) ≫
        eqToHom (orderedSimplicialChainComplex_X R n).symm
    simp
  | succ r ih =>
    rw [iteratedSubdivisionHomotopyEquiv_succ_hom, HomologicalComplex.comp_f, ih,
      subdivisionChainMap_f, OrderedSimplicialChain.iteratedSubdivision_succ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- Both sides are `ofHom (Sd ∘ₗ Sd^r)` up to `ModuleCat.ofHom_comp`; they differ only in
    -- writing `sd^(r + 1) K` as `sd (sd^r K)`, which holds by definition
    -- (`orderedIteratedBarycentricSubdivision_succ`).
    rfl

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

end TauCeti

/-! ### The subdivision chain maps are carried by the canonical homeomorphisms -/

namespace AbstractSimplicialComplex

open TauCeti

variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- **The subdivision of a cell lies in that cell.** If a cell `d` of the barycentric subdivision
`sd K` occurs in the subdivision `Sd c` of a cell `c` of `K`, then the canonical homeomorphism
`|sd K| ≃ₜ |K|` maps the closed simplex of `d` into the closed simplex of `c`. -/
theorem support_orderedBarycentricSubdivisionRealizationHomeomorph_subset {R : Type v} [Ring R]
    {n : ℕ} (c : RealizationCell K n) {d : RealizationCell (orderedBarycentricSubdivision K) n}
    (hd : d ∈ (OrderedSimplicialChain.subdivision R (subdivisionBarycenter K) n
      (Finsupp.single c 1)).support)
    {x : Realization (orderedBarycentricSubdivision K)} (hx : x.val.support ⊆ d.val.val) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K x).val.support ⊆ c.val.val := by
  intro v hv
  obtain ⟨p, hp, hvp⟩ := (mem_support_orderedBarycentricSubdivisionRealizationHomeomorph K x).1 hv
  obtain ⟨τ, hτ, rfl⟩ :=
    OrderedSimplicialChain.exists_le_eq_of_mem_support_subdivision c hd (hx hp)
  rw [subdivisionFace_subdivisionBarycenter] at hvp
  exact hτ hvp

/-- **The iterated subdivision of a cell lies in that cell.** If a cell `d` of `sd^r K` occurs in
the iterated subdivision `Sd^r c` of a cell `c` of `K`, then the canonical homeomorphism
`b_r : |sd^r K| ≃ₜ |K|` maps the closed simplex of `d` into the closed simplex of `c`. -/
theorem support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset
    (R : Type v) [Ring R] {r n : ℕ} (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n}
    (hd : d ∈ (OrderedSimplicialChain.iteratedSubdivision K R n r (Finsupp.single c 1)).support)
    {x : Realization (K.orderedIteratedBarycentricSubdivision r).2}
    (hx : x.val.support ⊆ d.val.val) :
    (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r x).val.support ⊆
      c.val.val := by
  induction r with
  | zero =>
    rw [OrderedSimplicialChain.iteratedSubdivision_zero_apply] at hd
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hd)
    exact (congrArg (fun y : Realization K ↦ y.val.support)
      (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply K x)).trans_subset hx
  | succ r ih =>
    -- The cell `d` occurs in `Sd e` for a cell `e` of `Sd^r c`.
    rw [OrderedSimplicialChain.iteratedSubdivision_succ_apply] at hd
    obtain ⟨e, he, hd⟩ := OrderedSimplicialChain.exists_mem_support_of_mem_support_subdivision hd
    rw [orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply]
    exact ih he (support_orderedBarycentricSubdivisionRealizationHomeomorph_subset _ e hd hx)

/-! ### The supports of the images under the canonical homeomorphism -/

/-- A vertex `v` of `K` carries positive weight in the image of a point `x` of `|sd^r K|` under the
canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|` exactly when it carries positive weight in the
image of a vertex of `sd^r K` carrying positive weight in `x`. -/
theorem mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph (r : ℕ)
    (x : Realization (K.orderedIteratedBarycentricSubdivision r).2) {v : α} :
    v ∈ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r x : α →₀ ℝ).support ↔
      ∃ p ∈ x.val.support, v ∈ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (vertex _ p) : α →₀ ℝ).support := by
  -- `b_r x` is a combination with positive weights of the images of the vertices, which have
  -- nonnegative coordinates.
  have hnn : ∀ p ∈ x.val.support, 0 ≤ (x.val p •
      (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r (vertex _ p) : α →₀ ℝ)) v :=
    fun p _ ↦ mul_nonneg (Realization.nonneg _ x p) (Realization.nonneg _ _ v)
  rw [Finsupp.mem_support_iff, orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Ne,
    Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [not_forall, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero, not_or,
    Finsupp.mem_support_iff, exists_prop]
  grind

/-- The canonical homeomorphism `b_0` is the identity, so the image of a vertex `p` of
`sd^0 K = K` has positive weight exactly on `p`. -/
@[simp]
theorem support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_vertex
    (p : (K.orderedIteratedBarycentricSubdivision 0).1) :
    (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0
      (vertex (K.orderedIteratedBarycentricSubdivision 0).2 p) : α →₀ ℝ).support = {p} :=
  -- `sd^0 K` is `K` only up to unfolding the tower, so the vertex is read as a vertex of `K`.
  (congrArg (fun y : Realization K ↦ (y : α →₀ ℝ).support)
    (orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_apply K _)).trans
      (support_vertex K p)

/-- The image under `b_(r + 1)` of a vertex `p` of `sd^(r + 1) K`, a face of `sd^r K`, has positive
weight exactly on the vertices of `K` carrying positive weight in the image under `b_r` of a vertex
of that face. -/
theorem mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_vertex
    (r : ℕ) (p : LinearExtension (TauCeti.SetLike.Face
      (K.orderedIteratedBarycentricSubdivision r).2.toPreAbstractSimplicialComplex)) {v : α} :
    v ∈ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph (r + 1)
        (vertex _ p) : α →₀ ℝ).support ↔
      ∃ q ∈ subdivisionFace (K.orderedIteratedBarycentricSubdivision r).2 p,
        v ∈ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
          (vertex _ q) : α →₀ ℝ).support :=
  -- `b_(r + 1) = b_r ∘ b_1`, and `b_1` sends the vertex `p` to the barycenter of its face.
  (mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph K r
    (orderedBarycentricSubdivisionRealizationHomeomorph _
      (vertex (orderedBarycentricSubdivision _) p))).trans (by simp [subdivisionFace_def])

/-- **The canonical homeomorphism `b_r` does not lower dimension.** The images under
`b_r : |sd^r K| ≃ₜ |K|` of the vertices of a face `s` of `sd^r K` together carry positive weight
on at least as many vertices of `K` as `s` has. -/
theorem card_le_card_biUnion_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph
    (r : ℕ) {s : Finset (K.orderedIteratedBarycentricSubdivision r).1}
    (hs : s ∈ (K.orderedIteratedBarycentricSubdivision r).2) :
    s.card ≤ (s.biUnion fun p ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex _ p) : α →₀ ℝ).support).card := by
  induction r with
  | zero =>
    simp only [support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_vertex]
    exact (congrArg Finset.card (Finset.biUnion_singleton_eq_self (s := s))).ge
  | succ r ih =>
    set L := (K.orderedIteratedBarycentricSubdivision r).2
    -- The largest vertex `m` of `s` is a face of `sd^r K` with at least as many vertices as `s`,
    -- and the images of the vertices of `m` carry weight on vertices of the images of `s`.
    have hne : s.Nonempty := ((mem_orderedBarycentricSubdivision_iff L).mp hs).1
    refine (card_le_card_subdivisionFace_max' L hs hne).trans
      ((ih (subdivisionFace_mem L (s.max' hne))).trans (Finset.card_le_card fun v hv ↦ ?_))
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨s.max' hne, s.max'_mem hne,
      (mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_vertex K r _).2
        ⟨q, hq, hv⟩⟩

end AbstractSimplicialComplex
