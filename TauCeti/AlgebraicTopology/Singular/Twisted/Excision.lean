/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.AlgebraicTopology.Singular.Twisted.Small.Relative
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.Algebra.Homology.ComplexShape.Basic
import TauCeti.Topology.Closure

/-!
# Excision for relative singular homology with local coefficients

Let `f : P ⟶ P'` be a map of topological pairs which is an embedding on ambient spaces and whose
subspace is the full preimage of the subspace of `P'`, and suppose that the ambient space of `P'`
has an open cover each of whose members lies in the subspace of `P'` or in the image of `f`. Then
for every local coefficient system `L` on the ambient space of `P'`, with arbitrary module fibres
over an arbitrary ring, `f` induces a quasi-isomorphism from the relative twisted chains of `P`
with coefficients in the pullback of `L` to those of `P'` with coefficients in `L`
(`TopPair.quasiIso_twistedChainComplexMap_of_open_cover`), hence isomorphisms on relative twisted
homology in every degree (`TopPair.isIso_twistedHomologyMap_of_open_cover`). In particular this
holds when `f` is an open embedding on ambient spaces and the subspace of `P'` is open and covers
the complement of the image of `f` (`TopPair.quasiIso_twistedChainComplexMap_of_isOpenEmbedding`,
`TopPair.isIso_twistedHomologyMap_of_isOpenEmbedding`).

As for constant coefficients (`TauCeti.AlgebraicTopology.Singular.Excision`), this specializes to
the inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` when the interiors of `A` and `B` cover `X`
(`TopPair.isIso_twistedHomologyMap_excisionMap`), to excising a set whose closure lies in the
interior of the subspace (`TopPair.isIso_twistedHomologyMap_excisionMap_compl`), and to computing
homology modulo the complement of a set `K` in an open neighbourhood `U` of its closure
(`TopPair.isIso_twistedHomologyMap_excisionMap_of_closure_subset`), in particular of a closed set
(`TopPair.isIso_twistedHomologyMap_excisionMap_of_isClosed_subset`), each with a chain-level
`quasiIso_twistedChainComplexMap_` counterpart. The last form is what
compares relative groups `H_*(U, U ∖ K; L)` of an open subset with those of the ambient space, as
needed for restriction of locally finite homology to open subsets and for compact pairs.

So relative homology modulo the complement of a set `K` only sees the coefficients near `K`: if
the restrictions of `L` and `L'` to an open neighbourhood `U` of the closure of `K` are identified,
then `Hₘ(X, X ∖ K; L) ≅ Hₘ(X, X ∖ K; L')` (`TopPair.twistedHomologyComplIsoOfRestrictIso`). When
the identification is the restriction of one on all of `X`, this is the change of coefficients
(`TopPair.twistedHomologyComplIsoOfRestrictIso_hom_of_iso`). It sends a composite of
identifications to the composite of the isomorphisms
(`TopPair.twistedHomologyComplIsoOfRestrictIso_trans`), and it does not depend on the
neighbourhood: for an open `U' ⊆ U` still containing the closure of `K`, an identification on `U'`
which agrees with `e` on every fibre induces the same isomorphism
(`TopPair.twistedHomologyComplIsoOfRestrictIso_eq_of_subset`).

The proof uses two facts about the relative twisted chains of an arbitrary pair, from
`TauCeti.AlgebraicTopology.Singular.Twisted.Small.Relative`. An ambient chain vanishes in relative
chains exactly when it is supported in the subspace
(`TopPair.twistedChainComplexπ_f_apply_eq_zero_iff`), and on a relative cycle, iterated
barycentric subdivision changes the relative class of a representative by the boundary of the
class of its subdivision prism (`TopPair.twistedChainComplexπ_f_sub_iterate_twistedSubdivision`).
Subdividing a representative until it is subordinate to the cover splits it into the image of a
chain of `P` and a chain in the subspace of `P'`; this gives surjectivity on homology, and the
same argument applied to a filling gives injectivity.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1, Theorem 2.20 and Proposition 2.21, and
  Section 3.H.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory Topology Simplicial

universe u v w

namespace TopPair

open TauCeti TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R]

section OpenCover

variable {P P' : TopPair.{v}} (f : P ⟶ P') (L : LocalCoefficientSystem.{u, v, max v w} R P'.fst)

/-- If each member of a family of subsets lies in the target subspace or in the image of an
embedding of ambient spaces, every chain subordinate to the family is the sum of a pushforward
and a chain supported in the target subspace. -/
private lemma smallTwistedChains_le_range_sup (hf : IsEmbedding (Hom.fst f)) {ι : Type*}
    (U : ι → Set P'.fst)
    (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f)) (n : ℕ) :
    smallTwistedChains L U n ≤
      LinearMap.range ((LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n).hom ⊔
        smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) n := by
  rw [smallTwistedChains_eq_iSup]
  refine iSup_le fun i ↦ ?_
  rcases hUf i with h | h
  · exact (smallTwistedChains_mono L _ _ id (fun _ ↦ h) n).trans le_sup_right
  · rw [range_twistedChainComplexMap_f _ L hf.isInducing]
    exact (smallTwistedChains_mono L _ _ id (fun _ ↦ h) n).trans le_sup_left

variable (hf : IsEmbedding (Hom.fst f))
  (hsnd : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map)
  {ι : Type*} (U : ι → Set P'.fst) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ)
  (hUf : ∀ i, U i ⊆ Set.range P'.map ∨ U i ⊆ Set.range (Hom.fst f))

include hf hsnd hU hcov hUf in
/-- Surjectivity half of excision: every relative cycle of the target pair is homologous to the
image of a relative cycle of the source pair. -/
private lemma exists_sub_twistedChainComplexMap_f_eq_d {n : ℕ} (y : (P'.twistedChainComplex L).X n)
    (hy : (P'.twistedChainComplex L).d n (n - 1) y = 0) :
    ∃ x : (P.twistedChainComplex ((pullback (Hom.fst f).hom).obj L)).X n,
      (P.twistedChainComplex _).d n (n - 1) x = 0 ∧
        ∃ b : (P'.twistedChainComplex L).X (n + 1),
          (P'.twistedChainComplex L).d (n + 1) n b = y - (twistedChainComplexMap f L).f n x := by
  have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).2 hf.injective
  obtain ⟨c, rfl⟩ := P'.twistedChainComplexπ_f_surjective L y
  obtain ⟨N, hN⟩ := exists_iterate_twistedSubdivision_small L U hU hcov c
  -- Subdivide `c` until it splits as a pushforward plus a chain in the target subspace.
  obtain ⟨_, ⟨a, rfl⟩, b, hb, hab⟩ :=
    Submodule.mem_sup.1 (smallTwistedChains_le_range_sup f L hf U hUf n (hN N le_rfl))
  have hb₀ := (P'.twistedChainComplexπ_f_apply_eq_zero_iff L b).2 hb
  have hdb : L.twistedChainComplex.d n (n - 1) b ∈
      smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) (n - 1) := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply, hb₀,
      map_zero]
  have hdc : L.twistedChainComplex.d n (n - 1) c ∈
      smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) (n - 1) := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply]
    exact hy
  refine ⟨(P.twistedChainComplexπ _).f n a, ?_,
    (P'.twistedChainComplexπ L).f (n + 1)
      (((twistedSubdivisionHomotopy L).idPow N).hom n (n + 1) c), ?_⟩
  · rw [HomologicalComplex.Hom.comm_apply]
    refine twistedChainComplexMap_f_injective f L hsnd (n - 1) ?_
    rw [map_zero, twistedChainComplexMap_f_twistedChainComplexπ_f_apply,
      twistedChainComplexπ_f_apply_eq_zero_iff, ← HomologicalComplex.Hom.comm_apply,
      eq_sub_of_add_eq hab, map_sub, HomologicalComplex.Hom.comm_apply]
    exact sub_mem (iterate_twistedSubdivision_mem_smallTwistedChains L _ hdc N) hdb
  · rw [← twistedChainComplexπ_f_sub_iterate_twistedSubdivision P' L c hy N,
      twistedChainComplexMap_f_twistedChainComplexπ_f_apply, ← hab, map_add, hb₀, add_zero]

include hf hsnd hU hcov hUf in
/-- Injectivity half of excision: a relative cycle of the source pair whose image bounds in the
target pair already bounds in the source pair. -/
private lemma exists_d_eq_of_twistedChainComplexMap_f_eq_d {n : ℕ}
    (x : (P.twistedChainComplex ((pullback (Hom.fst f).hom).obj L)).X n)
    (hx : (P.twistedChainComplex _).d n (n - 1) x = 0) (b : (P'.twistedChainComplex L).X (n + 1))
    (hb : (P'.twistedChainComplex L).d (n + 1) n b = (twistedChainComplexMap f L).f n x) :
    ∃ a, (P.twistedChainComplex _).d (n + 1) n a = x := by
  have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).2 hf.injective
  obtain ⟨a, rfl⟩ := P.twistedChainComplexπ_f_surjective _ x
  obtain ⟨w, rfl⟩ := P'.twistedChainComplexπ_f_surjective L b
  obtain ⟨N, hN⟩ := exists_iterate_twistedSubdivision_small L U hU hcov w
  -- Subdivide the filling `w` until it splits as a pushforward plus a chain in the subspace.
  obtain ⟨_, ⟨w₁, rfl⟩, w₂, hw₂, hw⟩ :=
    Submodule.mem_sup.1 (smallTwistedChains_le_range_sup f L hf U hUf (n + 1) (hN N le_rfl))
  -- The boundary of `w` differs from the image of `a` by a chain in the target subspace.
  have he : L.twistedChainComplex.d (n + 1) n w -
      (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n a ∈
        smallTwistedChains L (fun _ : Unit ↦ Set.range P'.map) n := by
    rw [← twistedChainComplexπ_f_apply_eq_zero_iff, map_sub, ← HomologicalComplex.Hom.comm_apply,
      hb, twistedChainComplexMap_f_twistedChainComplexπ_f_apply, sub_self]
  have key : (P.twistedChainComplexπ _).f n
      (((pullback (Hom.fst f).hom).obj L).twistedChainComplex.d (n + 1) n w₁) =
        (P.twistedChainComplexπ _).f n
          ((End.of (twistedSubdivisionChainMap ((pullback (Hom.fst f).hom).obj L)) ^ N).asHom.f n
            a) := by
    rw [← sub_eq_zero, ← map_sub]
    refine twistedChainComplexMap_f_injective f L hsnd n ?_
    rw [map_zero, twistedChainComplexMap_f_twistedChainComplexπ_f_apply,
      twistedChainComplexπ_f_apply_eq_zero_iff]
    have : (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n
        (((pullback (Hom.fst f).hom).obj L).twistedChainComplex.d (n + 1) n w₁ -
          (End.of (twistedSubdivisionChainMap ((pullback (Hom.fst f).hom).obj L)) ^ N).asHom.f n
            a) =
        (End.of (twistedSubdivisionChainMap L) ^ N).asHom.f n
            (L.twistedChainComplex.d (n + 1) n w -
              (LocalCoefficientSystem.twistedChainComplexMap (Hom.fst f) L).f n a) -
          L.twistedChainComplex.d (n + 1) n w₂ := by
      rw [map_sub, map_sub, ← HomologicalComplex.Hom.comm_apply,
        twistedChainComplexMap_f_iterate_twistedSubdivision, ← HomologicalComplex.Hom.comm_apply,
        ← hw, map_add]
      abel
    rw [this]
    exact sub_mem (iterate_twistedSubdivision_mem_smallTwistedChains L _ he N)
      (d_mem_smallTwistedChains L _ hw₂)
  refine ⟨(P.twistedChainComplexπ _).f (n + 1)
      (((twistedSubdivisionHomotopy _).idPow N).hom n (n + 1) a) +
    (P.twistedChainComplexπ _).f (n + 1) w₁, ?_⟩
  rw [map_add, ← twistedChainComplexπ_f_sub_iterate_twistedSubdivision P _ a hx N,
    HomologicalComplex.Hom.comm_apply, key, sub_add_cancel]

include hf hsnd hU hcov hUf in
/-- **Excision for relative singular homology with local coefficients.** Let `f : P ⟶ P'` be a
map of topological pairs which is an embedding on ambient spaces and whose subspace is the full
preimage of the subspace of `P'`. If the ambient space of `P'` has an open cover each of whose
members lies in the subspace of `P'` or in the image of `f`, then `f` induces a
quasi-isomorphism of relative twisted chain complexes, for every local coefficient system on the
ambient space of `P'`. -/
theorem quasiIso_twistedChainComplexMap_of_open_cover : QuasiIso (twistedChainComplexMap f L) := by
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n := n) (p := n + 1) (m := n - 1) (by simp)
    (ChainComplex.next_nat n)]
  exact ⟨fun y hy ↦ exists_sub_twistedChainComplexMap_f_eq_d f L hf hsnd U hU hcov hUf y hy,
    fun x hx b hb ↦
      exists_d_eq_of_twistedChainComplexMap_f_eq_d f L hf hsnd U hU hcov hUf x hx b hb⟩

include hf hsnd hU hcov hUf in
/-- **Excision for relative singular homology with local coefficients**, on homology: under the
hypotheses of `TopPair.quasiIso_twistedChainComplexMap_of_open_cover`, the map of pairs induces
isomorphisms on relative twisted homology in every degree. -/
theorem isIso_twistedHomologyMap_of_open_cover (n : ℕ) : IsIso (twistedHomologyMap f L n) := by
  have := quasiIso_twistedChainComplexMap_of_open_cover f L hf hsnd U hU hcov hUf
  infer_instance

end OpenCover

section OpenEmbedding

variable {P Q : TopPair.{v}} (f : P ⟶ Q) (L : LocalCoefficientSystem.{u, v, max v w} R Q.fst)

/-- **Excision along an open embedding with local coefficients**, on chains. Let `f : P ⟶ Q` be a
map of pairs which is an open embedding on ambient spaces, with image `A`, and whose subspace is
the full preimage of the subspace of `Q`. If the subspace `B` of `Q` is open and `A ∪ B` is the
ambient space of `Q`, then `f` induces a quasi-isomorphism of relative twisted chain complexes:
`A` and `B` are an open cover as in `TopPair.quasiIso_twistedChainComplexMap_of_open_cover`. -/
theorem quasiIso_twistedChainComplexMap_of_isOpenEmbedding (hf : IsOpenEmbedding (Hom.fst f))
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (Hom.fst f) ∪ Set.range Q.map = Set.univ) :
    QuasiIso (twistedChainComplexMap f L) :=
  quasiIso_twistedChainComplexMap_of_open_cover f L hf.isEmbedding hsnd
    (fun b ↦ cond b (Set.range (Hom.fst f)) (Set.range Q.map))
    (Bool.forall_bool.2 ⟨hB, hf.isOpen_range⟩) (Set.union_eq_iUnion.symm.trans hcov)
    (Bool.forall_bool.2 ⟨Or.inl subset_rfl, Or.inr subset_rfl⟩)

/-- **Excision along an open embedding with local coefficients.** Under the hypotheses of
`TopPair.quasiIso_twistedChainComplexMap_of_isOpenEmbedding`, `f` induces isomorphisms on relative
twisted homology in every degree. -/
theorem isIso_twistedHomologyMap_of_isOpenEmbedding (hf : IsOpenEmbedding (Hom.fst f))
    (hsnd : ∀ x, Hom.fst f x ∈ Set.range Q.map → x ∈ Set.range P.map)
    (hB : IsOpen (Set.range Q.map))
    (hcov : Set.range (Hom.fst f) ∪ Set.range Q.map = Set.univ) (n : ℕ) :
    IsIso (twistedHomologyMap f L n) := by
  have := quasiIso_twistedChainComplexMap_of_isOpenEmbedding f L hf hsnd hB hcov
  infer_instance

end OpenEmbedding

section Subsets

variable {X : TopCat.{v}} (A B : Set X) (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- **Excision with local coefficients.** If the interiors of `A` and `B` cover `X`, the
inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` induces a quasi-isomorphism of relative twisted chain
complexes. -/
theorem quasiIso_twistedChainComplexMap_excisionMap (h : interior A ∪ interior B = Set.univ) :
    QuasiIso (twistedChainComplexMap (excisionMap A B) L) := by
  exact quasiIso_twistedChainComplexMap_of_open_cover (excisionMap A B) L
    (isEmbedding_fst_excisionMap A B) (mem_range_map_of_fst_excisionMap_mem A B)
    (fun b : Bool ↦ bif b then interior A else interior B)
    (fun b ↦ by cases b <;> exact isOpen_interior) (Set.union_eq_iUnion.symm.trans h)
    (interior_subset_range_or_subset_range_fst_excisionMap A B)

/-- **Excision with local coefficients.** If the interiors of `A` and `B` cover `X`, the
inclusion of pairs `(A, A ∩ B) ⟶ (X, B)` induces isomorphisms on relative twisted homology. -/
theorem isIso_twistedHomologyMap_excisionMap (h : interior A ∪ interior B = Set.univ) (n : ℕ) :
    IsIso (twistedHomologyMap (excisionMap A B) L n) := by
  have := quasiIso_twistedChainComplexMap_excisionMap A B L h
  infer_instance

/-- **Excision with local coefficients of a set with closure in the interior of the subspace.**
If `closure Z ⊆ interior B`, the inclusion of pairs `(X ∖ Z, B ∖ Z) ⟶ (X, B)` induces a
quasi-isomorphism of relative twisted chain complexes. -/
theorem quasiIso_twistedChainComplexMap_excisionMap_compl (Z : Set X)
    (h : closure Z ⊆ interior B) : QuasiIso (twistedChainComplexMap (excisionMap Zᶜ B) L) := by
  exact quasiIso_twistedChainComplexMap_excisionMap Zᶜ B L
    (TauCeti.interior_compl_union_interior_eq_univ_iff.2 h)

/-- **Excision with local coefficients of a set with closure in the interior of the subspace.**
If `closure Z ⊆ interior B`, the inclusion of pairs `(X ∖ Z, B ∖ Z) ⟶ (X, B)` induces isomorphisms
on relative twisted homology. -/
theorem isIso_twistedHomologyMap_excisionMap_compl (Z : Set X) (h : closure Z ⊆ interior B)
    (n : ℕ) : IsIso (twistedHomologyMap (excisionMap Zᶜ B) L n) := by
  have := quasiIso_twistedChainComplexMap_excisionMap_compl B L Z h
  infer_instance

/-- **Excision with local coefficients onto a neighbourhood of the closure.** If `U` is open and
contains the closure of `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces a
quasi-isomorphism of relative twisted chain complexes. -/
theorem quasiIso_twistedChainComplexMap_excisionMap_of_closure_subset {U K : Set X}
    (hU : IsOpen U) (hKU : closure K ⊆ U) :
    QuasiIso (twistedChainComplexMap (excisionMap U Kᶜ) L) := by
  refine quasiIso_twistedChainComplexMap_excisionMap U Kᶜ L ?_
  rw [Set.union_comm, TauCeti.interior_compl_union_interior_eq_univ_iff, hU.interior_eq]
  exact hKU

/-- **Excision with local coefficients onto a neighbourhood of the closure.** If `U` is open and
contains the closure of `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces
isomorphisms on relative twisted homology. -/
theorem isIso_twistedHomologyMap_excisionMap_of_closure_subset {U K : Set X} (hU : IsOpen U)
    (hKU : closure K ⊆ U) (n : ℕ) :
    IsIso (twistedHomologyMap (excisionMap U Kᶜ) L n) := by
  have := quasiIso_twistedChainComplexMap_excisionMap_of_closure_subset L hU hKU
  infer_instance

/-- **Excision with local coefficients onto a neighbourhood.** If `U` is open and contains the
closed set `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces a quasi-isomorphism of
relative twisted chain complexes. -/
theorem quasiIso_twistedChainComplexMap_excisionMap_of_isClosed_subset {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    QuasiIso (twistedChainComplexMap (excisionMap U Kᶜ) L) :=
  quasiIso_twistedChainComplexMap_excisionMap_of_closure_subset L hU (hK.closure_eq.symm ▸ hKU)

/-- **Excision with local coefficients onto a neighbourhood.** If `U` is open and contains the
closed set `K`, the inclusion of pairs `(U, U ∖ K) ⟶ (X, X ∖ K)` induces isomorphisms on relative
twisted homology. -/
theorem isIso_twistedHomologyMap_excisionMap_of_isClosed_subset {U K : Set X} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    IsIso (twistedHomologyMap (excisionMap U Kᶜ) L n) :=
  isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU (hK.closure_eq.symm ▸ hKU) n

end Subsets

section RestrictIso

variable {X : TopCat.{v}} {U K : Set X} {L L' : LocalCoefficientSystem.{u, v, max v w} R X}

/-- Restricting a local coefficient system along the excision inclusion `(A, A ∩ B) ⟶ (X, B)` is
restricting it to `A`. -/
lemma pullback_obj_fst_excisionMap (A B : Set X) (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    (pullback (R := R) (Hom.fst (excisionMap A B)).hom).obj L =
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of A, X))).obj L :=
  congrArg (fun f ↦ (pullback (R := R) f).obj L) (ContinuousMap.ext (excisionMap_fst_apply A B))

/-- **Relative homology modulo the complement of `K` only sees the coefficients near `K`.** Let
`K` be a subset of `X` whose closure lies in an open set `U`, and let `e` identify the restrictions
of `L` and `L'` to `U`. Then `Hₘ(X, X ∖ K; L) ≅ Hₘ(X, X ∖ K; L')`: excise onto `U`, change the
coefficients along `e`, and undo the excision. -/
def twistedHomologyComplIsoOfRestrictIso (hU : IsOpen U) (hKU : closure K ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (m : ℕ) :
    (ofSubset Kᶜ).twistedHomology L m ≅ (ofSubset Kᶜ).twistedHomology L' m :=
  haveI := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hKU m
  haveI := isIso_twistedHomologyMap_excisionMap_of_closure_subset L' hU hKU m
  (asIso (twistedHomologyMap (excisionMap U Kᶜ) L m)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ m).mapIso
      ((interPair U Kᶜ).twistedChainComplexCoefficientIso
        (eqToIso (pullback_obj_fst_excisionMap U Kᶜ L) ≪≫ e ≪≫
          (eqToIso (pullback_obj_fst_excisionMap U Kᶜ L')).symm)) ≪≫
    asIso (twistedHomologyMap (excisionMap U Kᶜ) L' m)

/-- The defining square of `TopPair.twistedHomologyComplIsoOfRestrictIso`: after the excision
inclusion of `(U, U ∖ K)` it is the change of coefficients along `e` followed by the excision
inclusion. -/
@[reassoc]
lemma twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    (hU : IsOpen U) (hKU : closure K ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (m : ℕ) :
    twistedHomologyMap (excisionMap U Kᶜ) L m ≫
        (twistedHomologyComplIsoOfRestrictIso hU hKU e m).hom =
      (interPair U Kᶜ).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L) ≫ e.hom ≫
            eqToHom (pullback_obj_fst_excisionMap U Kᶜ L').symm) m ≫
        twistedHomologyMap (excisionMap U Kᶜ) L' m := by
  simp only [twistedHomologyComplIsoOfRestrictIso, HomologicalComplex.homologyFunctor_obj,
    Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom,
    twistedChainComplexCoefficientIso_hom, HomologicalComplex.homologyFunctor_map, asIso_hom,
    IsIso.hom_inv_id_assoc]
  -- The `hom` of the composite coefficient isomorphism stays folded: the ambient spaces of the
  -- excision inclusion are `U` and `X` only up to unfolding `TopPair.interPair` and
  -- `TopPair.ofSubset`, so the goal is not type-correct at the transparency used by `rw` and
  -- `simp`, and `Iso.trans_hom` cannot rewrite it. It is the stated composite of `eqToHom`s and
  -- `e.hom` by definition of `Iso.trans`.
  rfl

/-- The inverse of `TopPair.twistedHomologyComplIsoOfRestrictIso` after the excision inclusion of
`(U, U ∖ K)`: it is the change of coefficients along the inverse of `e` followed by the excision
inclusion. -/
@[reassoc]
lemma twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_inv
    (hU : IsOpen U) (hKU : closure K ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (m : ℕ) :
    twistedHomologyMap (excisionMap U Kᶜ) L' m ≫
        (twistedHomologyComplIsoOfRestrictIso hU hKU e m).inv =
      (interPair U Kᶜ).twistedHomologyCoefficientMap
          (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L') ≫ e.inv ≫
            eqToHom (pullback_obj_fst_excisionMap U Kᶜ L).symm) m ≫
        twistedHomologyMap (excisionMap U Kᶜ) L m := by
  simp only [twistedHomologyComplIsoOfRestrictIso, HomologicalComplex.homologyFunctor_obj,
    Iso.trans_inv, asIso_inv, Functor.mapIso_inv, twistedChainComplexCoefficientIso_inv,
    HomologicalComplex.homologyFunctor_map, Iso.symm_inv, asIso_hom, Category.assoc,
    IsIso.hom_inv_id_assoc]
  -- As in the `hom` lemma, the `inv` of the composite coefficient isomorphism is unfolded by
  -- definition of `Iso.trans`.
  rfl

/-- **Compatibility with a global identification.** If `φ` identifies `L` with `L'` on all of
`X`, then `TopPair.twistedHomologyComplIsoOfRestrictIso`, for the restriction of `φ` to `U`, is the
change of coefficients along `φ`. -/
lemma twistedHomologyComplIsoOfRestrictIso_hom_of_iso (hU : IsOpen U) (hKU : closure K ⊆ U)
    (φ : L ≅ L') (m : ℕ) :
    (twistedHomologyComplIsoOfRestrictIso hU hKU ((pullback _).mapIso φ) m).hom =
      (ofSubset Kᶜ).twistedHomologyCoefficientMap φ.hom m := by
  have := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hKU m
  rw [← cancel_epi (twistedHomologyMap (excisionMap U Kᶜ) L m),
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom]
  refine Eq.trans ?_ (twistedHomologyMap_naturality (excisionMap U Kᶜ) L φ.hom m).symm
  -- The restriction of `φ` to `U`, transported along the equation of the ambient map of the
  -- excision inclusion with the inclusion of `U`, is the pullback of `φ` along the excision map;
  -- `congr` sees this.
  congr 2

/-- **Changing the coefficients near a set respects composites.** The isomorphism induced by a
composite `e ≪≫ e'` of identifications on `U` is the composite of the isomorphisms induced by `e`
and by `e'`. -/
lemma twistedHomologyComplIsoOfRestrictIso_trans
    {L'' : LocalCoefficientSystem.{u, v, max v w} R X} (hU : IsOpen U) (hKU : closure K ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (e' : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L' ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L'')
    (m : ℕ) :
    twistedHomologyComplIsoOfRestrictIso hU hKU (e ≪≫ e') m =
      twistedHomologyComplIsoOfRestrictIso hU hKU e m ≪≫
        twistedHomologyComplIsoOfRestrictIso hU hKU e' m := by
  have := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU hKU m
  ext : 1
  rw [Iso.trans_hom, ← cancel_epi (twistedHomologyMap (excisionMap U Kᶜ) L m),
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom,
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom_assoc,
    twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom,
    ← twistedHomologyCoefficientMap_comp_assoc]
  congr 2

variable (K) in
/-- The inclusion `(U', U' ∖ K) ⟶ (U, U ∖ K)` for `U' ⊆ U`, written out so that its ambient
component is the inclusion `U' → U` up to unfolding, as the fibres of pulled-back systems
require. -/
private def interPairInclusion {U' : Set X} (hUU : U' ⊆ U) : interPair U' Kᶜ ⟶ interPair U Kᶜ :=
  ofHom (TopCat.ofHom ⟨Set.inclusion hUU, continuous_inclusion hUU⟩)
    (TopCat.ofHom ⟨fun z ↦ ⟨Set.inclusion hUU z.val, z.property⟩, by fun_prop⟩) (by ext; rfl)

variable (K) in
private lemma interPairInclusion_comp_excisionMap {U' : Set X} (hUU : U' ⊆ U) :
    interPairInclusion K hUU ≫ excisionMap U Kᶜ = excisionMap U' Kᶜ := by
  ext : 2 <;> rfl

/-- On `(U', U' ∖ K)`, changing the coefficients along `e'` is changing them along the pullback of
`e` by the inclusion into `(U, U ∖ K)`, when `e` and `e'` agree on every fibre. -/
private lemma twistedHomologyCoefficientMap_interPairInclusion {U' : Set X} (hUU : U' ⊆ U)
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (e' : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L')
    (he : ∀ y : TopCat.of U', e'.hom.app (FundamentalGroupoid.mk y) =
      e.hom.app (FundamentalGroupoid.mk ⟨y.val, hUU y.property⟩))
    (m : ℕ) :
    (interPair U' Kᶜ).twistedHomologyCoefficientMap
        ((fstPullbackCompIso (interPairInclusion K hUU) (excisionMap U Kᶜ) L).inv ≫
          eqToHom (congrArg (fun h ↦ (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L)
            (interPairInclusion_comp_excisionMap K hUU))) m ≫
      (interPair U' Kᶜ).twistedHomologyCoefficientMap
        (eqToHom (pullback_obj_fst_excisionMap U' Kᶜ L) ≫ e'.hom ≫
          eqToHom (pullback_obj_fst_excisionMap U' Kᶜ L').symm) m =
    (interPair U' Kᶜ).twistedHomologyCoefficientMap
        ((LocalCoefficientSystem.pullback (Hom.fst (interPairInclusion K hUU)).hom).map
          (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L) ≫ e.hom ≫
            eqToHom (pullback_obj_fst_excisionMap U Kᶜ L').symm)) m ≫
      (interPair U' Kᶜ).twistedHomologyCoefficientMap
        ((fstPullbackCompIso (interPairInclusion K hUU) (excisionMap U Kᶜ) L').inv ≫
          eqToHom (congrArg (fun h ↦ (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L')
            (interPairInclusion_comp_excisionMap K hUU))) m := by
  rw [← twistedHomologyCoefficientMap_comp, ← twistedHomologyCoefficientMap_comp]
  congr 1
  ext y : 2
  simp only [NatTrans.comp_app, eqToHom_app]
  -- As in `twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom`, the
  -- ambient spaces here are `U'`, `U` and `X` only up to unfolding `TopPair.interPair` and
  -- `TopPair.ofSubset`. So the goal is not type-correct at the transparency used by `rw` and
  -- `simp`, and the components are rewritten with `erw`. Then both sides are `e.hom` at the image
  -- of `y` between `eqToHom`s and identities of definitionally equal fibres, identified by `rfl`.
  erw [he, fstPullbackCompIso_inv_app, fstPullbackCompIso_inv_app]
  rfl

/-- **Changing the coefficients near a set does not depend on the neighbourhood.** Let `U' ⊆ U` be
open with the closure of `K` in `U'`, let `e` identify `L` and `L'` on `U`, and let `e'` identify
them on `U'` with the same component as `e` at every point of `U'`. Then `e` and `e'` induce the
same isomorphism `Hₘ(X, X ∖ K; L) ≅ Hₘ(X, X ∖ K; L')`. -/
lemma twistedHomologyComplIsoOfRestrictIso_eq_of_subset {U' : Set X} (hU : IsOpen U)
    (hU' : IsOpen U') (hUU : U' ⊆ U) (hKU' : closure K ⊆ U')
    (e : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U, X))).obj L')
    (e' : (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L ≅
      (pullback (R := R) (⟨Subtype.val, continuous_subtypeVal⟩ : C(TopCat.of U', X))).obj L')
    (he : ∀ y : TopCat.of U', e'.hom.app (FundamentalGroupoid.mk y) =
      e.hom.app (FundamentalGroupoid.mk ⟨y.val, hUU y.property⟩))
    (m : ℕ) :
    twistedHomologyComplIsoOfRestrictIso hU' hKU' e' m =
      twistedHomologyComplIsoOfRestrictIso hU (hKU'.trans hUU) e m := by
  let f := interPairInclusion K hUU
  have hfac := interPairInclusion_comp_excisionMap K hUU
  have h₁ := twistedHomologyMap_comp_of_comp_eq f (excisionMap U Kᶜ) (K := L) hfac m
  have h₁' := twistedHomologyMap_comp_of_comp_eq f (excisionMap U Kᶜ) (K := L') hfac m
  have hU'sq := twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU' hKU' e' m
  have hUsq := twistedHomologyMap_excisionMap_comp_twistedHomologyComplIsoOfRestrictIso_hom
    hU (hKU'.trans hUU) e m
  have hnat := twistedHomologyMap_naturality f
    ((LocalCoefficientSystem.pullback (Hom.fst (excisionMap U Kᶜ)).hom).obj L)
    (eqToHom (pullback_obj_fst_excisionMap U Kᶜ L) ≫ e.hom ≫
      eqToHom (pullback_obj_fst_excisionMap U Kᶜ L').symm) m
  have hcoeff := twistedHomologyCoefficientMap_interPairInclusion (K := K) hUU e e' he m
  have := isIso_twistedHomologyMap_excisionMap_of_closure_subset L hU' hKU' m
  ext : 1
  rw [← cancel_epi (twistedHomologyMap (excisionMap U' Kᶜ) L m)]
  refine hU'sq.trans ?_
  rw [← cancel_epi ((interPair U' Kᶜ).twistedHomologyCoefficientMap
      ((fstPullbackCompIso f (excisionMap U Kᶜ) L).inv ≫ eqToHom (congrArg (fun h ↦
        (LocalCoefficientSystem.pullback (Hom.fst h).hom).obj L) hfac)) m)]
  -- Paste the squares: the coefficient changes on `(U', U' ∖ K)` (`hcoeff`), the factorization
  -- of the excision inclusion of `U'` through that of `U` for `L'` (`h₁'`), naturality of the
  -- change of coefficients along `f` (`hnat`), the defining square on `U` (`hUsq`), and the
  -- factorization for `L` (`h₁`).
  rw [reassoc_of% hcoeff, ← h₁', ← reassoc_of% hnat, ← hUsq, reassoc_of% h₁]

end RestrictIso

end TopPair
