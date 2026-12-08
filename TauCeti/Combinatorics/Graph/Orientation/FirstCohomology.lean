/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Combinatorics.Graph.Orientation.Harmonic
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph
public import TauCeti.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Map
public import TauCeti.Combinatorics.SimpleGraph.Cohomology.Module

/-!
# Edge cochains of an oriented simple graph and its first cohomology

A simple graph `H` has two cochain models. Its multigraph realization `Graph.ofSimpleGraph H`,
with an orientation `o`, has edge cochains `(Graph.ofSimpleGraph H).edgeSet → A`, the
tail-minus-head differential `Graph.edgeDifferential` and the exact cochains
`Graph.exactCochains`. The graph itself has the dart cochains `SimpleGraph.oneCochains`, the
head-minus-tail coboundary `SimpleGraph.coboundary` and the first cohomology
`SimpleGraph.FirstCohomology`, with coefficients written multiplicatively.

Evaluating a dart cochain on the dart chosen by `o` over each edge identifies the two cochain
modules, preserving values. A cochain on edges is recovered on darts as its value on the chosen
dart and the negative value on the reversed one. Under this identification the differential of a
potential is the negative of its coboundary, so the identity on potentials and the negative of
the identification on cochains form a chain isomorphism. Negation preserves the coboundaries, so
the exact cochains correspond to the coboundaries and the identification descends to a linear
equivalence between edge cochains modulo exact cochains and first cohomology. For positive
rational edge lengths over a field of characteristic zero, every class therefore has a unique
harmonic representative: the harmonic cochains are linearly equivalent to first cohomology, and
the representative of a class is the harmonic projection of any cochain in it.

## Main definitions

* `Graph.Orientation.oneCochainsEquiv`: the value-preserving identification of dart cochains
  with edge cochains.
* `Graph.Orientation.firstCohomologyEquiv`: first cohomology is edge cochains modulo exact
  cochains.
* `Graph.Orientation.harmonicCochainsEquivFirstCohomology`: harmonic cochains represent first
  cohomology.

## Main results

* `Graph.Orientation.oneCochainsEquiv_coboundaryLinear`: the coboundary of a potential is the
  negative of its edge differential.
* `Graph.Orientation.map_range_coboundaryLinear`: the coboundaries correspond to the exact
  cochains.
* `Graph.Orientation.firstCohomologyEquiv_firstCohomologyMap`: the identification commutes with
  changing coefficients along an additive homomorphism.
* `Graph.Orientation.harmonicCochainsEquivFirstCohomology_symm_mkLinear`: the harmonic
  representative of a class is the harmonic projection of a cochain in it.

## References

* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957,
  Definitions 4.1–4.3 and Theorem 4.4.
-/

public section

namespace Graph.Orientation

variable {V : Type*} {H : SimpleGraph V} (o : (Graph.ofSimpleGraph H).Orientation)
  (R A : Type*) [AddCommGroup A]

variable {A} in
/-- The value of an edge cochain on a dart: its value on the edge when the dart is the one chosen
by the orientation, and the negative value when it is the reversed dart. -/
noncomputable def dartValue (c : (Graph.ofSimpleGraph H).edgeSet → A) (d : H.Dart) : A := by
  classical
  exact if d ∈ o.toDartOrientation then c ⟨d.edge, d.edge_mem⟩ else -c ⟨d.edge, d.edge_mem⟩

variable {A} in
/-- On a dart chosen by the orientation, the dart value is the value on its edge. -/
theorem dartValue_of_mem (c : (Graph.ofSimpleGraph H).edgeSet → A) {d : H.Dart}
    (hd : d ∈ o.toDartOrientation) : o.dartValue c d = c ⟨d.edge, d.edge_mem⟩ := by
  simp [dartValue, hd]

variable {A} in
/-- On a dart not chosen by the orientation, the dart value is the negative value on its edge. -/
theorem dartValue_of_notMem (c : (Graph.ofSimpleGraph H).edgeSet → A) {d : H.Dart}
    (hd : d ∉ o.toDartOrientation) : o.dartValue c d = -c ⟨d.edge, d.edge_mem⟩ := by
  simp [dartValue, hd]

variable {A} in
/-- The dart value on the dart chosen over an edge is the value on that edge. -/
@[simp]
theorem dartValue_dart (c : (Graph.ofSimpleGraph H).edgeSet → A)
    (e : (Graph.ofSimpleGraph H).edgeSet) : o.dartValue c (o.dart e) = c e := by
  rw [o.dartValue_of_mem c (o.dart_mem_toDartOrientation e)]
  exact congrArg c (Subtype.ext (o.dart_edge e))

/-- A dart and its reversal lie over the same edge of the multigraph realization. -/
private theorem edge_symm_eq (d : H.Dart) :
    (⟨d.symm.edge, d.symm.edge_mem⟩ : (Graph.ofSimpleGraph H).edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
  Subtype.ext d.edge_symm

variable {A} in
/-- Reversing a dart negates the dart value. -/
@[simp]
theorem dartValue_symm (c : (Graph.ofSimpleGraph H).edgeSet → A) (d : H.Dart) :
    o.dartValue c d.symm = -o.dartValue c d := by
  by_cases hd : d ∈ o.toDartOrientation
  · have hs : d.symm ∉ o.toDartOrientation := fun h ↦ (o.toDartOrientation.symm_mem_iff_notMem
      d).1 h hd
    rw [o.dartValue_of_notMem c hs, o.dartValue_of_mem c hd, edge_symm_eq]
  · have hs : d.symm ∈ o.toDartOrientation := (o.toDartOrientation.symm_mem_iff_notMem d).2 hd
    rw [o.dartValue_of_mem c hs, o.dartValue_of_notMem c hd, edge_symm_eq, neg_neg]

section Semiring

variable [Semiring R] [Module R A]

/-- The **value-preserving identification** of the dart cochains of a simple graph with the edge
cochains of its oriented multigraph realization: a dart cochain is evaluated on the dart chosen
over each edge. The inverse takes the value on the chosen dart and its negative on the reversed
dart. -/
noncomputable def oneCochainsEquiv :
    Additive (H.oneCochains (Multiplicative A)) ≃ₗ[R] ((Graph.ofSimpleGraph H).edgeSet → A) where
  toFun σ e := ((σ.toMul : H.Dart → Multiplicative A) (o.dart e)).toAdd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := .ofMul ⟨fun d ↦ .ofAdd (o.dartValue c d),
    SimpleGraph.mem_oneCochains_iff.2 fun d ↦ by simp⟩
  left_inv σ := by
    ext d
    simp only [toMul_ofMul, toAdd_ofAdd]
    by_cases hd : d ∈ o.toDartOrientation
    · rw [o.dartValue_of_mem _ hd, o.dart_of_mem_toDartOrientation hd]
    · have hs : d.symm ∈ o.toDartOrientation :=
        (o.toDartOrientation.symm_mem_iff_notMem d).2 hd
      rw [o.dartValue_of_notMem _ hd, ← edge_symm_eq, o.dart_of_mem_toDartOrientation hs,
        SimpleGraph.oneCochains_apply_symm, toAdd_inv, neg_neg]
  right_inv c := funext fun e ↦ o.dartValue_dart c e

variable {R A}

/-- The edge cochain of a dart cochain takes on each edge the value on the chosen dart. -/
@[simp]
theorem oneCochainsEquiv_apply (σ : Additive (H.oneCochains (Multiplicative A)))
    (e : (Graph.ofSimpleGraph H).edgeSet) :
    o.oneCochainsEquiv R A σ e = ((σ.toMul : H.Dart → Multiplicative A) (o.dart e)).toAdd :=
  (rfl)

/-- The dart cochain of an edge cochain takes on each dart the dart value. -/
@[simp]
theorem toAdd_oneCochainsEquiv_symm_apply (c : (Graph.ofSimpleGraph H).edgeSet → A)
    (d : H.Dart) :
    ((((o.oneCochainsEquiv R A).symm c).toMul : H.Dart → Multiplicative A) d).toAdd =
      o.dartValue c d :=
  (rfl)

/-- **Chain comparison.** The coboundary of a potential corresponds to the negative of its edge
differential: `SimpleGraph.coboundary` is head minus tail while `Graph.edgeDifferential` is
tail minus head. -/
theorem oneCochainsEquiv_coboundaryLinear (f : V → A) :
    o.oneCochainsEquiv R A (H.coboundaryLinear R A f) =
      -edgeDifferential o.tail o.head (f ∘ Subtype.val) := by
  ext e
  simp only [oneCochainsEquiv_apply, SimpleGraph.coboundaryLinear_apply, toMul_ofMul,
    SimpleGraph.coboundary_apply, toAdd_div, toAdd_ofAdd, Function.comp_apply, dart_snd,
    dart_fst, Pi.neg_apply, edgeDifferential_apply, neg_sub]

/-- The edge differential of a potential corresponds to the coboundary of its negative. -/
theorem oneCochainsEquiv_symm_edgeDifferential (g : (Graph.ofSimpleGraph H).vertexSet → A) :
    (o.oneCochainsEquiv R A).symm (edgeDifferential o.tail o.head g) =
      H.coboundaryLinear R A (-(g ∘ H.ofSimpleGraphVertexEquiv)) := by
  rw [LinearEquiv.symm_apply_eq, oneCochainsEquiv_coboundaryLinear, ← edgeDifferential_neg]
  congr 1
  ext v
  simp only [Function.comp_apply, Pi.neg_apply, neg_neg]
  rw [← H.ofSimpleGraphVertexEquiv_symm_apply v, Equiv.apply_symm_apply]

variable (R A) in
/-- **The coboundaries are the exact cochains.** Under the value-preserving identification the
range of the coboundary is the space of edge differentials. -/
theorem map_range_coboundaryLinear :
    (LinearMap.range (H.coboundaryLinear R A)).map (o.oneCochainsEquiv R A).toLinearMap =
      exactCochains R (A := A) o.tail o.head := by
  ext c
  rw [Submodule.mem_map_equiv, mem_exactCochains_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨-(f ∘ Subtype.val), ?_⟩
    rw [edgeDifferential_neg, ← oneCochainsEquiv_coboundaryLinear (R := R), hf,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨g, rfl⟩
    exact ⟨_, (o.oneCochainsEquiv_symm_edgeDifferential g).symm⟩

/-- The value-preserving identification commutes with changing coefficients along an additive
homomorphism. -/
theorem oneCochainsEquiv_oneCochainsMap {B : Type*} [AddCommGroup B] [Module R B] (φ : A →+ B)
    (σ : Additive (H.oneCochains (Multiplicative A))) :
    o.oneCochainsEquiv R B (.ofMul (H.oneCochainsMap φ.toMultiplicative σ.toMul)) =
      φ ∘ o.oneCochainsEquiv R A σ := by
  ext e
  simp [SimpleGraph.oneCochainsMap_apply]

end Semiring

section Ring

variable [Ring R] [Module R A]

/-- **First cohomology is edge cochains modulo exact cochains.** The value-preserving
identification descends to a linear equivalence between the first cohomology of a simple graph
and the edge cochains of its oriented multigraph realization modulo exact cochains. -/
noncomputable def firstCohomologyEquiv :
    Additive (H.FirstCohomology (Multiplicative A)) ≃ₗ[R]
      ((Graph.ofSimpleGraph H).edgeSet → A) ⧸ exactCochains R (A := A) o.tail o.head :=
  ((SimpleGraph.FirstCohomology.mkLinear H R A).quotKerEquivOfSurjective
      SimpleGraph.FirstCohomology.mkLinear_surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ SimpleGraph.FirstCohomology.ker_mkLinear ≪≫ₗ
    Submodule.Quotient.equiv _ _ (o.oneCochainsEquiv R A) (o.map_range_coboundaryLinear R A)

variable {R A}

/-- The class of a dart cochain corresponds to the class of its edge cochain. -/
@[simp]
theorem firstCohomologyEquiv_mkLinear (σ : Additive (H.oneCochains (Multiplicative A))) :
    o.firstCohomologyEquiv R A (SimpleGraph.FirstCohomology.mkLinear H R A σ) =
      Submodule.Quotient.mk (o.oneCochainsEquiv R A σ) := by
  simp only [firstCohomologyEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]

/-- The class of an edge cochain corresponds to the class of its dart cochain. -/
@[simp]
theorem firstCohomologyEquiv_symm_mk (c : (Graph.ofSimpleGraph H).edgeSet → A) :
    (o.firstCohomologyEquiv R A).symm (Submodule.Quotient.mk c) =
      SimpleGraph.FirstCohomology.mkLinear H R A ((o.oneCochainsEquiv R A).symm c) := by
  rw [LinearEquiv.symm_apply_eq, firstCohomologyEquiv_mkLinear, LinearEquiv.apply_symm_apply]

/-- Two dart cochains have the same class exactly when their edge cochains differ by an exact
cochain. -/
theorem mkLinear_eq_mkLinear_iff_sub_mem_exactCochains
    {σ τ : Additive (H.oneCochains (Multiplicative A))} :
    SimpleGraph.FirstCohomology.mkLinear H R A σ = SimpleGraph.FirstCohomology.mkLinear H R A τ ↔
      o.oneCochainsEquiv R A σ - o.oneCochainsEquiv R A τ ∈ exactCochains R o.tail o.head := by
  rw [← (o.firstCohomologyEquiv R A).injective.eq_iff, firstCohomologyEquiv_mkLinear,
    firstCohomologyEquiv_mkLinear, Submodule.Quotient.eq]

/-- The value-preserving identification commutes with changing coefficients along an additive
homomorphism on first cohomology: the image of the class of a dart cochain corresponds to the
class of the image of its edge cochain. -/
@[simp]
theorem firstCohomologyEquiv_firstCohomologyMap {B : Type*} [AddCommGroup B] [Module R B]
    (φ : A →+ B) (σ : Additive (H.oneCochains (Multiplicative A))) :
    o.firstCohomologyEquiv R B (.ofMul (H.firstCohomologyMap φ.toMultiplicative
        (SimpleGraph.FirstCohomology.mkLinear H R A σ).toMul)) =
      Submodule.Quotient.mk (φ ∘ o.oneCochainsEquiv R A σ) := by
  rw [SimpleGraph.FirstCohomology.mkLinear_apply, toMul_ofMul, SimpleGraph.firstCohomologyMap_mk,
    ← toMul_ofMul (H.oneCochainsMap _ _), ← SimpleGraph.FirstCohomology.mkLinear_apply (R := R),
    firstCohomologyEquiv_mkLinear, oneCochainsEquiv_oneCochainsMap]

end Ring

section Harmonic

variable (K : Type*) [Field K] [CharZero K] [Fintype (Graph.ofSimpleGraph H).edgeSet]
  (length : (Graph.ofSimpleGraph H).edgeSet → ℚ) (hpos : ∀ e, 0 < length e)

/-- **Harmonic representatives.** For positive rational edge lengths and coefficients in a field
of characteristic zero, sending a harmonic edge cochain to the class of its dart cochain is a
linear equivalence onto the first cohomology of the simple graph. -/
noncomputable def harmonicCochainsEquivFirstCohomology :
    harmonicCochains K o.tail o.head length ≃ₗ[K]
      Additive (H.FirstCohomology (Multiplicative K)) :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_harmonic_exact K o.tail o.head length hpos).symm
    ).symm ≪≫ₗ (o.firstCohomologyEquiv K K).symm

/-- A harmonic cochain is sent to the class of its dart cochain. -/
@[simp]
theorem harmonicCochainsEquivFirstCohomology_apply (h : harmonicCochains K o.tail o.head length) :
    o.harmonicCochainsEquivFirstCohomology K length hpos h =
      SimpleGraph.FirstCohomology.mkLinear H K K ((o.oneCochainsEquiv K K).symm h) := by
  rw [harmonicCochainsEquivFirstCohomology, LinearEquiv.trans_apply,
    (LinearEquiv.symm_apply_eq _).2 (Submodule.quotientEquivOfIsCompl_apply_mk_right _ h).symm,
    firstCohomologyEquiv_symm_mk]

/-- The harmonic representative of the class of a dart cochain is the harmonic projection of its
edge cochain. -/
@[simp]
theorem harmonicCochainsEquivFirstCohomology_symm_mkLinear
    (σ : Additive (H.oneCochains (Multiplicative K))) :
    (o.harmonicCochainsEquivFirstCohomology K length hpos).symm
        (SimpleGraph.FirstCohomology.mkLinear H K K σ) =
      harmonicProjectionOnto K o.tail o.head length hpos (o.oneCochainsEquiv K K σ) := by
  rw [LinearEquiv.symm_apply_eq, harmonicCochainsEquivFirstCohomology_apply,
    o.mkLinear_eq_mkLinear_iff_sub_mem_exactCochains, LinearEquiv.apply_symm_apply]
  exact sub_harmonicProjectionOnto_mem_exact K o.tail o.head length hpos _

end Harmonic

end Graph.Orientation
