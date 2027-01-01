/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Manifold.Boundary.IccPreimage
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.VectorSpace.Family.Chart

/-!
# The solutions along a regular path of Floer data form a manifold with boundary

Let `(K_p, J_p)` be a smooth path of data on the pair of pants `S = ℂ ∖ {0, 1}` with the same ends,
with `p` in an open set `O ⊆ ℝ` that contains `[a, b]`. Consider the pairs `(p, u)` of a parameter
`p ∈ [a, b]` and a Floer pair of pants `u` for the data at `p`, in a compact set `B` and with given
nondegenerate orbits at the ends, as a subspace of `ℝ × C(S, V)`. This space connects the solutions
for the data at `a` with the solutions for the data at `b`.

Suppose that the path is regular: the extended operator `(ξ, μ) ↦ D_{p,u} ξ + μ ∂_p F` is onto at
every solution `(p, u)` with `p ∈ [a, b]`. Suppose moreover that the data at `a` and at `b` are
regular, that is, that `D_{p,u}` itself is onto for `p = a` and `p = b`, and that no solution comes
close to the frontier of `B`. This file proves that the space of solutions is then a topological
manifold with boundary of dimension `ind D_{p,u} + 1`, and that its boundary consists of the
solutions for the data at `a` and for the data at `b`:

* `TauCeti.SymplecticForm.exists_chartedSpace_boundary_floerPairOfPantsFamilySpace_Icc_eq` is the
  statement for the operators on `W^{1,q}`, `2 < q < ∞`, and for data tamed by `ω`;
* `TauCeti.SymplecticForm.exists_chartedSpace_boundary_floerPairOfPantsFamilySpace_Icc_eq_of_sum_eq`
  is the statement for the operators on `W^{1,2}`, for compatible data in a complex inner product
  space. The dimension is given by the Conley–Zehnder indices of the orbits. Regularity is assumed
  at all Floer pairs of pants in `B`, whatever their ends, as in
  `TauCeti.SymplecticForm.exists_path_forall_surjective_floerPairOfPantsExtendedOperator`.

For indices with `ind D_{p,u} = 0` the space is one-dimensional. This is the space used to compare
the counts of the isolated solutions for the data at `a` and at `b`, and thus to show that the
pair-of-pants product does not depend on the data. It need not be compact: a sequence of solutions
can break at the ends of `S`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Theorem 3.1.8, on the parametrized moduli space of a regular
  homotopy as a manifold with boundary.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Tame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℝ → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O : Set ℝ} {L : Puncture → ℝ≥0}
  {y : Puncture → ℝ → V} {a b : ℝ}

variable (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJt : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J p z x))
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
include hO hKH hH hB hJt hJeq hL hnd hKs hKt hJ

/-- **The solutions along a regular path form a manifold with boundary.** Let `(K_p, J_p)`, `p ∈ O`,
be a smooth path of data on `S = ℂ ∖ {0, 1}` with values in `V` and the same ends for all `p`, with
every structure `J_p(z, x)` tamed by `ω` and every `1`-periodic orbit in the compact set `B` of the
Hamiltonians at the ends nondegenerate, and let `[a, b] ⊆ O`, `a < b`. Suppose that the image of
every solution `(p, u)` with ends `y_r` and `p ∈ [a, b]` has its closure in the interior of `B`, and
that, for some `2 < q < ∞`, the linearized operator `D_{p,u}` on `W^{1,q}` is Fredholm of index `n`
and the extended operator is onto. Suppose finally that for `p = a` and `p = b` the operators
`D_{p,u}` are onto.

Then the space of these solutions, as a subspace of `ℝ × C(S, V)`, has an atlas modelled on the
half-space of dimension `n + 1`, and its boundary consists of the solutions with `p = a` or `p = b`.
The atlas is topological: no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_boundary_floerPairOfPantsFamilySpace_Icc_eq (hab : a < b)
    (habO : Icc a b ⊆ O) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞)
    (hconf : ∀ p ∈ Icc a b, ∀ f ∈ ω.floerPairOfPantsSpace (K p) (J p) H B y,
      closure (range f) ⊆ interior B) {n : ℕ}
    (hreg : ∀ p ∈ Icc a b, ∀ w : ℝ × ℝ → V,
      (∃ E, w ∈ ω.floerPairsOfPants (K p) (J p) H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) →
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w).IsFredholm ∧
      Surjective (ω.floerConformalExtendedOperator thricePuncturedSphereReal
        cylindricalWeight q (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w p) ∧
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w).index = n)
    (hend : ∀ p, p = a ∨ p = b → ∀ w : ℝ × ℝ → V,
      (∃ E, w ∈ ω.floerPairsOfPants (K p) (J p) H B E fun r ↦
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)) →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) →
      Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight q
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) w)) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1))
        (ω.floerPairOfPantsFamilySpace K J H B (Icc a b) y),
      (𝓡∂ (n + 1)).boundary (ω.floerPairOfPantsFamilySpace K J H B (Icc a b) y) =
        {f | f.val.1 = a ∨ f.val.1 = b} := by
  -- The space over `O` is known to be locally Euclidean over `[a, b]`.
  have hsub : ω.floerPairOfPantsFamilySpace K J H B (Icc a b) y ⊆
      ω.floerPairOfPantsFamilySpace K J H B O y := fun f hf ↦ by
    rw [mem_floerPairOfPantsFamilySpace] at hf ⊢
    exact ⟨habO hf.1, hf.2⟩
  refine exists_chartedSpace_euclideanHalfSpace_boundary_eq_of_range_eq_preimage_Icc
    (p := fun f : ω.floerPairOfPantsFamilySpace K J H B O y ↦ f.val.1)
    (continuous_fst.comp continuous_subtypeVal) hab (fun f hf ↦ ?_) (fun f hf ↦ ?_)
    (j := inclusion hsub) (.inclusion hsub) ?_
  · have hfs := (mem_floerPairOfPantsFamilySpace.1 f.property).2
    obtain ⟨w, hfw, hw, hwy⟩ := mem_floerPairOfPantsSpace.1 hfs
    have hf' := Ioo_subset_Icc_self hf
    obtain ⟨hFred, hsurj, hn⟩ := hreg _ hf' w hw hwy
    exact exists_openPartialHomeomorph_floerPairOfPantsFamilySpace hO hKH hH hB hJt hJeq hL hnd hKs
      hKt hJ hq hqt f (hconf _ hf' _ hfs) hfw hFred hsurj (by simp [hn])
  · have hfs := (mem_floerPairOfPantsFamilySpace.1 f.property).2
    obtain ⟨w, hfw, hw, hwy⟩ := mem_floerPairOfPantsSpace.1 hfs
    have hf' : f.val.1 ∈ Icc a b := by
      obtain h | h := hf
      · exact ⟨h.ge, h.trans_le hab.le⟩
      · exact ⟨hab.le.trans h.ge, h.le⟩
    obtain ⟨hFred, -, hn⟩ := hreg _ hf' w hw hwy
    obtain ⟨e, he, hev⟩ := exists_openPartialHomeomorph_floerPairOfPantsFamilySpace_snd_eq hO hKH hH
      hB hJt hJeq hL hnd hKs hKt hJ hq hqt f (hconf _ hf' _ hfs) hfw hFred
      (hend _ hf w hw hwy) hn
    -- Make the parameter, translated by its value at `f`, the zeroth coordinate.
    refine ⟨e.transHomeomorph (((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.prodCongr
      (Homeomorph.addRight (-f.val.1))).trans ((Homeomorph.prodComm _ _).trans
        (euclideanFinConsEquiv rfl).toHomeomorph)), he, fun g hg ↦ ?_⟩
    simp [hev g hg, sub_eq_add_neg]
  · rw [range_inclusion]
    exact ext fun f ↦ mem_floerPairOfPantsFamilySpace.trans
      (and_iff_left (mem_floerPairOfPantsFamilySpace.1 f.property).2)

end Tame

section Compatible

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℝ → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O : Set ℝ} {L : Puncture → ℝ≥0}
  {y : Puncture → ℝ → F} {a b : ℝ}

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
  (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
  (hL : ∀ r, LipschitzWith (L r)
    (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
  (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
    (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
    (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
  (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
    ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
include hω hO hKH hH hB hJeq hL hnd hKs hKt hJc hJ

/-- **The solutions along a regular path of compatible data form a manifold with boundary, of
dimension `∑ r, CZ(y_r) - dim_ℂ F + 1`.** Let `(K_p, J_p)`, `p ∈ O`, be a smooth path of data on
`S = ℂ ∖ {0, 1}` with values in a complex inner product space `F`, with `ω = Im ⟪·, ·⟫`, and with
the same ends for all `p`, with every structure `J_p(z, x)` compatible with `ω` and every
`1`-periodic orbit in the compact set `B` of the Hamiltonians at the ends nondegenerate. Let
`[a, b] ⊆ O`, `a < b`, and let `y_r` be orbits of the end Hamiltonians `H'_r`, with
`∑ r, CZ(y_r) = dim_ℂ F + n`. Suppose that the image of every solution `(p, u)` with ends `y_r` and
`p ∈ [a, b]` has its closure in the interior of `B`. Suppose that the path is regular: the extended
operator on `W^{1,2}` is onto at every Floer pair of pants in `B` for the data at every
`p ∈ [a, b]`, whatever its energy and its ends. Suppose also that the data at `a` and at `b` are
regular: the linearized operator on `W^{1,2}` is onto at every Floer pair of pants in `B` for these
data. A regular path between data that are regular in this sense is provided by
`TauCeti.SymplecticForm.exists_path_forall_surjective_floerPairOfPantsExtendedOperator`.

Then the space of the solutions with ends `y_r` and `p ∈ [a, b]`, as a subspace of `ℝ × C(S, F)`,
has an atlas modelled on the half-space of dimension `n + 1`, and its boundary consists of the
solutions with `p = a` or `p = b`. The hypothesis `hHs` follows from the smoothness of the
perturbation; it is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem exists_chartedSpace_boundary_floerPairOfPantsFamilySpace_Icc_eq_of_sum_eq
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hab : a < b) (habO : Icc a b ⊆ O)
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t) {n : ℕ}
    (hn : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) = Module.finrank ℂ F + n)
    (hconf : ∀ p ∈ Icc a b, ∀ f ∈ ω.floerPairOfPantsSpace (K p) (J p) H B y,
      closure (range f) ⊆ interior B)
    (hreg : ∀ p ∈ Icc a b, ∀ E c, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E c,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    (hend : ∀ p, p = a ∨ p = b → ∀ E c, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E c,
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u)) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1))
        (ω.floerPairOfPantsFamilySpace K J H B (Icc a b) y),
      (𝓡∂ (n + 1)).boundary (ω.floerPairOfPantsFamilySpace K J H B (Icc a b) y) =
        {f | f.val.1 = a ∨ f.val.1 = b} := by
  have hs {p : ℝ} (hp : p ∈ O) :
      MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod hp
  have hJet {p : ℝ} (hp : p ∈ O) (r) := forall_apply_of_forall_positiveEndChart_eq (B := B) ω.Tames
    (fun z hz x _ ↦ (hJc p hp z hz x).tames) (hJeq p hp r)
  have hab' (p : ℝ) (hp : p = a ∨ p = b) : p ∈ O := by
    obtain rfl | rfl := hp
    · exact habO (left_mem_Icc.2 hab.le)
    · exact habO (right_mem_Icc.2 hab.le)
  -- On `W^{1,2}` the operators are Fredholm.
  have hF {p : ℝ} (hp : p ∈ O) {w : ℝ × ℝ → F} {E : ℝ} {c : Puncture → ℝ}
      (hw : w ∈ ω.floerPairsOfPants (K p) (J p) H B E c)
      (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) :=
    (isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω (hKH p hp)
      hH hHs hB (hJeq p hp) hL hnd (hKs.comp_prodMap_prodMk_right (hs hp))
      (hKt.comp_prodMap_prodMk_right (hs hp)) (hJ.comp_prodMap_prodMk_right (hs hp)) (hJc p hp) hw
      hy hwy).1
  refine exists_chartedSpace_boundary_floerPairOfPantsFamilySpace_Icc_eq (q := 4) hO hKH hH hB
    (fun p hp z hz x ↦ (hJc p hp z hz x).tames) hJeq hL hnd hKs hKt hJ hab habO (by norm_num)
    ENNReal.ofNat_ne_top hconf (fun p hp w ⟨E, hw⟩ hwy ↦ ?_) fun p hp w ⟨E, hw⟩ hwy ↦ ?_
  · obtain ⟨hF₄, hi⟩ := isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants
      hω (hKH p (habO hp)) hH hHs hB (hJeq p (habO hp)) hL hnd
      (hKs.comp_prodMap_prodMk_right (hs (habO hp))) (hKt.comp_prodMap_prodMk_right (hs (habO hp)))
      (hJ.comp_prodMap_prodMk_right (hs (habO hp))) (hJc p (habO hp)) hw hy hwy (p := 4)
      (by norm_num) ENNReal.ofNat_ne_top
    exact ⟨hF₄, (surjective_floerConformalExtendedOperator_iff_of_mem_floerPairsOfPants hO (habO hp)
      hKH hH hB (hJet (habO hp)) hJeq hL hnd hKs hKt hJ hw (q := 4) (by norm_num)
      ENNReal.ofNat_ne_top (hF (habO hp) hw hwy)).2 (hreg p hp _ _ w hw), by
      rw [hn, add_sub_cancel_left] at hi
      exact_mod_cast hi⟩
  · have hp' := hab' p hp
    exact (surjective_floerConformalW1pOperator_iff_of_mem_floerPairsOfPants (hKH p hp') hH hB
      (hJet hp') (hJeq p hp') hL hnd (hKs.comp_prodMap_prodMk_right (hs hp'))
      (hKt.comp_prodMap_prodMk_right (hs hp')) (hJ.comp_prodMap_prodMk_right (hs hp')) hw
      (p := 4) (by norm_num) ENNReal.ofNat_ne_top (hF hp' hw hwy)).2 (hend p hp _ _ w hw)

end Compatible

end TauCeti.SymplecticForm
