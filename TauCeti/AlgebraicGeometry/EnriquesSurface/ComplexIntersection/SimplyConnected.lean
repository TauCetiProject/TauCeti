/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.HypersurfaceSection
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.Topology.Category.TopCat.ZerothHomotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic

import TauCeti.AlgebraicTopology.Homotopy.Relative.ConnectedMap
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Simple connectivity of the Enriques K3 cover

The first zero, one, two, and three equations of the landed family of Enriques quadrics cut out
successive smooth closed submanifolds in native complex projective five-space. At a nonzero
solution of the first two equations there are at least three nonzero coordinates, and at a
nonzero solution of the first equation there are at least two. The selected columns of each
prefix Jacobian are a Vandermonde matrix scaled by nonzero coordinate factors. The rank at
a solution of all three equations is the landed rank theorem for the Enriques family.

Each degree-two section is transverse. The transverse hypersurface Lefschetz theorem uses
the Veronese map to put the section in a coordinate hyperplane and a tubular neighbourhood
to apply the high-index Morse argument to its actual complement. The parent dimensions
are five, four and three. The vanishing of the relative second homotopy group, including
in dimension three, gives injectivity on the fundamental group. The inclusions also
induce bijections on path components. The homeomorphism from the Hopf model of complex
projective space transfers simple connectivity to this chain of subtypes.

## Main results

* `TauCeti.enriquesPrefixInclusion_isNConnected`: each actual prefix inclusion is 2-connected.
* `TauCeti.bijective_fundamentalGroupMap_enriquesPrefixInclusion`: the induced map on fundamental
  groups is bijective at each inherited basepoint.
* `TauCeti.instSimplyConnectedSpaceEnriquesZeroSet`: the actual common zero locus is simply
  connected.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press,
  1963, §7, Corollary 7.3 and Theorem 7.4, pp. 41–42.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, arXiv:1412.7744v2, §4, p. 12.
-/

public section

open Function Matrix MvPolynomial Set Topology
open scoped ContDiff ContinuousMap Finset LinearAlgebra.Projectivization Manifold Topology.Homotopy

namespace TauCeti

private noncomputable def enriquesPrefix {k : ℕ} (hk : k ≤ 3) :
    Fin k → MvPolynomial (Fin 6) ℂ :=
  fun j ↦ enriquesQuadric (j.castLE hk)

private theorem enriquesPrefix_homogeneous {k : ℕ} (hk : k ≤ 3) (j : Fin k) :
    (enriquesPrefix hk j).IsHomogeneous 2 :=
  isHomogeneous_enriquesQuadric _

/-- Each Enriques equation is nonzero, as evaluation at the first coordinate vector gives one. -/
theorem enriquesQuadric_ne_zero (j : Fin 3) : enriquesQuadric j ≠ 0 := by
  intro h
  have hv := eval_enriquesQuadric (Pi.single (0 : Fin 6) (1 : ℂ)) j
  rw [h, map_zero] at hv
  simp [Pi.single_apply] at hv

private theorem enriquesPrefix_card_support {k : ℕ} (hk : k ≤ 3) {v : Fin 6 → ℂ}
    (hv : v ≠ 0) (hz : ∀ j, eval v (enriquesPrefix hk j) = 0) :
    k < #{i | v i ≠ 0} := by
  classical
  let s : Finset (Fin 6) := Finset.univ.filter fun i ↦ v i ≠ 0
  by_contra! hs
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hnode : Injective (fun i : Fin 6 ↦ (i.val + 1 : ℂ)) :=
    (add_left_injective 1).comp (Nat.cast_injective.comp Fin.val_injective)
  obtain ⟨j, hj, hsum⟩ := exists_lt_card_sum_mul_pow_ne_zero (s := s) (w := fun i ↦ v i ^ 2)
    hnode.injOn ⟨i, by simpa [s] using hi, pow_ne_zero 2 hi⟩
  have hz' := hz ⟨j, hj.trans_le hs⟩
  change eval v (enriquesQuadric ⟨j, (hj.trans_le hs).trans_le hk⟩) = 0 at hz'
  rw [eval_enriquesQuadric] at hz'
  apply hsum
  calc
    ∑ i ∈ s, v i ^ 2 * (i.val + 1 : ℂ) ^ j =
        ∑ i ∈ s, (i.val + 1 : ℂ) ^ j * v i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i, (i.val + 1 : ℂ) ^ j * v i ^ 2 :=
      Finset.sum_subset (Finset.subset_univ s) fun i _ hi' ↦ by
        have : v i = 0 := by simpa [s] using hi'
        simp [this]
    _ = 0 := hz'

private theorem enriquesPrefix_rank {k : ℕ} (hk : k ≤ 3) {v : Fin 6 → ℂ}
    (hv : v ≠ 0) (hz : ∀ j, eval v (enriquesPrefix hk j) = 0) :
    Surjective (jacobiMatrixAt (enriquesPrefix hk) v).mulVec := by
  classical
  by_cases h : k = 3
  · subst k
    exact mulVec_surjective_jacobiMatrixAt_enriquesQuadric hv hz
  have hc := enriquesPrefix_card_support hk hv hz
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hc.le
  let e : Fin k ≃ t := (t.equivFinOfCardEq htc).symm
  have hvₑ (j : Fin k) : v (e j) ≠ 0 := by simpa using ht (e j).property
  have hnode : Injective (fun i : Fin 6 ↦ (i.val + 1 : ℂ)) :=
    (add_left_injective 1).comp (Nat.cast_injective.comp Fin.val_injective)
  refine LinearIndependent.mulVec_surjective (Fintype.linearIndependent_iff.mpr fun c hc' ↦ ?_)
  refine congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (f := fun j ↦ ((e j : Fin 6).val + 1 : ℂ))
    (hnode.comp (Subtype.val_injective.comp e.injective)) fun j ↦ ?_)
  have hj := congrFun hc' (e j)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, jacobiMatrixAt_apply,
    enriquesPrefix, eval_pderiv_enriquesQuadric, Fin.val_castLE, smul_eq_mul, Pi.zero_apply] at hj
  have h' : (2 * v (e j)) * ∑ i, c i * ((e j : Fin 6).val + 1 : ℂ) ^ (i : ℕ) = 0 := by
    rw [← hj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero two_ne_zero (hvₑ j))

private theorem enriquesPrefix_rank_rep {k : ℕ} (hk : k ≤ 3)
    (L : ℙ ℂ (Fin 6 → ℂ)) (hL : L ∈ complexProjectiveZeroLocus (enriquesPrefix hk)) :
    Surjective (jacobiMatrixAt (enriquesPrefix hk) L.rep).mulVec :=
  enriquesPrefix_rank hk L.rep_ne_zero
    ((mem_complexProjectiveZeroLocus_iff_eval_rep (enriquesPrefix_homogeneous hk) L).mp hL)

/-- The Enriques cover contains the line of a vector with squared coordinates
`(-1, 3, -3, 1, 0, 0)`. -/
theorem enriquesZeroSet_nonempty : enriquesZeroSet.Nonempty := by
  let w : Fin 6 → ℂ := ![-1, 3, -3, 1, 0, 0]
  let v : Fin 6 → ℂ := fun i ↦ Complex.sqrt (w i)
  have hv : v ≠ 0 := by
    intro h
    have h₃ : v 3 = 0 := congrFun h 3
    have hsq : v 3 ^ 2 = 1 := Complex.sq_sqrt (w 3)
    rw [h₃] at hsq
    norm_num at hsq
  refine ⟨Projectivization.mk ℂ v hv, (mk_mem_enriquesZeroSet_iff v hv).2 fun j ↦ ?_⟩
  rw [eval_enriquesQuadric]
  simp only [v, Complex.sq_sqrt]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, w]


/-- The projective common zero set of the first `k` Enriques quadrics. -/
noncomputable def enriquesPrefixZeroSet (k : ℕ) (hk : k ≤ 3) : Set (ℙ ℂ (Fin 6 → ℂ)) :=
  complexProjectiveZeroLocus (enriquesPrefix hk)

/-- The empty prefix is all of the native projective five-space. -/
@[simp]
theorem enriquesPrefixZeroSet_zero : enriquesPrefixZeroSet 0 (by decide) = univ := by
  ext L
  simp [enriquesPrefixZeroSet]

/-- The full prefix is the landed Enriques zero set. -/
@[simp]
theorem enriquesPrefixZeroSet_three : enriquesPrefixZeroSet 3 (by decide) = enriquesZeroSet := by
  rw [enriquesZeroSet_eq]
  unfold enriquesPrefixZeroSet
  congr 1

/-- An additional Enriques equation cuts out a subset of the previous prefix. -/
theorem enriquesPrefixZeroSet_succ_subset (k : ℕ) (hk : k + 1 ≤ 3) :
    enriquesPrefixZeroSet (k + 1) hk ⊆ enriquesPrefixZeroSet k (Nat.le_of_succ_le hk) :=
  complexProjectiveZeroLocus_subset_comp (enriquesPrefix hk) Fin.castSucc

/-- The actual inclusion from the next Enriques section into its parent. -/
noncomputable def enriquesPrefixInclusion (k : ℕ) (hk : k + 1 ≤ 3) :
    C(enriquesPrefixZeroSet (k + 1) hk, enriquesPrefixZeroSet k (Nat.le_of_succ_le hk)) :=
  ContinuousMap.inclusion (enriquesPrefixZeroSet_succ_subset k hk)

/-- The inclusion sends each section point to the same projective line in its parent. -/
@[simp]
theorem coe_enriquesPrefixInclusion_apply (k : ℕ) (hk : k + 1 ≤ 3)
    (x : enriquesPrefixZeroSet (k + 1) hk) :
    (enriquesPrefixInclusion k hk x : ℙ ℂ (Fin 6 → ℂ)) = x := by
  unfold enriquesPrefixInclusion
  rfl

/-- The complex manifold atlas of a prefix, coming from its exact homogeneous equations. The
nonempty prefixes have model dimensions four, three and two. -/
@[instance_reducible]
noncomputable def enriquesPrefixChartedSpace (k : ℕ) (hk : k ≤ 3) :
    ChartedSpace (Fin (5 - Fintype.card (Fin k)) → ℂ) (enriquesPrefixZeroSet k hk) :=
  complexProjectiveZeroLocusChartedSpace (n := 5) (enriquesPrefix_homogeneous hk)
    isOpen_univ (inter_univ _).symm (enriquesPrefix_rank_rep hk)

/-- The atlas on each prefix makes it a complex manifold. -/
theorem isManifold_enriquesPrefix (k : ℕ) (hk : k ≤ 3) :
    letI := enriquesPrefixChartedSpace k hk
    IsManifold 𝓘(ℂ, Fin (5 - Fintype.card (Fin k)) → ℂ) ∞ (enriquesPrefixZeroSet k hk) :=
  isManifold_complexProjectiveZeroLocus (n := 5) (enriquesPrefix_homogeneous hk)
    isOpen_univ (inter_univ _).symm (enriquesPrefix_rank_rep hk) ∞

/-- The prefix is embedded in projective five-space by its subtype map. -/
theorem isSmoothEmbedding_enriquesPrefix (k : ℕ) (hk : k ≤ 3) :
    letI := enriquesPrefixChartedSpace k hk
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (5 - Fintype.card (Fin k)) → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ∞
      (Subtype.val : enriquesPrefixZeroSet k hk → ℙ ℂ (Fin 6 → ℂ)) :=
  isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus (n := 5)
    (enriquesPrefix_homogeneous hk) isOpen_univ (inter_univ _).symm (enriquesPrefix_rank_rep hk) ∞

private theorem isSmoothEmbedding_enriques_inclusion
    {m n : ℕ} {A B : Set (ℙ ℂ (Fin 6 → ℂ))}
    [ChartedSpace (Fin m → ℂ) A] [ChartedSpace (Fin n → ℂ) B]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ A] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ B] (h : A ⊆ B)
    (hA : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ∞
      (Subtype.val : A → ℙ ℂ (Fin 6 → ℂ)))
    (hB : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ∞
      (Subtype.val : B → ℙ ℂ (Fin 6 → ℂ))) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (Set.inclusion h) :=
  ⟨hB.isImmersion_of_isImmersion_comp (by simp) hA.isImmersion, IsEmbedding.inclusion h⟩

/-- With the inherited zero-locus atlases the inclusion of a section in its parent is a smooth
embedding. Composing with the parent's embedding gives the child's embedding in projective
five-space. -/
theorem isSmoothEmbedding_enriquesPrefixInclusion (k : ℕ) (hk : k + 1 ≤ 3) :
    letI := enriquesPrefixChartedSpace k (Nat.le_of_succ_le hk)
    letI := enriquesPrefixChartedSpace (k + 1) hk
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (5 - Fintype.card (Fin (k + 1))) → ℂ)
      𝓘(ℂ, Fin (5 - Fintype.card (Fin k)) → ℂ) ∞ (enriquesPrefixInclusion k hk) := by
  let := enriquesPrefixChartedSpace k (Nat.le_of_succ_le hk)
  let := enriquesPrefixChartedSpace (k + 1) hk
  have := isManifold_enriquesPrefix k (Nat.le_of_succ_le hk)
  have := isManifold_enriquesPrefix (k + 1) hk
  exact isSmoothEmbedding_enriques_inclusion (enriquesPrefixZeroSet_succ_subset k hk)
    (isSmoothEmbedding_enriquesPrefix (k + 1) hk)
    (isSmoothEmbedding_enriquesPrefix k (Nat.le_of_succ_le hk))

/-- The ordering that appends the next equation after the previous prefix. -/
private def enriquesAppendIndex (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

private theorem enriquesPrefix_sumElim {k : ℕ} (hk : k + 1 ≤ 3) :
    Sum.elim (enriquesPrefix (Nat.le_of_succ_le hk))
        (fun _ : Unit ↦ enriquesQuadric ⟨k, by omega⟩) =
      enriquesPrefix hk ∘ enriquesAppendIndex k := by
  funext j
  rcases j with j | ⟨⟩ <;> rfl

private theorem enriquesPrefix_succ_eq_inter {k : ℕ} (hk : k + 1 ≤ 3) :
    enriquesPrefixZeroSet (k + 1) hk =
      enriquesPrefixZeroSet k (Nat.le_of_succ_le hk) ∩
        complexProjectiveZeroLocus (fun _ : Unit ↦ enriquesQuadric ⟨k, by omega⟩) := by
  unfold enriquesPrefixZeroSet
  rw [← complexProjectiveZeroLocus_sumElim, enriquesPrefix_sumElim hk]
  exact (complexProjectiveZeroLocus_comp_of_surjective _ (enriquesAppendIndex k).surjective).symm

private theorem enriquesPrefix_sumElim_rank {k : ℕ} (hk : k + 1 ≤ 3) :
    ∀ L ∈ complexProjectiveZeroLocus (Sum.elim (enriquesPrefix (Nat.le_of_succ_le hk))
        (fun _ : Unit ↦ enriquesQuadric ⟨k, by omega⟩)),
      Surjective (jacobiMatrixAt (Sum.elim (enriquesPrefix (Nat.le_of_succ_le hk))
        (fun _ : Unit ↦ enriquesQuadric ⟨k, by omega⟩)) L.rep).mulVec := by
  rw [enriquesPrefix_sumElim hk,
    complexProjectiveZeroLocus_comp_of_surjective _ (enriquesAppendIndex k).surjective]
  intro L hL y
  let e := enriquesAppendIndex k
  obtain ⟨w, hw⟩ := enriquesPrefix_rank_rep hk L hL (y ∘ e.symm)
  refine ⟨w, funext fun i ↦ ?_⟩
  simpa only [Matrix.mulVec, dotProduct, jacobiMatrixAt_apply, Function.comp_apply,
    Equiv.symm_apply_apply] using congrFun hw (e i)

/-- **Successive Enriques sections have 2-connected inclusions.** The relative Lefschetz range
covers both degrees one and two in all three parent dimensions. The section in the parent
is identified with the next projective prefix by a homeomorphism that fixes every projective line. -/
theorem enriquesPrefixInclusion_isNConnected (k : ℕ) (hk : k + 1 ≤ 3) :
    (enriquesPrefixInclusion k hk).IsNConnected 2 := by
  let p := enriquesPrefix (Nat.le_of_succ_le hk)
  let g := enriquesQuadric ⟨k, by omega⟩
  let X := enriquesPrefixZeroSet k (Nat.le_of_succ_le hk)
  let Y := enriquesPrefixZeroSet (k + 1) hk
  let B : Set X := {x | (x : ℙ ℂ (Fin 6 → ℂ)) ∈ complexProjectiveZeroLocus (fun _ : Unit ↦ g)}
  have hp : ∀ j, (p j).IsHomogeneous 2 := enriquesPrefix_homogeneous _
  have hg : g.IsHomogeneous 2 := isHomogeneous_enriquesQuadric _
  have hX (L) (hL : L ∈ X) (_ : L ∉ complexProjectiveZeroLocus (fun _ : Unit ↦ g)) :
      Surjective (jacobiMatrixAt p L.rep).mulVec := enriquesPrefix_rank_rep _ L hL
  have htrans := enriquesPrefix_sumElim_rank hk
  have hB : (ContinuousMap.subtypeVal B).IsNConnected 2 := by
    apply ContinuousMap.isNConnected_subtypeVal_iff.2
    refine ⟨fun x ↦ ?_, fun j hj b ↦ ?_⟩
    · have hd : 0 < 5 - Fintype.card (Fin k) := by simp; omega
      obtain ⟨b, hb⟩ := exists_joined_complexProjectiveZeroLocus_hypersurface
        hp hg (by decide) hX htrans hd x
      exact ⟨b.val, b.property, hb.symm⟩
    · have hd : Nat.card (Fin j) + 1 < 5 - Fintype.card (Fin k) := by simp; omega
      exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_hypersurface
        hp hg (by decide) hX htrans hd b
  have hpre : (Subtype.val ⁻¹' Y : Set X) = B := by
    ext x
    change (x : ℙ ℂ (Fin 6 → ℂ)) ∈ Y ↔
      (x : ℙ ℂ (Fin 6 → ℂ)) ∈ complexProjectiveZeroLocus (fun _ : Unit ↦ g)
    rw [show Y = _ from enriquesPrefix_succ_eq_inter hk, mem_inter_iff]
    exact and_iff_right x.property
  let e : Y ≃ₜ B := (Homeomorph.Set.preimageVal
    (enriquesPrefixZeroSet_succ_subset k hk)).symm.trans (Homeomorph.setCongr hpre)
  have hcomp : enriquesPrefixInclusion k hk = (ContinuousMap.subtypeVal B).comp e.toContinuousMap :=
    ContinuousMap.ext fun x ↦ Subtype.ext (by simp [e])
  rw [hcomp, e.isWeakHomotopyEquivalence.isNConnected_comp_iff']
  exact hB

private noncomputable def enriquesPrefixZeroHomeomorph :
    enriquesPrefixZeroSet 0 (by decide) ≃ₜ ℙ ℂ (Fin 6 → ℂ) :=
  (Homeomorph.setCongr enriquesPrefixZeroSet_zero).trans (Homeomorph.Set.univ _)

/-- The first quadric embeds 2-connectedly in the ambient native projective space. -/
theorem enriquesFirstSection_isNConnected :
    (ContinuousMap.subtypeVal (enriquesPrefixZeroSet 1 (by decide))).IsNConnected 2 := by
  have heq : ContinuousMap.subtypeVal (enriquesPrefixZeroSet 1 (by decide)) =
      enriquesPrefixZeroHomeomorph.toContinuousMap.comp
        (enriquesPrefixInclusion 0 (by decide)) :=
    ContinuousMap.ext fun _ ↦ rfl
  rw [heq, enriquesPrefixZeroHomeomorph.isWeakHomotopyEquivalence.isNConnected_comp_iff]
  exact enriquesPrefixInclusion_isNConnected 0 (by decide)

private theorem enriquesZeroSet_subset_secondSection :
    enriquesZeroSet ⊆ enriquesPrefixZeroSet 2 (by decide) :=
  enriquesPrefixZeroSet_three ▸ enriquesPrefixZeroSet_succ_subset 2 (by decide)

/-- The actual inclusion of the landed Enriques zero set in the first two quadrics. -/
noncomputable def enriquesZeroSetInclusion :
    C(enriquesZeroSet, enriquesPrefixZeroSet 2 (by decide)) :=
  ContinuousMap.inclusion enriquesZeroSet_subset_secondSection

/-- The landed Enriques zero set has the subspace topology in its parent section. -/
theorem isEmbedding_enriquesZeroSetInclusion : IsEmbedding enriquesZeroSetInclusion :=
  IsEmbedding.inclusion enriquesZeroSet_subset_secondSection

/-- The native atlas on the landed three-quadric zero set. -/
@[instance_reducible]
noncomputable def enriquesZeroSetChartedSpace :
    ChartedSpace (Fin (5 - Fintype.card (Fin 3)) → ℂ) enriquesZeroSet :=
  complexProjectiveZeroLocusChartedSpace (n := 5) isHomogeneous_enriquesQuadric isOpen_univ
    (enriquesZeroSet_eq.trans (inter_univ _).symm)
    (fun _ hx ↦ mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet hx)

/-- The landed zero set embeds smoothly in the first two quadrics with the native
zero-locus atlases. -/
theorem isSmoothEmbedding_enriquesZeroSetInclusion :
    letI := enriquesPrefixChartedSpace 2 (by decide)
    letI := enriquesZeroSetChartedSpace
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (5 - Fintype.card (Fin 3)) → ℂ)
      𝓘(ℂ, Fin (5 - Fintype.card (Fin 2)) → ℂ) ∞ enriquesZeroSetInclusion := by
  let := enriquesPrefixChartedSpace 2 (by decide)
  let := enriquesZeroSetChartedSpace
  have := isManifold_enriquesPrefix 2 (by decide)
  have hrank (x) (hx : x ∈ enriquesZeroSet) :=
    mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet hx
  have hs := enriquesZeroSet_eq.trans (inter_univ _).symm
  have := isManifold_complexProjectiveZeroLocus (n := 5) isHomogeneous_enriquesQuadric
    isOpen_univ hs hrank ∞
  exact isSmoothEmbedding_enriques_inclusion enriquesZeroSet_subset_secondSection
    (isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus (n := 5)
      isHomogeneous_enriquesQuadric isOpen_univ hs hrank ∞)
    (isSmoothEmbedding_enriquesPrefix 2 (by decide))

/-- The last inclusion is 2-connected at the basepoints of the actual Enriques zero set. -/
theorem enriquesZeroSetInclusion_isNConnected : enriquesZeroSetInclusion.IsNConnected 2 := by
  let e := Homeomorph.setCongr enriquesPrefixZeroSet_three.symm
  have heq : enriquesZeroSetInclusion =
      (enriquesPrefixInclusion 2 (by decide)).comp e.toContinuousMap :=
    ContinuousMap.ext fun _ ↦ Subtype.ext rfl
  rw [heq, e.isWeakHomotopyEquivalence.isNConnected_comp_iff']
  exact enriquesPrefixInclusion_isNConnected 2 (by decide)

/-- Two points of a prefix section are joined inside the section exactly when their images are
joined in its parent. -/
theorem joined_enriquesPrefixInclusion_iff {k : ℕ} (hk : k + 1 ≤ 3)
    (x y : enriquesPrefixZeroSet (k + 1) hk) :
    Joined (enriquesPrefixInclusion k hk x) (enriquesPrefixInclusion k hk y) ↔ Joined x y :=
  (enriquesPrefixInclusion_isNConnected k hk).joined_iff (by decide)

/-- Every path component of a parent contains the image of a point of its next section. -/
theorem exists_joined_enriquesPrefixInclusion {k : ℕ} (hk : k + 1 ≤ 3)
    (y : enriquesPrefixZeroSet k (Nat.le_of_succ_le hk)) :
    ∃ x, Joined (enriquesPrefixInclusion k hk x) y :=
  (enriquesPrefixInclusion_isNConnected k hk).exists_joined y

/-- The actual map on path components of each successive Enriques section is a bijection. -/
theorem bijective_zerothHomotopyMap_enriquesPrefixInclusion (k : ℕ) (hk : k + 1 ≤ 3) :
    Bijective (TopCat.zerothHomotopyFunctor.map (TopCat.ofHom (enriquesPrefixInclusion k hk))) := by
  constructor
  · intro u v
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective u
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective v
    intro h
    have hj := ZerothHomotopy.mk_eq_mk_iff.mp h
    exact ZerothHomotopy.mk_eq_mk_iff.mpr ((joined_enriquesPrefixInclusion_iff hk x y).mp hj)
  · intro v
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective v
    obtain ⟨x, hx⟩ := exists_joined_enriquesPrefixInclusion hk y
    exact ⟨ZerothHomotopy.mk x, ZerothHomotopy.mk_eq_mk_iff.mpr hx⟩

/-- The inclusion of each Enriques section induces an isomorphism on fundamental groups at
the point itself and its inherited basepoint in the parent. -/
theorem bijective_fundamentalGroupMap_enriquesPrefixInclusion {k : ℕ} (hk : k + 1 ≤ 3)
    (x : enriquesPrefixZeroSet (k + 1) hk) :
    Bijective (FundamentalGroup.map (enriquesPrefixInclusion k hk) x) := by
  rw [← FundamentalGroup.mapOfEq_rfl, ← HomotopyGroup.bijective_map_iff_bijective_mapOfEq]
  have h := enriquesPrefixInclusion_isNConnected k hk
  exact ⟨h.injective 1 (by decide) x, h.surjective 1 (by decide) x⟩

private theorem simplyConnected_enriquesPrefix_zero :
    SimplyConnectedSpace (enriquesPrefixZeroSet 0 (by decide)) := by
  let e := enriquesPrefixZeroHomeomorph.trans
    (ComplexProjectiveSpace.homeomorphProjectivization 5).symm
  exact e.toHomotopyEquiv.simplyConnectedSpace

private theorem simplyConnected_enriquesPrefix (k : ℕ) (hk : k ≤ 3) :
    SimplyConnectedSpace (enriquesPrefixZeroSet k hk) := by
  induction k with
  | zero => exact simplyConnected_enriquesPrefix_zero
  | succ k ih =>
    exact ((enriquesPrefixInclusion_isNConnected k hk).simplyConnectedSpace_iff
      (by decide)).2 (ih (Nat.le_of_succ_le hk))

/-- The actual projective common zero locus of the three Enriques quadrics is simply connected. -/
instance instSimplyConnectedSpaceEnriquesZeroSet : SimplyConnectedSpace enriquesZeroSet :=
  enriquesPrefixZeroSet_three ▸ simplyConnected_enriquesPrefix 3 (by decide)

end TauCeti
