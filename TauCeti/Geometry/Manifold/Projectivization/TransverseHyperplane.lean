/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.Lefschetz

import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Lefschetz hyperplane theorems for a transverse coordinate hyperplane

Let `X = complexProjectiveZeroLocus p ⊆ ℂℙⁿ` be the zero locus of a finite family of homogeneous
polynomials and `H = {x_i = 0}` a coordinate hyperplane, so that `X ∩ H` is the zero locus of the
enlarged family `Sum.elim p (fun _ ↦ X i)`. Call `H` transverse to `X` when the cone Jacobian of
this enlarged family is onto at every point of `X ∩ H`. Then the cone Jacobian of `p` alone is onto
there as well, so `X` is smooth along `X ∩ H`, and `X ∩ H` is a complex submanifold of `ℂℙⁿ` of one
dimension less.

The Lefschetz theorems of `TauCeti.Geometry.Manifold.Projectivization.Lefschetz` assume that
`X ∩ H` has a neighbourhood `W` in `X` whose inclusion `(X ∩ H) ↪ W` is a weak homotopy equivalence
(or a homology isomorphism). When `X` is smooth and `H` is transverse to it, this neighbourhood
exists: the inclusion of the submanifold `X ∩ H` into the manifold `X` is a smooth embedding, so it
has a tubular neighbourhood, and the straight-line contraction of the fibres of its normal bundle
makes `X ∩ H` a strong deformation retract of an open neighbourhood `W`
(`TauCeti.SmoothEmbedding.exists_deformation_subset`). The inclusion `(X ∩ H) ↪ W` is then a
homotopy equivalence
(`TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`).

This removes the neighbourhood hypothesis: for a projective zero locus whose affine part `X \ H` is
a smooth complete intersection of dimension `n - |ι|` and a coordinate hyperplane `H` transverse to
`X`, the relative homotopy groups `π_{k+1}(X, X ∩ H)` vanish for `k + 1 < n - |ι|`, the inclusion
`X ∩ H ↪ X` induces surjections on `π_k` for `k < n - |ι|` and bijections for `k + 1 < n - |ι|`,
and the same holds for singular homology with coefficients in any abelian category with
coproducts, together with the vanishing of `H_k(X, X ∩ H)` for `k < n - |ι|`. The smoothness of
`X` along `H`, needed for the tubular neighbourhood, follows from the transversality of `H`.

## Main results

* `TauCeti.mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X`: transversality of `H` and smoothness
  of `X \ H` in the chart `i` make the cone Jacobian of `p` onto at every point of `X`.
* `TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`: for smooth
  `X` and transverse `H`, the inclusion of `X ∩ H` into some open neighbourhood in `X` is a
  homotopy equivalence.
* `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`:
  Milnor's relative homotopy Lefschetz theorem (Theorem 7.4) for a transverse hyperplane.
* `TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`: the
  homological Lefschetz theorem for a transverse hyperplane.
* `TauCeti.exists_joined_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
  `TauCeti.joined_complexProjectiveZeroLocus_notMem_affineOpen_iff_of_sumElim_X`: the statements
  on path components.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7, Theorem 7.4.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24, for tubular
  neighbourhoods.
-/

public section

open CategoryTheory Limits Function MvPolynomial Set Topology
open scoped ContDiff ContinuousMap LinearAlgebra.Projectivization Manifold Topology.Homotopy

universe v w

namespace TauCeti

variable {n : ℕ} {ι : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}

/-- **Smoothness of a zero locus along a transverse hyperplane.** If the dehomogenizations of a
homogeneous family `p` in chart `i` have surjective Jacobian at every common zero, and the
enlarged family `Sum.elim p (fun _ ↦ X i)` has surjective cone Jacobian at every point of the
hyperplane section, then the cone Jacobian of `p` is surjective at every point of its zero
locus. -/
theorem mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X [Finite ι]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
      Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec)
    {L : ℙ ℂ (Fin (n + 1) → ℂ)} (hL : L ∈ complexProjectiveZeroLocus p) :
    Surjective (jacobiMatrixAt p L.rep).mulVec := by
  cases nonempty_fintype ι
  by_cases hi : L ∈ Projectivization.affineOpen i
  · -- Off the hyperplane, read the rank in the affine chart `i`.
    have ha := (mem_complexProjectiveZeroLocus_iff_eval_affineChart hp hi).1 hL
    have h := hrank _ (mem_affineZeroLocus.2 ha)
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, rank_jacobiMatrixAt_dehomogenize i hp ha,
      ← Matrix.mulVec_surjective_iff_rank_eq_card] at h
    refine (mulVec_surjective_jacobiMatrixAt_iff_of_mk_eq_mk hp L.rep_ne_zero
      (Fin.insertNth_one_ne_zero i _) ?_).2 h
    rw [Projectivization.mk_rep, ← Projectivization.affineChart_symm_apply,
      (Projectivization.affineChart i).left_inv
        (by rwa [Projectivization.affineChart_source])]
  · -- On the hyperplane, the rows of `p` are among the rows of the enlarged family.
    have hLA : L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i) := by
      rw [complexProjectiveZeroLocus_sumElim, complexProjectiveZeroLocus_X]
      exact ⟨hL, hi⟩
    intro y
    obtain ⟨x, hx⟩ := htrans L hLA (Sum.elim y 0)
    refine ⟨x, funext fun m ↦ ?_⟩
    simpa [Matrix.fromRows_mulVec] using congr_fun hx (Sum.inl m)

/-- The points of the zero locus of `p` lying on the hyperplane `x_i = 0` are the image of the
zero locus of the enlarged family. -/
private theorem range_inclusion_complexProjectiveZeroLocus_sumElim_X (i : Fin (n + 1))
    (h : complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i) ⊆
      complexProjectiveZeroLocus p) :
    range (Set.inclusion h) = {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} := by
  rw [range_inclusion]
  ext x
  simp [complexProjectiveZeroLocus_sumElim]

/-- The inclusion of the zero locus of the enlarged family into that of `p` is a holomorphic
embedding, when both carry their complex submanifold structures. -/
private theorem isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim_X [Fintype ι]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec)
    (h : complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i) ⊆
      complexProjectiveZeroLocus p) :
    letI := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
    letI := complexProjectiveZeroLocusChartedSpace
      (d := Sum.elim d fun _ ↦ 1) (Sum.forall.2 ⟨hp, fun _ ↦ isHomogeneous_X ℂ i⟩) isOpen_univ
      (inter_univ _).symm htrans
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (n - Fintype.card (ι ⊕ Unit)) → ℂ)
      𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ) ∞ (Set.inclusion h) := by
  have hp' : ∀ m, (Sum.elim p (fun _ : Unit ↦ X i) m).IsHomogeneous (Sum.elim d (fun _ ↦ 1) m) :=
    Sum.forall.2 ⟨hp, fun _ ↦ isHomogeneous_X ℂ i⟩
  let := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
  let := complexProjectiveZeroLocusChartedSpace hp' isOpen_univ (inter_univ _).symm htrans
  have := isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX ∞
  have := isManifold_complexProjectiveZeroLocus hp' isOpen_univ (inter_univ _).symm htrans ∞
  -- The inclusion followed by the embedding of `X` is the embedding of `X ∩ H`, an immersion.
  exact ⟨(isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hp isOpen_univ
    (inter_univ _).symm hX ∞).isImmersion_of_isImmersion_comp (f := Set.inclusion h) (by simp)
      (isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hp' isOpen_univ
        (inter_univ _).symm htrans ∞).isImmersion, IsEmbedding.inclusion h⟩

/-- **A transverse hyperplane section is a homotopy retract of a neighbourhood.** Let
`X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` with surjective cone Jacobian at every
point, and let the coordinate hyperplane `H = {x_i = 0}` be transverse to `X`: the enlarged
family `Sum.elim p (fun _ ↦ X i)` has surjective cone Jacobian at every point of `X ∩ H`. Then
`X ∩ H` has an open neighbourhood `W` in `X` such that the inclusion `(X ∩ H) ↪ W` is a homotopy
equivalence: a tubular neighbourhood of the submanifold `X ∩ H` of `X`. -/
theorem exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen [Finite ι]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
      Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec) :
    ∃ W : Set (complexProjectiveZeroLocus p), IsOpen W ∧
      ∃ (hAW : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W)
        (e : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ≃ₕ W),
        e.toFun = ContinuousMap.inclusion hAW := by
  cases nonempty_fintype ι
  have hp' : ∀ m, (Sum.elim p (fun _ : Unit ↦ X i) m).IsHomogeneous (Sum.elim d (fun _ ↦ 1) m) :=
    Sum.forall.2 ⟨hp, fun _ ↦ isHomogeneous_X ℂ i⟩
  have h : complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i) ⊆
      complexProjectiveZeroLocus p := by
    rw [complexProjectiveZeroLocus_sumElim]
    exact inter_subset_left
  let := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
  let := complexProjectiveZeroLocusChartedSpace hp' isOpen_univ (inter_univ _).symm htrans
  have := isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX 1
  have := isManifold_complexProjectiveZeroLocus hp' isOpen_univ (inter_univ _).symm htrans 1
  have : IsManifold 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) ∞ (complexProjectiveZeroLocus p) :=
    (isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX ∞).restrictScalars
      ℝ
  have : IsManifold 𝓘(ℝ, Fin (n - Fintype.card (ι ⊕ Unit)) → ℂ) ∞
      (complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i)) :=
    (isManifold_complexProjectiveZeroLocus hp' isOpen_univ (inter_univ _).symm htrans
      ∞).restrictScalars ℝ
  -- The inclusion `X ∩ H ↪ X`, as a smooth embedding of real manifolds.
  have hemb := ((isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
    (by simp)).1 (isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim_X hp i hX htrans
      h)).1
  simp only [modelWithCornersSelf_restrictScalars] at hemb
  let f := SmoothEmbedding.ofIsSmoothEmbedding _ hemb
  have hf : ⇑f = Set.inclusion h := SmoothEmbedding.coe_ofIsSmoothEmbedding _ hemb
  -- Its tubular neighbourhood deformation retracts onto its image `X ∩ H`.
  obtain ⟨W, hW, -, hfW, r, hr, ⟨H⟩⟩ := f.exists_deformation_subset isOpen_univ (subset_univ _)
  have hrange : range f = {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} := by
    rw [hf, range_inclusion_complexProjectiveZeroLocus_sumElim_X]
  let e : range f ≃ₕ W :=
    { toFun := ContinuousMap.inclusion hfW
      invFun := r
      left_inv := by
        rw [show r.comp (ContinuousMap.inclusion hfW) = ContinuousMap.id _ from
          ContinuousMap.ext hr]
      right_inv := ⟨H.toHomotopy⟩ }
  -- Reading `X ∩ H` as `range f`, then including it in `W`, is the inclusion `X ∩ H ⊆ W`.
  exact ⟨W, hW, hrange ▸ hfW,
    (Homeomorph.setCongr hrange.symm).toHomotopyEquiv.trans e, rfl⟩

section Lefschetz

variable (hp : ∀ m, (p m).IsHomogeneous (d m)) (i : Fin (n + 1))
  (hrank : ∀ z ∈ affineZeroLocus fun m ↦ dehomogenize i (p m),
    Surjective (jacobiMatrixAt (fun m ↦ dehomogenize i (p m)) z).mulVec)
  (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p fun _ : Unit ↦ X i),
    Surjective (jacobiMatrixAt (Sum.elim p fun _ : Unit ↦ X i) L.rep).mulVec)
include hp hrank htrans

/-- The neighbourhood of `X ∩ H` of
`TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`, under the
hypotheses of the Lefschetz theorems below. -/
private theorem exists_isOpen_homotopyEquiv_of_sumElim_X [Finite ι] :
    ∃ W : Set (complexProjectiveZeroLocus p), IsOpen W ∧
      ∃ (hAW : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ⊆ W)
        (e : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ≃ₕ W),
        e.toFun = ContinuousMap.inclusion hAW :=
  exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen hp i
    (fun _ ↦ mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X hp i hrank htrans) htrans

variable [Fintype ι]

/-- **Path-component surjectivity for a transverse hyperplane section.** If the affine part of
the zero locus `X` in chart `i` is a smooth complete intersection of positive dimension and the
hyperplane `x_i = 0` is transverse to `X`, then every point of `X` is joined by a path in `X` to
a point of `X ∩ H`. -/
theorem exists_joined_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    (hd : 0 < n - Fintype.card ι) (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i},
      Joined (a : complexProjectiveZeroLocus p) x := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact exists_joined_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (he ▸ e.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hd x

/-- **Path-component injectivity for a transverse hyperplane section.** If the affine part of the
zero locus `X` in chart `i` is a smooth complete intersection of dimension at least `2` and the
hyperplane `x_i = 0` is transverse to `X`, then two points of `X ∩ H` are joined by a path in `X`
if and only if they are joined by a path in `X ∩ H`. -/
theorem joined_complexProjectiveZeroLocus_notMem_affineOpen_iff_of_sumElim_X
    (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact joined_complexProjectiveZeroLocus_notMem_affineOpen_iff hp i hrank
    (he ▸ e.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hd

/-- **Relative homotopy Lefschetz theorem for a transverse hyperplane section (Milnor,
Theorem 7.4).** Let `X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` whose
dehomogenizations in chart `i` have surjective Jacobian at every common zero, so that `X \ H` is
a smooth affine complete intersection of dimension `n - |ι|`, and let the hyperplane
`H = {x_i = 0}` be transverse to `X`. Then `π_{k+1}(X, X ∩ H, a₀) = 0` for `k + 1 < n - |ι|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}, a₀⟩) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (he ▸ e.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

/-- **Homotopy-group surjectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces a surjection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for
`k < n - |ι|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (he ▸ e.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

/-- **Homotopy-group bijectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces a bijection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for
`k + 1 < n - |ι|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (he ▸ e.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- **Homological Lefschetz epimorphism for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces an epimorphism `H_k(X ∩ H; R) ⟶ H_k(X; R)` for
`k < n - |ι|`. -/
theorem epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X (R : A_cat)
    {k : ℕ} (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (he ▸ e.isIso_homologyMap R k) (hW.mem_nhdsSet.2 hAW) hk

/-- **Homological Lefschetz isomorphism for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the inclusion `X ∩ H ↪ X` induces an isomorphism `H_k(X ∩ H; R) ≅ H_k(X; R)` for
`k + 1 < n - |ι|`. -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X (R : A_cat)
    {k : ℕ} (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}))) R k) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (he ▸ e.isIso_homologyMap R k) (hW.mem_nhdsSet.2 hAW) hk

/-- **Homological weak Lefschetz theorem for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the relative singular homology `H_k(X, X ∩ H; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    (R : A_cat) {k : ℕ} (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}).singularHomology R k) := by
  obtain ⟨W, hW, hAW, e, he⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (fun m _ ↦ he ▸ e.isIso_homologyMap R m) (hW.mem_nhdsSet.2 hAW) hk

end Lefschetz

end TauCeti
