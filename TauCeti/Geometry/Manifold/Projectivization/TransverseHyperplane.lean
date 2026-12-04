/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Projectivization.GenericHyperplane
public import TauCeti.Geometry.Manifold.Projectivization.Lefschetz
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus

import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Lefschetz hyperplane theorems for a transverse hyperplane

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
(`TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_notMem_affineOpen`). This part
of the argument uses nothing about `X i` beyond its homogeneity, so it is proved for the section
`X ∩ Z(q)` cut out by any homogeneous family `q` transverse to `X`, and then specialised.

This removes the neighbourhood hypothesis: for a projective zero locus whose affine part `X \ H` is
a smooth complete intersection of dimension `n - |ι|` and a coordinate hyperplane `H` transverse to
`X`, the relative homotopy groups `π_{k+1}(X, X ∩ H)` vanish for `k + 1 < n - |ι|`, the inclusion
`X ∩ H ↪ X` induces surjections on `π_k` for `k < n - |ι|` and bijections for `k + 1 < n - |ι|`,
and the same holds for singular homology with coefficients in any abelian category with
coproducts, together with the vanishing of `H_k(X, X ∩ H)` for `k < n - |ι|`. The smoothness of
`X` along `H`, needed for the tubular neighbourhood, follows from the transversality of `H`.

The same theorems hold for an arbitrary hyperplane `H = {ℓ = 0}`, the zero locus of the
linear form `(Matrix.replicateRow Unit ℓ).toMvPolynomial`, when `X` is smooth off `H` and `H` is
transverse to `X`: the transversality condition is that `Sum.elim p (replicateRow Unit ℓ)` has
surjective cone Jacobian at every point of `X ∩ H`. A linear automorphism `φ` of `ℂⁿ⁺¹` whose
`i`-th coordinate is `ℓ` carries `H` onto the coordinate hyperplane `{x_i = 0}`, and pulling `p`
back along `φ⁻¹` gives a smooth zero locus `φ X` with `φ X ∩ {x_i = 0} = φ (X ∩ H)`
(`TauCeti.mulVec_surjective_jacobiMatrixAt_rep_aeval_toMvPolynomial`). The high-index Morse
function on the affine part of `φ X`
(`TauCeti.exists_openEmbedding_isMorse_affineChartInvOneAddDistSq`), transported back along `φ`,
together with the tubular neighbourhood of the transverse section `X ∩ H`, gives the Lefschetz
theorems for `(X, X ∩ H)`. Since almost every hyperplane is
transverse to a smooth `X` (`TauCeti.ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim`),
the relative homotopy and homology of `(X, X ∩ {ℓ = 0})` vanish below the dimension of `X` for
almost every linear form `ℓ`.

## Main results

* `TauCeti.mulVec_surjective_jacobiMatrixAt_rep_of_sumElim_X`: transversality of `H` and smoothness
  of `X \ H` in the chart `i` make the cone Jacobian of `p` onto at every point of `X`.
* `TauCeti.isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim`: for smooth `X` and
  a transverse homogeneous family `q`, the section `X ∩ Z(q)` is a complex submanifold of `X`.
* `TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus`:
  for smooth `X` and a transverse homogeneous family `q`, the inclusion of `X ∩ Z(q)` into some
  open neighbourhood in `X` is a homotopy equivalence.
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
* `TauCeti.mulVec_surjective_jacobiMatrixAt_rep_of_sumElim`: smoothness of `X` off a section
  `X ∩ Z(q)` transverse to `X` makes `X` smooth.
* `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.surjective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.bijective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow`: Milnor's relative
  homotopy Lefschetz theorem for an arbitrary transverse hyperplane `H = {ℓ = 0}`.
* `TauCeti.isZero_singularHomology_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.epi_homologyMap_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.isIso_homologyMap_complexProjectiveZeroLocus_replicateRow`: the homological Lefschetz
  theorem for an arbitrary transverse hyperplane.
* `TauCeti.exists_joined_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.joined_complexProjectiveZeroLocus_replicateRow_iff`: the statements on path components.
* `TauCeti.ae_subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
  `TauCeti.ae_isZero_singularHomology_complexProjectiveZeroLocus_replicateRow`: the relative
  homotopy and homology of `(X, X ∩ {ℓ = 0})` vanish below the dimension of a smooth `X` for
  almost every linear form `ℓ`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 7, Theorem 7.4.
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24, for tubular
  neighbourhoods.
-/

public section

open CategoryTheory Limits Function MvPolynomial Set Topology
open scoped ContDiff ContinuousMap LinearAlgebra.Projectivization Manifold Matrix Topology.Homotopy

universe v w

namespace TauCeti

variable {n : ℕ} {ι κ : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}
  {q : κ → MvPolynomial (Fin (n + 1)) ℂ} {e : κ → ℕ}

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
    refine mulVec_surjective_jacobiMatrixAt_of_sumElim (htrans L ?_)
    rw [complexProjectiveZeroLocus_sumElim, complexProjectiveZeroLocus_X]
    exact ⟨hL, hi⟩

/-- Joining two homogeneous families gives a homogeneous family. -/
private theorem isHomogeneous_sumElim (hp : ∀ m, (p m).IsHomogeneous (d m))
    (hq : ∀ m, (q m).IsHomogeneous (e m)) :
    ∀ m, (Sum.elim p q m).IsHomogeneous (Sum.elim d e m) :=
  Sum.forall.2 ⟨hp, hq⟩

/-- **A transverse section is a holomorphic submanifold.** Let `p` and `q` be homogeneous
families such that `p` has surjective cone Jacobian on its zero locus `X` and the joined family
`Sum.elim p q` has surjective cone Jacobian on the section `X ∩ Z(q)`. Then the inclusion of
`X ∩ Z(q)` into `X` is a holomorphic embedding, when both carry their complex submanifold
structures. -/
theorem isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim [Fintype ι] [Fintype κ]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (hq : ∀ m, (q m).IsHomogeneous (e m))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p q),
      Surjective (jacobiMatrixAt (Sum.elim p q) L.rep).mulVec)
    (h : complexProjectiveZeroLocus (Sum.elim p q) ⊆ complexProjectiveZeroLocus p) :
    letI := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
    letI := complexProjectiveZeroLocusChartedSpace (d := Sum.elim d e) (Sum.forall.2 ⟨hp, hq⟩)
      isOpen_univ (inter_univ _).symm htrans
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (n - Fintype.card (ι ⊕ κ)) → ℂ)
      𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ) ∞ (Set.inclusion h) := by
  have hpq := isHomogeneous_sumElim hp hq
  let := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
  let := complexProjectiveZeroLocusChartedSpace hpq isOpen_univ (inter_univ _).symm htrans
  have := isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX ∞
  have := isManifold_complexProjectiveZeroLocus hpq isOpen_univ (inter_univ _).symm htrans ∞
  -- The inclusion followed by the embedding of `X` is the embedding of `X ∩ Z(q)`, an immersion.
  exact ⟨(isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hp isOpen_univ
    (inter_univ _).symm hX ∞).isImmersion_of_isImmersion_comp (f := Set.inclusion h) (by simp)
      (isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hpq isOpen_univ
        (inter_univ _).symm htrans ∞).isImmersion, IsEmbedding.inclusion h⟩

/-- **A transverse section is a homotopy retract of a neighbourhood.** Let `X ⊆ ℂℙⁿ` be the zero
locus of a homogeneous family `p` with surjective cone Jacobian at every point, and let `q` be a
homogeneous family transverse to `X`: the joined family `Sum.elim p q` has surjective cone
Jacobian at every point of `X ∩ Z(q)`. Then `X ∩ Z(q)` has an open neighbourhood `W` in `X` such
that the inclusion `(X ∩ Z(q)) ↪ W` is a homotopy equivalence: a tubular neighbourhood of the
submanifold `X ∩ Z(q)` of `X`. -/
theorem exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus
    [Finite ι] [Finite κ]
    (hp : ∀ m, (p m).IsHomogeneous (d m)) (hq : ∀ m, (q m).IsHomogeneous (e m))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p q),
      Surjective (jacobiMatrixAt (Sum.elim p q) L.rep).mulVec) :
    ∃ W : Set (complexProjectiveZeroLocus p), IsOpen W ∧
      ∃ (hAW : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus q} ⊆ W)
        (φ : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus q} ≃ₕ W),
        φ.toFun = ContinuousMap.inclusion hAW := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hpq := isHomogeneous_sumElim hp hq
  have h : complexProjectiveZeroLocus (Sum.elim p q) ⊆ complexProjectiveZeroLocus p := by
    rw [complexProjectiveZeroLocus_sumElim]
    exact inter_subset_left
  let := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hX
  let := complexProjectiveZeroLocusChartedSpace hpq isOpen_univ (inter_univ _).symm htrans
  have := isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX 1
  have := isManifold_complexProjectiveZeroLocus hpq isOpen_univ (inter_univ _).symm htrans 1
  have : IsManifold 𝓘(ℝ, Fin (n - Fintype.card ι) → ℂ) ∞ (complexProjectiveZeroLocus p) :=
    (isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hX ∞).restrictScalars
      ℝ
  have : IsManifold 𝓘(ℝ, Fin (n - Fintype.card (ι ⊕ κ)) → ℂ) ∞
      (complexProjectiveZeroLocus (Sum.elim p q)) :=
    (isManifold_complexProjectiveZeroLocus hpq isOpen_univ (inter_univ _).symm htrans
      ∞).restrictScalars ℝ
  -- The inclusion `X ∩ Z(q) ↪ X`, as a smooth embedding of real manifolds.
  have hemb := ((isSmoothEmbedding_iff_isSmoothEmbedding_restrictScalars_and_mdifferentiable
    (by simp)).1 (isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim hp hq hX htrans
      h)).1
  simp only [modelWithCornersSelf_restrictScalars] at hemb
  let f := SmoothEmbedding.ofIsSmoothEmbedding _ hemb
  have hf : ⇑f = Set.inclusion h := SmoothEmbedding.coe_ofIsSmoothEmbedding _ hemb
  -- Its tubular neighbourhood deformation retracts onto its image `X ∩ Z(q)`.
  obtain ⟨W, hW, -, hfW, r, hr, ⟨H⟩⟩ := f.exists_deformation_subset isOpen_univ (subset_univ _)
  have hrange : range f = {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus q} := by
    rw [hf, range_inclusion]
    ext x
    simp [complexProjectiveZeroLocus_sumElim]
  refine ⟨W, hW, hrange ▸ hfW, (Homeomorph.setCongr hrange.symm).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.ofDeformationRetraction (ContinuousMap.inclusion hfW) r hr
      ⟨H.toHomotopy⟩), ContinuousMap.ext fun x ↦ ?_⟩
  -- Pointwise, both sides are `x` itself, viewed in `W`.
  exact ContinuousMap.HomotopyEquiv.ofDeformationRetraction_apply _ _ hr _ _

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
        (φ : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ≃ₕ W),
        φ.toFun = ContinuousMap.inclusion hAW := by
  obtain ⟨W, hW, hAW, φ, hφ⟩ :=
    exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus hp
      (fun _ : Unit ↦ isHomogeneous_X ℂ i) hX htrans
  have hS : {x : complexProjectiveZeroLocus p |
      (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus fun _ : Unit ↦ X i} =
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} := by
    simp
  refine ⟨W, hW, hS ▸ hAW, (Homeomorph.setCongr hS.symm).toHomotopyEquiv.trans φ,
    ContinuousMap.ext fun x ↦ ?_⟩
  -- Pointwise, both sides are the inclusion of `x` into `W`.
  exact DFunLike.congr_fun hφ _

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
        (φ : {x : complexProjectiveZeroLocus p |
          (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i} ≃ₕ W),
        φ.toFun = ContinuousMap.inclusion hAW :=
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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact exists_joined_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (hφ ▸ φ.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hd x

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact joined_complexProjectiveZeroLocus_notMem_affineOpen_iff hp i hrank
    (hφ ▸ φ.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hd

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (hφ ▸ φ.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact surjective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (hφ ▸ φ.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact bijective_homotopyGroupMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank
    (hφ ▸ φ.isWeakHomotopyEquivalence) (hW.mem_nhdsSet.2 hAW) hJ a₀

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact epi_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (hφ ▸ φ.isIso_homologyMap R k) (hW.mem_nhdsSet.2 hAW) hk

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
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact isIso_homologyMap_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (hφ ▸ φ.isIso_homologyMap R k) (hW.mem_nhdsSet.2 hAW) hk

/-- **Homological weak Lefschetz theorem for a transverse hyperplane section.** Under the
hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X`,
the relative singular homology `H_k(X, X ∩ H; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen_of_sumElim_X
    (R : A_cat) {k : ℕ} (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p |
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∉ Projectivization.affineOpen i}).singularHomology R k) := by
  obtain ⟨W, hW, hAW, φ, hφ⟩ := exists_isOpen_homotopyEquiv_of_sumElim_X hp i hrank htrans
  exact isZero_singularHomology_complexProjectiveZeroLocus_notMem_affineOpen hp i hrank R
    (fun m _ ↦ hφ ▸ φ.isIso_homologyMap R m) (hW.mem_nhdsSet.2 hAW) hk

end Lefschetz

/-! ### An arbitrary transverse hyperplane -/

section LinearHyperplane

variable {ℓ : Fin (n + 1) → ℂ}

/-- A nonzero linear form `ℓ` becomes a coordinate after a linear change of coordinates: some
continuous linear automorphism `φ` of `ℂⁿ⁺¹` has `ℓ` as its `i`-th coordinate. -/
private theorem exists_continuousLinearEquiv_apply_eq_dotProduct (hℓ : ℓ ≠ 0) :
    ∃ (i : Fin (n + 1)) (φ : (Fin (n + 1) → ℂ) ≃L[ℂ] Fin (n + 1) → ℂ), ∀ v, φ v i = ℓ ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hℓ
  -- Replacing the `i`-th coordinate by `ℓ` is injective since `ℓ i ≠ 0`, hence invertible.
  let f : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ :=
    { toFun := fun v ↦ Function.update v i (ℓ ⬝ᵥ v)
      map_add' := fun v w ↦ by
        ext k
        by_cases hk : k = i <;> simp [hk, dotProduct_add]
      map_smul' := fun c v ↦ by
        ext k
        by_cases hk : k = i <;> simp [hk, dotProduct_smul] }
  have hf : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv ↦ funext fun k ↦ ?_
    have hk (k : Fin (n + 1)) (hk : k ≠ i) : v k = 0 := by
      simpa [f, hk] using congr_fun hv k
    have hvi : ℓ ⬝ᵥ v = 0 := by simpa [f] using congr_fun hv i
    rw [dotProduct, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hk k hki]) (by simp)] at hvi
    by_cases hki : k = i
    · subst hki
      exact (mul_eq_zero.1 hvi).resolve_left (by simpa using hi)
    · exact hk k hki
  exact ⟨i, (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv, fun v ↦ by simp [f]⟩

/-- If the `i`-th coordinate of a linear automorphism `φ` is the linear form `ℓ`, then `φ` maps
the hyperplane `{ℓ = 0}` onto the coordinate hyperplane `{x_i = 0}`, the complement of the
standard affine open `U_i`. -/
private theorem mapProjectivization_notMem_affineOpen_iff {i : Fin (n + 1)}
    {φ : (Fin (n + 1) → ℂ) ≃L[ℂ] Fin (n + 1) → ℂ} (hφ : ∀ v, φ v i = ℓ ⬝ᵥ v)
    (L : ℙ ℂ (Fin (n + 1) → ℂ)) :
    φ.mapProjectivization L ∉ Projectivization.affineOpen i ↔
      L ∈ complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial := by
  rw [mem_complexProjectiveZeroLocus_replicateRow_toMvPolynomial_iff, ← hφ]
  conv_lhs => rw [← L.mk_rep, φ.mapProjectivization_mk, Projectivization.mk_mem_affineOpen_iff,
    not_not]

/-- **Smoothness of a zero locus along a transverse section.** If the cone Jacobian of `p` is
onto at every point of its zero locus `X` off the zero locus `Z(q)` of a family `q`, and `Z(q)` is
transverse to `X`, that is the joined family `Sum.elim p q` has onto cone Jacobian at every point
of `X ∩ Z(q)`, then the cone Jacobian of `p` is onto at every point of `X`. -/
theorem mulVec_surjective_jacobiMatrixAt_rep_of_sumElim
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, L ∉ complexProjectiveZeroLocus q →
      Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus (Sum.elim p q),
      Surjective (jacobiMatrixAt (Sum.elim p q) L.rep).mulVec)
    {L : ℙ ℂ (Fin (n + 1) → ℂ)} (hL : L ∈ complexProjectiveZeroLocus p) :
    Surjective (jacobiMatrixAt p L.rep).mulVec := by
  by_cases hq : L ∈ complexProjectiveZeroLocus q
  · refine mulVec_surjective_jacobiMatrixAt_of_sumElim (htrans L ?_)
    rw [complexProjectiveZeroLocus_sumElim]
    exact ⟨hL, hq⟩
  · exact hX L hL hq

/-- **A high-index Morse function off a hyperplane section.** Let `X` be the zero locus of a
homogeneous family `p` whose cone Jacobian is onto at every point, and let `ℓ ≠ 0` be a linear
form. After a linear change of coordinates making `ℓ` the coordinate `x_i`, the Morse function of
`TauCeti.exists_openEmbedding_isMorse_affineChartInvOneAddDistSq` on the transformed zero locus
gives a Morse function on `X \ {ℓ = 0}`, extended by `0` across `X ∩ {ℓ = 0}`, whose critical
points have index at least `n - |ι|`. -/
private theorem exists_isMorse_of_ne_zero [Fintype ι] (hp : ∀ m, (p m).IsHomogeneous (d m))
    (hℓ : ℓ ≠ 0)
    (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec) :
    ∃ (M : Set (Fin n → ℂ)) (_ : ChartedSpace (Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) M)
      (_ : IsManifold 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) ∞ M)
      (j : M → complexProjectiveZeroLocus p) (F : complexProjectiveZeroLocus p → ℝ),
      IsOpenEmbedding j ∧ Continuous F ∧
      IsMorse 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j) ∧
      BddAbove (range F) ∧ (∀ x ∉ range j, F x ≤ 0) ∧
      (∀ x ∈ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, F x ≤ 0) ∧
      (∀ x ∉ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, 0 < F x) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j),
        n - Fintype.card ι ≤
          manifoldMorseIndex 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j) q := by
  -- Step 1: change coordinates by `φ` so that `ℓ` becomes the coordinate `x_i`, and pull `p`
  -- back along `e = φ⁻¹` to a family `p'` with zero locus `e⁻¹ X`.
  obtain ⟨i, φ, hφ⟩ := exists_continuousLinearEquiv_apply_eq_dotProduct hℓ
  set e := φ.symm
  set A := LinearMap.toMatrix' (e.toLinearEquiv : (Fin (n + 1) → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ)
  set p' : ι → MvPolynomial (Fin (n + 1)) ℂ := fun m ↦ aeval A.toMvPolynomial (p m)
  have hp' : ∀ m, (p' m).IsHomogeneous (d m) := fun m ↦ by
    simpa only [one_mul] using (hp m).aeval _ fun k ↦ Matrix.toMvPolynomial_isHomogeneous A k
  have hZ' : complexProjectiveZeroLocus p' =
      e.mapProjectivization ⁻¹' complexProjectiveZeroLocus p := by
    rw [ContinuousLinearEquiv.coe_mapProjectivization]
    exact (preimage_map_complexProjectiveZeroLocus _ e.injective p).symm
  -- Step 2: the transformed zero locus is smooth, so its affine part in chart `i` is a complex
  -- manifold carrying the Morse function of the coordinate case.
  have hX' (L : ℙ ℂ (Fin (n + 1) → ℂ)) (hL : L ∈ complexProjectiveZeroLocus p') :=
    mulVec_surjective_jacobiMatrixAt_rep_aeval_toMvPolynomial hp e.toLinearEquiv hX hL
  have hrank' (z : Fin n → ℂ) (hz : z ∈ affineZeroLocus fun m ↦ dehomogenize i (p' m)) :=
    mulVec_surjective_jacobiMatrixAt_dehomogenize hp' hX' i hz
  let _ := affineZeroLocusChartedSpace hrank'
  have := isManifold_affineZeroLocus hrank' ∞
  obtain ⟨j', F', hj', hF', hf', hbdd', hA', hAF', hpos', hcpt', hindex'⟩ :=
    exists_openEmbedding_isMorse_affineChartInvOneAddDistSq (isClosed_complexProjectiveZeroLocus p')
      i (image_affineChart_complexProjectiveZeroLocus_inter_affineOpen hp' i)
      (contMDiff_coe_affineZeroLocus hrank' ∞) (injective_mfderiv_coe_affineZeroLocus hrank')
  -- Step 3: transport the Morse function back to `X` along the homeomorphism `e⁻¹ X ≃ X`, which
  -- carries `e⁻¹ X ∩ {x_i = 0}` onto `X ∩ {ℓ = 0}`.
  let h : complexProjectiveZeroLocus p' ≃ₜ complexProjectiveZeroLocus p :=
    e.mapProjectivization.sets hZ'
  have hH (x : complexProjectiveZeroLocus p) :
      ((h.symm x : complexProjectiveZeroLocus p') : ℙ ℂ (Fin (n + 1) → ℂ)) ∉
          Projectivization.affineOpen i ↔
        (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial := by
    have hx : ((h.symm x : complexProjectiveZeroLocus p') : ℙ ℂ (Fin (n + 1) → ℂ)) =
        φ.mapProjectivization x := by
      simp [h, e]
    rw [hx]
    exact mapProjectivization_notMem_affineOpen_iff hφ _
  have hcomp : (F' ∘ h.symm) ∘ (h ∘ j') = F' ∘ j' := funext fun y ↦ by simp
  refine ⟨_, _, (isManifold_affineZeroLocus hrank' ∞).restrictScalars ℝ, h ∘ j', F' ∘ h.symm,
    h.isOpenEmbedding.comp hj', hF'.comp h.symm.continuous, hcomp ▸ hf', ?_,
    fun x hx ↦ hA' _ fun ⟨y, hy⟩ ↦ hx ⟨y, by simp [hy]⟩, fun x hx ↦ hAF' _ ((hH x).2 hx),
    fun x hx ↦ hpos' _ fun hx' ↦ hx ((hH x).1 hx'), fun a b ha hab ↦ ?_, fun q hq ↦ ?_⟩
  · rwa [h.symm.surjective.range_comp]
  · rw [preimage_comp, ← h.image_eq_preimage_symm]
    exact (hcpt' a b ha hab).image h.continuous
  · rw [hcomp] at hq ⊢
    simpa [Module.finrank_fin_fun] using hindex' q hq

/-- **The Morse function and the tubular neighbourhood of a transverse hyperplane section.** If
`X` is smooth off the hyperplane `{ℓ = 0}` and the hyperplane is transverse to `X`, then `X` is
smooth and carries the Morse function of `TauCeti.exists_isMorse_of_ne_zero`, and the tubular
neighbourhood of the transverse section supplies a neighbourhood `W` of `X ∩ {ℓ = 0}` homotopy
equivalent to it, containing a positive sublevel of that function. The zero form is transverse
to `X` only when `X` is empty, where everything is vacuous. -/
private theorem exists_isMorse_of_sumElim_toMvPolynomial [Fintype ι]
    (hp : ∀ m, (p m).IsHomogeneous (d m))
    (hX : ∀ L ∈ complexProjectiveZeroLocus p,
      L ∉ complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial →
        Surjective (jacobiMatrixAt p L.rep).mulVec)
    (htrans : ∀ L ∈ complexProjectiveZeroLocus
        (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial),
      Surjective (jacobiMatrixAt (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial)
        L.rep).mulVec) :
    ∃ (M : Set (Fin n → ℂ)) (_ : ChartedSpace (Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) M)
      (_ : IsManifold 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) ∞ M)
      (j : M → complexProjectiveZeroLocus p) (F : complexProjectiveZeroLocus p → ℝ)
      (W : Set (complexProjectiveZeroLocus p))
      (hAW : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial} ⊆ W)
      (φ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial} ≃ₕ W),
      φ.toFun = ContinuousMap.inclusion hAW ∧ (∃ δ > 0, {x | F x ≤ δ} ⊆ W) ∧
      IsOpenEmbedding j ∧ Continuous F ∧
      IsMorse 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j) ∧
      BddAbove (range F) ∧ (∀ x ∉ range j, F x ≤ 0) ∧
      (∀ x ∈ {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, F x ≤ 0) ∧
      (∀ a b, 0 < a → a ≤ b → IsCompact (F ⁻¹' Icc a b)) ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j),
        n - Fintype.card ι ≤
          manifoldMorseIndex 𝓘(ℝ, Fin (Fintype.card (Fin n) - Fintype.card ι) → ℂ) (F ∘ j) q := by
  replace hX (L) (hL : L ∈ complexProjectiveZeroLocus p) :=
    mulVec_surjective_jacobiMatrixAt_rep_of_sumElim hX htrans hL
  have : CompactSpace (complexProjectiveZeroLocus p) :=
    isCompact_iff_compactSpace.1 (isClosed_complexProjectiveZeroLocus p).isCompact
  obtain ⟨W, hW, hAW, ψ, hψ⟩ :=
    exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus hp
      (fun _ ↦ Matrix.toMvPolynomial_isHomogeneous _ _) hX htrans
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · -- The zero form vanishes on all of `ℂℙⁿ`, and is transverse to `X` only if `X` is empty.
    have : IsEmpty (complexProjectiveZeroLocus p) := ⟨fun ⟨L, hL⟩ ↦ by
      have h := htrans L (by
        rw [complexProjectiveZeroLocus_sumElim]
        exact ⟨hL, by simp⟩)
      exact (mulVec_surjective_jacobiMatrixAt_sumElim_toMvPolynomial_iff
        (mulVec_surjective_jacobiMatrixAt_of_sumElim h) 0).1 h ⟨0, Matrix.zero_vecMul _⟩⟩
    obtain ⟨M, hMc, hMm, j, F, hj, hF, hf, hbdd, hA, -, -, hcpt, hindex⟩ :=
      exists_isMorse_of_ne_zero (ℓ := Pi.single 0 1) hp (by simp) hX
    exact ⟨M, hMc, hMm, j, F, W, hAW, ψ, hψ, ⟨1, one_pos, fun x _ ↦ isEmptyElim x⟩, hj, hF, hf,
      hbdd, hA, fun x ↦ isEmptyElim x, hcpt, hindex⟩
  obtain ⟨M, hMc, hMm, j, F, hj, hF, hf, hbdd, hA, hAF, hpos, hcpt, hindex⟩ :=
    exists_isMorse_of_ne_zero hp hℓ hX
  exact ⟨M, hMc, hMm, j, F, W, hAW, ψ, hψ,
    exists_pos_sublevel_subset_of_mem_nhdsSet hF hpos (hW.mem_nhdsSet.2 hAW), hj, hF, hf, hbdd,
    hA, hAF, hcpt, hindex⟩

section Lefschetz

variable (hp : ∀ m, (p m).IsHomogeneous (d m))
  (hX : ∀ L ∈ complexProjectiveZeroLocus p,
    L ∉ complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial →
      Surjective (jacobiMatrixAt p L.rep).mulVec)
  (htrans : ∀ L ∈ complexProjectiveZeroLocus
      (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial),
    Surjective (jacobiMatrixAt (Sum.elim p (Matrix.replicateRow Unit ℓ).toMvPolynomial)
      L.rep).mulVec)
include hp hX htrans

variable [Fintype ι]

/-- **Path-component surjectivity for a transverse hyperplane section.** Let `X ⊆ ℂℙⁿ` be the
zero locus of a homogeneous family `p` and `H = {ℓ = 0}` a hyperplane such that `X` is smooth off
`H` and `H` is transverse to `X`. If `X` has positive dimension `n - |ι|`, then
every point of `X` is joined by a path in `X` to a point of `X ∩ H`. -/
theorem exists_joined_complexProjectiveZeroLocus_replicateRow (hd : 0 < n - Fintype.card ι)
    (x : complexProjectiveZeroLocus p) :
    ∃ a : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial},
      Joined (a : complexProjectiveZeroLocus p) x := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.exists_joined_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hd x

/-- **Path-component injectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.exists_joined_complexProjectiveZeroLocus_replicateRow`, if `X` has dimension at least
`2`, then two points of `X ∩ H` are joined by a path in `X` if and only if they are joined by a
path in `X ∩ H`. -/
theorem joined_complexProjectiveZeroLocus_replicateRow_iff (hd : 1 < n - Fintype.card ι)
    {a₀ a₁ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}} :
    Joined (a₀ : complexProjectiveZeroLocus p) (a₁ : complexProjectiveZeroLocus p) ↔
      Joined a₀ a₁ := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.joined_subtypeVal_iff_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hd

/-- **Relative homotopy Lefschetz theorem for a transverse hyperplane section (Milnor,
Theorem 7.4).** Let `X ⊆ ℂℙⁿ` be the zero locus of a homogeneous family `p` and `H = {ℓ = 0}`
a hyperplane such that `X` is smooth off `H` and `H` is transverse to `X`, so that `X` is a smooth
complete intersection of dimension `n - |ι|`. Then
`π_{k+1}(X, X ∩ H, a₀) = 0` for `k + 1 < n - |ι|`. -/
theorem subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Subsingleton (RelHomotopyGroup J
      ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, a₀⟩) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.subsingleton_relHomotopyGroup_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

/-- **Homotopy-group surjectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`, the inclusion
`X ∩ H ↪ X` induces a surjection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for `k < n - |ι|`. -/
theorem surjective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Surjective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.surjective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

/-- **Homotopy-group bijectivity for a transverse hyperplane section.** Under the hypotheses of
`TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`, the inclusion
`X ∩ H ↪ X` induces a bijection `π_k(X ∩ H, a₀) → π_k(X, a₀)` for `k + 1 < n - |ι|`. -/
theorem bijective_homotopyGroupMap_complexProjectiveZeroLocus_replicateRow
    {J : Type v} [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι)
    (a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
      complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}) :
    Bijective (HomotopyGroup.map (N := J) (x := a₀)
      (ContinuousMap.subtypeVal {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial})
      (rfl : (a₀ : complexProjectiveZeroLocus p) = (a₀ : complexProjectiveZeroLocus p))) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.bijective_homotopyGroupMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex
    (hφ ▸ φ.isWeakHomotopyEquivalence) hδ hJ a₀

variable {A_cat : Type v} [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat]

/-- **Homological Lefschetz epimorphism for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the inclusion `X ∩ H ↪ X` induces an epimorphism `H_k(X ∩ H; R) ⟶ H_k(X; R)` for
`k < n - |ι|`. -/
theorem epi_homologyMap_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}))) R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.epi_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (hφ ▸ φ.isIso_homologyMap R k) hδ hk

/-- **Homological Lefschetz isomorphism for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the inclusion `X ∩ H ↪ X` induces an isomorphism `H_k(X ∩ H; R) ≅ H_k(X; R)` for
`k + 1 < n - |ι|`. -/
theorem isIso_homologyMap_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k + 1 < n - Fintype.card ι) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}))) R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.isIso_homologyMap_subtypeVal_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (hφ ▸ φ.isIso_homologyMap R k) hδ hk

/-- **Homological weak Lefschetz theorem for a transverse hyperplane section.** Under the
hypotheses of `TauCeti.subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow`,
the relative singular homology `H_k(X, X ∩ H; R)` vanishes for `k < n - |ι|`. -/
theorem isZero_singularHomology_complexProjectiveZeroLocus_replicateRow (R : A_cat) {k : ℕ}
    (hk : k < n - Fintype.card ι) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
      {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}).singularHomology
      R k) := by
  obtain ⟨M, _, _, j, F, W, hAW, φ, hφ, hδ, hj, hF, hf, hbdd, hA, hAF, hcpt, hindex⟩ :=
    exists_isMorse_of_sumElim_toMvPolynomial hp hX htrans
  exact hf.isZero_singularHomology_ofSubset_of_isOpenEmbedding hj hF hbdd hA hAF hcpt hindex R
    (fun m _ ↦ hφ ▸ φ.isIso_homologyMap R m) hδ hk

end Lefschetz

/-! ### Almost every hyperplane -/

variable [Fintype ι] (hp : ∀ m, (p m).IsHomogeneous (d m))
  (hX : ∀ L ∈ complexProjectiveZeroLocus p, Surjective (jacobiMatrixAt p L.rep).mulVec)
include hp hX

/-- **Relative homotopy Lefschetz theorem for almost every hyperplane.** Let `X ⊆ ℂℙⁿ` be the zero
locus of a homogeneous family `p` whose cone Jacobian is onto at every point, a smooth complete
intersection of dimension `n - |ι|`. For almost every linear form `ℓ`, the relative homotopy sets
`π_{k+1}(X, X ∩ {ℓ = 0}, a₀)` vanish for `k + 1 < n - |ι|` and every basepoint `a₀`. -/
theorem ae_subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow {J : Type v}
    [Finite J] (hJ : Nat.card J + 1 < n - Fintype.card ι) :
    ∀ᵐ ℓ : Fin (n + 1) → ℂ, ∀ a₀ : {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
        complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial},
      Subsingleton (RelHomotopyGroup J
        ⟨TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
          {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
            complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}, a₀⟩) := by
  filter_upwards [ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim hp hX] with ℓ htrans a₀
  exact subsingleton_relHomotopyGroup_complexProjectiveZeroLocus_replicateRow hp
    (fun L hL _ ↦ hX L hL) htrans hJ a₀

/-- **Homological weak Lefschetz theorem for almost every hyperplane.** Let `X ⊆ ℂℙⁿ` be the zero
locus of a homogeneous family `p` whose cone Jacobian is onto at every point, a smooth complete
intersection of dimension `n - |ι|`. For almost every linear form `ℓ`, the relative singular
homology `H_k(X, X ∩ {ℓ = 0}; R)` vanishes for every `k < n - |ι|`. -/
theorem ae_isZero_singularHomology_complexProjectiveZeroLocus_replicateRow {A_cat : Type v}
    [Category.{w} A_cat] [Abelian A_cat] [HasCoproducts.{0} A_cat] (R : A_cat) :
    ∀ᵐ ℓ : Fin (n + 1) → ℂ, ∀ k < n - Fintype.card ι,
      IsZero ((TopPair.ofSubset (X := TopCat.of (complexProjectiveZeroLocus p))
        {x : complexProjectiveZeroLocus p | (x : ℙ ℂ (Fin (n + 1) → ℂ)) ∈
          complexProjectiveZeroLocus (Matrix.replicateRow Unit ℓ).toMvPolynomial}).singularHomology
      R k) := by
  filter_upwards [ae_forall_mem_mulVec_surjective_jacobiMatrixAt_sumElim hp hX] with ℓ htrans k hk
  exact isZero_singularHomology_complexProjectiveZeroLocus_replicateRow hp
    (fun L hL _ ↦ hX L hL) htrans R hk

end LinearHyperplane

end TauCeti
