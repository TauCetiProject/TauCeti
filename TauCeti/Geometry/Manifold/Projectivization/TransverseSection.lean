/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus

import TauCeti.Geometry.Manifold.Complex.Immersion
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Tubular neighbourhoods of transverse sections of projective zero loci

Let `X = complexProjectiveZeroLocus p ⊆ ℂℙⁿ` be the zero locus of a finite homogeneous family `p`
with surjective cone Jacobian at every point, so that `X` is a complex submanifold of `ℂℙⁿ`, and let
`q` be a homogeneous family transverse to `X`: the joined family `Sum.elim p q` has surjective cone
Jacobian at every point of the section `X ∩ Z(q)`. Then `X ∩ Z(q)` is a complex submanifold of
`X`, and the inclusion of the submanifold `X ∩ Z(q)` into the manifold `X` is a smooth embedding,
so it has a tubular neighbourhood. The straight-line contraction of the fibres of its normal bundle
makes `X ∩ Z(q)` a strong deformation retract of an open neighbourhood `W`
(`TauCeti.SmoothEmbedding.exists_deformation_subset`), so the inclusion `(X ∩ Z(q)) ↪ W` is a
homotopy equivalence. This is the neighbourhood hypothesis of the Lefschetz theorems of
`TauCeti.Geometry.Manifold.Projectivization.Lefschetz`, for hyperplane and hypersurface sections.

## Main results

* `TauCeti.isSmoothEmbedding_inclusion_complexProjectiveZeroLocus_sumElim`: for smooth `X` and
  a transverse homogeneous family `q`, the section `X ∩ Z(q)` is a complex submanifold of `X`.
* `TauCeti.exists_isOpen_homotopyEquiv_complexProjectiveZeroLocus_mem_complexProjectiveZeroLocus`:
  for smooth `X` and a transverse homogeneous family `q`, the inclusion of `X ∩ Z(q)` into some
  open neighbourhood in `X` is a homotopy equivalence.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24, for tubular
  neighbourhoods.
-/

public section

open Function Set Topology
open scoped ContDiff ContinuousMap LinearAlgebra.Projectivization Manifold

namespace TauCeti

variable {n : ℕ} {ι κ : Type*} {p : ι → MvPolynomial (Fin (n + 1)) ℂ} {d : ι → ℕ}
  {q : κ → MvPolynomial (Fin (n + 1)) ℂ} {e : κ → ℕ}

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

end TauCeti
