/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Sign
public import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The quotient topology on the projective general linear group

Mathlib defines `PGL(n, R)` as the quotient of `GL n R` by its centre, as a `def` carrying no
topology. For a commutative ring `R` with a topology we give it the quotient topology of `GL n R`,
the topology Mathlib puts on the quotient group `GL n R ⧸ Subgroup.center (GL n R)`, so that the
projection `GL n R → PGL(n, R)` is a continuous quotient map. When `R` is moreover a topological
ring, `PGL(n, R)` is a topological group, the projection is an open quotient map, and the map
`PSL(n, R) → PGL(n, R)`, induced by the inclusion of `SL n R` in `GL n R`, is continuous. If in
addition `R` is Hausdorff, the centre of `GL n R` is closed, so `PGL(n, R)` is a regular Hausdorff
space.

Over `ℝ` the map `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding. Its inverse on the image is induced
by `g ↦ |det g|^(-1/n) g` on the open set of matrices of positive determinant, which rescales such
a matrix to determinant one. In even dimension the image is the subgroup of classes of positive
determinant, which is open because the sign of the determinant is continuous; for `n` nonempty it
has index two (`Matrix.ProjGenLinGroup.index_range_toPGL_eq_two`). In odd dimension the map is a
homeomorphism. In dimension two this compares discrete subgroups of the orientation-preserving
isometry group `PSL(2, ℝ)` of the hyperbolic plane with discrete subgroups of the full isometry
group `PGL(2, ℝ)`. For `n = 2` and matrices of positive determinant, the same normalization is the
homomorphism `glPosToSL2R` and its projectivization `glPosToPSL2R` in
`TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup`, split out of the AINTLIB
`LeanModularForms` port
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

## Main definitions

* `Matrix.ProjGenLinGroup.instTopologicalSpacePGL`: the quotient topology on `PGL(n, R)`.

## Main results

* `Matrix.ProjGenLinGroup.isQuotientMap_mk`: for any topology on `R`, the projection
  `GL n R → PGL(n, R)` is a quotient map.
* `Matrix.ProjGenLinGroup.isOpenQuotientMap_mk`: for a topological commutative ring `R`, the
  projection is an open quotient map.
* For a topological commutative ring `R`, `PGL(n, R)` is a topological group (an
  `IsTopologicalGroup` instance), and a `T3Space` when `R` is moreover Hausdorff.
* `Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL`: for a topological commutative ring `R`,
  the map `PSL(n, R) → PGL(n, R)` is continuous.
* `Matrix.ProjGenLinGroup.continuous_signDet`: in even dimension, over a linearly ordered
  topological commutative ring with the order topology, the sign of the determinant is continuous.
* `Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL`: over `ℝ`, the map
  `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding.

## References

* S. Katok, *Fuchsian Groups*, University of Chicago Press, 1992, Chapter 1.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, §33.
-/

public section

open scoped MatrixGroups
open Topology

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]

/-- The quotient topology of `GL n R` on `PGL(n, R)`, the topology of the quotient group
`GL n R ⧸ Subgroup.center (GL n R)`. -/
instance instTopologicalSpacePGL : TopologicalSpace PGL(n, R) :=
  inferInstanceAs (TopologicalSpace (GL n R ⧸ Subgroup.center (GL n R)))

/-- The projection `GL n R → PGL(n, R)` is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.isQuotientMap_mk _

/-- The projection `GL n R → PGL(n, R)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.continuous_mk

variable [IsTopologicalRing R]

/-- For a topological commutative ring `R`, the projection `GL n R → PGL(n, R)` is an open quotient
map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : GL n R → PGL(n, R)) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- For a topological commutative ring `R`, `PGL(n, R)` is a topological group, as the quotient of
the topological group `GL n R` by a normal subgroup. -/
instance : IsTopologicalGroup PGL(n, R) :=
  inferInstanceAs (IsTopologicalGroup (GL n R ⧸ Subgroup.center (GL n R)))

/-- For a Hausdorff topological commutative ring `R`, the centre of `GL n R` is closed, so the
quotient `PGL(n, R)` is regular Hausdorff. -/
instance [T2Space R] : T3Space PGL(n, R) :=
  inferInstanceAs (T3Space (GL n R ⧸ Subgroup.center (GL n R)))

section Sign

variable [Fact (Even (Fintype.card n))] [LinearOrder R] [IsStrictOrderedRing R] [OrderTopology R]

/-- In even dimension, over a linearly ordered topological commutative ring with the order
topology, the sign of the determinant is continuous on `PGL(n, R)`: the determinant of an
invertible matrix is nonzero, and the sign is continuous away from zero. -/
@[continuity, fun_prop]
theorem continuous_signDet : Continuous (signDet : PGL(n, R) → SignTypeˣ) := by
  have h : Continuous fun x : PGL(n, R) ↦ (signDet x : SignType) := by
    refine isQuotientMap_mk.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun g ↦ ?_)
    simp only [Function.comp_def, val_signDet_mk]
    exact (continuousAt_sign_of_ne_zero g.det.ne_zero).comp (f := fun x : GL n R ↦ (x.det : R))
      (Units.continuous_val.comp GeneralLinearGroup.continuous_det).continuousAt
  exact Units.continuous_iff.mpr
    ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩

end Sign

end Matrix.ProjGenLinGroup

namespace Matrix.ProjectiveSpecialLinearGroup

open ProjGenLinGroup

section Continuous

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-- For a topological commutative ring `R`, the map `PSL(n, R) → PGL(n, R)` induced by the
inclusion of `SL n R` in `GL n R` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toPGL : Continuous (toPGL : ProjectiveSpecialLinearGroup n R → PGL(n, R)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    simpa only [Function.comp_def, toPGL_mk] using
      ProjGenLinGroup.continuous_mk.comp SpecialLinearGroup.continuous_toGL

end Continuous

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive scalar `|det g|^(-1/n)`, which rescales `g` to a matrix of determinant `±1`. -/
private noncomputable def normScalar (g : GL n ℝ) : ℝ :=
  (|(g.det : ℝ)| ^ ((Fintype.card n : ℝ)⁻¹))⁻¹

private theorem continuous_normScalar : Continuous (normScalar (n := n)) :=
  ((Units.continuous_val.comp GeneralLinearGroup.continuous_det).abs.rpow_const
    fun _ ↦ Or.inr (by positivity)).inv₀
      fun g ↦ (Real.rpow_pos_of_pos (abs_pos.mpr g.det.ne_zero) _).ne'

private theorem normScalar_pos (g : GL n ℝ) : 0 < normScalar g :=
  inv_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr g.det.ne_zero) _)

private theorem normScalar_pow (g : GL n ℝ) :
    normScalar g ^ Fintype.card n = |(g.det : ℝ)|⁻¹ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [normScalar]
  rw [normScalar, inv_pow, Real.rpow_inv_natCast_pow (abs_nonneg _) Fintype.card_ne_zero]

/-- A matrix of determinant one needs no rescaling. -/
private theorem normScalar_toGL (s : SpecialLinearGroup n ℝ) :
    normScalar (SpecialLinearGroup.toGL s) = 1 := by
  simp [normScalar]

/-- The image of a subset `U` of `PSL(n, ℝ)` in `PGL(n, ℝ)` is the image of the matrices of
positive determinant whose rescaling to determinant one lies over `U`. Here `W` is a set of
matrices cutting out the preimage of `U` in `SL(n, ℝ)`. -/
private theorem image_toPGL_eq_image_mk {U : Set (ProjectiveSpecialLinearGroup n ℝ)}
    {W : Set (Matrix n n ℝ)}
    (hWU : Subtype.val ⁻¹' W = (QuotientGroup.mk ⁻¹' U : Set (SpecialLinearGroup n ℝ))) :
    toPGL '' U = (mk : GL n ℝ → PGL(n, ℝ)) ''
      ({g | 0 < (g.det : ℝ)} ∩ (fun g : GL n ℝ ↦ normScalar g • (g : Matrix n n ℝ)) ⁻¹' W) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective u
    have hs : s ∈ (Subtype.val ⁻¹' W : Set (SpecialLinearGroup n ℝ)) := hWU ▸ hu
    refine ⟨SpecialLinearGroup.toGL s, ⟨by simp, ?_⟩, (toPGL_mk s).symm⟩
    simpa [normScalar_toGL] using Set.mem_preimage.mp hs
  · rintro ⟨g, ⟨hg, hgW⟩, rfl⟩
    have hdet : (normScalar g • (g : Matrix n n ℝ)).det = 1 := by
      rw [Matrix.det_smul, normScalar_pow, ← GeneralLinearGroup.val_det_apply, abs_of_pos hg,
        inv_mul_cancel₀ hg.ne']
    obtain ⟨s, hs⟩ : ∃ s : SpecialLinearGroup n ℝ,
        (s : Matrix n n ℝ) = normScalar g • (g : Matrix n n ℝ) := ⟨⟨_, hdet⟩, rfl⟩
    have hsW : s ∈ (Subtype.val ⁻¹' W : Set (SpecialLinearGroup n ℝ)) :=
      show (s : Matrix n n ℝ) ∈ W from hs ▸ (hgW : normScalar g • (g : Matrix n n ℝ) ∈ W)
    have hsU : s ∈ (QuotientGroup.mk ⁻¹' U : Set (SpecialLinearGroup n ℝ)) := hWU ▸ hsW
    refine ⟨s, hsU,
      (mk_eq_mk_iff.mpr ⟨Units.mk0 _ (normScalar_pos g).ne', Units.ext ?_⟩).symm⟩
    rw [SpecialLinearGroup.coe_GL_coe_matrix, hs]
    simp [← Matrix.smul_one_eq_diagonal]

/-- Over `ℝ`, the map `PSL(n, ℝ) → PGL(n, ℝ)` is open. -/
theorem isOpenMap_toPGL : IsOpenMap (toPGL : ProjectiveSpecialLinearGroup n ℝ → PGL(n, ℝ)) := by
  intro U hU
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp (hU.preimage QuotientGroup.continuous_mk)
  rw [image_toPGL_eq_image_mk hWU]
  exact isOpenQuotientMap_mk.isOpenMap _ ((isOpen_lt continuous_const
    (Units.continuous_val.comp GeneralLinearGroup.continuous_det)).inter
      (hW.preimage (continuous_normScalar.smul Units.continuous_val)))

/-- Over `ℝ`, the map `PSL(n, ℝ) → PGL(n, ℝ)` is an open embedding. In even dimension its image is
the open subgroup of classes of positive determinant (`Matrix.ProjGenLinGroup.ker_signDet`). -/
theorem isOpenEmbedding_toPGL :
    IsOpenEmbedding (toPGL : ProjectiveSpecialLinearGroup n ℝ → PGL(n, ℝ)) :=
  .of_continuous_injective_isOpenMap continuous_toPGL toPGL_injective isOpenMap_toPGL

end Real

end Matrix.ProjectiveSpecialLinearGroup
