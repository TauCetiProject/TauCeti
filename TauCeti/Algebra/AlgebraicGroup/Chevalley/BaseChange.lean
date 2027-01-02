/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology

/-!
# Matrix points of a Chevalley group as points of its base change

Let `D` be a Chevalley datum with group scheme `G_D` over `ℤ`, and let `K` be a commutative ring.
For a commutative `K`-algebra `B`, the group `D.points B` of matrices is the group of `B`-points of
the base change of `G_D` to `K`. The identification is natural in `B` and carries root elements to
values of the base changes of the root subgroups `𝔾ₐ → G_D`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.baseChangePointsMulEquiv`: the matrix points over a `K`-algebra
  as points of the base change of `G_D` to `K`.
* `TauCeti.DynkinType.ChevalleyDatum.baseChangePointsContinuousMulEquiv`: the same identification
  over a topological ring, as an isomorphism of topological groups.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.mapValue_baseChangePointsMulEquiv`: the identification is
  natural in the `K`-algebra.
* `TauCeti.DynkinType.ChevalleyDatum.baseChangePointsMulEquiv_rootSubgroupPoints`: root elements
  are values of the base changes of the root subgroups.
* `TauCeti.DynkinType.ChevalleyDatum.baseChangePointsMulEquiv_mem_quotientPointsSubgroup_iff`: the
  points of the base change of a closed subgroup scheme of `G_D`.
* `TauCeti.DynkinType.ChevalleyDatum.mem_range_map_iff_forall_baseChangePointsMulEquiv`: a matrix
  point comes from a subring exactly when the coordinate functions of `G_D` take values in the
  subring at the corresponding point.
-/

public section

open scoped TensorProduct

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

/-- The matrix points of a Chevalley datum over a commutative `K`-algebra `B` are the `B`-points of
its group scheme over `K`. -/
noncomputable def baseChangePointsMulEquiv :
    D.points B ≃* WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B) :=
  ((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).symm.trans
    AlgHom.baseChangePointsMulEquiv

variable {K B}

-- The simp lemmas below are tagged `simp↓`: simplifying subterms first unfolds the carrier of
-- `D.coordinateHopfAlgebra` in their types, after which the left-hand sides no longer match.

/-- The point attached to a matrix `g` sends `s ⊗ h` to `s` times the value of `h` at `g`. -/
@[simp↓]
theorem baseChangePointsMulEquiv_apply_tmul (g : D.points B) (s : K)
    (h : D.coordinateHopfAlgebra) :
    (D.baseChangePointsMulEquiv K B g).ofConv (s ⊗ₜ h) =
      s • (((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).symm g).ofConv h := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, AlgHom.baseChangePointsMulEquiv_apply_tmul]

/-- The matrix of a point of the base change is the value of the universal matrix. -/
@[simp↓]
theorem coe_baseChangePointsMulEquiv_symm_apply
    (q : WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B)) :
    (((D.baseChangePointsMulEquiv K B).symm q : D.points B) :
        Matrix.GeneralLinearGroup (Fin D.dim) B).val =
      D.coordinateMatrix.map fun h ↦ q.ofConv (1 ⊗ₜ h) := by
  obtain ⟨g, rfl⟩ := (D.baseChangePointsMulEquiv K B).surjective q
  rw [MulEquiv.symm_apply_apply, ← D.map_ofConv_symm_coordinateMatrix g]
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, baseChangePointsMulEquiv_apply_tmul, one_smul]

/-- **Naturality in the coefficients**: a map of `K`-algebras acts on the points of the base change
as it acts on matrices. -/
theorem mapValue_baseChangePointsMulEquiv {C : Type*} [CommRing C] [Algebra K C] (φ : B →ₐ[K] C)
    (g : D.points B) :
    AlgHom.mapValue φ (D.baseChangePointsMulEquiv K B g) = D.baseChangePointsMulEquiv K C
      ((D.pointsPresentation B).map (D.pointsPresentation C) φ g) := by
  rw [← MulEquiv.symm_apply_eq]
  apply Subtype.ext
  apply Units.ext
  have hg := D.coe_baseChangePointsMulEquiv_symm_apply (D.baseChangePointsMulEquiv K B g)
  rw [MulEquiv.symm_apply_apply] at hg
  rw [coe_baseChangePointsMulEquiv_symm_apply, GeneralLinear.IntegralPointsPresentation.coe_map]
  ext i j
  simp [hg, AlgHom.mapValue_apply, -baseChangePointsMulEquiv_apply_tmul]

/-- The root element `x_γ(b)` is the image of `b` under the base change to `K` of the root subgroup
`𝔾ₐ → G_D` of `γ`. -/
theorem baseChangePointsMulEquiv_rootSubgroupPoints (γ : Fin t.numRoots) (b : B) :
    D.baseChangePointsMulEquiv K B (D.rootSubgroupPoints γ B (.ofAdd b)) =
      ((AdditiveGroup.gaScalarTensorBialgEquiv (k := ℤ) (K := K)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id K K)
          (D.rootSubgroupCoordinateMap γ).hom)).mapDomain
        (AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd b)) := by
  rw [BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange, baseChangePointsMulEquiv,
    MulEquiv.trans_apply]
  congr 1
  rw [MulEquiv.symm_apply_eq, mulEquiv_mapDomain_rootSubgroupCoordinateMap,
    MulEquiv.apply_symm_apply]

/-- **Points of a base-changed closed subgroup scheme.** A matrix point over a `K`-algebra lies in
the base change to `K` of the closed subgroup scheme of `G_D` cut out by `J` exactly when it lies in
that closed subgroup scheme. -/
theorem baseChangePointsMulEquiv_mem_quotientPointsSubgroup_iff
    (J : HopfIdeal ℤ D.coordinateHopfAlgebra) (g : D.points B) :
    D.baseChangePointsMulEquiv K B g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (CommHopfAlgCat.baseChange (K := K) D.coordinateHopfAlgebra)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J) (CommAlgCat.of K B) ↔
      ((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).symm g ∈
        CommHopfAlgCat.quotientPointsSubgroup D.coordinateHopfAlgebra J (CommAlgCat.of ℤ B) := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem J _).symm

/-- **Integral points.** Let `f : A → B` be an injective ring homomorphism to a `K`-algebra. A
matrix point over `B` comes from a point over `A` exactly when the coordinate functions of the
integral group scheme `G_D` take values in the image of `f` at the corresponding point of the base
change of `G_D` to `K`. -/
theorem mem_range_map_iff_forall_baseChangePointsMulEquiv {A : Type*} [CommRing A] {f : A →+* B}
    (hf : Function.Injective f) {g : D.points B} :
    g ∈ ((D.pointsPresentation A).map (D.pointsPresentation B) f).range ↔
      ∀ h : D.coordinateHopfAlgebra,
        (D.baseChangePointsMulEquiv K B g).ofConv (1 ⊗ₜ h) ∈ f.range := by
  -- Read a point of the datum as a homomorphism from the coordinate algebra.
  have hmap (q : WithConv (D.coordinateHopfAlgebra →ₐ[ℤ] A)) :
      (D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)
          (WithConv.toConv (f.toIntAlgHom.comp q.ofConv)) =
        (D.pointsPresentation A).map (D.pointsPresentation B) f
          ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A) q) :=
    (D.pointsPresentation A).mulEquiv_toConv_comp (A := CommAlgCat.of ℤ A)
      (B := CommAlgCat.of ℤ B) (D.pointsPresentation B) f.toIntAlgHom q.ofConv
  constructor
  · rintro ⟨k, rfl⟩ h
    obtain ⟨q, rfl⟩ := ((D.pointsPresentation A).mulEquiv (A := CommAlgCat.of ℤ A)).surjective k
    rw [← hmap, baseChangePointsMulEquiv_apply_tmul, one_smul, MulEquiv.symm_apply_apply]
    exact ⟨q.ofConv h, rfl⟩
  · intro h
    obtain ⟨q, rfl⟩ := ((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).surjective g
    have hq (h' : D.coordinateHopfAlgebra) : q.ofConv h' ∈ f.toIntAlgHom.range := by
      obtain ⟨a, ha⟩ := h h'
      rw [baseChangePointsMulEquiv_apply_tmul, one_smul, MulEquiv.symm_apply_apply] at ha
      exact ⟨a, ha⟩
    let e := AlgEquiv.ofInjective f.toIntAlgHom hf
    refine ⟨_, (hmap (.toConv (e.symm.toAlgHom.comp (q.ofConv.codRestrict _ hq)))).symm.trans
      (congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun h' ↦ ?_)))⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q.ofConv h', hq h'⟩)

section Topology

open PointTopology

variable [TopologicalSpace B] [IsTopologicalRing B]

variable (K B) in
/-- Over a topological ring, the identification of the matrix points with the points of the base
change is a homeomorphism. -/
private theorem isHomeomorph_baseChangePointsMulEquiv :
    IsHomeomorph (D.baseChangePointsMulEquiv K B) := by
  let e := ((D.pointsPresentation B).mulEquiv (A := CommAlgCat.of ℤ B)).toEquiv
    |>.toHomeomorphOfIsInducing (D.pointsPresentation B).isHomeomorph_mulEquiv.isInducing
  -- By definition `D.baseChangePointsMulEquiv K B` is `e.symm` followed by base change of points.
  have h : ⇑(D.baseChangePointsMulEquiv K B) =
      baseChangePointsContinuousMulEquiv (k := ℤ) (K := K) ∘ e.symm :=
    funext fun _ ↦ (baseChangePointsContinuousMulEquiv_apply _).symm
  rw [h]
  exact baseChangePointsContinuousMulEquiv.toHomeomorph.isHomeomorph.comp e.symm.isHomeomorph

variable (K B) in
/-- Over a topological `K`-algebra `B`, the identification `baseChangePointsMulEquiv` of the matrix
points, with the topology of matrices, and the points of the base change, with the topology of
points, as an isomorphism of topological groups. -/
noncomputable def baseChangePointsContinuousMulEquiv :
    D.points B ≃ₜ* WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] B) :=
  (D.baseChangePointsMulEquiv K B).toContinuousMulEquiv fun _ ↦
    (D.isHomeomorph_baseChangePointsMulEquiv K B).isQuotientMap.isOpen_preimage

@[simp↓]
theorem baseChangePointsContinuousMulEquiv_apply (g : D.points B) :
    D.baseChangePointsContinuousMulEquiv K B g = D.baseChangePointsMulEquiv K B g :=
  (rfl)

end Topology

end TauCeti.DynkinType.ChevalleyDatum
