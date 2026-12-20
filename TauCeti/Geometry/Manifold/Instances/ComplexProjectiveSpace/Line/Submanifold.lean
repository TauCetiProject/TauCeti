/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Submanifold.Affine
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.PointedIncidence
public import TauCeti.Geometry.Manifold.Instances.Grassmannian
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization

/-!
# The pointed line incidence correspondence is a complex submanifold

For a finite type of labels `L`, the pointed line incidence correspondence
`TauCeti.ComplexProjectiveSpace.pointedLineIncidence n L` of `CPⁿ⁺¹` consists of the pairs `(W, x)`
of a plane `W` of `ℂⁿ⁺²` and a family of points `x l` of its line `ℙ(W)`. This file proves that it
is a complex analytic submanifold of `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` of complex dimension `2 n + |L|`
(`TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`): the Grassmannian
has dimension `2 n`, and each point moves on a line, a copy of `CP¹`. It is compact
(`TauCeti.ComplexProjectiveSpace.isCompact_pointedLineIncidence`), and
`TauCeti.IsMAnalyticSubmanifold.exists_isSmoothEmbedding` makes it a compact complex manifold whose
inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` is an analytic embedding. This file fixes such an atlas,
modelled on `ℂ^(2 n + |L|)` (`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`,
`TauCeti.ComplexProjectiveSpace.instIsManifoldPointedLineIncidence`,
`TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_subtypeVal_pointedLineIncidence`). Any two such
atlases have the same analytic maximal atlas, since a chart of one is analytic for the other
through the embedding, so maps into the compact manifold are tested for smoothness after the
inclusion (`Manifold.IsSmoothEmbedding.contMDiffAt_iff_comp`).

For three labels, every three-pointed genus-zero stable map in the line class of `CPⁿ⁺¹` gives a
point of the incidence correspondence, and the three-pointed lines form a dense open subset of it
(`TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.PointedIncidence`). Its dimension
`2 n + 3` is the dimension `(n + 1) + (n + 1) + 1 + 3 - 3` of the space of three-pointed genus-zero
stable maps of degree one to `CPⁿ⁺¹`.

The proof straightens the incidence correspondence in charts adapted to it.

* **Adapted charts.** Around a point `(W, x)`, choose an ordering `σ` of the coordinates of `ℂⁿ⁺²`
  in whose graph chart `W` lies, so that `W` is spanned by the rows of `(1 | A)` read in the
  ordering `σ`. A vector of `W` has as its remaining coordinates the products of its pivot
  coordinates with `A`, so a nonzero one has a nonzero pivot coordinate
  (`TauCeti.finiteGrassmannian.exists_apply_castAdd_ne_zero_of_mem_orderedGraph`), and each point
  `x l` lies in the affine chart of `CPⁿ⁺¹` normalizing one of the pivot coordinates. In the
  product of the graph chart and these affine charts, the coordinates `(A, z)` describe a point of
  the incidence correspondence exactly when each vector `Fin.insertNth κ_l 1 (z l)`, with `κ_l`
  the pivot coordinate normalized for the point labelled `l`, lies in the plane of `A`.
* **The shear.** Subtracting from the remaining coordinates of these vectors the products of their
  pivot coordinates with `A` is a polynomial automorphism of the chart coordinates, with
  polynomial inverse. It carries the incidence correspondence onto the linear subspace on which the
  remaining coordinates of all points vanish, which has dimension `2 n + |L|`, and linear subspaces
  are analytic submanifolds.

## Main results

* `TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`: the pointed line
  incidence correspondence is a complex analytic submanifold of dimension `2 n + |L|`.
* `TauCeti.ComplexProjectiveSpace.instIsManifoldPointedLineIncidence`,
  `TauCeti.ComplexProjectiveSpace.instCompactSpacePointedLineIncidence`,
  `TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_subtypeVal_pointedLineIncidence`: with the
  fixed atlas it is a compact complex manifold, analytically embedded in
  `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §5 (the
  Grassmannian, its affine coordinate charts, and incidence correspondences).
* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Theorem 2
  (the dimension of the spaces of genus-zero stable maps to projective space).
-/

public section

open Function Set
open scoped Manifold ContDiff LinearAlgebra.Projectivization Matrix

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### Graph coordinates of the points of a plane -/

section Correction

variable {q : ℕ} (σ : Fin (2 + q) ≃ Fin (n + 2))

/-- The correction of `v` for the plane of `A` in the ordering `σ`: zero in the pivot coordinates
`σ (Fin.castAdd q i)`, and in the remaining coordinates `σ (Fin.natAdd 2 j)` the value
`(∑ i, v (σ (Fin.castAdd q i)) A i j)` that a vector of the plane with the pivot coordinates of `v`
takes there. -/
private noncomputable def graphCorrection (A : Fin 2 → Fin q → ℂ) (v : Fin (n + 2) → ℂ) :
    Fin (n + 2) → ℂ :=
  fun x ↦ Fin.append (0 : Fin 2 → ℂ)
    ((fun i ↦ v (σ (Fin.castAdd q i))) ᵥ* Matrix.of A) (σ.symm x)

private theorem graphCorrection_castAdd (A : Fin 2 → Fin q → ℂ) (v : Fin (n + 2) → ℂ)
    (i : Fin 2) : graphCorrection σ A v (σ (Fin.castAdd q i)) = 0 := by
  simp [graphCorrection]

private theorem graphCorrection_natAdd (A : Fin 2 → Fin q → ℂ) (v : Fin (n + 2) → ℂ)
    (j : Fin q) : graphCorrection σ A v (σ (Fin.natAdd 2 j)) =
      ((fun i ↦ v (σ (Fin.castAdd q i))) ᵥ* Matrix.of A) j := by
  simp [graphCorrection]

/-- The correction only depends on the pivot coordinates. -/
private theorem graphCorrection_congr (A : Fin 2 → Fin q → ℂ) {v w : Fin (n + 2) → ℂ}
    (h : ∀ i, v (σ (Fin.castAdd q i)) = w (σ (Fin.castAdd q i))) :
    graphCorrection σ A v = graphCorrection σ A w := by
  have hvw : (fun i ↦ v (σ (Fin.castAdd q i))) = fun i ↦ w (σ (Fin.castAdd q i)) := funext h
  unfold graphCorrection
  rw [hvw]

/-- A vector lies in the plane of `A` in the ordering `σ` exactly when subtracting its correction
leaves it with no remaining coordinates. -/
private theorem mem_orderedGraph_iff_sub_graphCorrection (A : Fin 2 → Fin q → ℂ)
    (v : Fin (n + 2) → ℂ) :
    v ∈ (finiteGrassmannian.orderedGraph σ (Matrix.of A)).val ↔
      ∀ j, (v - graphCorrection σ A v) (σ (Fin.natAdd 2 j)) = 0 := by
  rw [finiteGrassmannian.mem_orderedGraph_iff, funext_iff]
  simp only [Pi.sub_apply, graphCorrection_natAdd, sub_eq_zero]

private theorem contDiff_graphCorrection_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {A : X → Fin 2 → Fin q → ℂ} {v : X → Fin (n + 2) → ℂ}
    (hA : ContDiff ℂ ω A) (hv : ContDiff ℂ ω v) (x : Fin (n + 2)) :
    ContDiff ℂ ω fun y ↦ graphCorrection σ (A y) (v y) x := by
  simp only [graphCorrection]
  generalize σ.symm x = i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]
    exact contDiff_const
  · simp only [Fin.append_right, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    have hA' : ∀ i j, ContDiff ℂ ω fun y ↦ A y i j := fun i j ↦
      contDiff_pi.1 (contDiff_pi.1 hA i) j
    have hv' : ∀ x, ContDiff ℂ ω fun y ↦ v y x := fun x ↦ contDiff_pi.1 hv x
    exact ((hv' _).mul (hA' _ _)).add ((hv' _).mul (hA' _ _))

/-- Adding a multiple of a correction does not change the correction, since corrections vanish in
the pivot coordinates. -/
private theorem graphCorrection_add_smul_graphCorrection (A : Fin 2 → Fin q → ℂ)
    (v w : Fin (n + 2) → ℂ) (c : ℂ) :
    graphCorrection σ A (v + c • graphCorrection σ A w) = graphCorrection σ A v :=
  graphCorrection_congr σ _ fun i ↦ by simp [graphCorrection_castAdd]

end Correction

/-! ### The shear straightening the incidence correspondence -/

section Shear

variable {L : Type*} {q : ℕ} (σ : Fin (2 + q) ≃ Fin (n + 2)) (k : L → Fin 2)

/-- The shear by `s` of the chart coordinates `(A, z)`: to the affine coordinates `z l` of the
point labelled `l`, in the chart normalizing its pivot coordinate `σ (Fin.castAdd q (k l))`, it
adds `s` times the correction for the plane of `A`. The shears by `-1` and `1` are inverse to each
other. -/
private noncomputable def shearBy (s : ℂ) (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) :
    (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ) :=
  (w.1, fun l ↦ w.2 l + Fin.removeNth (σ (Fin.castAdd q (k l)))
    (s • graphCorrection σ w.1 (Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1
      (w.2 l))))

@[simp]
private theorem shearBy_fst (s : ℂ) (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) :
    (shearBy σ k s w).1 = w.1 :=
  rfl

private theorem shearBy_snd_apply (s : ℂ) (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ))
    (l : L) :
    (shearBy σ k s w).2 l = w.2 l + Fin.removeNth (σ (Fin.castAdd q (k l)))
      (s • graphCorrection σ w.1 (Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1
        (w.2 l))) :=
  rfl

private theorem insertNth_shearBy (s : ℂ) (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ))
    (l : L) :
    Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1 ((shearBy σ k s w).2 l) =
      Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1 (w.2 l) +
        s • graphCorrection σ w.1 (Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1
          (w.2 l)) := by
  have hd : (s • graphCorrection σ w.1 (Fin.insertNth (α := fun _ ↦ ℂ)
      (σ (Fin.castAdd q (k l))) 1 (w.2 l))) (σ (Fin.castAdd q (k l))) = 0 := by
    simp [graphCorrection_castAdd]
  rw [shearBy_snd_apply]
  conv_rhs => rw [← Fin.insertNth_self_removeNth (σ (Fin.castAdd q (k l))) (s • _), hd,
    ← Fin.insertNth_add, add_zero]

private theorem shearBy_shearBy_neg (s : ℂ) (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) :
    shearBy σ k s (shearBy σ k (-s) w) = w := by
  refine Prod.ext (by simp) (funext fun l ↦ ?_)
  rw [shearBy_snd_apply, shearBy_fst, insertNth_shearBy, graphCorrection_add_smul_graphCorrection,
    shearBy_snd_apply]
  ext i
  simp [Fin.removeNth]

private theorem contDiff_shearBy [Fintype L] (s : ℂ) :
    ContDiff ℂ ω (shearBy (L := L) σ k s) := by
  refine contDiff_fst.prodMk (contDiff_pi.2 fun l ↦ contDiff_pi.2 fun i ↦ ?_)
  simp only [Pi.add_apply, Fin.removeNth, Pi.smul_apply, smul_eq_mul]
  exact (contDiff_pi.1 (contDiff_pi.1 contDiff_snd l) i).add (contDiff_const.mul
    (contDiff_graphCorrection_apply σ contDiff_fst
      (contDiff_const.finInsertNth (F := fun _ ↦ ℂ) _ (contDiff_pi.1 contDiff_snd l)) _))

/-- The shear by `-1` as a homeomorphism of the chart coordinates, with inverse the shear by `1`;
both are polynomial. -/
@[simps]
private noncomputable def shearHomeomorph [Fintype L] :
    ((Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) ≃ₜ
      ((Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) where
  toFun := shearBy σ k (-1)
  invFun := shearBy σ k 1
  left_inv w := by simpa using shearBy_shearBy_neg σ k 1 w
  right_inv w := by simpa using shearBy_shearBy_neg σ k (-1) w
  continuous_toFun := (contDiff_shearBy σ k _).continuous
  continuous_invFun := (contDiff_shearBy σ k _).continuous

end Shear

/-! ### The kernel of the remaining coordinates -/

section Kernel

variable {L : Type*} {q : ℕ} (σ : Fin (2 + q) ≃ Fin (n + 2)) (k : L → Fin 2)

/-- The affine coordinate, in the chart of the point labelled `l`, of the remaining coordinate
`σ (Fin.natAdd 2 j)`. -/
private noncomputable def graphIndex (l : L) (j : Fin q) : Fin (n + 1) :=
  (Fin.exists_succAbove_eq (σ.injective.ne (Fin.natAdd_ne_castAdd (k l) j))).choose

private theorem succAbove_graphIndex (l : L) (j : Fin q) :
    (σ (Fin.castAdd q (k l))).succAbove (graphIndex σ k l j) = σ (Fin.natAdd 2 j) :=
  (Fin.exists_succAbove_eq (σ.injective.ne (Fin.natAdd_ne_castAdd (k l) j))).choose_spec

private theorem graphIndex_injective (l : L) : Injective (graphIndex σ k l) := fun j j' h ↦ by
  have h' := congrArg (σ (Fin.castAdd q (k l))).succAbove h
  rw [succAbove_graphIndex, succAbove_graphIndex] at h'
  exact Fin.ext (by simpa using congrArg Fin.val (σ.injective h'))

/-- The remaining coordinates of the points, read in their affine charts. -/
private noncomputable def graphCoordinates :
    ((Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) →ₗ[ℂ] L → Fin q → ℂ :=
  LinearMap.pi fun l ↦ LinearMap.funLeft ℂ ℂ (graphIndex σ k l) ∘ₗ LinearMap.proj l ∘ₗ
    LinearMap.snd ℂ _ _

private theorem graphCoordinates_apply (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ))
    (l : L) (j : Fin q) : graphCoordinates σ k w l j = w.2 l (graphIndex σ k l j) := by
  simp [graphCoordinates, LinearMap.funLeft_apply]

private theorem graphCoordinates_surjective : Surjective (graphCoordinates σ k) := fun t ↦ by
  choose z hz using fun l ↦
    LinearMap.funLeft_surjective_of_injective ℂ ℂ _ (graphIndex_injective σ k l) (t l)
  exact ⟨(0, z), funext fun l ↦ hz l⟩

private theorem finrank_ker_graphCoordinates [Fintype L] :
    Module.finrank ℂ (LinearMap.ker (graphCoordinates σ k)) = 2 * q + Fintype.card L := by
  have h := LinearMap.finrank_range_add_finrank_ker (graphCoordinates σ k)
  rw [LinearMap.range_eq_top.2 (graphCoordinates_surjective σ k), finrank_top] at h
  have hq : q = n := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin] at this
    omega
  subst hq
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [Nat.mul_succ] at h
  omega

/-- The chart coordinates of the incidence correspondence are the preimage under the shear of the
kernel of the remaining coordinates. -/
private theorem mem_shear_preimage_ker_iff (w : (Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) :
    w ∈ shearBy σ k (-1) ⁻¹' LinearMap.ker (graphCoordinates σ k) ↔
      ∀ l, Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1 (w.2 l) ∈
        (finiteGrassmannian.orderedGraph σ (Matrix.of w.1)).val := by
  simp only [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, funext_iff, graphCoordinates_apply,
    Pi.zero_apply]
  refine forall_congr' fun l ↦ ?_
  have h := insertNth_shearBy σ k (-1) w l
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [mem_orderedGraph_iff_sub_graphCorrection, ← h]
  refine forall_congr' fun j ↦ ?_
  rw [← succAbove_graphIndex σ k l j, Fin.insertNth_apply_succAbove]

/-- In chart coordinates, the incidence correspondence is an analytic submanifold of dimension
`2 q + |L|`. -/
private theorem isAnalyticSubmanifold_image_setOf_mem_orderedGraph [Fintype L] {m : ℕ}
    (e : ((Fin 2 → Fin q → ℂ) × (L → Fin (n + 1) → ℂ)) ≃L[ℂ] Fin m → ℂ) :
    IsAnalyticSubmanifold (2 * q + Fintype.card L)
      (e '' {w | ∀ l, Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1 (w.2 l) ∈
        (finiteGrassmannian.orderedGraph σ (Matrix.of w.1)).val}) := by
  set K := LinearMap.ker (graphCoordinates σ k)
  have hK : {w | ∀ l, Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd q (k l))) 1 (w.2 l) ∈
      (finiteGrassmannian.orderedGraph σ (Matrix.of w.1)).val} = shearBy σ k (-1) ⁻¹' K := by
    ext w
    exact (mem_shear_preimage_ker_iff σ k w).symm
  let Ψ : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) :=
    e.symm.toHomeomorph.trans ((shearHomeomorph σ k).trans e.toHomeomorph)
  have himage : e '' (shearBy σ k (-1) ⁻¹' K) =
      Ψ ⁻¹' (K.map (e.toLinearEquiv : _ →ₗ[ℂ] Fin m → ℂ)) := by
    ext y
    simp [Ψ, ContinuousLinearEquiv.image_eq_preimage_symm]
  have hΨ (s : ℂ) : ContDiff ℂ ω fun y ↦ e (shearBy σ k s (e.symm y)) :=
    e.contDiff.comp ((contDiff_shearBy σ k s).comp e.symm.contDiff)
  rw [hK, himage, ← finrank_ker_graphCoordinates σ k,
    ← LinearEquiv.finrank_map_eq e.toLinearEquiv K]
  exact (K.map (e.toLinearEquiv : _ →ₗ[ℂ] Fin m → ℂ)).isAnalyticSubmanifold.preimage Ψ
    (hΨ _).analyticOnNhd (hΨ _).analyticOnNhd

end Kernel

/-! ### Charts adapted to the incidence correspondence -/

section Chart

variable {L : Type*}

/-- The points of a plane with the points `affineParam κ_l (z l)` lie on its line exactly when
the vectors `Fin.insertNth κ_l 1 (z l)` lie in the plane. -/
private theorem mem_pointedLineIncidence_affineParam_iff (W : finiteGrassmannian ℂ 2 (n + 2))
    (κ : L → Fin (n + 2)) (z : L → Fin (n + 1) → ℂ) :
    (W, fun l ↦ affineParam (κ l) (z l)) ∈ pointedLineIncidence n L ↔
      ∀ l, Fin.insertNth (α := fun _ ↦ ℂ) (κ l) 1 (z l) ∈ W.val := by
  simp only [mem_pointedLineIncidence_iff, homeomorphProjectivization_affineParam,
    Projectivization.affineChart_symm_apply, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem]

variable (σ : Fin (2 + (n + 2 - 2)) ≃ Fin (n + 2)) (k : L → Fin 2)

/-- The chart of `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` given by the graph chart of the ordering `σ` on the
plane and, on the point labelled `l`, by the affine chart normalizing the pivot coordinate
`σ (Fin.castAdd _ (k l))`. -/
private noncomputable def incidenceChart [Finite L] :
    OpenPartialHomeomorph (finiteGrassmannian ℂ 2 (n + 2) × (L → ComplexProjectiveSpace (n + 1)))
      (ModelProd (Fin 2 → Fin (n + 2 - 2) → ℂ) (ModelPi fun _ : L ↦ Fin (n + 1) → ℂ)) :=
  (finiteGrassmannian.orderedGraphChart σ).prod
    (OpenPartialHomeomorph.pi fun l ↦ affineChart (σ (Fin.castAdd (n + 2 - 2) (k l))))

private theorem incidenceChart_symm_apply [Finite L]
    (w : ModelProd (Fin 2 → Fin (n + 2 - 2) → ℂ) (ModelPi fun _ : L ↦ Fin (n + 1) → ℂ)) :
    (incidenceChart σ k).symm w = (finiteGrassmannian.orderedGraph σ (Matrix.of w.1),
      fun l ↦ affineParam (σ (Fin.castAdd (n + 2 - 2) (k l))) (w.2 l)) :=
  Prod.ext (finiteGrassmannian.orderedGraphChart_symm_apply σ w.1)
    (funext fun l ↦ affineChart_symm_apply _ (w.2 l))

private theorem incidenceChart_target [Finite L] : (incidenceChart σ k).target = univ := by
  simp [incidenceChart]

/-- In the chart adapted to `σ` and `k`, the incidence correspondence consists of the chart
coordinates `(A, z)` for which the vectors `Fin.insertNth κ_l 1 (z l)` lie in the plane of `A`. -/
private theorem extend_image_incidenceChart [Fintype L] :
    (incidenceChart σ k).extend ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : L ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) ''
        (pointedLineIncidence n L ∩ (incidenceChart σ k).source) =
      {w | ∀ l, Fin.insertNth (α := fun _ ↦ ℂ) (σ (Fin.castAdd (n + 2 - 2) (k l))) 1 (w.2 l) ∈
        (finiteGrassmannian.orderedGraph σ (Matrix.of w.1)).val} := by
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hsrc⟩, rfl⟩
    rw [← (incidenceChart σ k).left_inv hsrc, incidenceChart_symm_apply,
      mem_pointedLineIncidence_affineParam_iff] at hy
    exact hy
  · intro hw
    refine ⟨(incidenceChart σ k).symm w, ⟨?_, (incidenceChart σ k).map_target ?_⟩,
      (incidenceChart σ k).right_inv ?_⟩
    · rw [incidenceChart_symm_apply, mem_pointedLineIncidence_affineParam_iff]
      exact hw
    all_goals simp [incidenceChart_target]

end Chart

/-! ### The incidence correspondence is a complex submanifold -/

section Submanifold

variable {L : Type*} [Fintype L]

/-- **The pointed line incidence correspondence of `CPⁿ⁺¹` is a complex submanifold.** For a
finite type of labels `L`, the pairs `(W, x)` of a plane `W` of `ℂⁿ⁺²` and points `x l` of its
line `ℙ(W)` form a complex analytic submanifold of `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` of complex dimension
`2 n + |L|`. -/
theorem isMAnalyticSubmanifold_pointedLineIncidence {m : ℕ}
    (e : ((Fin 2 → Fin (n + 2 - 2) → ℂ) × (L → Fin (n + 1) → ℂ)) ≃L[ℂ] Fin m → ℂ) :
    IsMAnalyticSubmanifold ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : L ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) e
      (2 * n + Fintype.card L) (pointedLineIncidence n L) := by
  have hdim : 2 * n + Fintype.card L = 2 * (n + 2 - 2) + Fintype.card L := by omega
  rw [isMAnalyticSubmanifold_iff_exists_mem_maximalAtlas, hdim]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · -- The plane of `0` in the ordering `Fin (2 + n) ≃ Fin (n + 2)`, with all its points at the
    -- first pivot.
    let σ : Fin (2 + (n + 2 - 2)) ≃ Fin (n + 2) := finCongr (by omega)
    refine ⟨(finiteGrassmannian.orderedGraph σ (Matrix.of 0),
      fun _ : L ↦ affineParam (σ (Fin.castAdd (n + 2 - 2) 0)) 0),
      (mem_pointedLineIncidence_affineParam_iff _ (fun _ ↦ _) (fun _ ↦ 0)).2 fun _ ↦ ?_⟩
    rw [finiteGrassmannian.mem_orderedGraph_iff]
    funext j
    simp [Fin.insertNth_zero_right, Pi.single_apply, σ.injective.eq_iff, Fin.natAdd_ne_castAdd]
  · obtain ⟨σ, hσ⟩ := finiteGrassmannian.exists_mem_orderedGraphChart_source x.1
    have hW : x.1 = finiteGrassmannian.orderedGraph σ
        (Matrix.of (finiteGrassmannian.orderedGraphChart σ x.1)) := by
      rw [← finiteGrassmannian.orderedGraphChart_symm_apply,
        (finiteGrassmannian.orderedGraphChart σ).left_inv hσ]
    -- Each point lies in the affine chart of a pivot coordinate of the plane.
    have hk : ∀ l, ∃ c : Fin 2, x.2 l ∈ affineOpen (σ (Fin.castAdd (n + 2 - 2) c)) := fun l ↦ by
      set v := (homeomorphProjectivization (n + 1) (x.2 l)).rep
      have hv : v ∈ x.1.val := mem_pointedLineIncidence_iff.1 hx l (by
        rw [← (homeomorphProjectivization (n + 1) (x.2 l)).mk_rep,
          Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self v)
      rw [hW] at hv
      obtain ⟨c, hc⟩ := finiteGrassmannian.exists_apply_castAdd_ne_zero_of_mem_orderedGraph σ hv
        (homeomorphProjectivization (n + 1) (x.2 l)).rep_ne_zero
      exact ⟨c, (homeomorphProjectivization_mem_affineOpen_iff _ _).1
        ((Projectivization.mem_affineOpen_iff _ _).2 hc)⟩
    choose k hk using hk
    refine ⟨incidenceChart σ k, IsManifold.mem_maximalAtlas_prod
      (IsManifold.subset_maximalAtlas (finiteGrassmannian.orderedGraphChart_mem_atlas σ))
      (pi_mem_maximalAtlas fun _ ↦ IsManifold.subset_maximalAtlas ((mem_atlas_iff _).2 ⟨_, rfl⟩)),
      ⟨hσ, fun l _ ↦ by simpa only [affineChart_source] using hk l⟩, univ, isOpen_univ,
      mem_univ _, ?_⟩
    rw [univ_inter, image_comp, extend_image_incidenceChart]
    exact isAnalyticSubmanifold_image_setOf_mem_orderedGraph σ k e

end Submanifold

/-! ### The compact complex manifold of pointed lines -/

section Manifold

variable (n L) [Fintype L]

/-- The pointed line incidence correspondence carries a complex analytic manifold structure,
modelled on `ℂ^(2 n + |L|)`, for which its inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` is an analytic
embedding. -/
theorem exists_isSmoothEmbedding_subtypeVal_pointedLineIncidence :
    ∃ C : ChartedSpace (Fin (2 * n + Fintype.card L) → ℂ) (pointedLineIncidence n L), letI := C
      IsManifold 𝓘(ℂ, Fin (2 * n + Fintype.card L) → ℂ) ω (pointedLineIncidence n L) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (2 * n + Fintype.card L) → ℂ)
          ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
            (ModelWithCorners.pi fun _ : L ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) ω
          (Subtype.val : pointedLineIncidence n L → _) :=
  (isMAnalyticSubmanifold_pointedLineIncidence (m := 2 * (n + 2 - 2) + Fintype.card L * (n + 1))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_pi_fintype])))
    |>.exists_isSmoothEmbedding

/-- **The atlas of the pointed line incidence correspondence**, modelled on `ℂ^(2 n + |L|)`: an
atlas for which the inclusion into `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ` is an analytic embedding. Any two such
atlases have the same analytic maximal atlas, since a chart of one is analytic for the other
through the embedding. -/
@[instance_reducible]
noncomputable def pointedLineIncidenceChartedSpace :
    ChartedSpace (Fin (2 * n + Fintype.card L) → ℂ) (pointedLineIncidence n L) :=
  (exists_isSmoothEmbedding_subtypeVal_pointedLineIncidence n L).choose

/-- The pointed line incidence correspondence is charted by
`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceChartedSpace`. -/
noncomputable instance instChartedSpacePointedLineIncidence :
    ChartedSpace (Fin (2 * n + Fintype.card L) → ℂ) (pointedLineIncidence n L) :=
  pointedLineIncidenceChartedSpace n L

/-- **The pointed line incidence correspondence is a complex manifold** of dimension `2 n + |L|`:
a `C^r` manifold over `ℂ` for every `r`, including `ω`. -/
instance instIsManifoldPointedLineIncidence (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin (2 * n + Fintype.card L) → ℂ) r (pointedLineIncidence n L) :=
  (exists_isSmoothEmbedding_subtypeVal_pointedLineIncidence n L).choose_spec.1.of_le le_top

/-- **The underlying real manifold of the pointed line incidence correspondence**: with the same
charts, a real `C^r` manifold modelled on `ℂ^(2 n + |L|)` for every `r`. -/
instance instIsManifoldRealPointedLineIncidence (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin (2 * n + Fintype.card L) → ℂ) r (pointedLineIncidence n L) :=
  (instIsManifoldPointedLineIncidence n L r).restrictScalars ℝ

/-- The pointed line incidence correspondence is compact
(`TauCeti.ComplexProjectiveSpace.isCompact_pointedLineIncidence`). -/
instance instCompactSpacePointedLineIncidence : CompactSpace (pointedLineIncidence n L) :=
  isCompact_iff_compactSpace.1 (isCompact_pointedLineIncidence n L)

/-- **The pointed line incidence correspondence is an embedded complex submanifold** of
`Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ`: its inclusion is a `C^r` embedding for every `r`, analytic for
`r = ω`. -/
theorem isSmoothEmbedding_subtypeVal_pointedLineIncidence (r : ℕ∞ω) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (2 * n + Fintype.card L) → ℂ)
      ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : L ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n L → _) :=
  (exists_isSmoothEmbedding_subtypeVal_pointedLineIncidence n L).choose_spec.2.of_le le_top

end Manifold

end TauCeti.ComplexProjectiveSpace
