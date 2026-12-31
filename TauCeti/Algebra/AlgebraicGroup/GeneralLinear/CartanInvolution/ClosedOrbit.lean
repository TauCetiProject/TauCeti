/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.Subgroup
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Conjugation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.SelfAdjoint
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Points
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AdjointCompatible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RealOrbit
import TauCeti.Analysis.InnerProductSpace.KempfNess.Stabilizer
import TauCeti.Analysis.Matrix.GeneralLinearGroup.ContinuousLinearEquiv
import TauCeti.Analysis.Matrix.GeneralLinearGroup.RealMidpoint
import TauCeti.LinearAlgebra.Matrix.OfReal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cartan involutions of stabilizers of vectors with closed orbit

Let `V` be a representation, of any dimension, of the algebraic group `GLₙ` over `ℝ`, and let `v` be
a vector of `V` whose orbit under `GLₙ(ℂ)` is closed in `ℂ ⊗ V`. Let `G ⊆ GLₙ` be the stabilizer of
`v`, a closed subgroup over `ℝ`. Then some conjugate `a G a⁻¹` by a real matrix `a` is stable under
transpose (`TauCeti.GeneralLinear.exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq`). So
`G` has a Cartan involution, namely `g ↦ a⁻¹ ((a g a⁻¹)ᵀ)⁻¹ a`
(`TauCeti.GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal`), and `a G(ℝ) a⁻¹`
is a self-adjoint linear group
(`TauCeti.GeneralLinear.exists_isSelfAdjointLinearGroup_conj_smul_stabilizer`).

The proof is the argument of Kempf and Ness. In real coordinates on `V` the action of the conjugate
transpose `g*` is adjoint to that of `g`
(`TauCeti.GeneralLinear.exists_forall_star_conj_matrixHom`). The real orbit of `v` is closed too, so
it has a point `a v` of least norm. The norm along `GLₙ(ℂ)` is logarithmically convex and invariant
under complex conjugation. The midpoint of a positive definite matrix and its conjugate is real, so
`a v` also has least norm in the orbit under `GLₙ(ℂ)`. Hence the stabilizer of `a v` in `GLₙ(ℂ)`,
which consists of the complex points of `a G a⁻¹`, is stable under `g ↦ g*`. Since `a G a⁻¹` is
reduced and defined over `ℝ`, it is stable under transpose.

## Main results

* `TauCeti.GeneralLinear.exists_forall_star_matrixHom_mulVec_eq`: a real vector with closed complex
  orbit has a real translate whose complex stabilizer is stable under conjugate transpose.
* `TauCeti.GeneralLinear.exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq`: a real
  conjugate of the stabilizer is stable under transpose.
* `TauCeti.GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal`: the stabilizer has
  a Cartan involution.
* `TauCeti.GeneralLinear.exists_isSelfAdjointLinearGroup_conj_smul_stabilizer`: the real points of
  the stabilizer are conjugate to a self-adjoint linear group.

## References

* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §§1–2.
* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*,
  J. London Math. Soc. (2) 42 (1990), 409–429.
-/

public section

open CategoryTheory Matrix Matrix.GeneralLinearGroup WithConv
open scoped ComplexOrder InnerProductSpace Pointwise TensorProduct

namespace TauCeti.GeneralLinear

section MatrixHom

variable {m n : ℕ} (φ : coordinateHopfAlgebra ℝ m →ₐc[ℝ] coordinateHopfAlgebra ℝ n)

/-- A closed orbit of `GLₙ(ℝ)` has a point of least Euclidean norm in the coordinates given by
`q`. -/
private theorem exists_forall_norm_mulVec_le {w : Fin m → ℝ} (q : GL (Fin m) ℝ)
    (h : IsClosed (Set.range fun g ↦ (matrixHom φ ℝ g : Matrix (Fin m) (Fin m) ℝ) *ᵥ w)) :
    ∃ a : GL (Fin n) ℝ, ∀ b : GL (Fin n) ℝ,
      ‖WithLp.toLp 2 (q.val *ᵥ (matrixHom φ ℝ a).val *ᵥ w)‖ ≤
        ‖WithLp.toLp 2 (q.val *ᵥ (matrixHom φ ℝ b).val *ᵥ w)‖ := by
  let e : (Fin m → ℝ) ≃ₜ EuclideanSpace ℝ (Fin m) :=
    (toContinuousLinearEquiv q).toHomeomorph.trans
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph
  have he (x : Fin m → ℝ) : e x = WithLp.toLp 2 (q.val *ᵥ x) :=
    congrArg (WithLp.toLp 2) (toContinuousLinearEquiv_apply q x)
  obtain ⟨y, ⟨-, ⟨a, rfl⟩, rfl⟩, hy⟩ :=
    (e.isClosedMap _ h).exists_infDist_eq_dist ((Set.range_nonempty _).image e) 0
  refine ⟨a, fun b ↦ ?_⟩
  rw [← he, ← he, ← dist_zero_left, ← hy, ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem ⟨_, ⟨b, rfl⟩, rfl⟩

/-- In coordinates `q` compatible with adjoints, the complex points of `φ` form a representation on
the Hermitian space `ℂᵐ` in which `star g` acts by the adjoint of `g`. -/
private theorem exists_representation_inner_star_left {q : GL (Fin m) ℂ}
    (hq : ∀ g : GL (Fin n) ℂ,
      star (q * matrixHom φ ℂ g * q⁻¹) = q * matrixHom φ ℂ (star g) * q⁻¹) :
    ∃ T : Representation ℂ (GL (Fin n) ℂ) (EuclideanSpace ℂ (Fin m)),
      (∀ g x y, ⟪T (star g) x, y⟫_ℂ = ⟪x, T g y⟫_ℂ) ∧
        ∀ g u, T g (WithLp.toLp 2 (q.val *ᵥ u)) =
          WithLp.toLp 2 (q.val *ᵥ (matrixHom φ ℂ g).val *ᵥ u) := by
  let ψ : GL (Fin n) ℂ →* GL (Fin m) ℂ := (MulAut.conj q).toMonoidHom.comp (matrixHom φ ℂ)
  have hψ (g) : ψ g = q * matrixHom φ ℂ g * q⁻¹ := rfl
  let T : Representation ℂ (GL (Fin n) ℂ) (EuclideanSpace ℂ (Fin m)) :=
    { toFun g := toEuclideanLin (ψ g).val
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [toLpLin_apply] }
  have hT (g) : T g = toEuclideanLin (ψ g).val := rfl
  refine ⟨T, fun g x y ↦ ?_, fun g u ↦ ?_⟩
  · rw [hT, hT, hψ, ← hq, Units.coe_star, star_eq_conjTranspose,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hψ]
  · rw [hT, toLpLin_apply, hψ]
    simp [mulVec_mulVec, Matrix.mul_assoc]

/-- **A minimal vector has a self-adjoint stabilizer.** Let `φ` be a representation of `GLₙ` on `ℝᵐ`
and `w` a real vector whose orbit under `GLₙ(ℂ)` is closed. There is a real matrix `a` such that the
stabilizer of `a w` in `GLₙ(ℂ)` is stable under conjugate transpose. -/
theorem exists_forall_star_matrixHom_mulVec_eq {w : Fin m → ℝ}
    (h : IsClosed (Set.range fun g ↦
      (matrixHom φ ℂ g : Matrix (Fin m) (Fin m) ℂ) *ᵥ (Complex.ofReal ∘ w))) :
    ∃ a : GL (Fin n) ℝ, ∀ g : GL (Fin n) ℂ,
      (matrixHom φ ℂ g).val *ᵥ (Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ w)) =
          Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ w) →
        (matrixHom φ ℂ (star g)).val *ᵥ (Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ w)) =
          Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ w) := by
  obtain ⟨q, hq⟩ := exists_forall_star_conj_matrixHom φ
  obtain ⟨a, ha⟩ := exists_forall_norm_mulVec_le φ q
    (isClosed_range_matrixHom_mulVec_of_isClosed_range_complex φ h)
  refine ⟨a, ?_⟩
  set w' := (matrixHom φ ℝ a).val *ᵥ w
  set Q := map (algebraMap ℝ ℂ) q with hQ
  obtain ⟨T, hT, hTQ⟩ := exists_representation_inner_star_left φ hq
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (Q.val *ᵥ (Complex.ofReal ∘ w'))
  have hTv (g) : T g v =
      WithLp.toLp 2 (Q.val *ᵥ (matrixHom φ ℂ g).val *ᵥ (Complex.ofReal ∘ w')) := hTQ g _
  have hmap (X : GL (Fin m) ℝ) (x : Fin m → ℝ) :
      (map (algebraMap ℝ ℂ) X).val *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (X.val *ᵥ x) :=
    map_ofReal_mulVec _ _
  have hnorm (x : Fin m → ℝ) :
      ‖(WithLp.toLp 2 (Complex.ofReal ∘ x) : EuclideanSpace ℂ (Fin m))‖ =
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ := by
    simp [EuclideanSpace.norm_eq]
  have hreal (b : GL (Fin n) ℝ) : ‖v‖ ≤ ‖T (map (algebraMap ℝ ℂ) b) v‖ := by
    have hv : v = WithLp.toLp 2 (Complex.ofReal ∘ (q.val *ᵥ w')) :=
      congrArg (WithLp.toLp 2) (hmap q w')
    have hvb : T (map (algebraMap ℝ ℂ) b) v =
        WithLp.toLp 2 (Complex.ofReal ∘ (q.val *ᵥ (matrixHom φ ℝ b).val *ᵥ w')) := by
      rw [hTv, ← map_algebraMap_matrixHom, hmap, hQ, hmap]
    have h1 := ha (b * a)
    rwa [map_mul, Units.val_mul, ← mulVec_mulVec, ← hnorm, ← hnorm, ← hv, ← hvb] at h1
  have hconj (g) : ‖T (map (starRingEnd ℂ) g) v‖ = ‖T g v‖ := by
    have hQc : map (starRingEnd ℂ) Q = Q := by ext; simp [hQ]
    have hu : starRingEnd ℂ ∘ Complex.ofReal ∘ w' = Complex.ofReal ∘ w' := by ext; simp
    have hcm (M : GL (Fin m) ℂ) (y : Fin m → ℂ) :
        starRingEnd ℂ ∘ (M.val *ᵥ y) = (map (starRingEnd ℂ) M).val *ᵥ (starRingEnd ℂ ∘ y) :=
      funext (RingHom.map_mulVec _ _ _)
    have h1 : T (map (starRingEnd ℂ) g) v = WithLp.toLp 2 (starRingEnd ℂ ∘ (T g v).ofLp) := by
      rw [hTv, hTv, ← map_starRingEnd_matrixHom, hcm, hcm, hQc, hu]
    rw [h1]
    simp [EuclideanSpace.norm_eq]
  have hmin (g) : ‖v‖ ≤ ‖T g v‖ := by
    obtain ⟨s, c, hc, hs, hg'⟩ := exists_real_star_mul_self_eq g
    exact (hreal s).trans
      (Representation.norm_apply_le_of_star_mul_self_eq hT hc hs hg' le_rfl (hconj g).le)
  have hfix (g) : T g v = v ↔
      (matrixHom φ ℂ g).val *ᵥ (Complex.ofReal ∘ w') = Complex.ofReal ∘ w' := by
    rw [hTv, (WithLp.toLp_injective 2).eq_iff, (mulVec_injective_of_isUnit Q.isUnit).eq_iff]
  intro g hg
  exact (hfix _).1 (Representation.apply_star_eq_self_of_forall_norm_le hT hmin
    (exists_star_mul_self_mul_self_eq g) ((hfix g).2 hg))

end MatrixHom

section Stabilizer

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  [Comodule ℝ (coordinateHopfAlgebra ℝ n) V] [TopologicalSpace (ℂ ⊗[ℝ] V)]
  [IsModuleTopology ℂ (ℂ ⊗[ℝ] V)] {v : V}

omit [TopologicalSpace (ℂ ⊗[ℝ] V)] [IsModuleTopology ℂ (ℂ ⊗[ℝ] V)] in
/-- In coordinates given by a basis `b` of `V`, a complex point of `GLₙ` acts on a vector of `V` by
its matrix. -/
private theorem matrixHom_coordinateBialgHom_mulVec {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (g : GL (Fin n) ℂ) (x : V) :
    (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra ℝ n) b) ℂ g).val *ᵥ
        (Complex.ofReal ∘ b.equivFun x) =
      (b.baseChange ℂ).equivFun
        (Comodule.endOfPoint V ((pointsMulEquiv (R := ℝ) n).symm g).ofConv (1 ⊗ₜ[ℝ] x)) := by
  rw [matrixHom_apply]
  exact Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec b _ x

/-- An orbit which is closed in `ℂ ⊗ V` is closed in the coordinates given by a basis of `V`. -/
private theorem isClosed_range_matrixHom_coordinateBialgHom_mulVec {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V)
    (hv : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v))) :
    IsClosed (Set.range fun g ↦
      (matrixHom (Comodule.coordinateBialgHom (H := coordinateHopfAlgebra ℝ n) b) ℂ g).val *ᵥ
        (Complex.ofReal ∘ b.equivFun v)) := by
  let e := (b.baseChange ℂ).equivFun.toContinuousLinearEquivOfIsModuleTopology
  have he (x : ℂ ⊗[ℝ] V) : e.toHomeomorph x = (b.baseChange ℂ).equivFun x :=
    congrFun (LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology _) x
  have h := e.toHomeomorph.isClosedMap _ hv
  rw [← Set.range_comp] at h
  convert h using 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact ⟨((pointsMulEquiv n).symm g).ofConv,
      (he _).trans (matrixHom_coordinateBialgHom_mulVec b g v).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨pointsMulEquiv n (toConv g), (matrixHom_coordinateBialgHom_mulVec b _ v).trans ?_⟩
    rw [MulEquiv.symm_apply_apply, Function.comp_apply, he]

/-- The finite-dimensional case of
`TauCeti.GeneralLinear.exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq`. -/
private theorem exists_comapOfSurjective_conjugate_eq_of_finite [Module.Finite ℝ V]
    (hv : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v))) :
    ∃ a : WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ),
      ((Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v).conjugate
          a).comapOfSurjective (inverseTransposeCoordinateIso ℝ n).hom.hom
          (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℝ n).hom).2 =
        (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v).conjugate a := by
  let b := Module.finBasis ℝ V
  let φ := Comodule.coordinateBialgHom (H := coordinateHopfAlgebra ℝ n) b
  obtain ⟨a, ha⟩ := exists_forall_star_matrixHom_mulVec_eq φ
    (isClosed_range_matrixHom_coordinateBialgHom_mulVec b hv)
  refine ⟨(pointsMulEquiv n).symm a, ?_⟩
  rw [comapOfSurjective_inverseTransposeCoordinateIso_eq_iff_star_mem,
    ← Comodule.stabilizerHopfIdeal_basePointsRepresentation]
  have hbase : (matrixHom φ ℝ a).val *ᵥ b.equivFun v =
      b.equivFun (Comodule.basePointsRepresentation (H := coordinateHopfAlgebra ℝ n) V
        ((pointsMulEquiv n).symm a) v) := by
    rw [matrixHom_apply]
    exact Comodule.pointsMulEquiv_mapDomain_coordinateBialgHom_mulVec_equivFun b _ v
  have hone (x : V) : Complex.ofReal ∘ b.equivFun x = (b.baseChange ℂ).equivFun (1 ⊗ₜ[ℝ] x) := by
    ext i
    simp
  have hmem (g : GL (Fin n) ℂ) (x : V) :
      g ∈ hopfIdealPointsSubgroup n
          (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) x) ℂ ↔
        (matrixHom φ ℂ g).val *ᵥ (Complex.ofReal ∘ b.equivFun x) =
          Complex.ofReal ∘ b.equivFun x := by
    obtain ⟨y, rfl⟩ := (pointsMulEquiv (R := ℝ) n).surjective g
    rw [matrixHom_coordinateBialgHom_mulVec, hone, (b.baseChange ℂ).equivFun.injective.eq_iff,
      MulEquiv.symm_apply_apply, pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff]
    exact Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint x y
  intro g hg
  rw [hmem, ← hbase] at hg ⊢
  exact ha g hg

/-- **The stabilizer of a vector with closed orbit is conjugate to a transpose-stable group.** If
the orbit of `v` under `GLₙ(ℂ)` is closed, then for some `a` in `GLₙ(ℝ)` the conjugate by `a` of the
stabilizer of `v` is stable under inverse transpose, as a closed subgroup of `GLₙ` over `ℝ`. -/
theorem exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq
    (hv : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v))) :
    ∃ a : WithConv (coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℝ),
      ((Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v).conjugate
          a).comapOfSurjective (inverseTransposeCoordinateIso ℝ n).hom.hom
          (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso ℝ n).hom).2 =
        (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v).conjugate a := by
  -- Replace `V` by a finite-dimensional subrepresentation containing `v`.
  obtain ⟨N, hN, hvN⟩ :=
    Subcomodule.exists_finite_subcomodule_mem (R := ℝ) (C := coordinateHopfAlgebra ℝ n) v
  have : Module.Finite ℝ N := hN
  let _ : TopologicalSpace (ℂ ⊗[ℝ] N) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] N) := ⟨rfl⟩
  let ι : ℂ ⊗[ℝ] N →ₗ[ℂ] ℂ ⊗[ℝ] V := (Subcomodule.subtype N).toLinearMap.baseChange ℂ
  have hι : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Subcomodule.subtype_injective N)
  have hιcont : Continuous ι := by
    have : ContinuousAdd (ℂ ⊗[ℝ] V) := IsModuleTopology.toContinuousAdd ℂ _
    exact IsModuleTopology.continuous_of_linearMap ι
  have hg (g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ) :
      ι (Comodule.endOfPoint N g (1 ⊗ₜ[ℝ] ⟨v, hvN⟩)) = Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v) :=
    (LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint (Subcomodule.subtype N) g)
      (1 ⊗ₜ[ℝ] ⟨v, hvN⟩)).trans (by simp)
  have hclosed : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint N g (1 ⊗ₜ[ℝ] ⟨v, hvN⟩)) := by
    convert hv.preimage hιcont
    ext x
    simp only [Set.mem_range, Set.mem_preimage, ← hg, hι.eq_iff]
  simpa only [← Comodule.stabilizerHopfIdeal_coe] using
    exists_comapOfSurjective_conjugate_eq_of_finite hclosed

/-- **The stabilizer of a vector with closed orbit has a Cartan involution.** Here the orbit is the
one under `GLₙ(ℂ)`, and the stabilizer is a closed subgroup of `GLₙ` over `ℝ`. -/
theorem exists_isCartanInvolution_quotient_stabilizerHopfIdeal
    (hv : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v))) :
    ∃ θ : CommHopfAlgCat.quotient (coordinateHopfAlgebra ℝ n)
          (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v) ≅
        CommHopfAlgCat.quotient (coordinateHopfAlgebra ℝ n)
          (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v),
      IsCartanInvolution θ := by
  obtain ⟨a, ha⟩ := exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq hv
  let e := _root_.CommHopfAlgCat.isoMk (HopfIdeal.quotientConjugationEquiv
    (Comodule.stabilizerHopfIdeal ℝ (coordinateHopfAlgebra ℝ n) v) _ a rfl)
  exact ⟨_, (isCartanInvolution_conj_iff e).2
    (isCartanInvolution_inverseTransposeQuotientIso _ ha)⟩

/-- **The real stabilizer of a vector with closed orbit is conjugate to a self-adjoint group.** If
the orbit of `v` under `GLₙ(ℂ)` is closed, then for some `a` in `GLₙ(ℝ)` the conjugate by `a` of the
group of real points of the stabilizer of `v` is a self-adjoint linear group. -/
theorem exists_isSelfAdjointLinearGroup_conj_smul_stabilizer
    (hv : IsClosed (Set.range fun g : coordinateHopfAlgebra ℝ n →ₐ[ℝ] ℂ ↦
      Comodule.endOfPoint V g (1 ⊗ₜ[ℝ] v))) :
    ∃ a : GL (Fin n) ℝ,
      (MulAut.conj a • hopfIdealPointsSubgroup n (Comodule.stabilizerHopfIdeal ℝ
        (coordinateHopfAlgebra ℝ n) v) ℝ).IsSelfAdjointLinearGroup := by
  obtain ⟨a, ha⟩ := exists_comapOfSurjective_conjugate_stabilizerHopfIdeal_eq hv
  refine ⟨pointsMulEquiv n a, ?_⟩
  have h := isSelfAdjointLinearGroup_hopfIdealPointsSubgroup ha
  rwa [hopfIdealPointsSubgroup_conjugate, Algebra.algebraMap_self,
    GeneralLinearGroup.map_id, MonoidHom.id_apply] at h

end Stabilizer

end TauCeti.GeneralLinear
