/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.StabilizerDimension
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Dense
public import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
public import TauCeti.LinearAlgebra.Unimodular
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.ChartFibers
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Points
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Orbits of vectors as homogeneous spaces

Let `G = Spec H` be an affine group over a field `k` acting on a finite-dimensional
representation `M`, and let `v ∈ M`. The orbit of `v` is realized inside the projective
completion `P(M × k)` of `M`, where `k` carries the trivial action: it is the orbit of the line
through `(v, 1)`. A point fixes that line exactly when it fixes `v`, because it cannot rescale the
trivial coordinate. So the projective orbit machinery applies with the stabilizer `Stab_G(v)` of
`v` as the line stabilizer.

* The whole orbit lies in the affine chart `M = {t ≠ 0}` of `P(M × k)`, where `t` is the trivial
  coordinate: `t` pulls back to the constant function `1` on `G`.
* The matrix coefficients of `(v, 1)` detect the left cosets of `Stab_G(v)` over every value
  algebra, including nonreduced ones.
* Hence, for a reduced group of finite type over an algebraically closed field, the orbit scheme
  represents the fppf homogeneous quotient `G / Stab_G(v)`.
* In the same setting the orbit satisfies `dim (G • v) + dim Stab_G(v) = dim G`. In
  characteristic zero every group of finite type is reduced and the stabilizer is smooth with Lie
  algebra the annihilator of `v`, so `dim (G • v) = dim 𝔤 • v`, the dimension of the image of the
  differentiated action on `v`.
* An orbit of dimension `dim M` is open and dense in `P(M × k)`, and any two vectors whose orbits
  have dimension `dim M` are carried to each other by a rational point of `G`. In characteristic
  zero this applies to every vector `v` with `𝔤 • v = M`: the orbit of such a vector is open, and
  any two such vectors are conjugate.

The rational orbits form the quotient `TauCeti.Comodule.VectorOrbit k H M` of `M` by conjugacy
under the rational points of `G`, and each orbit has a geometric image in `P(M × k)`, the image
of the projective orbit morphism of any of its vectors.

Applied to the adjoint representation, these statements describe the adjoint orbit of an element
of the Lie algebra as the homogeneous space of its centralizer.

## Main declarations

* `Comodule.range_projectiveOrbitMap_subset_basicOpen_snd`: the orbit lies in the affine
  chart `M` of `P(M × k)`.
* `Comodule.rationalConjugacy`: conjugacy under the rational points of `G`.
* `Comodule.VectorOrbit`: the rational orbits of `G` in `M`, with constructor
  `Comodule.VectorOrbit.mk`, induction principle `Comodule.VectorOrbit.ind` and eliminator
  `Comodule.VectorOrbit.lift`.
* `Comodule.VectorOrbit.image`: the geometric image of an orbit in `P(M × k)`.
* `Comodule.coset_stabilizerHopfIdeal_eq_iff_exists_units_matrixCoefficient`: the matrix
  coefficients of `(v, 1)` detect the cosets of the stabilizer of `v`.
* `Comodule.fppfHomogeneousQuotientIsoVectorOrbitPoints`: `G / Stab_G(v)` is represented
  by the orbit scheme of `v`.
* `Comodule.topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_stabilizerHopfIdeal`:
  `dim (G • v) + dim Stab_G(v) = dim G`.
* `Comodule.topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range`: in
  characteristic zero, `dim (G • v) = dim 𝔤 • v`.
* `Comodule.isOpen_range_projectiveOrbitMap_mk_one` and
  `Comodule.closure_range_projectiveOrbitMap_mk_one_eq_univ`: an orbit of dimension `dim M` is
  open and dense.
* `Comodule.exists_basePointsRepresentation_eq_of_finrank_le` and
  `Comodule.range_projectiveOrbitMap_mk_one_eq_of_finrank_le`: two vectors whose orbits have
  dimension `dim M` are conjugate under the rational points of `G` and have identical topological
  orbit images in `P(M × k)`, including nonclosed points.
* `Comodule.isOpen_range_projectiveOrbitMap_mk_one_of_range_eq_top`,
  `Comodule.closure_range_projectiveOrbitMap_mk_one_eq_univ_of_range_eq_top`,
  `Comodule.exists_basePointsRepresentation_eq_of_range_eq_top`, and
  `Comodule.range_projectiveOrbitMap_mk_one_eq_of_range_eq_top`: in characteristic zero, a vector
  `v` with `𝔤 • v = M` has an open dense orbit, and any two such vectors are conjugate and share
  the same topological orbit image in `P(M × k)`, including nonclosed points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.c and §7.c, orbits and isotropy groups.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §8.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.Comodule

universe u v w x

attribute [local instance] prodTrivial

section Chart

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **The orbit of a vector lies in the affine chart.** The orbit of the line through `(v, 1)`
lies in the standard open `M = {t ≠ 0}` of `P(M × k)`, where `t` is the trivial coordinate. This
holds at every scheme point, since `t` pulls back to the constant function `1`. -/
theorem range_projectiveOrbitMap_subset_basicOpen_snd (v : M) :
    Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v)) ⊆
      (Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)) : Set _) := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v) ⁻¹ᵁ
        Proj.basicOpen _
          (SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)) := by
    rw [projectiveOrbitMap_preimage_basicOpen_ι, matrixCoefficient_prodTrivial]
    simp
  exact (Scheme.Hom.mem_preimage _).mp hx

/-- Acting on a vector by a rational point leaves its topological orbit image in `P(M × k)`,
including nonclosed points, unchanged. -/
@[simp]
theorem range_projectiveOrbitMap_mk_one_basePointsRepresentation
    (g : WithConv (H →ₐ[k] k)) (v : M) :
    Set.range (projectiveOrbitMap (H := H)
        ((basePointsRepresentation M g v, 1) : M × k)
        (Module.isUnimodular_mk_one (basePointsRepresentation M g v))) =
      Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v)) := by
  refine range_projectiveOrbitMap_eq_of_span_basePointsRepresentation_eq (g := g⁻¹)
    (Module.isUnimodular_mk_one (basePointsRepresentation M g v))
    (Module.isUnimodular_mk_one v) ?_
  rw [basePointsRepresentation_prodTrivial, Representation.inv_self_apply]

omit [Module.Finite k M] in
/-- A rational point carrying the line through `(v, 1)` to the line through `(w, 1)` carries `v`
to `w`: it cannot rescale the trivial coordinate. -/
theorem basePointsRepresentation_eq_of_span_eq {g : WithConv (H →ₐ[k] k)} {v w : M}
    (h : k ∙ basePointsRepresentation (M × k) g ((v, 1) : M × k) = k ∙ ((w, 1) : M × k)) :
    basePointsRepresentation M g v = w := by
  rw [basePointsRepresentation_prodTrivial] at h
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.mp h
  have h1 : (c : k) = 1 := by simpa [Units.smul_def] using congrArg Prod.snd hc
  simpa [Units.smul_def, h1] using congrArg Prod.fst hc

omit [Module.Finite k M] in
/-- Under the affine chart identification `awaySndEquiv`, the homogeneous orbit coordinates of
`(m, 1)` in `M × k` pull back to the affine orbit coordinates of `m` in `M` as algebra
homomorphisms. -/
theorem awayLiftAlgHom_orbitCoordinates_comp_awaySndEquiv (m : M)
    (hm : IsUnit (orbitCoordinates (H := H) ((m, 1) : M × k)
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)))) :
    (HomogeneousLocalization.Away.liftAlgHom
        (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (orbitCoordinates (H := H) ((m, 1) : M × k)) hm).comp
        (_root_.SymmetricAlgebra.awaySndEquiv k M).toAlgHom =
      orbitCoordinates (R := k) (H := H) m := by
  refine _root_.SymmetricAlgebra.algHom_ext <| LinearMap.ext fun φ ↦ ?_
  have hfst0 : (φ ∘ₗ LinearMap.fst k M k) (0, (1 : k)) = 0 := by simp
  have hfstl : (φ ∘ₗ LinearMap.fst k M k) ∘ₗ LinearMap.inl k M k = φ := by
    ext _; simp
  have h1 : hm.unit = 1 := Units.ext <| by
    have hsnd0 : LinearMap.snd k M k (0, (1 : k)) = 1 := rfl
    have hsndl : LinearMap.snd k M k ∘ₗ LinearMap.inl k M k = 0 := by ext _; simp
    simp [orbitCoordinates_ι, matrixCoefficient_prodTrivial, hsnd0, hsndl]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← AlgHom.toLinearMap_eq_coe,
    ← AlgHom.toLinearMap_eq_coe, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, _root_.SymmetricAlgebra.awaySndEquiv_ι,
    HomogeneousLocalization.Away.liftAlgHom_mk, pow_one, h1, inv_one, Units.val_one, mul_one,
    orbitCoordinates_ι, orbitCoordinates_ι, matrixCoefficient_prodTrivial, hfst0, hfstl,
    map_zero, add_zero]

omit [Module.Finite k M] in
/-- Under the affine chart identification `awaySndEquiv`, the homogeneous orbit coordinates of
`(m, 1)` in `M × k` pull back to the affine orbit coordinates of `m` in `M`. -/
theorem awayLift_orbitCoordinates_comp_awaySndEquiv (m : M)
    (hm : IsUnit (orbitCoordinates (H := H) ((m, 1) : M × k)
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k)))) :
    (HomogeneousLocalization.Away.lift
        (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hm).comp
        (_root_.SymmetricAlgebra.awaySndEquiv k M).toAlgHom.toRingHom =
      (orbitCoordinates (R := k) (H := H) m).toRingHom := by
  refine RingHom.ext fun x ↦ ?_
  have h := DFunLike.congr_fun (awayLiftAlgHom_orbitCoordinates_comp_awaySndEquiv m hm) x
  simpa only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, HomogeneousLocalization.Away.liftAlgHom_apply] using h

/-- **Affine-to-projective orbit factorization.** The projective orbit morphism of `(m, 1)` factors
through the affine orbit morphism `Spec (orbitCoordinates m)` via the standard `snd ≠ 0` open
chart of `P((M × k)*)`. -/
theorem projectiveOrbitMap_mk_one_eq_specMap_comp (m : M) :
    projectiveOrbitMap (H := H) ((m, 1) : M × k) (Module.isUnimodular_mk_one m) =
      Spec.map (CommRingCat.ofHom (orbitCoordinates (R := k) (H := H) m).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom
            (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.toRingEquiv.toRingHom) ≫
          Proj.awayι (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
            (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k))
            (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (M × k))
              (LinearMap.snd k M k))
            one_pos) := by
  have hu :
      IsUnit (matrixCoefficient (C := H) (LinearMap.snd k M k) ((m, 1) : M × k)) := by
    have hsnd0 : LinearMap.snd k M k (0, (1 : k)) = 1 := rfl
    have hsndl : LinearMap.snd k M k ∘ₗ LinearMap.inl k M k = 0 := by ext _; simp
    simp [matrixCoefficient_prodTrivial, hsnd0, hsndl]
  have hu_coord : IsUnit (orbitCoordinates (H := H) ((m, 1) : M × k)
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k))) := by
    simpa [orbitCoordinates_ι] using hu
  have hspec_chart := projectiveOrbitMap_SpecMap_eq_awayLift
    (R := k) (H := H) ((m, 1) : M × k) (Module.isUnimodular_mk_one m)
    (AlgHom.id k H) (LinearMap.snd k M k) hu
  simp only [AlgHom.id_comp] at hspec_chart
  have hcomp_lift :
      HomogeneousLocalization.Away.lift
          (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
          (orbitCoordinates (H := H) ((m, 1) : M × k)).toRingHom hu_coord =
        (orbitCoordinates (R := k) (H := H) m).toRingHom.comp
          (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.toRingEquiv.toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    have h := DFunLike.congr_fun
      (awayLift_orbitCoordinates_comp_awaySndEquiv m hu_coord)
      ((_root_.SymmetricAlgebra.awaySndEquiv k M).symm x)
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toAlgHom, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.apply_symm_apply] using h
  have hid : Spec.map (CommRingCat.ofHom (AlgHom.id k H).toRingHom) = 𝟙 (Spec (.of H)) := by
    simp [AlgHom.toRingHom_eq_coe]
  rw [← Category.id_comp (projectiveOrbitMap (H := H) ((m, 1) : M × k)
      (Module.isUnimodular_mk_one m)), ← hid, hspec_chart, hcomp_lift, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc]

end Chart

section Conjugacy

variable (k : Type u) (H : Type v) (M : Type w) [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- Conjugacy under the rational points of `G = Spec H`: the vectors `v` and `w` are conjugate
when some rational point of `G` carries `v` to `w`. -/
def rationalConjugacy : Setoid M where
  r v w := ∃ g : WithConv (H →ₐ[k] k), basePointsRepresentation M g v = w
  iseqv :=
    { refl v := ⟨1, by simp⟩
      symm := by
        rintro v _ ⟨g, rfl⟩
        exact ⟨g⁻¹, Representation.inv_self_apply _ g v⟩
      trans := by
        rintro v _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
        exact ⟨g' * g, by simp⟩ }

variable {k H M} in
/-- Unfolding lemma for `TauCeti.Comodule.rationalConjugacy`. -/
theorem rationalConjugacy_iff {v w : M} :
    rationalConjugacy k H M v w ↔ ∃ g : WithConv (H →ₐ[k] k), basePointsRepresentation M g v = w :=
  Iff.rfl

/-- The rational orbits of `G = Spec H` in `M`: the vectors of `M` up to conjugacy by rational
points of `G`. -/
def VectorOrbit : Type w :=
  Quotient (rationalConjugacy k H M)

namespace VectorOrbit

variable {k H M}

/-- The rational orbit of a vector. -/
def mk (v : M) : VectorOrbit k H M :=
  Quotient.mk _ v

/-- Every rational orbit is the orbit of a vector. -/
theorem mk_surjective : Function.Surjective (mk : M → VectorOrbit k H M) :=
  Quotient.mk_surjective

/-- Induction on rational orbits: it suffices to treat the orbit of each vector. -/
@[elab_as_elim]
theorem ind {p : VectorOrbit k H M → Prop} (h : ∀ v, p (mk v)) (O : VectorOrbit k H M) : p O :=
  Quotient.ind h O

/-- Two vectors have the same rational orbit exactly when a rational point carries one to the
other. -/
theorem mk_eq_mk_iff {v w : M} :
    (mk v : VectorOrbit k H M) = mk w ↔
      ∃ g : WithConv (H →ₐ[k] k), basePointsRepresentation M g v = w :=
  Quotient.eq

/-- A vector and its translate by a rational point have the same orbit. -/
@[simp]
theorem mk_basePointsRepresentation (g : WithConv (H →ₐ[k] k)) (v : M) :
    (mk (basePointsRepresentation M g v) : VectorOrbit k H M) = mk v :=
  (mk_eq_mk_iff.mpr ⟨g, rfl⟩).symm

/-- Only `0` lies in the zero rational orbit of a linear representation. -/
@[simp]
theorem mk_eq_mk_zero_iff {v : M} :
    (mk v : VectorOrbit k H M) = mk 0 ↔ v = 0 := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hv ↦ ⟨1, by simp [hv]⟩⟩
  have hinv := congrArg (basePointsRepresentation M g⁻¹) hg
  simpa [Representation.inv_self_apply] using hinv

/-- Only `0` lies in the zero rational orbit of a linear representation (symmetric orientation). -/
@[simp]
theorem mk_zero_eq_mk_iff {v : M} :
    (mk 0 : VectorOrbit k H M) = mk v ↔ v = 0 := by
  rw [eq_comm, mk_eq_mk_zero_iff]

/-- Descend a function on vectors that is invariant under the rational points of `G` to a
function on rational orbits. -/
def lift {α : Sort*} (f : M → α)
    (hf : ∀ (g : WithConv (H →ₐ[k] k)) (v : M), f (basePointsRepresentation M g v) = f v) :
    VectorOrbit k H M → α :=
  Quotient.lift f (by
    rintro v _ ⟨g, rfl⟩
    exact (hf g v).symm)

/-- The value of a lifted function on the orbit of `v` is its value on `v`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : M → α)
    (hf : ∀ (g : WithConv (H →ₐ[k] k)) (v : M), f (basePointsRepresentation M g v) = f v)
    (v : M) : lift f hf (mk v : VectorOrbit k H M) = f v :=
  (rfl)

end VectorOrbit

end Conjugacy

namespace VectorOrbit

section Image

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- The geometric image of a rational orbit in the projective completion `P(M × k)` of `M`: the
full topological image, including nonclosed points, of the projective orbit morphism of the line
through `(v, 1)`, for any vector `v` of the orbit. -/
noncomputable def image (O : VectorOrbit k H M) :
    Set (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))) :=
  lift (fun v ↦ Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v)))
    range_projectiveOrbitMap_mk_one_basePointsRepresentation O

/-- The image of the orbit of `v` is the image of the projective orbit morphism of `(v, 1)`. -/
@[simp]
theorem image_mk (v : M) :
    (mk v : VectorOrbit k H M).image =
      Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v)) :=
  (rfl)

end Image

end VectorOrbit

section Coset

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
  {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **Matrix coefficients of `(v, 1)` detect the cosets of the stabilizer of `v`.** Two
algebra-valued points lie in the same left coset of `Stab_G(v)` exactly when the matrix
coefficients of `(v, 1)` at them differ by one common unit. The value algebra may be
nonreduced. -/
theorem coset_stabilizerHopfIdeal_eq_iff_exists_units_matrixCoefficient (v : M)
    (A : CommAlgCat.{x} k) (g h : HopfAlgebra.points (R := k) (H := H) A) :
    (QuotientGroup.mk g : HopfAlgebra.points (R := k) (H := H) A ⧸
        CommHopfAlgCat.quotientPointsSubgroup H (stabilizerHopfIdeal k H v) A) =
          QuotientGroup.mk h ↔
      ∃ c : Aˣ, ∀ φ : Module.Dual k (M × k),
        h.ofConv (matrixCoefficient (C := H) φ ((v, 1) : M × k)) =
          c * g.ofConv (matrixCoefficient (C := H) φ ((v, 1) : M × k)) := by
  refine HopfIdeal.coset_eq_iff_exists_units_matrixCoefficient _ _
    (Module.isUnimodular_mk_one v) A (fun a ↦ ?_) g h
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff, stabilizerHopfIdeal_def,
    ← Submodule.stabilizerHopfIdeal_le_ker_iff]
  exact ⟨fun ha x hx ↦ ha x hx, fun ha x hx ↦ ha hx⟩

end Coset

section Quotient

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [_root_.IsReduced H]
  {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **The orbit of a vector is the homogeneous space of its stabilizer.** For a reduced affine
group `G` of finite type over an algebraically closed field, the fppf homogeneous quotient
`G / Stab_G(v)` is isomorphic to the sheaf of points of the orbit scheme of `v`, the projective
orbit scheme of the line through `(v, 1)` in `P(M × k)`. -/
noncomputable def fppfHomogeneousQuotientIsoVectorOrbitPoints (v : M) :
    CommHopfAlgCat.fppfHomogeneousQuotient H (stabilizerHopfIdeal k H v) ≅
      projectiveOrbitPointsSheaf (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v) :=
  fppfHomogeneousQuotientIsoProjectiveOrbitPoints _ _ _
    (coset_stabilizerHopfIdeal_eq_iff_exists_units_matrixCoefficient v)

/-- The isomorphism `G / Stab_G(v) ≅ G • v` restricts to the orbit map along the projection
`G ⟶ G / Stab_G(v)`. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientIsoVectorOrbitPoints_hom
    (v : M) :
    CommHopfAlgCat.fppfHomogeneousQuotientProjection H (stabilizerHopfIdeal k H v) ≫
        (fppfHomogeneousQuotientIsoVectorOrbitPoints v).hom.hom =
      toProjectiveOrbitPoints ((v, 1) : M × k) (Module.isUnimodular_mk_one v) := by
  rw [fppfHomogeneousQuotientIsoVectorOrbitPoints,
    fppfHomogeneousQuotientIsoProjectiveOrbitPoints_hom,
    fppfHomogeneousQuotientProjection_comp_toProjectiveOrbitPoints]

end Quotient

section Dimension

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- **The dimension of the orbit of a vector.** For a reduced affine group `G` of finite type over
an algebraically closed field, `dim (G • v) + dim Stab_G(v) = dim G`, where `G • v` is the orbit
of the line through `(v, 1)` in `P(M × k)`. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_stabilizerHopfIdeal
    [_root_.IsReduced H] (v : M) :
    topologicalKrullDim
        (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v))) +
      ringKrullDim (H ⧸ (stabilizerHopfIdeal k H v).toIdeal) = ringKrullDim H :=
  topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_eq _ _ _ fun a ↦ by
    rw [projectiveOrbitMap_kernelPoint_eq_one_iff, stabilizerHopfIdeal_def,
      Submodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff]

/-- **The dimension of an orbit in characteristic zero.** For an affine group `G` of finite type
over an algebraically closed field of characteristic zero, the orbit of `v` has the dimension of
the space `𝔤 • v` swept out by the differentiated action of the Lie algebra on `v`. No reducedness
hypothesis is needed: such a group is reduced by Cartier's theorem. -/
theorem topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range [CharZero k]
    (v : M) :
    topologicalKrullDim
        (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v))) =
      Module.finrank k
        (LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v)) := by
  have := HopfAlgebra.isReduced_of_charZero k H
  have horbit := topologicalKrullDim_range_projectiveOrbitMap_add_ringKrullDim_stabilizerHopfIdeal
    (k := k) (H := H) v
  have hlie := ringKrullDim_quotient_stabilizerHopfIdeal_add_finrank_range (k := k) (H := H) v
  rw [← hlie, ringKrullDim_quotient_stabilizerHopfIdeal (k := k) (H := H) v] at horbit
  -- Cancel the finite stabilizer dimension; the orbit dimension is neither `⊥` nor `⊤`.
  generalize topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
    (Module.isUnimodular_mk_one v))) = d at horbit ⊢
  induction d using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add, ← Nat.cast_add] at horbit
    exact absurd horbit (WithBot.bot_ne_natCast _)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => norm_cast at horbit
    | coe d => norm_cast at horbit ⊢; omega

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The affine orbit image `Set.range (PrimeSpectrum.comap (orbitCoordinates m))` in
`Spec (Sym(M*))` is the inverse image of the projective orbit of `(m, 1)` under the standard
`snd ≠ 0` open immersion. -/
private theorem preimage_chartAwaySnd_range_projectiveOrbitMap (m : M) :
    (Spec.map (CommRingCat.ofHom
        (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.toRingEquiv.toRingHom) ≫
      Proj.awayι (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
        (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k))
        (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (M × k))
          (LinearMap.snd k M k))
        one_pos).base ⁻¹'
        Set.range (projectiveOrbitMap (H := H) ((m, 1) : M × k) (Module.isUnimodular_mk_one m)) =
      (Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) m).toRingHom) :
        Set (Spec (.of (_root_.SymmetricAlgebra k (Module.Dual k M))))) := by
  let ψ := (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.toRingEquiv.toRingHom
  let j := Spec.map (CommRingCat.ofHom ψ) ≫
    Proj.awayι (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k))
      (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (M × k))
        (LinearMap.snd k M k))
      one_pos
  have : IsIso (CommRingCat.ofHom ψ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.bijective
  have : IsOpenImmersion j := inferInstance
  let fSpec := Spec.map (CommRingCat.ofHom (orbitCoordinates (R := k) (H := H) m).toRingHom)
  have hcomp :
      ⇑(projectiveOrbitMap (H := H) ((m, 1) : M × k) (Module.isUnimodular_mk_one m)) =
        j.base ∘ fSpec.base := by
    ext x
    rw [projectiveOrbitMap_mk_one_eq_specMap_comp, Scheme.Hom.comp_apply, Function.comp_apply]
  have hrange :
      Set.range fSpec.base =
        (Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) m).toRingHom) :
          Set (Spec (.of (_root_.SymmetricAlgebra k (Module.Dual k M))))) := by
    let φ := CommRingCat.ofHom (orbitCoordinates (R := k) (H := H) m).toRingHom
    ext p
    simp only [Set.mem_range, fSpec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Spec.map_apply φ x).symm.trans hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨(x : Spec (.of H)), (Spec.map_apply φ (x : Spec (.of H))).trans hx⟩⟩
  rw [hcomp, Set.range_comp, hrange]
  exact Set.preimage_image_eq _ j.isOpenEmbedding.injective

/-- **Affine orbit images are locally closed.** Over an algebraically closed field, the affine
orbit image `Set.range (PrimeSpectrum.comap (orbitCoordinates m))` in `Spec (Sym(M*))` is locally
closed. -/
theorem isLocallyClosed_range_comap_orbitCoordinates (m : M) :
    IsLocallyClosed
      (Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) m).toRingHom) :
        Set (Spec (.of (_root_.SymmetricAlgebra k (Module.Dual k M))))) := by
  rw [← preimage_chartAwaySnd_range_projectiveOrbitMap (H := H) m]
  exact (isLocallyClosed_range_projectiveOrbitMap (H := H) ((m, 1) : M × k)
    (Module.isUnimodular_mk_one m)).preimage (Scheme.Hom.continuous _)

/-- **Dimension of an affine orbit closure.** Over an algebraically closed field, for any vector
`m` in a finite-dimensional comodule of a finite-type affine group, the closure of the affine
orbit image `Set.range (PrimeSpectrum.comap (orbitCoordinates m))` in `Spec (Sym(M*))` has the
same Krull dimension as the projective orbit of `(m, 1)`. -/
theorem topologicalKrullDim_closure_range_comap_orbitCoordinates (m : M) :
    topologicalKrullDim (closure (Set.range (PrimeSpectrum.comap
        (orbitCoordinates (R := k) (H := H) m).toRingHom))) =
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((m, 1) : M × k)
        (Module.isUnimodular_mk_one m))) := by
  let P := _root_.SymmetricAlgebra k (Module.Dual k M)
  let ψ := (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.toRingEquiv.toRingHom
  let j := Spec.map (CommRingCat.ofHom ψ) ≫
    Proj.awayι (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (M × k)))
      (_root_.SymmetricAlgebra.ι k (Module.Dual k (M × k)) (LinearMap.snd k M k))
      (SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Module.Dual k (M × k))
        (LinearMap.snd k M k))
      one_pos
  have : IsIso (CommRingCat.ofHom ψ) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (_root_.SymmetricAlgebra.awaySndEquiv k M).symm.bijective
  have : IsOpenImmersion j := inferInstance
  have hsub :
      Set.range (projectiveOrbitMap (H := H) ((m, 1) : M × k) (Module.isUnimodular_mk_one m)) ⊆
        Set.range j.base := by
    rintro _ ⟨y, rfl⟩
    rw [projectiveOrbitMap_mk_one_eq_specMap_comp, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  let S : Set (Spec (.of P)) :=
    Set.range (PrimeSpectrum.comap (orbitCoordinates (R := k) (H := H) m).toRingHom)
  have hdim_cl : topologicalKrullDim (closure S) = topologicalKrullDim S :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed
      (Spec.algebraMap k P) (isLocallyClosed_range_comap_orbitCoordinates m)
  have hdim_S : topologicalKrullDim S =
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((m, 1) : M × k)
        (Module.isUnimodular_mk_one m))) := by
    rw [show S = _ from (preimage_chartAwaySnd_range_projectiveOrbitMap (H := H) m).symm,
      j.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage _,
      Set.inter_eq_left.mpr hsub]
  exact hdim_cl.trans hdim_S

end Dimension

section Dense

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H M : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- If the orbit of `v` has dimension `dim M`, the orbit of the line through `(v, 1)` has the
maximal dimension `dim (M × k) - 1`. -/
private theorem finrank_prod_le_of_finrank_le (v : M)
    (hv : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v)))) :
    (Module.finrank k (M × k) : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v))) + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Nat.cast_add, Nat.cast_one]
  gcongr

/-- **An orbit of full dimension is dense.** If the orbit of `v` has dimension `dim M`, its
closure is the whole projective completion `P(M × k)` of `M`. -/
theorem closure_range_projectiveOrbitMap_mk_one_eq_univ (v : M)
    (hv : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v)))) :
    closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v))) = Set.univ :=
  closure_range_projectiveOrbitMap_eq_univ _ _ (finrank_prod_le_of_finrank_le v hv)

/-- **An orbit of full dimension is open.** If the orbit of `v` has dimension `dim M`, it is an
open subset of the projective completion `P(M × k)` of `M`. -/
theorem isOpen_range_projectiveOrbitMap_mk_one (v : M)
    (hv : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v)))) :
    IsOpen (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v))) :=
  isOpen_range_projectiveOrbitMap _ _ (finrank_prod_le_of_finrank_le v hv)

/-- **Two orbits of full dimension are conjugate.** If the orbits of `v` and `w` both have
dimension `dim M`, some rational point of `G` carries `v` to `w`. -/
theorem exists_basePointsRepresentation_eq_of_finrank_le (v w : M)
    (hv : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v))))
    (hw : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((w, 1) : M × k)
        (Module.isUnimodular_mk_one w)))) :
    ∃ g : WithConv (H →ₐ[k] k), basePointsRepresentation M g v = w := by
  obtain ⟨g, hg⟩ := exists_span_basePointsRepresentation_eq _ _ _ _
    (finrank_prod_le_of_finrank_le v hv) (finrank_prod_le_of_finrank_le w hw)
  exact ⟨g, basePointsRepresentation_eq_of_span_eq hg⟩

/-- **Two orbits of full dimension coincide.** If the orbits of `v` and `w` both have dimension
`dim M`, their topological orbit images in `P(M × k)`, including nonclosed points, are equal. -/
theorem range_projectiveOrbitMap_mk_one_eq_of_finrank_le (v w : M)
    (hv : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v))))
    (hw : (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((w, 1) : M × k)
        (Module.isUnimodular_mk_one w)))) :
    Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v)) =
      Set.range (projectiveOrbitMap (H := H) ((w, 1) : M × k) (Module.isUnimodular_mk_one w)) :=
  range_projectiveOrbitMap_eq _ _ _ _ (finrank_prod_le_of_finrank_le v hv)
    (finrank_prod_le_of_finrank_le w hw)

/-- In characteristic zero, the orbit of a vector `v` with `𝔤 • v = M` has dimension `dim M`. -/
private theorem finrank_le_of_range_eq_top [CharZero k] (v : M)
    (hv : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v) = ⊤) :
    (Module.finrank k M : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
        (Module.isUnimodular_mk_one v))) := by
  rw [topologicalKrullDim_range_projectiveOrbitMap_mk_one_eq_finrank_range, hv, finrank_top]

/-- **A vector with surjective orbit differential has a dense orbit.** In characteristic zero, if
the differentiated action `X ↦ X • v` of the Lie algebra `𝔤` of `G` is onto `M`, the closure of the
orbit of `v` is the whole projective completion `P(M × k)` of `M`. -/
theorem closure_range_projectiveOrbitMap_mk_one_eq_univ_of_range_eq_top [CharZero k] (v : M)
    (hv : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v) = ⊤) :
    closure (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v))) = Set.univ :=
  closure_range_projectiveOrbitMap_mk_one_eq_univ v (finrank_le_of_range_eq_top v hv)

/-- **A vector with surjective orbit differential has an open orbit.** In characteristic zero, if
the differentiated action `X ↦ X • v` of the Lie algebra `𝔤` of `G` is onto `M`, the orbit of `v`
is open in the projective completion `P(M × k)` of `M`. -/
theorem isOpen_range_projectiveOrbitMap_mk_one_of_range_eq_top [CharZero k] (v : M)
    (hv : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v) = ⊤) :
    IsOpen (Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k)
      (Module.isUnimodular_mk_one v))) :=
  isOpen_range_projectiveOrbitMap_mk_one v (finrank_le_of_range_eq_top v hv)

/-- **Vectors with surjective orbit differentials are conjugate.** In characteristic zero, if the
differentiated actions `X ↦ X • v` and `X ↦ X • w` of the Lie algebra `𝔤` of `G` are both onto
`M`, some rational point of `G` carries `v` to `w`. -/
theorem exists_basePointsRepresentation_eq_of_range_eq_top [CharZero k] (v w : M)
    (hv : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v) = ⊤)
    (hw : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip w) = ⊤) :
    ∃ g : WithConv (H →ₐ[k] k), basePointsRepresentation M g v = w :=
  exists_basePointsRepresentation_eq_of_finrank_le v w (finrank_le_of_range_eq_top v hv)
    (finrank_le_of_range_eq_top w hw)

/-- **Vectors with surjective orbit differentials have the same orbit.** In characteristic zero, if
the differentiated actions `X ↦ X • v` and `X ↦ X • w` of the Lie algebra `𝔤` of `G` are both onto
`M`, the topological orbit images of `v` and `w` in `P(M × k)`, including nonclosed points,
coincide. -/
theorem range_projectiveOrbitMap_mk_one_eq_of_range_eq_top [CharZero k] (v w : M)
    (hv : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip v) = ⊤)
    (hw : LinearMap.range ((differential (R := k) (H := H) (M := M)).toLinearMap.flip w) = ⊤) :
    Set.range (projectiveOrbitMap (H := H) ((v, 1) : M × k) (Module.isUnimodular_mk_one v)) =
      Set.range (projectiveOrbitMap (H := H) ((w, 1) : M × k) (Module.isUnimodular_mk_one w)) :=
  range_projectiveOrbitMap_mk_one_eq_of_finrank_le v w (finrank_le_of_range_eq_top v hv)
    (finrank_le_of_range_eq_top w hw)

end Dense

end TauCeti.Comodule
