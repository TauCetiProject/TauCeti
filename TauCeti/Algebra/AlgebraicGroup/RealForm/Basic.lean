/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Real forms of complex affine group schemes and their conjugations

Let `H` be the coordinate Hopf algebra of an affine group scheme over `ℂ`. A real form of the group
is an affine group scheme over `ℝ`, with coordinate Hopf algebra `A`, together with an isomorphism
between its complexification and the given group. On coordinate rings the isomorphism is
`ℂ ⊗[ℝ] A ≃ₐc[ℂ] H`. Complex conjugation on the complex points of the real group is then carried to
a map `τ` of the group `H(ℂ)`, the **conjugation** of the real form.

The conjugation is an involutive automorphism of the topological group `H(ℂ)`
(`TauCeti.RealForm.conjugation_conjugation`). It is antiholomorphic in the algebraic sense that
`x ↦ conj (h (τ x))` is a regular function for every regular function `h`, namely the function
`F.coordinateConj h` (`TauCeti.RealForm.conjugation_apply`). When `H` is of finite type there is
a closed embedding of `H(ℂ)` in some `ℂⁿ` by regular functions under which `τ` is coordinatewise
complex conjugation (`TauCeti.RealForm.exists_isClosedEmbedding_conjugation`). The points fixed by
`τ` are the real points of the real form (`TauCeti.RealForm.mem_range_realPointsHom_iff`).

When `H` is reduced and of finite type, for instance the coordinate ring of a reductive group, a
real form is determined by its conjugation: two real forms with the same conjugation are isomorphic
by exactly one isomorphism over the identity of `H`
(`TauCeti.RealForm.existsUnique_bialgEquiv`). The proof is Galois descent along `ℂ/ℝ`. The regular
functions fixed by `F.coordinateConj` are exactly those coming from `A`, and `F.coordinateConj` is
determined by the conjugation because regular functions are determined by their values.

## Main definitions

* `TauCeti.RealForm`: a real form of a complex Hopf algebra.
* `TauCeti.RealForm.conjugation`: its conjugation on the group of complex points.
* `TauCeti.RealForm.coordinateConj`: the corresponding conjugate-linear involution of the
  coordinate ring.
* `TauCeti.RealForm.realPointsHom`: the inclusion of the real points into `H(ℂ)`.
* `TauCeti.RealForm.map`: transport of a real form along an isomorphism of complex groups.
* `TauCeti.RealForm.complexification`: a real group as a real form of its complexification.

## Main results

* `TauCeti.RealForm.mem_range_realPointsHom_iff`: the real points are the fixed points of the
  conjugation.
* `TauCeti.RealForm.existsUnique_bialgEquiv`: uniqueness of the real form with a given conjugation.
* `TauCeti.RealForm.conjugation_eq_iff`: two real forms have the same conjugation exactly when they
  are isomorphic over the identity of `H`.

## References

* S. Bradlow, B. Collier, O. García-Prada, P. Gothen, A. Oliveira, *A general Cayley correspondence
  and higher Teichmüller spaces*, Ann. of Math. 200 (2024), §2.3 (real forms as fixed groups of
  antiholomorphic involutions).
-/

public section

open TensorProduct WithConv
open scoped ComplexConjugate TauCeti.PointTopology

namespace TauCeti

universe v

/-- A **real form** of the affine group scheme over `ℂ` with coordinate Hopf algebra `H`: a real
commutative Hopf algebra `A` and an isomorphism of its complexification with `H`. -/
structure RealForm (H : Type v) [CommRing H] [HopfAlgebra ℂ H] where
  /-- The coordinate Hopf algebra of the real group scheme. -/
  coordinateRing : CommHopfAlgCat.{v} ℝ
  /-- The identification of the complexification with the given complex group. -/
  equiv : ℂ ⊗[ℝ] coordinateRing ≃ₐc[ℂ] H

namespace RealForm

variable {H : Type v} [CommRing H] [HopfAlgebra ℂ H] (F G : RealForm H)

/-- The complex points of `H` are the complex points of a real form: a point is restricted to the
real coordinate ring. -/
noncomputable def pointsEquiv :
    WithConv (H →ₐ[ℂ] ℂ) ≃ₜ* WithConv (F.coordinateRing →ₐ[ℝ] ℂ) :=
  F.equiv.mapDomainContinuousMulEquiv.trans
    { (AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ) (A := F.coordinateRing)
        (R := ℂ)).symm with
      continuous_toFun := by
        refine (PointTopology.baseChangeConvHomeomorph ℝ ℂ F.coordinateRing ℂ).continuous.congr
          fun x ↦ ?_
        exact (PointTopology.baseChangeConvHomeomorph ℝ ℂ F.coordinateRing ℂ).eq_symm_apply.mp
          (by rw [PointTopology.coe_baseChangeConvHomeomorph_symm]; simp)
      continuous_invFun := by
        have h := (PointTopology.baseChangeConvHomeomorph ℝ ℂ F.coordinateRing ℂ).symm.continuous
        rwa [PointTopology.coe_baseChangeConvHomeomorph_symm] at h }

/-- The restriction of a complex point to the real coordinate ring evaluates it on the elements
`1 ⊗ a` of the complexification. -/
@[simp]
theorem pointsEquiv_apply (x : WithConv (H →ₐ[ℂ] ℂ)) (a : F.coordinateRing) :
    (F.pointsEquiv x).ofConv a = x.ofConv (F.equiv (1 ⊗ₜ a)) := by
  -- `pointsEquiv` is a composite whose second factor is an anonymous structure built from
  -- `baseChangePointsMulEquiv.symm`; `simp` does not see through that structure, so unfold it here.
  change ((AlgHom.baseChangePointsMulEquiv (k := ℝ) (K := ℂ) (A := F.coordinateRing)
    (R := ℂ)).symm (F.equiv.mapDomainContinuousMulEquiv x)).ofConv a = _
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, BialgEquiv.mapDomainContinuousMulEquiv_apply]
  simp

/-- The extension of a complex point of the real coordinate ring to `H` evaluates on the elements
`1 ⊗ a` of the complexification as the point does on `a`. -/
@[simp]
theorem pointsEquiv_symm_apply_equiv_one_tmul (y : WithConv (F.coordinateRing →ₐ[ℝ] ℂ))
    (a : F.coordinateRing) : (F.pointsEquiv.symm y).ofConv (F.equiv (1 ⊗ₜ a)) = y.ofConv a := by
  rw [← pointsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- Complex points are equal when they agree on the real coordinate ring. -/
theorem point_ext {x y : WithConv (H →ₐ[ℂ] ℂ)}
    (h : ∀ a : F.coordinateRing, x.ofConv (F.equiv (1 ⊗ₜ a)) = y.ofConv (F.equiv (1 ⊗ₜ a))) :
    x = y :=
  F.equiv.point_ext h

/-- The **conjugation** of a real form: complex conjugation on the complex points of the real
group, carried to the group `H(ℂ)`. It is an automorphism of the topological group `H(ℂ)`. -/
noncomputable def conjugation : WithConv (H →ₐ[ℂ] ℂ) ≃ₜ* WithConv (H →ₐ[ℂ] ℂ) :=
  (F.pointsEquiv.trans Complex.conjCAE.mapValueContinuousMulEquiv).trans F.pointsEquiv.symm

/-- The value of the conjugate of a point on a function defined over `ℝ` is the complex conjugate
of the value of the point. -/
@[simp]
theorem conjugation_apply_equiv_one_tmul (x : WithConv (H →ₐ[ℂ] ℂ)) (a : F.coordinateRing) :
    (F.conjugation x).ofConv (F.equiv (1 ⊗ₜ a)) = conj (x.ofConv (F.equiv (1 ⊗ₜ a))) := by
  rw [← pointsEquiv_apply]
  simp [conjugation]

/-- The topological conjugation of a real form agrees with the action on points
of complex conjugation on the value algebra. -/
theorem conjugation_eq_scalarActionOnPoints (x : WithConv (H →ₐ[ℂ] ℂ)) :
    F.conjugation x = F.equiv.scalarActionOnPoints ℂ Complex.conjAe x :=
  F.point_ext fun a ↦ by
    rw [conjugation_apply_equiv_one_tmul, BialgEquiv.scalarActionOnPoints_apply, Complex.conjAe_coe]

/-- The conjugation of a real form is an involution. -/
@[simp]
theorem conjugation_conjugation (x : WithConv (H →ₐ[ℂ] ℂ)) :
    F.conjugation (F.conjugation x) = x :=
  F.point_ext fun a ↦ by simp

/-- The conjugation of a real form is its own inverse. -/
@[simp]
theorem conjugation_symm : F.conjugation.symm = F.conjugation :=
  ContinuousMulEquiv.ext fun x ↦ F.conjugation.symm_apply_eq.mpr (F.conjugation_conjugation x).symm

/-- The conjugation of a real form, as a function, is an involution. -/
theorem conjugation_involutive : Function.Involutive F.conjugation := F.conjugation_conjugation

/-- The coordinate ring of a real form embeds in `H` by `a ↦ F.equiv (1 ⊗ₜ a)`. -/
theorem equiv_one_tmul_injective :
    Function.Injective fun a : F.coordinateRing ↦ F.equiv (1 ⊗ₜ a) := fun _ _ h ↦
  Algebra.TensorProduct.includeRight_injective (A := ℂ) (algebraMap ℝ ℂ).injective
    (EmbeddingLike.injective F.equiv h)

/-- The conjugate-linear involution of the coordinate ring `H` attached to a real form: complex
conjugation of the scalars in `ℂ ⊗[ℝ] A`. On functions it is `h ↦ conj ∘ h ∘ τ`, where `τ` is the
conjugation of the real form. -/
noncomputable def coordinateConj : H ≃+* H :=
  ((F.equiv : ℂ ⊗[ℝ] F.coordinateRing ≃+* H).symm.trans
    (MulSemiringAction.toRingEquiv (ℂ ≃ₐ[ℝ] ℂ) (ℂ ⊗[ℝ] F.coordinateRing) Complex.conjAe)).trans
    (F.equiv : ℂ ⊗[ℝ] F.coordinateRing ≃+* H)

/-- On the complexification the coordinate conjugation is conjugation of the scalars. -/
theorem coordinateConj_equiv (z : ℂ ⊗[ℝ] F.coordinateRing) :
    F.coordinateConj (F.equiv z) = F.equiv ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) • z) := by
  -- Unfolding `coordinateConj` leaves the action through `MulSemiringAction.toRingEquiv`, which is
  -- the scalar action `•` only up to unfolding instances, so the last step is `rfl`.
  change F.equiv (_ • F.equiv.symm (F.equiv z)) = _
  rw [BialgEquiv.symm_apply_apply]
  rfl

/-- The coordinate conjugation on a scalar multiple of a function defined over `ℝ`. -/
@[simp]
theorem coordinateConj_equiv_tmul (c : ℂ) (a : F.coordinateRing) :
    F.coordinateConj (F.equiv (c ⊗ₜ a)) = F.equiv (conj c ⊗ₜ a) := by
  rw [coordinateConj_equiv, ScalarAut.smul_tmul, Complex.conjAe_coe]

/-- The coordinate conjugation is conjugate-linear. -/
@[simp]
theorem coordinateConj_smul (c : ℂ) (h : H) :
    F.coordinateConj (c • h) = conj c • F.coordinateConj h := by
  obtain ⟨z, rfl⟩ := EquivLike.surjective F.equiv h
  rw [← map_smul, coordinateConj_equiv, coordinateConj_equiv, ScalarAut.smul_smulₛₗ, map_smul,
    Complex.conjAe_coe]

/-- The coordinate conjugation is an involution. -/
@[simp]
theorem coordinateConj_coordinateConj (h : H) : F.coordinateConj (F.coordinateConj h) = h := by
  obtain ⟨z, rfl⟩ := EquivLike.surjective F.equiv h
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c a => simp

/-- The coordinate conjugation is its own inverse. -/
@[simp]
theorem coordinateConj_symm : F.coordinateConj.symm = F.coordinateConj :=
  RingEquiv.ext fun h ↦ F.coordinateConj.symm_apply_eq.mpr (F.coordinateConj_coordinateConj h).symm

/-- The coordinate conjugation, as a function, is an involution. -/
theorem coordinateConj_involutive : Function.Involutive F.coordinateConj :=
  F.coordinateConj_coordinateConj

/-- **The conjugation of a real form is antiholomorphic**, in algebraic form: for every regular
function `h` the function `x ↦ conj (h (τ x))` is the regular function `F.coordinateConj h`. -/
theorem conjugation_apply (x : WithConv (H →ₐ[ℂ] ℂ)) (h : H) :
    (F.conjugation x).ofConv h = conj (x.ofConv (F.coordinateConj h)) := by
  obtain ⟨z, rfl⟩ := EquivLike.surjective F.equiv h
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c a =>
    rw [coordinateConj_equiv_tmul, TensorProduct.tmul_eq_smul_one_tmul,
      TensorProduct.tmul_eq_smul_one_tmul (conj c)]
    simp only [map_smul, smul_eq_mul, conjugation_apply_equiv_one_tmul, map_mul,
      Complex.conj_conj]

/-- The functions fixed by the coordinate conjugation are those defined over `ℝ`. -/
theorem coordinateConj_eq_self_iff {h : H} :
    F.coordinateConj h = h ↔ ∃ a : F.coordinateRing, F.equiv (1 ⊗ₜ a) = h := by
  obtain ⟨z, rfl⟩ := EquivLike.surjective F.equiv h
  simp only [coordinateConj_equiv, EmbeddingLike.apply_eq_iff_eq]
  rw [← GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq (k := ℝ) (L := ℂ)]
  simp only [ScalarAut.tensorProductMap_eq_smul]
  refine ⟨fun hz σ ↦ ?_, fun hz ↦ hz _⟩
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℝ ℂ conjAe_ne_one σ with rfl | rfl
  · exact one_smul _ z
  · exact hz

section RealPoints

/-- The inclusion of the real points of a real form into the complex points of `H`. -/
noncomputable def realPointsHom :
    WithConv (F.coordinateRing →ₐ[ℝ] ℝ) →ₜ* WithConv (H →ₐ[ℂ] ℂ) where
  toMonoidHom := (F.pointsEquiv.symm : WithConv (F.coordinateRing →ₐ[ℝ] ℂ) →*
    WithConv (H →ₐ[ℂ] ℂ)).comp (AlgHom.mapValue (Algebra.ofId ℝ ℂ))
  continuous_toFun := F.pointsEquiv.symm.continuous.comp
    (AlgHom.continuous_mapValue (ψ := Algebra.ofId ℝ ℂ) Complex.continuous_ofReal)

/-- Restricted to the real coordinate ring, a real point is its composite with `ℝ → ℂ`. -/
@[simp]
theorem pointsEquiv_realPointsHom (x : WithConv (F.coordinateRing →ₐ[ℝ] ℝ)) :
    F.pointsEquiv (F.realPointsHom x) = AlgHom.mapValue (Algebra.ofId ℝ ℂ) x :=
  F.pointsEquiv.apply_symm_apply _

/-- A real point evaluates a function defined over `ℝ` to the corresponding real number. -/
@[simp]
theorem realPointsHom_apply_equiv_one_tmul (x : WithConv (F.coordinateRing →ₐ[ℝ] ℝ))
    (a : F.coordinateRing) :
    (F.realPointsHom x).ofConv (F.equiv (1 ⊗ₜ a)) = (x.ofConv a : ℂ) := by
  rw [← pointsEquiv_apply, pointsEquiv_realPointsHom]
  simp

/-- The real points of a real form are a closed subspace of the complex points. -/
theorem isClosedEmbedding_realPointsHom : Topology.IsClosedEmbedding F.realPointsHom := by
  have h : ⇑F.realPointsHom = F.pointsEquiv.symm ∘ AlgHom.mapValue (Algebra.ofId ℝ ℂ) :=
    funext fun x ↦ F.pointsEquiv.eq_symm_apply.mpr (F.pointsEquiv_realPointsHom x)
  rw [h]
  exact F.pointsEquiv.symm.toHomeomorph.isClosedEmbedding.comp <|
    AlgHom.isClosedEmbedding_mapValue (ψ := Algebra.ofId ℝ ℂ)
      Complex.isometry_ofReal.isClosedEmbedding

/-- **The real points of a real form are the points fixed by its conjugation.** -/
theorem mem_range_realPointsHom_iff {x : WithConv (H →ₐ[ℂ] ℂ)} :
    x ∈ Set.range F.realPointsHom ↔ F.conjugation x = x := by
  have hτ : {z : ℂ | (Complex.conjCAE : ℂ →ₐ[ℝ] ℂ) z = z} = Set.range (Algebra.ofId ℝ ℂ) := by
    ext z
    simpa [eq_comm] using Complex.conj_eq_iff_real
  rw [conjugation, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.symm_apply_eq,
    ContinuousMulEquiv.trans_apply, ContinuousAlgEquiv.mapValueContinuousMulEquiv_apply,
    ← AlgHom.mem_mrange_mapValue_iff_mapValue_eq Complex.ofReal_injective hτ]
  exact exists_congr fun y ↦ by rw [← pointsEquiv_realPointsHom, F.pointsEquiv.injective.eq_iff]

/-- The conjugation of a real form fixes its real points. -/
@[simp]
theorem conjugation_realPointsHom (x : WithConv (F.coordinateRing →ₐ[ℝ] ℝ)) :
    F.conjugation (F.realPointsHom x) = F.realPointsHom x :=
  F.mem_range_realPointsHom_iff.mp ⟨x, rfl⟩

end RealPoints

section FiniteType

/-- The coordinate ring of a real form is of finite type over `ℝ` when `H` is of finite type over
`ℂ`. -/
instance instFiniteTypeCoordinateRing [Algebra.FiniteType ℂ H] :
    Algebra.FiniteType ℝ F.coordinateRing := by
  have : Algebra.FiniteType ℂ (ℂ ⊗[ℝ] F.coordinateRing) :=
    .equiv inferInstance (F.equiv.symm : H ≃ₐ[ℂ] _)
  exact .of_finiteType_tensorProduct_of_faithfullyFlat ℂ

/-- When `H` is of finite type, finitely many functions defined over `ℝ` generate `H`. -/
theorem exists_finset_adjoin_eq_top [Algebra.FiniteType ℂ H] :
    ∃ s : Finset F.coordinateRing,
      Algebra.adjoin ℂ ((fun a ↦ F.equiv (1 ⊗ₜ a)) '' (s : Set F.coordinateRing)) = ⊤ := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℝ) (A := F.coordinateRing)
  refine ⟨s, ?_⟩
  let e : ℂ ⊗[ℝ] F.coordinateRing →ₐ[ℂ] H := (F.equiv : ℂ ⊗[ℝ] F.coordinateRing ≃ₐ[ℂ] H)
  have he : Function.Surjective e := EquivLike.surjective F.equiv
  rw [show (fun a ↦ F.equiv (1 ⊗ₜ a)) '' (s : Set F.coordinateRing) =
      e '' ((1 ⊗ₜ[ℝ] ·) '' (s : Set F.coordinateRing)) from (Set.image_image _ _ _).symm,
    Algebra.adjoin_image, Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := ℂ) _ hs,
    Algebra.map_top, AlgHom.range_eq_top]
  exact he

/-- **The conjugation of a real form is coordinatewise complex conjugation** in a closed embedding
of `H(ℂ)` in affine space by finitely many regular functions generating `H`. -/
theorem exists_isClosedEmbedding_conjugation [Algebra.FiniteType ℂ H] :
    ∃ (n : ℕ) (f : Fin n → H), Algebra.adjoin ℂ (Set.range f) = ⊤ ∧
      Topology.IsClosedEmbedding (fun (x : WithConv (H →ₐ[ℂ] ℂ)) i ↦ x.ofConv (f i)) ∧
      ∀ x i, (F.conjugation x).ofConv (f i) = conj (x.ofConv (f i)) := by
  obtain ⟨s, hs⟩ := F.exists_finset_adjoin_eq_top
  let f (i : Fin s.card) : H := F.equiv (1 ⊗ₜ (s.equivFin.symm i : F.coordinateRing))
  have hf : Algebra.adjoin ℂ (Set.range f) = ⊤ := by
    rw [← hs]
    congr 1
    ext h
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (s.equivFin.symm i).property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨s.equivFin ⟨a, ha⟩, by simp [f]⟩
  refine ⟨s.card, f, hf, ?_, fun x i ↦ F.conjugation_apply_equiv_one_tmul x _⟩
  exact (PointTopology.isClosedEmbedding_eval_generators hf).comp
    PointTopology.isHomeomorph_ofConv.isClosedEmbedding

end FiniteType

section Uniqueness

variable {F G}

/-- Two real forms have the same conjugation when every function defined over `ℝ` for the first is
defined over `ℝ` for the second, through a map `α` of real coordinate rings. In particular an
isomorphism over the identity of `H` identifies the conjugations. -/
theorem conjugation_eq_of_equiv_one_tmul_eq (α : F.coordinateRing → G.coordinateRing)
    (hα : ∀ a, G.equiv (1 ⊗ₜ α a) = F.equiv (1 ⊗ₜ a)) : F.conjugation = G.conjugation :=
  ContinuousMulEquiv.ext fun x ↦ F.point_ext fun a ↦ by
    rw [conjugation_apply_equiv_one_tmul, ← hα, conjugation_apply_equiv_one_tmul]

variable [IsReduced H] [Algebra.FiniteType ℂ H]

/-- The conjugation of a real form determines the coordinate conjugation when regular functions are
determined by their values. -/
theorem coordinateConj_eq_of_conjugation_eq (h : F.conjugation = G.conjugation) :
    F.coordinateConj = G.coordinateConj := by
  ext a
  refine eq_of_forall_algHom_apply_eq (k := ℂ) (K := ℂ) fun x ↦ ?_
  have h1 := (F.conjugation_apply (toConv x) a).symm.trans
    ((congrArg (fun τ ↦ (τ (toConv x)).ofConv a) h).trans (G.conjugation_apply (toConv x) a))
  exact (starRingEnd ℂ).injective h1

private theorem exists_bialgHom (h : F.conjugation = G.conjugation) :
    ∃ f : F.coordinateRing →ₐc[ℝ] G.coordinateRing,
      ∀ a, G.equiv (1 ⊗ₜ f a) = F.equiv (1 ⊗ₜ a) := by
  let E : ℂ ⊗[ℝ] F.coordinateRing →ₐc[ℂ] ℂ ⊗[ℝ] G.coordinateRing :=
    (F.equiv.trans G.equiv.symm).toBialgHom
  have hG (z) : G.equiv (E z) = F.equiv z := G.equiv.apply_symm_apply _
  have hconj (z) : E ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) • z) = (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) • E z := by
    apply EmbeddingLike.injective G.equiv
    rw [hG, ← coordinateConj_equiv, ← coordinateConj_equiv, hG,
      coordinateConj_eq_of_conjugation_eq h]
  have hE (σ : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ ⊗[ℝ] F.coordinateRing) :
      E (TensorProduct.map σ.toLinearMap LinearMap.id z) =
        TensorProduct.map σ.toLinearMap LinearMap.id (E z) := by
    rw [ScalarAut.tensorProductMap_eq_smul, ScalarAut.tensorProductMap_eq_smul]
    rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℝ ℂ conjAe_ne_one σ with rfl | rfl
    · exact (congrArg E (one_smul _ z)).trans (one_smul _ (E z)).symm
    · exact hconj z
  exact ⟨E.galoisDescend hE, fun a ↦ by rw [E.one_tmul_galoisDescend hE, hG]⟩

/-- **A real form is determined by its conjugation.** Two real forms of a reduced Hopf algebra of
finite type over `ℂ` with the same conjugation are isomorphic by exactly one isomorphism of real
Hopf algebras over the identity of `H`. -/
theorem existsUnique_bialgEquiv (h : F.conjugation = G.conjugation) :
    ∃! α : F.coordinateRing ≃ₐc[ℝ] G.coordinateRing,
      ∀ a, G.equiv (1 ⊗ₜ α a) = F.equiv (1 ⊗ₜ a) := by
  obtain ⟨f, hf⟩ := exists_bialgHom h
  obtain ⟨g, hg⟩ := exists_bialgHom h.symm
  refine ⟨BialgEquiv.ofBialgHom f g ?_ ?_, hf, fun α hα ↦ ?_⟩
  · ext a
    exact G.equiv_one_tmul_injective ((hf (g a)).trans (hg a))
  · ext a
    exact F.equiv_one_tmul_injective ((hg (f a)).trans (hf a))
  · ext a
    exact G.equiv_one_tmul_injective ((hα a).trans (hf a).symm)

/-- **Two real forms have the same conjugation exactly when they are isomorphic over the identity
of `H`.** -/
theorem conjugation_eq_iff :
    F.conjugation = G.conjugation ↔
      ∃ α : F.coordinateRing ≃ₐc[ℝ] G.coordinateRing,
        ∀ a, G.equiv (1 ⊗ₜ α a) = F.equiv (1 ⊗ₜ a) :=
  ⟨fun h ↦ (existsUnique_bialgEquiv h).exists,
    fun ⟨α, hα⟩ ↦ conjugation_eq_of_equiv_one_tmul_eq α hα⟩

end Uniqueness

section Map

variable {H' : Type v} [CommRing H'] [HopfAlgebra ℂ H']

/-- Transport of a real form along an isomorphism of complex Hopf algebras. -/
-- Reducible, like `complexification` below, so that elements of its coordinate ring are recognized
-- as elements of the given one when rewriting with its equivalence.
@[simps] noncomputable abbrev map (e : H ≃ₐc[ℂ] H') : RealForm H' where
  coordinateRing := F.coordinateRing
  equiv := F.equiv.trans e

/-- The conjugation of a transported real form is the transported conjugation. -/
theorem mapDomain_conjugation_map (e : H ≃ₐc[ℂ] H') (x : WithConv (H' →ₐ[ℂ] ℂ)) :
    BialgHom.mapDomain e.toBialgHom ((F.map e).conjugation x) =
      F.conjugation (BialgHom.mapDomain e.toBialgHom x) :=
  F.point_ext fun a ↦ by
    rw [conjugation_apply_equiv_one_tmul]
    simpa [map_equiv] using (F.map e).conjugation_apply_equiv_one_tmul x a

end Map

section Complexification

/-- An affine group scheme over `ℝ` as a real form of its own complexification. -/
@[simps]
noncomputable abbrev complexification (A : CommHopfAlgCat.{v} ℝ) : RealForm (ℂ ⊗[ℝ] A) where
  coordinateRing := A
  equiv := BialgEquiv.refl ℂ _

/-- The conjugation on the complex points of a real group is the action of the scalar automorphism
`Complex.conjAe` on points. -/
theorem conjugation_complexification (A : CommHopfAlgCat.{v} ℝ) (x : WithConv (ℂ ⊗[ℝ] A →ₐ[ℂ] ℂ)) :
    (complexification A).conjugation x =
      (BialgEquiv.refl ℂ (ℂ ⊗[ℝ] A)).scalarActionOnPoints ℂ Complex.conjAe x :=
  (complexification A).conjugation_eq_scalarActionOnPoints x

end Complexification

end RealForm

end TauCeti
