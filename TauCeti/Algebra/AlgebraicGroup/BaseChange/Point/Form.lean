/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Action
public import TauCeti.Algebra.Bialgebra.Equiv
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Points of a form as fixed points of a twisted endomorphism

Let `G = Spec H` and `G' = Spec H'` be affine groups over `k` which become isomorphic over a
`k`-algebra `L`, by an isomorphism `e` of the coordinate algebras `L ⊗[k] H` and `L ⊗[k] H'`. For
every `L`-algebra `B` this identifies the group `G(B)` with `G'(B)`.

Let `σ` be an automorphism of `L` over `k`. The isomorphism need not commute with `σ`. Suppose that
the difference is an automorphism `γ` of `H'` defined over `k`, in the sense that
`e⁻¹ (1 ⊗ γ h) = σ (e⁻¹ (1 ⊗ h))`; so the value at `σ` of the cocycle of the form `G` of `G'` is
defined over `k`. Let `φ` be an endomorphism of `B` over `k` which acts on `L` by `σ`. Then the
endomorphism `x ↦ φ ∘ x` of `G(B)` becomes the endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of `G'(B)`. If `A` is
the ring of elements of `B` fixed by `φ`, it follows that `G(A)` is the group of fixed points of
the latter, `G(A) = {x ∈ G'(B) | φ ∘ x = x ∘ γ}`, also as topological groups.

The main case is that of a quasi-split reductive group `G` over a local field `A` which splits over
an unramified extension. Then `B` is the completion of the maximal unramified extension of `A`, `φ`
is its Frobenius, `G'` is a split group and `γ` is an automorphism of `G'` which preserves a
pinning. This twisted Frobenius is `BialgEquiv.twistedFrobenius`, and the untwisted case `G' = G` is
`TauCeti.MaxUnramifiedCompletion.rationalPointsContinuousMulEquiv`.

For a finite set of functions on `G'`, only finitely many elements of `L` are needed to express
them in terms of functions on `G`. So a point of `G'` which corresponds to a point of `G` with
integral values has integral values too, as soon as these elements of `L` are integral
(`BialgEquiv.exists_finset_forall_formPointsMulEquiv_apply_mem`).

## Main definitions

* `BialgEquiv.twistedMapValue`: the endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of `G'(B)`.
* `BialgEquiv.formPointsMulEquiv`, `BialgEquiv.formPointsContinuousMulEquiv`: the isomorphism
  `G(B) ≃ G'(B)`.
* `BialgEquiv.formPointsHom`: its restriction to `G(A)`, for a homomorphism `A → B`.
* `BialgEquiv.fixedPointsContinuousMulEquiv`: the isomorphism of `G(A)` with a group of fixed
  points in `G'(B)`.

## Main results

* `BialgEquiv.symm_one_tmul_eq_smul_iff`: the condition on `γ` in terms of the scalar conjugate of
  `e⁻¹`.
* `BialgEquiv.formPointsMulEquiv_comp_mapValue`: the isomorphism `G(B) ≃ G'(B)` intertwines `φ` with
  its twist by `γ`.
* `BialgEquiv.range_formPointsHom`: the image of `G(A)` in `G'(B)` consists of the fixed points of
  the twist.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter III, §1 (forms and twisting).
-/

public section

noncomputable section

open TauCeti
open scoped TensorProduct

namespace BialgEquiv

/-! ### Twisting by an automorphism of the coordinate algebra -/

section Twist

variable {k H B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [CommSemiring B]
  [Algebra k B]

/-- The endomorphism `x ↦ φ ∘ x ∘ γ⁻¹` of the points of `Spec H` with values in `B`, for an
endomorphism `φ` of `B` and an automorphism `γ` of the bialgebra `H`. -/
def twistedMapValue (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) :
    WithConv (H →ₐ[k] B) →* WithConv (H →ₐ[k] B) :=
  (BialgHom.mapDomain γ.symm.toBialgHom).comp (AlgHom.mapValue φ)

/-- The twisted endomorphism is composition with `φ` followed by precomposition with `γ⁻¹`. -/
theorem twistedMapValue_def (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) :
    γ.twistedMapValue φ = (BialgHom.mapDomain γ.symm.toBialgHom).comp (AlgHom.mapValue φ) :=
  (rfl)

@[simp]
theorem twistedMapValue_apply (γ : H ≃ₐc[k] H) (φ : B →ₐ[k] B) (x : WithConv (H →ₐ[k] B))
    (h : H) : (γ.twistedMapValue φ x).ofConv h = φ (x.ofConv (γ.symm h)) := by
  simp [twistedMapValue]

/-- Without a twist, `twistedMapValue` is composition with `φ`. -/
@[simp]
theorem twistedMapValue_refl (φ : B →ₐ[k] B) :
    (BialgEquiv.refl k H).twistedMapValue φ = AlgHom.mapValue φ := by
  ext x h
  simp

/-- The composite of two twisted endomorphisms. -/
theorem twistedMapValue_comp (γ δ : H ≃ₐc[k] H) (φ ψ : B →ₐ[k] B) :
    (γ.twistedMapValue φ).comp (δ.twistedMapValue ψ) =
      (δ.trans γ).twistedMapValue (φ.comp ψ) := by
  ext x h
  obtain ⟨h, rfl⟩ := EquivLike.surjective (δ.trans γ) h
  rw [twistedMapValue_apply (δ.trans γ), symm_apply_apply]
  simp only [MonoidHom.comp_apply, twistedMapValue_apply, trans_apply, symm_apply_apply,
    AlgHom.comp_apply]

/-- A point `x` is fixed by the twisted endomorphism exactly when `x ∘ γ = φ ∘ x`. -/
@[simp]
theorem twistedMapValue_eq_self_iff {γ : H ≃ₐc[k] H} {φ : B →ₐ[k] B} {x : WithConv (H →ₐ[k] B)} :
    γ.twistedMapValue φ x = x ↔ ∀ h, x.ofConv (γ h) = φ (x.ofConv h) := by
  rw [WithConv.ext_iff, AlgHom.ext_iff, (EquivLike.surjective γ).forall]
  simp [eq_comm]

/-- Twisted endomorphisms are natural in the values. -/
theorem mapValue_comp_twistedMapValue {C : Type*} [CommSemiring C] [Algebra k C]
    (γ : H ≃ₐc[k] H) {φ : B →ₐ[k] B} {ψ : C →ₐ[k] C} {f : B →ₐ[k] C} (hf : f.comp φ = ψ.comp f) :
    (AlgHom.mapValue f).comp (γ.twistedMapValue φ) =
      (γ.twistedMapValue ψ).comp (AlgHom.mapValue f) := by
  ext x h
  simpa using DFunLike.congr_fun hf _

end Twist

variable {k L H H' : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [Semiring H]
  [Semiring H']

/-! ### Points of a form with values in an algebra over the splitting ring -/

section Points

variable [Bialgebra k H] [Bialgebra k H'] (e : L ⊗[k] H ≃ₐc[L] L ⊗[k] H')
  (B : Type*) [CommSemiring B] [Algebra L B] [Algebra k B] [IsScalarTower k L B]

/-- An isomorphism of the scalar extensions to `L` of two bialgebras over `k` identifies their
points with values in an `L`-algebra `B`. On coordinate algebras this is `x ↦ x_L ∘ e⁻¹`, where
`x_L` is the `L`-linear extension of `x`. -/
def formPointsMulEquiv : WithConv (H →ₐ[k] B) ≃* WithConv (H' →ₐ[k] B) :=
  (e.restrictPointsMulEquiv B).symm.trans AlgHom.baseChangePointsMulEquiv.symm

variable {B}

/-- The `L`-linear extension of the point corresponding to `x` is `x_L ∘ e⁻¹`. -/
theorem baseChangePointsMulEquiv_formPointsMulEquiv_apply (x : WithConv (H →ₐ[k] B))
    (y : L ⊗[k] H') :
    (AlgHom.baseChangePointsMulEquiv (e.formPointsMulEquiv B x)).ofConv y =
      (AlgHom.baseChangePointsMulEquiv x).ofConv (e.symm y) := by
  obtain ⟨y, rfl⟩ := EquivLike.surjective e y
  rw [formPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | tmul l h =>
    rw [restrictPointsMulEquiv_symm_apply_tmul, AlgHom.baseChangePointsMulEquiv_apply_tmul]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]

@[simp]
theorem formPointsMulEquiv_apply (x : WithConv (H →ₐ[k] B)) (h : H') :
    (e.formPointsMulEquiv B x).ofConv h =
      (AlgHom.baseChangePointsMulEquiv x).ofConv (e.symm (1 ⊗ₜ h)) := by
  rw [← baseChangePointsMulEquiv_formPointsMulEquiv_apply,
    AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul]

/-- The point corresponding to `x` in terms of the `L`-linear extension of `x`, written as a map on
the tensor product. -/
theorem formPointsMulEquiv_apply_eq_lift (x : WithConv (H →ₐ[k] B)) (h : H') :
    (e.formPointsMulEquiv B x).ofConv h =
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k L B) x.ofConv (fun _ _ ↦ .all _ _)
        (e.symm (1 ⊗ₜ h)) := by
  rw [formPointsMulEquiv_apply]
  induction e.symm (1 ⊗ₜ h) using TensorProduct.inductionOn with
  | tmul l h => simp [Algebra.smul_def]
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- The identity identifies the points of `Spec H` with themselves. -/
@[simp]
theorem formPointsMulEquiv_refl :
    (BialgEquiv.refl L (L ⊗[k] H)).formPointsMulEquiv B = MulEquiv.refl _ := by
  rw [formPointsMulEquiv, restrictPointsMulEquiv_refl, MulEquiv.symm_symm,
    MulEquiv.self_trans_symm]

/-- The inverse of `formPointsMulEquiv` belongs to the inverse isomorphism. -/
@[simp]
theorem formPointsMulEquiv_symm : (e.formPointsMulEquiv B).symm = e.symm.formPointsMulEquiv B := by
  ext x h
  obtain ⟨y, rfl⟩ := (e.formPointsMulEquiv B).surjective x
  have hy := e.baseChangePointsMulEquiv_formPointsMulEquiv_apply y (e (1 ⊗ₜ h))
  rw [symm_apply_apply, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul] at hy
  rw [MulEquiv.symm_apply_apply, formPointsMulEquiv_apply, symm_symm, hy]

/-- The isomorphism on points of a composite is the composite of the isomorphisms on points. -/
theorem formPointsMulEquiv_trans {H'' : Type*} [Semiring H''] [Bialgebra k H'']
    (e' : L ⊗[k] H' ≃ₐc[L] L ⊗[k] H'') :
    (e.trans e').formPointsMulEquiv B =
      (e.formPointsMulEquiv B).trans (e'.formPointsMulEquiv B) := by
  ext x h
  rw [MulEquiv.trans_apply, formPointsMulEquiv_apply, formPointsMulEquiv_apply,
    baseChangePointsMulEquiv_formPointsMulEquiv_apply, symm_trans_apply]

/-- `formPointsMulEquiv` is natural in the values, for homomorphisms of `L`-algebras. For
homomorphisms which act on `L` by an automorphism see `formPointsMulEquiv_comp_mapValue`. -/
theorem mapValue_formPointsMulEquiv {C : Type*} [CommSemiring C] [Algebra L C] [Algebra k C]
    [IsScalarTower k L C] (f : B →ₐ[L] C) (x : WithConv (H →ₐ[k] B)) :
    AlgHom.mapValue (f.restrictScalars k) (e.formPointsMulEquiv B x) =
      e.formPointsMulEquiv C (AlgHom.mapValue (f.restrictScalars k) x) := by
  ext h
  rw [formPointsMulEquiv_apply, ← AlgHom.mapValue_baseChangePointsMulEquiv]
  simp

/-- The trivial form satisfies the condition `e⁻¹ (1 ⊗ γ h) = σ (e⁻¹ (1 ⊗ h))` for the trivial
automorphism `γ`. -/
theorem refl_symm_one_tmul_eq_smul (σ : L ≃ₐ[k] L) (h : H) :
    (BialgEquiv.refl L (L ⊗[k] H)).symm (1 ⊗ₜ BialgEquiv.refl k H h) =
      σ • (BialgEquiv.refl L (L ⊗[k] H)).symm (1 ⊗ₜ h) := by
  simp

/-- The condition `e⁻¹ (1 ⊗ γ h) = σ (e⁻¹ (1 ⊗ h))` says that the scalar conjugate of `e⁻¹` by `σ`
is the composite of `e⁻¹` with the scalar extension of `γ`. -/
theorem symm_one_tmul_eq_smul_iff {σ : L ≃ₐ[k] L} {γ : H' ≃ₐc[k] H'} :
    (∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h)) ↔
      e.symm.toBialgHom.scalarConj σ =
        e.symm.toBialgHom.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) γ.toBialgHom) := by
  rw [← BialgHom.coe_toAlgHom_injective.eq_iff, ← (AlgHom.liftEquiv k L H' _).symm.injective.eq_iff,
    AlgHom.ext_iff]
  exact forall_congr' fun h ↦ by simp [eq_comm]

/-- **The form twists the endomorphisms of the values.** Let `γ` be an automorphism of `H'` over `k`
with `e⁻¹ (1 ⊗ γ h) = σ (e⁻¹ (1 ⊗ h))`, and let `φ` be an endomorphism of `B` which acts on `L` by
`σ`. Then `formPointsMulEquiv` carries `x ↦ φ ∘ x` to `x ↦ φ ∘ x ∘ γ⁻¹`. -/
theorem formPointsMulEquiv_comp_mapValue {σ : L ≃ₐ[k] L} {γ : H' ≃ₐc[k] H'}
    (hγ : ∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h)) {φ : B →ₐ[k] B}
    (hφ : ∀ s, φ (algebraMap L B s) = algebraMap L B (σ s)) :
    (e.formPointsMulEquiv B : WithConv (H →ₐ[k] B) →* WithConv (H' →ₐ[k] B)).comp
        (AlgHom.mapValue φ) =
      (γ.twistedMapValue φ).comp (e.formPointsMulEquiv B) := by
  ext x h
  obtain ⟨h, rfl⟩ := EquivLike.surjective γ h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, twistedMapValue_apply, symm_apply_apply,
    MonoidHom.coe_ofClass, formPointsMulEquiv_apply, hγ,
    σ.baseChangePointsMulEquiv_mapValue_smul hφ, formPointsMulEquiv_apply]

section Topology

variable [TopologicalSpace B] [ContinuousAdd B] [ContinuousConstSMul L B]

variable (B) in
/-- `formPointsMulEquiv` as an isomorphism of topological monoids, for the point topologies. -/
def formPointsContinuousMulEquiv : WithConv (H →ₐ[k] B) ≃ₜ* WithConv (H' →ₐ[k] B) :=
  (PointTopology.baseChangePointsContinuousMulEquiv.trans
    e.symm.mapDomainContinuousMulEquiv).trans
      PointTopology.baseChangePointsContinuousMulEquiv.symm

/-- `formPointsContinuousMulEquiv` is `formPointsMulEquiv` on points. -/
@[simp]
theorem formPointsContinuousMulEquiv_apply (x : WithConv (H →ₐ[k] B)) :
    e.formPointsContinuousMulEquiv B x = e.formPointsMulEquiv B x := by
  ext h
  simp [formPointsContinuousMulEquiv]

/-- The identity identifies the points of `Spec H` with themselves, as a topological monoid. -/
@[simp]
theorem formPointsContinuousMulEquiv_refl :
    (BialgEquiv.refl L (L ⊗[k] H)).formPointsContinuousMulEquiv B = ContinuousMulEquiv.refl _ := by
  ext x : 1
  rw [formPointsContinuousMulEquiv_apply, formPointsMulEquiv_refl, MulEquiv.refl_apply,
    ContinuousMulEquiv.refl_apply]

/-- The isomorphism of topological monoids of a composite is the composite of the isomorphisms. -/
theorem formPointsContinuousMulEquiv_trans {H'' : Type*} [Semiring H''] [Bialgebra k H'']
    (e' : L ⊗[k] H' ≃ₐc[L] L ⊗[k] H'') :
    (e.trans e').formPointsContinuousMulEquiv B =
      (e.formPointsContinuousMulEquiv B).trans (e'.formPointsContinuousMulEquiv B) := by
  ext x : 1
  simp only [ContinuousMulEquiv.trans_apply, formPointsContinuousMulEquiv_apply,
    formPointsMulEquiv_trans, MulEquiv.trans_apply]

/-- The inverse of `formPointsContinuousMulEquiv` belongs to the inverse isomorphism. -/
@[simp]
theorem formPointsContinuousMulEquiv_symm :
    (e.formPointsContinuousMulEquiv B).symm = e.symm.formPointsContinuousMulEquiv B := by
  ext x : 1
  rw [ContinuousMulEquiv.symm_apply_eq, formPointsContinuousMulEquiv_apply,
    formPointsContinuousMulEquiv_apply, ← formPointsMulEquiv_symm, MulEquiv.apply_symm_apply]

end Topology

end Points

/-! ### Points of a form with values in the fixed ring -/

section FixedRing

variable {A B : Type*} [CommSemiring A] [Algebra k A] [CommSemiring B] [Algebra L B] [Algebra k B]
  [IsScalarTower k L B]

section Bialgebra

variable [Bialgebra k H] [Bialgebra k H'] (e : L ⊗[k] H ≃ₐc[L] L ⊗[k] H') (j : A →ₐ[k] B)

/-- The homomorphism `G(A) → G(B) ≃ G'(B)` for a homomorphism `j : A → B`. Here `A` need not be an
`L`-algebra. -/
def formPointsHom : WithConv (H →ₐ[k] A) →* WithConv (H' →ₐ[k] B) :=
  (e.formPointsMulEquiv B : WithConv (H →ₐ[k] B) →* WithConv (H' →ₐ[k] B)).comp
    (AlgHom.mapValue j)

@[simp]
theorem formPointsHom_apply (x : WithConv (H →ₐ[k] A)) :
    e.formPointsHom j x = e.formPointsMulEquiv B (AlgHom.mapValue j x) :=
  (rfl)

variable {j}

theorem formPointsHom_injective (hj : Function.Injective j) :
    Function.Injective (e.formPointsHom j) :=
  (e.formPointsMulEquiv B).injective.comp (AlgHom.mapValue_injective hj)

theorem isEmbedding_formPointsHom [TopologicalSpace A] [TopologicalSpace B] [ContinuousAdd B]
    [ContinuousConstSMul L B] (hj : Topology.IsEmbedding j) :
    Topology.IsEmbedding (e.formPointsHom j) := by
  have h : ⇑(e.formPointsHom j) =
      e.formPointsContinuousMulEquiv B ∘ AlgHom.mapValue (H := H) j :=
    funext fun x ↦ (e.formPointsContinuousMulEquiv_apply _).symm
  rw [h]
  exact (e.formPointsContinuousMulEquiv B).toHomeomorph.isEmbedding.comp
    (AlgHom.isEmbedding_mapValue hj)

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra k H] [HopfAlgebra k H'] (e : L ⊗[k] H ≃ₐc[L] L ⊗[k] H') {j : A →ₐ[k] B}
  {σ : L ≃ₐ[k] L} {γ : H' ≃ₐc[k] H'} {φ : B →ₐ[k] B}

/-- **The points of a form are the fixed points of a twisted endomorphism.** Let `γ` be an
automorphism of `H'` over `k` with `e⁻¹ (1 ⊗ γ h) = σ (e⁻¹ (1 ⊗ h))`, let `φ` be an endomorphism of
`B` which acts on `L` by `σ`, and let `j : A → B` be injective with image the fixed ring of `φ`.
Then the image of `G(A)` in `G'(B)` is the group of fixed points of `x ↦ φ ∘ x ∘ γ⁻¹`. -/
theorem range_formPointsHom (hγ : ∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h))
    (hφ : ∀ s, φ (algebraMap L B s) = algebraMap L B (σ s))
    (hj : Function.Injective j) (hfix : {b | φ b = b} = Set.range j) :
    (e.formPointsHom j).range = fixedSubgroup (γ.twistedMapValue φ) := by
  have hrange : (AlgHom.mapValue (H := H) j).range = fixedSubgroup (AlgHom.mapValue φ) :=
    SetLike.ext fun _ ↦ AlgHom.mem_mrange_mapValue_iff_mapValue_eq hj hfix
  rw [formPointsHom, MonoidHom.range_comp, hrange]
  exact map_fixedSubgroup_eq _ (e.formPointsMulEquiv_comp_mapValue hγ hφ)

variable [TopologicalSpace A] [TopologicalSpace B] [ContinuousAdd B] [ContinuousConstSMul L B]

/-- The isomorphism of topological groups of `G(A)` with the group of fixed points of
`x ↦ φ ∘ x ∘ γ⁻¹` in `G'(B)`, under the hypotheses of `range_formPointsHom`, if `A` has the subspace
topology of `B`. -/
def fixedPointsContinuousMulEquiv (hγ : ∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h))
    (hφ : ∀ s, φ (algebraMap L B s) = algebraMap L B (σ s))
    (hj : Topology.IsEmbedding j) (hfix : {b | φ b = b} = Set.range j) :
    WithConv (H →ₐ[k] A) ≃ₜ* fixedSubgroup (γ.twistedMapValue φ) :=
  (ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨e.formPointsHom j, (e.isEmbedding_formPointsHom hj).continuous⟩
      (e.isEmbedding_formPointsHom hj)).trans <|
    ContinuousMulEquiv.subgroupCongr (e.range_formPointsHom hγ hφ hj.injective hfix)

@[simp]
theorem coe_fixedPointsContinuousMulEquiv
    (hγ : ∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h))
    (hφ : ∀ s, φ (algebraMap L B s) = algebraMap L B (σ s))
    (hj : Topology.IsEmbedding j) (hfix : {b | φ b = b} = Set.range j)
    (x : WithConv (H →ₐ[k] A)) :
    (e.fixedPointsContinuousMulEquiv hγ hφ hj hfix x : WithConv (H' →ₐ[k] B)) =
      e.formPointsHom j x := by
  rw [fixedPointsContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_subgroupCongr_apply]
  exact congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ x)

/-- The point of `G(A)` corresponding to a fixed point `y` of `G'(B)` has in `B` the values of the
point of `G(B)` corresponding to `y`. -/
@[simp]
theorem apply_fixedPointsContinuousMulEquiv_symm_apply_apply
    (hγ : ∀ h, e.symm (1 ⊗ₜ γ h) = σ • e.symm (1 ⊗ₜ h))
    (hφ : ∀ s, φ (algebraMap L B s) = algebraMap L B (σ s))
    (hj : Topology.IsEmbedding j) (hfix : {b | φ b = b} = Set.range j)
    (y : fixedSubgroup (γ.twistedMapValue φ)) (h : H) :
    j (((e.fixedPointsContinuousMulEquiv hγ hφ hj hfix).symm y).ofConv h) =
      (e.symm.formPointsMulEquiv B (y : WithConv (H' →ₐ[k] B))).ofConv h := by
  obtain ⟨x, rfl⟩ := (e.fixedPointsContinuousMulEquiv hγ hφ hj hfix).surjective y
  rw [ContinuousMulEquiv.symm_apply_apply, coe_fixedPointsContinuousMulEquiv, formPointsHom_apply,
    ← formPointsMulEquiv_symm, MulEquiv.symm_apply_apply, AlgHom.mapValue_apply,
    WithConv.ofConv_toConv, AlgHom.comp_apply]

end HopfAlgebra

end FixedRing

/-! ### Integrality -/

section Integral

universe w

/-- **Integral points of a form correspond to integral points, up to finitely many denominators.**
Let `X` generate the `k`-algebra `H`, and let `Y` be a finite subset of `H'`. There are finitely
many elements of `L` such that, for every `L`-algebra `B` and every subsemiring `C` of `B`
containing them, a point of `G` with values in `C` on `X` corresponds under `formPointsMulEquiv` to
a point of `G'` with values in `C` on `Y`. -/
theorem exists_finset_forall_formPointsMulEquiv_apply_mem [Bialgebra k H] [Bialgebra k H']
    (e : L ⊗[k] H ≃ₐc[L] L ⊗[k] H') {X : Set H} (hX : Algebra.adjoin k X = ⊤) (Y : Finset H') :
    ∃ t : Finset L, ∀ (B : Type w) [CommSemiring B] [Algebra L B] [Algebra k B]
      [IsScalarTower k L B] (C : Subsemiring B), (∀ l ∈ t, algebraMap L B l ∈ C) →
        ∀ x : WithConv (H →ₐ[k] B), (∀ h ∈ X, x.ofConv h ∈ C) →
          ∀ h ∈ Y, (e.formPointsMulEquiv B x).ofConv h ∈ C := by
  classical
  choose t ht using AlgHom.exists_finset_forall_baseChangePointsMulEquiv_apply_mem.{w} (K := L) hX
  refine ⟨Y.biUnion fun h ↦ t (e.symm (1 ⊗ₜ h)), fun B _ _ _ _ C hC x hx h hh ↦ ?_⟩
  rw [formPointsMulEquiv_apply]
  exact ht _ B C (fun l hl ↦ hC l (Finset.mem_biUnion.2 ⟨h, hh, hl⟩)) x hx

end Integral

end BialgEquiv
