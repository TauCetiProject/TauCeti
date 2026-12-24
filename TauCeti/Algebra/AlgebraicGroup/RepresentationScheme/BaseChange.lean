/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic

/-!
# Base change of the representation scheme

Let `G` be an affine group scheme over `k` with coordinate Hopf algebra `A`, let `Γ` be a group with
a finite generating family `s`, and let `K` be a commutative `k`-algebra. The representation scheme
commutes with the extension of scalars from `k` to `K`: `Hom(Γ, G)_K = Hom(Γ, G_K)`. On coordinate
rings this is the isomorphism `baseChangeEquiv` between `K ⊗[k] RepresentationAlgebra k A s` and
`RepresentationAlgebra K (K ⊗[k] A) s`. It carries `1 ⊗ u(γ)(a)` to `u'(γ)(1 ⊗ a)`, where `u` and
`u'` are the universal homomorphisms, and it is the only homomorphism of `K`-algebras that does.
-/

public section

open HopfAlgebra PiTensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

namespace RepresentationScheme

variable {k A : Type*} (K : Type*) [CommRing k] [CommRing A] [_root_.HopfAlgebra k A] [CommRing K]
  [Algebra k K] {Γ S : Type*} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤)

variable (s) in
/-- The extension of the relation ideal along the base-change isomorphism of the tensor powers
is the relation ideal of the base-changed coordinate Hopf algebra. -/
theorem relationIdeal_baseChange :
    relationIdeal K (K ⊗[k] A) s =
      ((relationIdeal k A s).map
        (Algebra.TensorProduct.includeRightRingHom (R := k) (A := K))).map
        (baseChangeAlgEquiv (R := k) K (fun _ : S ↦ A) : _ →+* _) := by
  let f : (⨂[k] _ : S, A) →ₐ[k] (⨂[K] _ : S, K ⊗[k] A) :=
    ((baseChangeAlgEquiv (R := k) K (fun _ : S ↦ A)).toAlgHom.restrictScalars k).comp
      Algebra.TensorProduct.includeRight
  have hf : f.toRingHom =
      (baseChangeAlgEquiv (R := k) K (fun _ : S ↦ A) : _ →+* _).comp
        (Algebra.TensorProduct.includeRightRingHom (R := k) (A := K)) := by
    exact RingHom.ext fun x ↦ by simp [f]
  rw [Ideal.map_map, ← hf, relationIdeal_eq_iSup_identityIdeal, relationIdeal_eq_iSup_identityIdeal]
  simp only [Ideal.map_iSup]
  congr 1
  funext w
  congr 1
  funext _
  refine Eq.trans ?_ (AlgHom.map_identityIdeal f (HopfAlgebra.universalWordPoint k A w)).symm
  rw [← HopfAlgebra.baseChangePointsMulEquiv_mapValue_universalWordPoint K w]
  exact AlgHom.identityIdeal_baseChangePointsMulEquiv _

omit [Fintype S] in
/-- Two homomorphisms of `K`-algebras out of the base change of the representing algebra are equal
when they agree on the values of the universal homomorphism. -/
private theorem baseChange_algHom_ext [Finite S] {R : Type*} [Semiring R] [Algebra K R]
    {f g : K ⊗[k] RepresentationAlgebra k A s →ₐ[K] R}
    (h : ∀ γ a, f (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      g (1 ⊗ₜ (universalHom k A hs γ).ofConv a)) : f = g := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext_ring
  exact algHom_ext_universalHom hs fun γ a ↦ by simpa using h γ a

omit [Fintype S] in
/-- Two homomorphisms of `K`-algebras out of the representing algebra of the base change of `G` are
equal when they agree on the values of the universal homomorphism at functions defined over `k`. -/
private theorem algHom_ext_one_tmul [Finite S] {R : Type*} [Semiring R] [Algebra K R]
    {f g : RepresentationAlgebra K (K ⊗[k] A) s →ₐ[K] R}
    (h : ∀ γ a, f ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      g ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a))) : f = g := by
  let : Algebra k R := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := .of_algebraMap_eq' rfl
  refine algHom_ext_universalHom hs fun γ x ↦ ?_
  have hγ : f.comp (universalHom K (K ⊗[k] A) hs γ).ofConv =
      g.comp (universalHom K (K ⊗[k] A) hs γ).ofConv :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext fun a ↦ h γ a)
  exact AlgHom.congr_fun hγ x

private noncomputable def baseChangeHom :
    K ⊗[k] RepresentationAlgebra k A s →ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s :=
  letI : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) :=
    Algebra.compHom _ (algebraMap k K)
  haveI : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  AlgHom.liftEquiv k K _ _ <| ofHom s <|
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A)
      (R := RepresentationAlgebra K (K ⊗[k] A) s)).symm.toMonoidHom.comp
        (universalHom K (K ⊗[k] A) hs)

private theorem baseChangeHom_one_tmul (γ : Γ) (a : A) :
    baseChangeHom K hs (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a) := by
  let : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  rw [baseChangeHom, AlgHom.liftEquiv_tmul, one_smul, ofHom_universalHom]
  exact AlgHom.baseChangePointsMulEquiv_symm_apply _ a

private noncomputable def baseChangeInv :
    RepresentationAlgebra K (K ⊗[k] A) s →ₐ[K] K ⊗[k] RepresentationAlgebra k A s :=
  ofHom s ((AlgHom.pointsLTensor K).comp (universalHom k A hs))

private theorem baseChangeInv_universalHom (γ : Γ) (a : A) :
    baseChangeInv K hs ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      1 ⊗ₜ (universalHom k A hs γ).ofConv a := by
  rw [baseChangeInv, ofHom_universalHom, MonoidHom.comp_apply, AlgHom.ofConv_pointsLTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- **The representation scheme commutes with base change**: `Hom(Γ, G)_K = Hom(Γ, G_K)`. -/
noncomputable def baseChangeEquiv :
    K ⊗[k] RepresentationAlgebra k A s ≃ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s :=
  AlgEquiv.ofAlgHom (baseChangeHom K hs) (baseChangeInv K hs)
    (algHom_ext_one_tmul K hs fun γ a ↦ by
      rw [AlgHom.comp_apply, baseChangeInv_universalHom, baseChangeHom_one_tmul, AlgHom.id_apply])
    (baseChange_algHom_ext K hs fun γ a ↦ by
      rw [AlgHom.comp_apply, baseChangeHom_one_tmul, baseChangeInv_universalHom, AlgHom.id_apply])

/-- The base change isomorphism on the values of the universal homomorphism. -/
@[simp↓]
theorem baseChangeEquiv_one_tmul (γ : Γ) (a : A) :
    baseChangeEquiv K hs (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a) :=
  baseChangeHom_one_tmul K hs γ a

/-- The inverse of the base change isomorphism on the values of the universal homomorphism. -/
@[simp↓]
theorem baseChangeEquiv_symm_universalHom (γ : Γ) (a : A) :
    (baseChangeEquiv K hs).symm ((universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) =
      1 ⊗ₜ (universalHom k A hs γ).ofConv a :=
  baseChangeInv_universalHom K hs γ a

/-- The scalar extension of the class of a generator coefficient is the class of the
base-changed coefficient in the same factor. -/
@[simp↓]
theorem baseChangeEquiv_tmul_mk_singleAlgHom (i : S) (c : K) (a : A) :
    baseChangeEquiv K hs (c ⊗ₜ mk k A s (singleAlgHom (A := fun _ : S ↦ A) i a)) =
      mk K (K ⊗[k] A) s (singleAlgHom i (c ⊗ₜ[k] a)) := by
  rw [TensorProduct.tmul_eq_smul_one_tmul (R := k) c, map_smul,
    ← universalHom_apply_generator hs, baseChangeEquiv_one_tmul,
    universalHom_apply_generator hs, ← map_smul, ← map_smul,
    ← TensorProduct.tmul_eq_smul_one_tmul (R := k)]

/-- The inverse base-change isomorphism on a generator coefficient. -/
@[simp↓]
theorem baseChangeEquiv_symm_mk_singleAlgHom (i : S) (c : K) (a : A) :
    (baseChangeEquiv K hs).symm (mk K (K ⊗[k] A) s (singleAlgHom i (c ⊗ₜ[k] a))) =
      c ⊗ₜ mk k A s (singleAlgHom (A := fun _ : S ↦ A) i a) :=
  (AlgEquiv.eq_symm_apply _).mp (baseChangeEquiv_tmul_mk_singleAlgHom K hs i c a).symm

/-- The base-change isomorphism is induced by scalar extension of the tensor power: on a
pure tensor of a quotient class it applies the tensor-power base-change isomorphism. -/
theorem baseChangeEquiv_tmul_mk (c : K) (x : ⨂[k] _ : S, A) :
    baseChangeEquiv K hs (c ⊗ₜ mk k A s x) =
      mk K (K ⊗[k] A) s (baseChangeAlgEquiv K (fun _ : S ↦ A) (c ⊗ₜ x)) := by
  let : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  let f := ((baseChangeEquiv K hs).toAlgHom.restrictScalars k).comp
    (Algebra.TensorProduct.includeRight.comp (mk k A s))
  let g := ((mk K (K ⊗[k] A) s).restrictScalars k).comp
    (((baseChangeAlgEquiv K (fun _ : S ↦ A)).toAlgHom.restrictScalars k).comp
      Algebra.TensorProduct.includeRight)
  have h : f = g := PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun a ↦ by
    simp only [f, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, baseChangeEquiv_tmul_mk_singleAlgHom,
      baseChangeAlgEquiv_one_tmul_singleAlgHom]
  have hx := AlgHom.congr_fun h x
  simp only [f, g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply] at hx
  simp only [TensorProduct.tmul_eq_smul_one_tmul (R := k) c, map_smul, hx]

/-- The inverse base-change isomorphism on any class in the base-changed tensor power. -/
theorem baseChangeEquiv_symm_mk (y : ⨂[K] _ : S, K ⊗[k] A) :
    (baseChangeEquiv K hs).symm (mk K (K ⊗[k] A) s y) =
      Algebra.TensorProduct.map (AlgHom.id K K) (mk k A s)
        ((baseChangeAlgEquiv K (fun _ : S ↦ A)).symm y) := by
  let : Algebra k (RepresentationAlgebra K (K ⊗[k] A) s) := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (RepresentationAlgebra K (K ⊗[k] A) s) := .of_algebraMap_eq' rfl
  have h : (baseChangeEquiv K hs).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K K) (mk k A s)) =
      (mk K (K ⊗[k] A) s).comp (baseChangeAlgEquiv K (fun _ : S ↦ A)).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro c x
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply] using baseChangeEquiv_tmul_mk K hs c x
  apply (baseChangeEquiv K hs).injective
  simpa only [AlgEquiv.apply_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] using
    (AlgHom.congr_fun h ((baseChangeAlgEquiv K (fun _ : S ↦ A)).symm y)).symm

/-- The comparison of points induced by the inverse of the base-change isomorphism transports
each value of the represented homomorphism along the base-change isomorphism of group points. -/
theorem homEquiv_comp_baseChangeEquiv_symm {R : Type*} [CommSemiring R] [Algebra K R]
    [Algebra k R] [IsScalarTower k K R]
    (p : K ⊗[k] RepresentationAlgebra k A s →ₐ[K] R) :
    homEquiv hs (p.comp (baseChangeEquiv K hs).symm.toAlgHom) =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).toMonoidHom.comp
        (homEquiv hs ((AlgHom.liftEquiv k K (RepresentationAlgebra k A s) R).symm p)) := by
  apply MonoidHom.ext
  intro γ
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := A) (R := R)).symm.injective
  apply ofConv_injective
  ext a
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    AlgHom.baseChangePointsMulEquiv_symm_apply, homEquiv_apply_apply_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, baseChangeEquiv_symm_universalHom, AlgHom.liftEquiv_symm_apply]

/-- The base change isomorphism is the only homomorphism of `K`-algebras compatible with the
universal homomorphisms. -/
theorem eq_baseChangeEquiv
    {f : K ⊗[k] RepresentationAlgebra k A s →ₐ[K] RepresentationAlgebra K (K ⊗[k] A) s}
    (hf : ∀ γ a, f (1 ⊗ₜ (universalHom k A hs γ).ofConv a) =
      (universalHom K (K ⊗[k] A) hs γ).ofConv (1 ⊗ₜ a)) :
    f = (baseChangeEquiv K hs).toAlgHom :=
  baseChange_algHom_ext K hs fun γ a ↦ (hf γ a).trans (baseChangeEquiv_one_tmul K hs γ a).symm

end RepresentationScheme

end TauCeti
