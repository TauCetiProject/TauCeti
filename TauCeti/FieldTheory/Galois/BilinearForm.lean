/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.ScalarAut
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.Topology.Algebra.MulAction.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.NonabelianH1
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ConjClasses

/-!
# Forms of a bilinear form and nonabelian Galois cohomology

Let `L / k` be a finite Galois extension and let `B` be a bilinear form on a `k`-vector space `V`,
which can have infinite dimension. The bilinear forms on `V` that become isometric to `B` over `L`,
up to isometry over `k`, are in bijection with `H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))`, for the action of
the Galois group on the isometry group by conjugation.

The group of linear automorphisms of `L ⊗[k] V` acts on the bilinear forms on this space. The
stabilizer of `B_L` is its isometry group, and the forms above are the points of the orbit of `B_L`
that the Galois group fixes. So the classification is the general one of rational orbits in a
geometric orbit, `TauCeti.NonabelianH1.fixedOrbitQuotientEquivKerMap`, together with Hilbert's
Theorem 90 for the linear automorphisms.

If `B` is alternating and nondegenerate and `V` has finite dimension, then the isometry group is a
symplectic group, and its cohomology is trivial.

## Main definitions

* `LinearMap.BilinForm.galoisFormsEquiv`: the classification of the forms of `B`.

## Main results

* `LinearMap.BilinForm.galoisFormSetoid_iff`: the relation is isometry over `k`.
* `LinearMap.BilinForm.exists_baseChange_eq_iff`: a bilinear form on `L ⊗[k] V` comes from `V` if
  and only if it commutes with the Galois action, when the fixed scalars are `k`.
* `LinearMap.BilinForm.exists_galoisFormsEquiv_mk`: the isometry determines a cocycle
  representing the class of the target form.
* `LinearMap.BilinForm.galoisFormsEquiv_mk`: the class of a form `C` is the class of the cocycle
  `σ ↦ φ⁻¹ * σ • φ`, for any isometry `φ` from `B_L` to `C_L`.
* `LinearMap.BilinForm.IsAlt.subsingleton_nonabelianH1`: the cohomology of the isometry group of a
  nondegenerate alternating form on a finite-dimensional space is trivial.

## References

* J.-P. Serre, *Local Fields*, Springer, 1979, X.2.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4 and III.1.
-/

public section

open TauCeti
open LinearMap (BilinForm)
open scoped TensorProduct LinearEquiv

namespace LinearMap.BilinForm

section Descent

variable {k L V : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [AddCommMonoid V] [Module k V]

/-! ### Descent of forms and isometries -/

/-- **Galois descent for bilinear forms.** A bilinear form on `L ⊗[k] V` is the scalar extension of
a form on `V` if and only if it commutes with the Galois action. -/
theorem exists_baseChange_eq_iff [FaithfulSMul k L]
    [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    {C : BilinForm L (L ⊗[k] V)} :
    (∃ B : BilinForm k V, B.baseChange L = C) ↔
      ∀ (σ : L ≃ₐ[k] L) (x y : L ⊗[k] V), C (σ • x) (σ • y) = σ (C x y) := by
  refine ⟨fun ⟨B, hB⟩ σ x y ↦ hB ▸ baseChange_smul_smul B σ x y, fun hC ↦ ?_⟩
  have h (v w : V) : ∃ c, algebraMap k L c = C (1 ⊗ₜ v) (1 ⊗ₜ w) :=
    Algebra.IsInvariant.isInvariant (A := k) (B := L) (G := L ≃ₐ[k] L) _ fun σ ↦ by
      rw [AlgEquiv.smul_def, ← hC, ScalarAut.smul_tmul, ScalarAut.smul_tmul, map_one]
  let i := TensorProduct.mk k L V 1
  let B : BilinForm k V := LinearMap.restrictScalarsRange₂ i i (Algebra.linearMap k L)
    (FaithfulSMul.algebraMap_injective k L) C h
  refine ⟨B, ?_⟩
  refine LinearMap.ext_one_tmul₂ fun v w ↦ ?_
  rw [baseChange_one_tmul_one_tmul]
  exact LinearMap.restrictScalarsRange₂_apply i i (Algebra.linearMap k L)
    (FaithfulSMul.algebraMap_injective k L) C h v w

variable (L) in
/-- Isometry over `k`, on the bilinear forms on `V` that are isometric to `B` over `L`. -/
@[instance_reducible]
def galoisFormSetoid (B : BilinForm k V) :
    Setoid {C : BilinForm k V // (B.baseChange L).Equivalent (C.baseChange L)} where
  r C D := C.val.Equivalent D.val
  iseqv := ⟨fun C ↦ .refl C.val, .symm, .trans⟩

variable (B : BilinForm k V)

/-- The relation on forms is isometry over the base field. -/
@[simp]
theorem galoisFormSetoid_iff
    {C D : {C : BilinForm k V // (B.baseChange L).Equivalent (C.baseChange L)}} :
    galoisFormSetoid L B C D ↔ C.val.Equivalent D.val :=
  Iff.rfl

end Descent

variable {k L V : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V]

/-! ### Forms as points of an orbit

The linear automorphisms of a space act on its bilinear forms by transport, and the Galois group
acts on the bilinear forms on `L ⊗[k] V` by conjugation. Both actions are local to this file. -/

attribute [local instance] transportAction

/-- Transport gives the second form exactly when the map preserves the pairings. -/
private theorem transport_eq_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {e : M ≃ₗ[R] M} {C D : BilinForm R M} : e • C = D ↔ ∀ x y, D (e x) (e y) = C x y :=
  (congrArg (· = D) (transportAction_smul e C)).to_iff.trans congr_eq_iff

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

private noncomputable def conjForm (σ : Gal(L/k)) (C : BilinForm L (L ⊗[k] V)) :
    BilinForm L (L ⊗[k] V) :=
  let e := ScalarAut.semilinearEquiv (A := V) σ
  e.arrowCongr (e.arrowCongr σ.toRingEquiv.toSemilinearEquiv) C

/-- Galois conjugation applies the inverse action to the arguments and acts on the value. -/
private theorem conjForm_apply (σ : Gal(L/k)) (C : BilinForm L (L ⊗[k] V)) (x y : L ⊗[k] V) :
    conjForm σ C x y = σ (C (σ⁻¹ • x) (σ⁻¹ • y)) :=
  by
    let e := ScalarAut.semilinearEquiv (A := V) σ
    let a := σ.toRingEquiv.toSemilinearEquiv
    refine (LinearMap.congr_fun (LinearEquiv.arrowCongr_apply e (e.arrowCongr a) C x) y).trans ?_
    refine (LinearEquiv.arrowCongr_apply e a (C (e.symm x)) y).trans ?_
    rw [ScalarAut.semilinearEquiv_symm_apply, ScalarAut.semilinearEquiv_symm_apply]
    -- The semilinear equivalence of the ring automorphism has the same underlying function.
    rfl

-- The action must reduce to conjForm in the pointwise conjugation formula below.
private noncomputable abbrev conjFormAction : MulAction Gal(L/k) (BilinForm L (L ⊗[k] V)) where
  smul := conjForm
  one_smul C := LinearMap.ext₂ fun x y ↦ (conjForm_apply 1 C x y).trans <| congrArg₂ (C · ·)
    ((congrArg (· • x) inv_one).trans (one_smul Gal(L/k) x))
    ((congrArg (· • y) inv_one).trans (one_smul Gal(L/k) y))
  mul_smul σ τ C := LinearMap.ext₂ fun x y ↦ by
    refine (conjForm_apply (σ * τ) C x y).trans
      (Eq.trans ?_ (conjForm_apply σ (conjForm τ C) x y).symm)
    rw [conjForm_apply, mul_inv_rev, ScalarAut.mul_smul_tensor, ScalarAut.mul_smul_tensor]
    exact AlgEquiv.mul_apply σ τ _

attribute [local instance] conjFormAction

/-- The Galois action on forms is conjugation on the two arguments and the value. -/
private theorem galois_smul_apply (σ : Gal(L/k)) (C : BilinForm L (L ⊗[k] V)) (x y : L ⊗[k] V) :
    (σ • C) x y = σ (C (σ⁻¹ • x) (σ⁻¹ • y)) :=
  conjForm_apply σ C x y

/-- A form is fixed by an automorphism exactly when its pairing commutes with that action. -/
private theorem galois_smul_eq_iff {σ : Gal(L/k)} {C : BilinForm L (L ⊗[k] V)} :
    σ • C = C ↔ ∀ x y, C (σ • x) (σ • y) = σ (C x y) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ LinearMap.ext₂ fun x y ↦ ?_⟩
  · have he := LinearMap.congr_fun₂ h (σ • x) (σ • y)
    rw [galois_smul_apply, ScalarAut.inv_smul_smul_tensor, ScalarAut.inv_smul_smul_tensor] at he
    exact he.symm
  · rw [galois_smul_apply, ← h, ScalarAut.smul_inv_smul_tensor, ScalarAut.smul_inv_smul_tensor]

/-- Scalar extension of a form over the base field is Galois invariant. -/
private theorem galois_smul_baseChange (B : BilinForm k V) (σ : Gal(L/k)) :
    σ • B.baseChange L = B.baseChange L :=
  galois_smul_eq_iff.2 (baseChange_smul_smul B σ)

/-- The Galois action distributes over transport by linear automorphisms. -/
private theorem smulDistribClass_transport :
    SMulDistribClass Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (BilinForm L (L ⊗[k] V)) where
  smul_distrib_smul σ e C := by
    refine (transport_eq_iff.2 fun x y ↦ ?_).symm
    have h (z : L ⊗[k] V) : σ⁻¹ • (σ • e) z = e (σ⁻¹ • z) := by
      rw [LinearEquiv.conj_smul_apply, ScalarAut.inv_smul_smul_tensor]
    rw [galois_smul_apply, h, h, transport_eq_iff.1 (rfl : e • C = e • C), galois_smul_apply]

attribute [local instance] smulDistribClass_transport

/-- Two forms on `V` are isometric over `k` if and only if a linear automorphism of `L ⊗[k] V` that
commutes with the Galois action carries one scalar extension to the other. -/
private theorem equivalent_iff_exists_smul_eq [IsGalois k L] {C D : BilinForm k V} :
    C.Equivalent D ↔ ∃ t : FixedPoints.subgroup Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V),
      (t : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) • C.baseChange L = D.baseChange L := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨(f.baseChange L).toLinearEquiv, fun σ ↦ LinearEquiv.ext fun x ↦ ?_⟩,
      transport_eq_iff.2 fun x y ↦ (f.baseChange L).map_app y x⟩
    have h := LinearMap.rTensor_baseChange (σ : L →ₐ[k] L) (σ⁻¹ • x) f.toLinearEquiv.toLinearMap
    rw [ScalarAut.rTensor_toLinearMap_eq_smul, ScalarAut.rTensor_toLinearMap_eq_smul,
      ScalarAut.smul_inv_smul_tensor] at h
    rw [LinearEquiv.conj_smul_apply, IsometryEquiv.toLinearEquiv_baseChange]
    exact h
  · rintro ⟨⟨t, ht⟩, htC⟩
    obtain ⟨f, hf, -⟩ := (LinearMap.existsUnique_baseChange_eq_iff t.toLinearMap).2 fun σ x ↦ by
      rw [ScalarAut.tensorProductMap_eq_smul, ScalarAut.tensorProductMap_eq_smul]
      apply (LinearMap.semilinearConj_eq_self_iff t.toLinearMap σ).1 _ x
      rw [← LinearEquiv.toLinearMap_semilinearConj, ← LinearEquiv.conj_smul_def, ht σ]
    have hbij : Function.Bijective f :=
      (LinearMap.baseChange_bijective_iff (A := L) (f := f)).mp (by rw [hf]; exact t.bijective)
    have hunit (v : V) : 1 ⊗ₜ[k] f v = t (1 ⊗ₜ v) :=
      (f.baseChange_tmul 1 v).symm.trans (LinearMap.congr_fun hf (1 ⊗ₜ v))
    exact ⟨⟨LinearEquiv.ofBijective f hbij, fun v w ↦ (algebraMap k L).injective <| by
      rw [LinearEquiv.toFun_eq_coe, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
        ← baseChange_one_tmul_one_tmul C, ← transport_eq_iff.1 htC, ← hunit, ← hunit,
        baseChange_one_tmul_one_tmul]⟩⟩

/-! ### The classification -/

variable (B : BilinForm k V)

/-- The forms of `B` are the points of the orbit of `B_L` that the Galois group fixes. -/
private noncomputable def formsEquivFixedOrbit [IsGalois k L] :
    {C : BilinForm k V // (B.baseChange L).Equivalent (C.baseChange L)} ≃
      fixedOrbit Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (B.baseChange L) :=
  .ofBijective
    (fun C ↦ ⟨C.val.baseChange L, mem_fixedOrbit_iff.2
      ⟨C.property.elim fun φ ↦ MulAction.mem_orbit_iff.2
        ⟨φ.toLinearEquiv, transport_eq_iff.2 fun x y ↦ φ.map_app y x⟩,
        galois_smul_baseChange C.val⟩⟩)
    ⟨fun C D h ↦ Subtype.ext <| LinearMap.ext₂ fun v w ↦ (algebraMap k L).injective <| by
        rw [← baseChange_one_tmul_one_tmul, ← baseChange_one_tmul_one_tmul]
        exact LinearMap.congr_fun₂ (congrArg Subtype.val h) _ _,
      fun ⟨D, hD⟩ ↦ by
        obtain ⟨⟨e, he⟩, hσ⟩ := mem_fixedOrbit_iff.1 hD
        obtain ⟨C, rfl⟩ := exists_baseChange_eq_iff.2 fun σ ↦ galois_smul_eq_iff.1 (hσ σ)
        exact ⟨⟨C, ⟨⟨e, transport_eq_iff.1 he⟩⟩⟩, rfl⟩⟩

/-- The image of the isometry group is the stabilizer of the extended form. -/
private theorem range_subtype_isometryGroup :
    (isometryGroup (B.baseChange L)).subtype.range =
      MulAction.stabilizer (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (B.baseChange L) := by
  ext e
  rw [Subgroup.range_subtype, MulAction.mem_stabilizer_iff, transport_eq_iff,
    mem_isometryGroup_iff]

section Topology

-- The local topology must reduce to the discrete topology for the embedding proof.
private abbrev discreteLinearEquiv : TopologicalSpace (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) := ⊥

attribute [local instance] discreteLinearEquiv

attribute [local instance] discreteTopology_bot

variable [t : TopologicalSpace (isometryGroup (B.baseChange L))]
  [DiscreteTopology (isometryGroup (B.baseChange L))]

private def isometryGroupInclusion :
    isometryGroup (B.baseChange L) →ₜ* (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) :=
  ⟨(isometryGroup (B.baseChange L)).subtype, continuous_of_discreteTopology⟩

/-- The inclusion of the discrete isometry group is a topological embedding. -/
private theorem isEmbedding_isometryGroupInclusion :
    Topology.IsEmbedding (isometryGroupInclusion (L := L) B) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    Subtype.val_injective fun _ _ ↦ isOpen_discrete _).isEmbedding

variable [FiniteDimensional k L] [IsGalois k L]

/-- **The classification of the forms of a bilinear form.** For a finite Galois extension `L / k`,
the bilinear forms on `V` that are isometric to `B` over `L`, up to isometry over `k`, are in
bijection with `H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))`. -/
private noncomputable def discreteFormsEquiv :
    Quotient (galoisFormSetoid L B) ≃ NonabelianH1 Gal(L/k) (isometryGroup (B.baseChange L)) :=
  (Quotient.congr (formsEquivFixedOrbit B) fun C D ↦
    -- The quotient uses the reverse orientation of isometry, so use symmetry in both directions.
    (show C.val.Equivalent D.val ↔ D.val.Equivalent C.val from ⟨.symm, .symm⟩).trans <|
      equivalent_iff_exists_smul_eq.trans <| exists_congr fun _ ↦
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩).trans <|
  (NonabelianH1.fixedOrbitQuotientEquivKerMap (i := isometryGroupInclusion B)
    (galois_smul_baseChange B) (range_subtype_isometryGroup B) AlgEquiv.coe_smul_isometryGroup
    (isEmbedding_isometryGroupInclusion B)).trans <|
  .subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _

/-- The class of a form `C` is the class of the cocycle `σ ↦ φ⁻¹ * σ • φ`, for any isometry `φ`
from `B_L` to `C_L`. -/
private theorem discreteFormsEquiv_mk {C : BilinForm k V}
    (φ : (B.baseChange L).IsometryEquiv (C.baseChange L))
    (c : NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)))
    (hc : ∀ σ, (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv) :
    discreteFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨C, ⟨φ⟩⟩) = .mk c := by
  have hi := isEmbedding_isometryGroupInclusion (L := L) B
  -- The orbit API uses the action from MulDistribMulAction. The formula uses conjSMul.
  -- Compare them via their common pointwise action rather than unfolding semilinearConj.
  let _ : SMul Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) :=
    (inferInstance : MulDistribMulAction Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V)).toMulAction.toSMul
  have hc₀ (σ : Gal(L/k)) : isometryGroupInclusion B (c σ) =
      φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv := by
    refine (hc σ).trans (congrArg (φ.toLinearEquiv⁻¹ * ·) ?_)
    apply LinearEquiv.ext
    intro x
    simp only [LinearEquiv.conj_smul_apply]
  have h := NonabelianH1.orbitInvariant_eq_mk_connecting (i := isometryGroupInclusion B)
    (galois_smul_baseChange B) (range_subtype_isometryGroup B) AlgEquiv.coe_smul_isometryGroup hi
    (x' := formsEquivFixedOrbit B ⟨C, ⟨φ⟩⟩) (b := φ.toLinearEquiv)
    (transport_eq_iff.2 fun x y ↦ φ.map_app y x) fun σ ↦
      ⟨c σ, hc₀ σ⟩
  refine (NonabelianH1.coe_fixedOrbitQuotientEquivKerMap_mk _ _ _ _ _).trans
    (h.trans (congrArg NonabelianH1.mk ?_))
  exact ((NonabelianH1.Cocycle.eq_connecting_iff AlgEquiv.coe_smul_isometryGroup hi _).2 hc₀).symm

/-- The cocycle of an isometry between scalar extensions represents the class of its target. -/
private theorem exists_discreteFormsEquiv_mk {C : BilinForm k V}
    (φ : (B.baseChange L).IsometryEquiv (C.baseChange L)) :
    ∃ c : NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)),
      (∀ σ, (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv) ∧
      discreteFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨C, ⟨φ⟩⟩) = .mk c := by
  have hφ : φ.toLinearEquiv • B.baseChange L = C.baseChange L :=
    transport_eq_iff.2 fun x y ↦ φ.map_app y x
  have hb := NonabelianH1.inv_mul_smul_mem_range_of_smul_eq (i := isometryGroupInclusion B)
    (galois_smul_baseChange B) (range_subtype_isometryGroup B) (b := φ.toLinearEquiv)
    (fun σ ↦ by rw [hφ, galois_smul_baseChange])
  let hi := isEmbedding_isometryGroupInclusion (L := L) B
  let c := NonabelianH1.Cocycle.connecting (G := Gal(L/k)) (i := isometryGroupInclusion B)
    AlgEquiv.coe_smul_isometryGroup hi φ.toLinearEquiv hb
  have hc (σ : Gal(L/k)) : (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) =
      φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv :=
    NonabelianH1.Cocycle.apply_connecting (G := Gal(L/k)) (i := isometryGroupInclusion B)
      AlgEquiv.coe_smul_isometryGroup hi hb σ
  exact ⟨c, hc, discreteFormsEquiv_mk B φ c hc⟩

end Topology

section Classification

variable [FiniteDimensional k L] [IsGalois k L]
  [TopologicalSpace (isometryGroup (B.baseChange L))]

attribute [local instance] discreteTopology_bot

/-- The finite Galois group is discrete, so changing the coefficient topology leaves the
cocycle functions unchanged. -/
private def changeTopology :
    @NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)) _ _ _ ⊥ _ ≃
      NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)) where
  toFun c := by
    let f := @NonabelianH1.Cocycle.toFun _ _ _ _ _ ⊥ _ c
    exact ⟨f, continuous_of_discreteTopology, @NonabelianH1.Cocycle.map_mul' _ _ _ _ _ ⊥ _ c⟩
  invFun c := by
    let f := c.toFun
    have h := c.map_mul'
    let _ : TopologicalSpace (isometryGroup (B.baseChange L)) := ⊥
    exact ⟨f, continuous_of_discreteTopology, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The classification of the forms of a bilinear form.** For a finite Galois extension `L / k`,
the bilinear forms on `V` that are isometric to `B` over `L`, up to isometry over `k`, are in
bijection with `H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))`. -/
noncomputable def galoisFormsEquiv :
    Quotient (galoisFormSetoid L B) ≃ NonabelianH1 Gal(L/k) (isometryGroup (B.baseChange L)) :=
  (discreteFormsEquiv (t := ⊥) B).trans <|
    @NonabelianH1.congr _ _ _ _ _ ⊥ _ _ _ _ _ _ _ _ (changeTopology B) fun c c' ↦
      (@NonabelianH1.Cocycle.equiv_iff _ _ _ _ _ ⊥ _ c c').trans
        (NonabelianH1.Cocycle.equiv_iff (f := changeTopology B c)
          (f' := changeTopology B c')).symm

/-- The class of a form `C` is the class of the cocycle `σ ↦ φ⁻¹ * σ • φ`, for any isometry `φ`
from `B_L` to `C_L`. -/
theorem galoisFormsEquiv_mk {C : BilinForm k V}
    (φ : (B.baseChange L).IsometryEquiv (C.baseChange L))
    (c : NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)))
    (hc : ∀ σ, (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv) :
    galoisFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨C, ⟨φ⟩⟩) = .mk c := by
  have h := discreteFormsEquiv_mk (t := ⊥) B φ ((changeTopology B).symm c) hc
  rw [galoisFormsEquiv, Equiv.trans_apply, h,
    @NonabelianH1.congr_mk _ _ _ _ _ ⊥ _ _ _ _ _ _ _ _ (changeTopology B),
    Equiv.apply_symm_apply]

/-- The cocycle of an isometry between scalar extensions represents the class of its target. -/
theorem exists_galoisFormsEquiv_mk {C : BilinForm k V}
    (φ : (B.baseChange L).IsometryEquiv (C.baseChange L)) :
    ∃ c : NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)),
      (∀ σ, (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv) ∧
      galoisFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨C, ⟨φ⟩⟩) = .mk c := by
  obtain ⟨c, hc, -⟩ := exists_discreteFormsEquiv_mk (t := ⊥) B φ
  exact ⟨changeTopology B c, hc, galoisFormsEquiv_mk B φ (changeTopology B c) hc⟩

/-- The class of `B` is the base point. -/
@[simp]
theorem galoisFormsEquiv_mk_self :
    galoisFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨B, .refl _⟩) = 1 := by
  refine (galoisFormsEquiv_mk (L := L) (C := B) B (.refl _) 1 ?_).trans NonabelianH1.mk_one
  intro σ
  -- The identity isometry and the trivial cocycle both have identity underlying maps.
  change (1 : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = 1⁻¹ * σ • (1 : L ⊗[k] V ≃ₗ[L] L ⊗[k] V)
  rw [inv_one, one_mul]
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.conj_smul_apply]
  simp only [FunLike.coe_one_eq_id, id_eq, ScalarAut.smul_inv_smul_tensor]

end Classification

/-- **The cohomology of a symplectic group is trivial.** If `B` is a nondegenerate alternating form
on a finite-dimensional space `V` and `L / k` is a finite Galois extension, then
`H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))` is trivial. -/
theorem IsAlt.subsingleton_nonabelianH1 [FiniteDimensional k L] [IsGalois k L]
    [FiniteDimensional k V] {B : BilinForm k V}
    [TopologicalSpace (isometryGroup (B.baseChange L))]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    Subsingleton (NonabelianH1 Gal(L/k) (isometryGroup (B.baseChange L))) := by
  have h (C : BilinForm k V) (hC : (B.baseChange L).Equivalent (C.baseChange L)) :
      B.Equivalent C := by
    obtain ⟨φ⟩ := hC
    have hφ : congr φ.toLinearEquiv (B.baseChange L) = C.baseChange L :=
      congr_eq_iff.2 fun x y ↦ φ.map_app y x
    have hCalt : C.IsAlt := fun v ↦ (algebraMap k L).injective <| by
      rw [← baseChange_one_tmul_one_tmul, ← hφ, congr_apply, map_zero]
      exact (hB.baseChange (A := L)).self_eq_zero _
    have hndL := ((nondegenerate_baseChange_iff (A := L) B (Module.finBasis k V)).2 hnd).congr
      φ.toLinearEquiv
    rw [hφ] at hndL
    exact hB.equivalent_of_finrank_eq hCalt hnd
      ((nondegenerate_baseChange_iff C (Module.finBasis k V)).1 hndL) rfl
  have : Subsingleton (Quotient (galoisFormSetoid L B)) :=
    ⟨Quotient.ind₂ fun C D ↦ Quotient.sound ((h C.val C.property).symm.trans (h D.val D.property))⟩
  exact (galoisFormsEquiv B).symm.subsingleton

end LinearMap.BilinForm
