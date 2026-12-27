/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.TensorProduct.SMulDistribClass
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension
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

* `LinearMap.BilinForm.isometryGroupGaloisAction`: the action of the Galois group on the isometry
  group of `B_L`, a scoped instance.
* `LinearMap.BilinForm.galoisFormsEquiv`: the classification of the forms of `B`.

## Main results

* `LinearMap.BilinForm.exists_baseChange_eq_iff`: a bilinear form on `L ⊗[k] V` comes from `V` if
  and only if it commutes with the Galois action.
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

variable {k L V : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V]

/-! ### The Galois action on a scalar extension -/

/-- `smul_inv_smul` for the `SMul` instance of the tensor product, which `rw` does not identify with
the one of a general action. -/
private theorem tensor_smul_inv_smul (σ : Gal(L/k)) (x : L ⊗[k] V) : σ • σ⁻¹ • x = x :=
  smul_inv_smul σ x

/-- `LinearEquiv.semilinearConj_apply` for the `SMul` instance of the tensor product. -/
private theorem tensor_conj_apply (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (σ : Gal(L/k)) (x : L ⊗[k] V) :
    e.semilinearConj σ x = σ • e (σ⁻¹ • x) :=
  e.semilinearConj_apply σ x

/-- Conjugation fixes the identity automorphism. -/
private theorem conj_smul_one (σ : Gal(L/k)) : σ • (1 : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = 1 :=
  LinearEquiv.ext fun x ↦ (LinearEquiv.conj_smul_apply σ 1 x).trans (smul_inv_smul σ x)

/-- The scalar extension of a bilinear form commutes with the Galois action. -/
theorem baseChange_smul_smul (B : BilinForm k V) (σ : Gal(L/k)) (x y : L ⊗[k] V) :
    B.baseChange L (σ • x) (σ • y) = σ (B.baseChange L x y) := by
  rw [← ScalarAut.tensorProductMap_eq_smul σ x, ← ScalarAut.tensorProductMap_eq_smul σ y]
  exact B.baseChange_rTensor_rTensor (σ : L →ₐ[k] L) x y

/-- The Galois group acts on the isometry group of `B_L` by conjugation. -/
noncomputable scoped instance isometryGroupGaloisAction (B : BilinForm k V) :
    MulDistribMulAction Gal(L/k) (isometryGroup (B.baseChange L)) where
  smul σ e := ⟨σ • (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V), mem_isometryGroup_iff.2 fun x y ↦ by
    rw [LinearEquiv.conj_smul_def, tensor_conj_apply, tensor_conj_apply, baseChange_smul_smul,
      isometryGroup_map_app, ← baseChange_smul_smul, tensor_smul_inv_smul, tensor_smul_inv_smul]⟩
  one_smul e := Subtype.ext (one_smul Gal(L/k) (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V))
  mul_smul σ τ e := Subtype.ext (mul_smul σ τ (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V))
  smul_mul σ e f := Subtype.ext (smul_mul' σ (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) f)
  smul_one σ := Subtype.ext (by exact conj_smul_one σ)

/-- The Galois action on the isometry group is the conjugation action on the linear
automorphisms. -/
@[simp]
theorem coe_galois_smul {B : BilinForm k V} (σ : Gal(L/k)) (e : isometryGroup (B.baseChange L)) :
    ((σ • e : isometryGroup (B.baseChange L)) : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) =
      σ • (e : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) :=
  (rfl)

/-! ### Descent of forms and isometries -/

/-- Scalar extension embeds the original vector space by the unit tensor. -/
private theorem one_tmul_injective : Function.Injective fun v : V ↦ (1 : L) ⊗ₜ[k] v :=
  Module.FaithfullyFlat.tensorProduct_mk_injective V

/-- **Galois descent for bilinear forms.** A bilinear form on `L ⊗[k] V` is the scalar extension of
a form on `V` if and only if it commutes with the Galois action. -/
theorem exists_baseChange_eq_iff [IsGalois k L] [FiniteDimensional k L]
    {C : BilinForm L (L ⊗[k] V)} :
    (∃ B : BilinForm k V, B.baseChange L = C) ↔
      ∀ (σ : Gal(L/k)) (x y : L ⊗[k] V), C (σ • x) (σ • y) = σ (C x y) := by
  refine ⟨fun ⟨B, hB⟩ σ x y ↦ hB ▸ baseChange_smul_smul B σ x y, fun hC ↦ ?_⟩
  have h (v w : V) : ∃ c, algebraMap k L c = C (1 ⊗ₜ v) (1 ⊗ₜ w) :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ by
      rw [← hC, ScalarAut.smul_tmul, ScalarAut.smul_tmul, map_one]
  choose b hb using h
  have hi := (algebraMap k L).injective
  have hs (c : k) (v : V) : (1 : L) ⊗ₜ[k] (c • v) = algebraMap k L c • (1 : L) ⊗ₜ[k] v := by
    rw [algebraMap_smul, TensorProduct.tmul_smul]
  refine ⟨LinearMap.mk₂ k b
    (fun v v' w ↦ hi (by simp only [map_add, hb, TensorProduct.tmul_add, LinearMap.add_apply]))
    (fun c v w ↦ hi (by
      rw [hb, hs, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hb]))
    (fun v w w' ↦ hi (by simp only [map_add, hb, TensorProduct.tmul_add]))
    (fun c v w ↦ hi (by rw [hb, hs, map_smul, smul_eq_mul, smul_eq_mul, map_mul, hb])), ?_⟩
  ext v w
  simp [← hb, Algebra.algebraMap_eq_smul_one]

/-! ### Forms as points of an orbit

The linear automorphisms of a space act on its bilinear forms by transport, and the Galois group
acts on the bilinear forms on `L ⊗[k] V` by conjugation. Both actions are local to this file. -/

-- The local action must reduce to congruence in the orbit calculation.
private abbrev transportAction {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    MulAction (M ≃ₗ[R] M) (BilinForm R M) where
  smul e C := congr e C
  one_smul _ := LinearMap.ext₂ fun _ _ ↦ rfl
  mul_smul _ _ _ := LinearMap.ext₂ fun _ _ ↦ rfl

attribute [local instance] transportAction

/-- Transport evaluates the form on the inverse images of the arguments. -/
private theorem transport_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] M) (C : BilinForm R M) (x y : M) : (e • C) x y = C (e.symm x) (e.symm y) :=
  congr_apply e C x y

/-- Transport gives the second form exactly when the map preserves the pairings. -/
private theorem transport_eq_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {e : M ≃ₗ[R] M} {C D : BilinForm R M} : e • C = D ↔ ∀ x y, D (e x) (e y) = C x y := by
  refine ⟨?_, fun h ↦ LinearMap.ext₂ fun x y ↦ ?_⟩
  · rintro rfl x y
    rw [transport_apply, e.symm_apply_apply, e.symm_apply_apply]
  · rw [transport_apply, ← h, e.apply_symm_apply, e.apply_symm_apply]

private noncomputable def conjForm (σ : Gal(L/k)) (C : BilinForm L (L ⊗[k] V)) :
    BilinForm L (L ⊗[k] V) :=
  have h (c : L) : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  LinearMap.mk₂ L (fun x y ↦ σ (C (σ⁻¹ • x) (σ⁻¹ • y)))
    (fun x x' y ↦ by rw [ScalarAut.smul_add_tensor, map_add, LinearMap.add_apply, map_add])
    (fun c x y ↦ by
      rw [ScalarAut.smul_smulₛₗ, map_smul C, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        map_mul, h])
    (fun x y y' ↦ by rw [ScalarAut.smul_add_tensor, map_add, map_add])
    (fun c x y ↦ by
      rw [ScalarAut.smul_smulₛₗ, map_smul, smul_eq_mul, smul_eq_mul, map_mul, h])

/-- Galois conjugation applies the inverse action to the arguments and acts on the value. -/
private theorem conjForm_apply (σ : Gal(L/k)) (C : BilinForm L (L ⊗[k] V)) (x y : L ⊗[k] V) :
    conjForm σ C x y = σ (C (σ⁻¹ • x) (σ⁻¹ • y)) :=
  rfl

private noncomputable abbrev conjFormAction : MulAction Gal(L/k) (BilinForm L (L ⊗[k] V)) where
  smul := conjForm
  one_smul C := LinearMap.ext₂ fun x y ↦ (conjForm_apply 1 C x y).trans <| congrArg₂ (C · ·)
    ((congrArg (· • x) inv_one).trans (one_smul Gal(L/k) x))
    ((congrArg (· • y) inv_one).trans (one_smul Gal(L/k) y))
  mul_smul σ τ C := LinearMap.ext₂ fun x y ↦ (conjForm_apply (σ * τ) C x y).trans <|
    congrArg₂ (fun x y ↦ σ (τ (C x y)))
      ((congrArg (· • x) (mul_inv_rev σ τ)).trans (mul_smul τ⁻¹ σ⁻¹ x))
      ((congrArg (· • y) (mul_inv_rev σ τ)).trans (mul_smul τ⁻¹ σ⁻¹ y))

attribute [local instance] conjFormAction

/-- A form is fixed by an automorphism exactly when its pairing commutes with that action. -/
private theorem galois_smul_eq_iff {σ : Gal(L/k)} {C : BilinForm L (L ⊗[k] V)} :
    σ • C = C ↔ ∀ x y, C (σ • x) (σ • y) = σ (C x y) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ LinearMap.ext₂ fun x y ↦ (conjForm_apply σ C x y).trans ?_⟩
  · refine (LinearMap.congr_fun₂ h (σ • x) (σ • y)).symm.trans ((conjForm_apply σ C _ _).trans ?_)
    exact congrArg₂ (fun x y ↦ σ (C x y)) (inv_smul_smul σ x) (inv_smul_smul σ y)
  · rw [← h, tensor_smul_inv_smul, tensor_smul_inv_smul]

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
      rw [LinearEquiv.conj_smul_def, tensor_conj_apply]
      exact inv_smul_smul σ (e (σ⁻¹ • z))
    refine (conjForm_apply σ (e • C) _ _).trans ?_
    rw [h, h, transport_eq_iff.1 (rfl : e • C = e • C)]
    exact (conjForm_apply σ C x y).symm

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
    have h := ScalarAut.map_smul_eq_of_forall_one_tmul σ
      ((f.baseChange L).toLinearEquiv : L ⊗[k] V →ₗ[L] L ⊗[k] V) (ScalarAut.semilinearMap σ)
      (fun v ↦ by
        have h : (f.baseChange L).toLinearEquiv (1 ⊗ₜ v) = 1 ⊗ₜ f v := f.baseChange_tmul 1 v
        rw [LinearEquiv.coe_toLinearMap, h, ScalarAut.semilinearMap_apply, ScalarAut.smul_tmul,
          map_one])
      (σ⁻¹ • x)
    rw [ScalarAut.semilinearMap_apply, tensor_smul_inv_smul] at h
    exact (tensor_conj_apply _ σ x).trans h.symm
  · rintro ⟨⟨t, ht⟩, htC⟩
    have hsmul (s : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (hs : ∀ σ : Gal(L/k), σ • s = s) :
        ∃ f : V →ₗ[k] V, ∀ v, 1 ⊗ₜ[k] f v = s (1 ⊗ₜ v) := by
      obtain ⟨f, hf, -⟩ := (LinearMap.existsUnique_baseChange_eq_iff
        (s : L ⊗[k] V →ₗ[L] L ⊗[k] V)).2 fun σ x ↦ by
          rw [ScalarAut.tensorProductMap_eq_smul, ScalarAut.tensorProductMap_eq_smul]
          have h := (tensor_conj_apply s σ (σ • x)).symm.trans
            (LinearEquiv.congr_fun (hs σ) (σ • x))
          exact h.symm.trans (congrArg (σ • s ·) (inv_smul_smul σ x))
      exact ⟨f, fun v ↦ LinearMap.congr_fun hf (1 ⊗ₜ v)⟩
    obtain ⟨f, hf⟩ := hsmul t ht
    obtain ⟨g, hg⟩ := hsmul t⁻¹ fun σ ↦ (smul_inv' σ t).trans (congrArg _ (ht σ))
    have hfg : f ∘ₗ g = .id := LinearMap.ext fun v ↦ one_tmul_injective (L := L) (k := k) <|
      ((hf (g v)).trans (congrArg t (hg v))).trans (t.apply_symm_apply _)
    have hgf : g ∘ₗ f = .id := LinearMap.ext fun v ↦ one_tmul_injective (L := L) (k := k) <|
      ((hg (f v)).trans (congrArg (t⁻¹ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) (hf v))).trans
        (t.symm_apply_apply _)
    exact ⟨⟨.ofLinearMap f g hfg hgf, fun v w ↦ (algebraMap k L).injective <| by
      rw [← baseChange_one_tmul_one_tmul C, ← transport_eq_iff.1 htC, ← hf, ← hf,
        baseChange_one_tmul_one_tmul]
      rfl⟩⟩

/-! ### The classification -/

variable (L) in
/-- Isometry over `k`, on the bilinear forms on `V` that are isometric to `B` over `L`. -/
@[instance_reducible]
def galoisFormSetoid (B : BilinForm k V) :
    Setoid {C : BilinForm k V // (B.baseChange L).Equivalent (C.baseChange L)} where
  r C D := C.val.Equivalent D.val
  iseqv := ⟨fun C ↦ .refl C.val, .symm, .trans⟩

variable (B : BilinForm k V)

/-- The forms of `B` are the points of the orbit of `B_L` that the Galois group fixes. -/
private noncomputable def formsEquivFixedOrbit [FiniteDimensional k L] [IsGalois k L] :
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

/-- The local topology on the automorphism group is discrete. -/
private theorem discreteTopology_linearEquiv :
    DiscreteTopology (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) := ⟨rfl⟩

attribute [local instance] discreteTopology_linearEquiv

variable [TopologicalSpace (isometryGroup (B.baseChange L))]
  [DiscreteTopology (isometryGroup (B.baseChange L))]

private def isometryGroupInclusion :
    isometryGroup (B.baseChange L) →ₜ* (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) :=
  ⟨(isometryGroup (B.baseChange L)).subtype, continuous_of_discreteTopology⟩

/-- The inclusion of the discrete isometry group is a topological embedding. -/
private theorem isEmbedding_isometryGroupInclusion :
    Topology.IsEmbedding (isometryGroupInclusion (L := L) B) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    Subtype.val_injective fun _ _ ↦ isOpen_discrete _).isEmbedding

/-- The Galois action on the discrete automorphism group is continuous. -/
private theorem continuousSMul_linearEquiv [FiniteDimensional k L] :
    ContinuousSMul Gal(L/k) (L ⊗[k] V ≃ₗ[L] L ⊗[k] V) := ⟨continuous_of_discreteTopology⟩

attribute [local instance] continuousSMul_linearEquiv

variable [FiniteDimensional k L] [IsGalois k L]

/-- **The classification of the forms of a bilinear form.** For a finite Galois extension `L / k`,
the bilinear forms on `V` that are isometric to `B` over `L`, up to isometry over `k`, are in
bijection with `H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))`. -/
noncomputable def galoisFormsEquiv :
    Quotient (galoisFormSetoid L B) ≃ NonabelianH1 Gal(L/k) (isometryGroup (B.baseChange L)) :=
  (Quotient.congr (formsEquivFixedOrbit B) fun C D ↦
    -- The quotient uses the reverse orientation of isometry, so use symmetry in both directions.
    (show C.val.Equivalent D.val ↔ D.val.Equivalent C.val from ⟨.symm, .symm⟩).trans <|
      equivalent_iff_exists_smul_eq.trans <| exists_congr fun _ ↦
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩).trans <|
  (NonabelianH1.fixedOrbitQuotientEquivKerMap (i := isometryGroupInclusion B)
    (galois_smul_baseChange B) (range_subtype_isometryGroup B) coe_galois_smul
    (isEmbedding_isometryGroupInclusion B)).trans <|
  .subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _

/-- The class of a form `C` is the class of the cocycle `σ ↦ φ⁻¹ * σ • φ`, for any isometry `φ`
from `B_L` to `C_L`. -/
theorem galoisFormsEquiv_mk {C : BilinForm k V}
    (φ : (B.baseChange L).IsometryEquiv (C.baseChange L))
    (c : NonabelianH1.Cocycle Gal(L/k) (isometryGroup (B.baseChange L)))
    (hc : ∀ σ, (c σ : L ⊗[k] V ≃ₗ[L] L ⊗[k] V) = φ.toLinearEquiv⁻¹ * σ • φ.toLinearEquiv) :
    galoisFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨C, ⟨φ⟩⟩) = .mk c := by
  have hi := isEmbedding_isometryGroupInclusion (L := L) B
  have hc' (σ : Gal(L/k)) : isometryGroupInclusion B (c σ) =
      φ.toLinearEquiv⁻¹ * φ.toLinearEquiv.semilinearConj σ :=
    (hc σ).trans (congrArg (_ * ·) (LinearEquiv.conj_smul_def σ _))
  have h := NonabelianH1.orbitInvariant_eq_mk_connecting (i := isometryGroupInclusion B)
    (galois_smul_baseChange B) (range_subtype_isometryGroup B) coe_galois_smul hi
    (x' := formsEquivFixedOrbit B ⟨C, ⟨φ⟩⟩) (b := φ.toLinearEquiv)
    (transport_eq_iff.2 fun x y ↦ φ.map_app y x) fun σ ↦
      ⟨c σ, by rw [hc', LinearEquiv.conj_smul_def]⟩
  refine (NonabelianH1.coe_fixedOrbitQuotientEquivKerMap_mk _ _ _ _ _).trans
    (h.trans (congrArg NonabelianH1.mk ?_))
  exact ((NonabelianH1.Cocycle.eq_connecting_iff coe_galois_smul hi _).2 fun σ ↦ by
    rw [hc', LinearEquiv.conj_smul_def]).symm

/-- The class of `B` is the base point. -/
@[simp]
theorem galoisFormsEquiv_mk_self :
    galoisFormsEquiv B (Quotient.mk (galoisFormSetoid L B) ⟨B, .refl _⟩) = 1 :=
  (galoisFormsEquiv_mk B (.refl _) 1 fun σ ↦
    (congrArg Subtype.val (NonabelianH1.Cocycle.one_apply σ)).trans
      ((congrArg ((1 : L ⊗[k] V ≃ₗ[L] L ⊗[k] V)⁻¹ * ·) (conj_smul_one σ)).trans
        (inv_mul_cancel 1)).symm).trans NonabelianH1.mk_one

end Topology

/-- **The cohomology of a symplectic group is trivial.** If `B` is a nondegenerate alternating form
on a finite-dimensional space `V` and `L / k` is a finite Galois extension, then
`H¹(Gal(L/k), Aut(L ⊗[k] V, B_L))` is trivial. -/
theorem IsAlt.subsingleton_nonabelianH1 [FiniteDimensional k L] [IsGalois k L]
    [FiniteDimensional k V] {B : BilinForm k V}
    [TopologicalSpace (isometryGroup (B.baseChange L))]
    [DiscreteTopology (isometryGroup (B.baseChange L))] (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    Subsingleton (NonabelianH1 Gal(L/k) (isometryGroup (B.baseChange L))) := by
  have h (C : BilinForm k V) (hC : (B.baseChange L).Equivalent (C.baseChange L)) :
      B.Equivalent C := by
    obtain ⟨φ⟩ := hC
    have hφ : congr φ.toLinearEquiv (B.baseChange L) = C.baseChange L :=
      transport_eq_iff.2 fun x y ↦ φ.map_app y x
    have hCalt : C.IsAlt := fun v ↦ (algebraMap k L).injective <| by
      rw [← baseChange_one_tmul_one_tmul, ← hφ, congr_apply, map_zero]
      exact (hB.baseChange (A := L)).self_eq_zero _
    have hndL := ((nondegenerate_baseChange_iff (A := L) B (Module.finBasis k V)).2 hnd).congr
      φ.toLinearEquiv
    rw [hφ] at hndL
    exact hB.equivalent_of_finrank_eq hnd hCalt
      ((nondegenerate_baseChange_iff C (Module.finBasis k V)).1 hndL) rfl
  have : Subsingleton (Quotient (galoisFormSetoid L B)) :=
    ⟨Quotient.ind₂ fun C D ↦ Quotient.sound ((h C.val C.property).symm.trans (h D.val D.property))⟩
  exact (galoisFormsEquiv B).symm.subsingleton

end LinearMap.BilinForm
