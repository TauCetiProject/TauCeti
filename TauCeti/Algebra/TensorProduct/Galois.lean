/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.GroupAction.Equiv
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.IsTensorProduct.Pushout

/-!
# Invariants of a scalar extension under the automorphisms of the extension field

Let `L / k` be a field extension whose automorphism group `Gal(L/k)` has fixed field `k`, that
is, `Algebra.IsInvariant k L Gal(L/k)`. Galois extensions, finite or infinite, satisfy this
(`IsGaloisGroup.of_isGalois`), and so do some transcendental extensions, for instance an
algebraically closed field over a perfect subfield (`TauCeti.IsAlgClosed.isGaloisGroup`). The
extension is not assumed algebraic.

For such an extension, the elements of `L ⊗[k] A` fixed by the scalar-factor action are precisely
the tensors `1 ⊗ a`. This identifies the original vector space inside its scalar extension, in
arbitrary characteristic.

For an extension of commutative semirings and any group acting on the coefficients by algebra
automorphisms, the same fixed-tensor criterion holds for free modules when the invariant
scalars are exactly the image of the base ring. For a single automorphism whose fixed scalars come
from the base ring, it holds for flat modules.

More generally, a subspace of `L ⊗[k] V` stable under the scalar-factor action is the scalar
extension of a unique subspace of `V`, namely of the vectors `v` with `1 ⊗ v` in it. The proof
reduces to the case of a stable subspace meeting the original space trivially, by passing to the
quotient; such a subspace is zero, because a nonzero element with fewest nonzero coordinates can be
normalized to be fixed. No finiteness of `L / k` or of `V` is required. Closed subgroups of an
affine group over `k` are recovered from their scalar extensions in this way.

A linear map between scalar extensions, and likewise an algebra morphism, therefore descends
uniquely if and only if it commutes with the scalar-factor action. For algebra morphisms this is
proved for free algebras along an injective extension of commutative rings.
This supplies the underlying algebra map for descent of coordinate bialgebra morphisms.

For integral extensions, each tensor also has an open stabilizer in the Krull topology.

## Main declarations

* `TauCeti.ScalarAut.stabilizer_isOpen_of_isIntegral`: tensors have open stabilizers.
* `TauCeti.ScalarAut.isLocallyConstant_smul`: the action of a continuous family of automorphisms on
  a locally constant family of tensors is locally constant.
* `TauCeti.GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq`: fixed tensors
  in the scalar extension of a free module come from that module when the fixed scalars come
  from the base ring.
* `TauCeti.GaloisDescent.tensorProduct_smul_eq_self_iff_exists_one_tmul_eq`: the same for the
  tensors fixed by a single automorphism, for a flat module.
* `TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq`: the fixed
  tensors are exactly those coming from the original vector space.
* `Submodule.baseChange_comap_eq_of_forall_smul_mem`: a subspace of a scalar extension that is
  stable under a group with fixed field `k` is the scalar extension of its intersection with the
  original space.
* `Submodule.baseChange_comap_eq_of_forall_map_mem`: the same for the automorphism group.
* `Submodule.baseChange_comap_eq_of_forall_algEquiv_smul_mem`: the same for a single automorphism
  with fixed field `k`, for instance a Frobenius.
* `Submodule.inv_smul_mem_of_forall_algEquiv_smul_mem`: a subspace of a scalar extension which an
  automorphism maps into itself is stable under the inverse automorphism.
* `Ideal.map_comap_includeRight_eq_of_forall_smul_mem`: a left ideal of the scalar extension of
  an algebra that is stable under a group with fixed field `k` is extended from its
  contraction.
* `Ideal.map_comap_includeLeft_eq_of_forall_map_mem`: the same for the tensor product with the
  algebra as the left factor.
* `Algebra.IsPushout.mem_range_algebraMap_iff_forall_apply_eq` and
  `Ideal.map_comap_algebraMap_eq_of_forall_apply_mem`: the descriptions of fixed elements and of
  stable ideals for any pushout `B` of `A` and `L` over `k`, in place of the tensor product.
* `Submodule.existsUnique_baseChange_eq_iff_forall_map_mem`: the subspaces arising by scalar
  extension are exactly the stable ones, and each arises from a unique subspace.
* `LinearMap.existsUnique_baseChange_eq_iff`: a linear map between scalar extensions descends
  uniquely exactly when it is equivariant.
* `AlgHom.exists_forall_one_tmul_eq`: an algebra morphism `A → L ⊗ B` with values in the tensors
  `1 ⊗ b` comes from an algebra morphism `A → B`, for flat `B`.
* `AlgHom.galoisDescend`: descent of an equivariant algebra morphism.
* `AlgHom.existsUnique_map_eq_iff`: equivariance characterizes unique descent.
* `AlgEquiv.galoisDescend`: descent of an equivariant algebra isomorphism.
* `AlgEquiv.congr_galoisDescend`: its scalar extension is the original isomorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14.
-/

public section

open scoped TensorProduct

namespace TauCeti.ScalarAut

/-- For an integral field extension, every tensor has an open stabilizer for the scalar-factor
action of the Galois group. -/
theorem stabilizer_isOpen_of_isIntegral {k K A : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsIntegral k K] [AddCommMonoid A] [Module k A] (x : K ⊗[k] A) :
    IsOpen (MulAction.stabilizer Gal(K/k) x : Set Gal(K/k)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
      refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Gal(K/k) a)
        ?_ (_root_.stabilizer_isOpen_of_isIntegral a)
      intro σ hσ
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hσ
      rw [MulAction.mem_stabilizer_iff, smul_tmul, hσ]
  | add x y hx hy =>
      refine Subgroup.isOpen_mono
        (H₁ := MulAction.stabilizer Gal(K/k) x ⊓ MulAction.stabilizer Gal(K/k) y)
        ?_ (hx.inter hy)
      intro σ hσ
      rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hσ
      rw [MulAction.mem_stabilizer_iff, smul_add_tensor, hσ.1, hσ.2]

/-- For an integral field extension, a continuous family of Galois automorphisms carries a locally
constant family of tensors to a locally constant family, through the scalar-factor action. -/
theorem isLocallyConstant_smul {k K A X : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra.IsIntegral k K] [AddCommMonoid A] [Module k A] [TopologicalSpace X]
    {σ : X → Gal(K/k)} {f : X → K ⊗[k] A} (hσ : Continuous σ) (hf : IsLocallyConstant f) :
    IsLocallyConstant fun t ↦ σ t • f t := by
  let : TopologicalSpace (K ⊗[k] A) := ⊥
  have : DiscreteTopology (K ⊗[k] A) := ⟨rfl⟩
  have : ContinuousSMul Gal(K/k) (K ⊗[k] A) :=
    continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  rw [IsLocallyConstant.iff_continuous] at hf ⊢
  exact hσ.smul hf

end TauCeti.ScalarAut

namespace TauCeti.GaloisDescent

section Invariants

variable {k L A : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [AddCommMonoid A]
  [Module k A] {G : Type*} [Monoid G] [MulSemiringAction G L] [SMulCommClass G k L]

local instance : SMulCommClass k G L := SMulCommClass.symm _ _ _

/-- For a free module, invariant tensors descend when invariant scalars do. -/
theorem tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq (G : Type*) [Group G]
    [MulSemiringAction G L] [SMulCommClass G k L] [Algebra.IsInvariant k L G]
    [Module.Free k A] (x : L ⊗[k] A) :
    (∀ g : G, g • x = x) ↔ ∃ a : A, 1 ⊗ₜ[k] a = x := by
  classical
  let b := Module.Free.chooseBasis k A
  constructor
  · intro hx
    refine b.exists_one_tmul_eq_of_baseChange_repr_mem_range x fun i ↦
      Algebra.IsInvariant.isInvariant (A := k) (G := G) _ fun g ↦ ?_
    rw [← b.baseChange_repr_smul, hx g]
  · rintro ⟨a, rfl⟩ g
    rw [TensorProduct.smul_tmul', smul_one]

end Invariants

/-- **Fixed tensors of one automorphism.** If the scalars fixed by an automorphism `σ` of `L` come
from `k`, then for a flat module the tensors fixed by `σ` are the tensors `1 ⊗ a`. The extension
`L / k` need not be algebraic. -/
theorem tensorProduct_smul_eq_self_iff_exists_one_tmul_eq {k L A : Type*} [CommRing k] [CommRing L]
    [Algebra k L] [AddCommMonoid A] [Module k A] [Module.Flat k A] {σ : L ≃ₐ[k] L}
    (hσ : {x | σ x = x} = Set.range (algebraMap k L)) (x : L ⊗[k] A) :
    σ • x = x ↔ ∃ a : A, 1 ⊗ₜ[k] a = x := by
  let := Module.addCommMonoidToAddCommGroup k (M := A)
  constructor
  · intro hx
    -- By flatness, `x` comes from `A ⊗ L^σ`, and the elements of `L^σ` come from `k`.
    let S := LinearMap.eqLocus σ.toLinearMap (LinearMap.id : L →ₗ[k] L)
    have hcomm (y : L ⊗[k] A) : TensorProduct.comm k L A (σ • y) =
        σ.toLinearMap.lTensor A (TensorProduct.comm k L A y) := by
      induction y using TensorProduct.inductionOn with
      | tmul l a => simp [ScalarAut.smul_tmul]
      | add y z hy hz => rw [ScalarAut.smul_add_tensor, map_add, hy, hz, map_add, map_add]
    have hx' : TensorProduct.comm k L A x ∈ LinearMap.eqLocus
        (TensorProduct.AlgebraTensorModule.lTensor k A σ.toLinearMap)
        (TensorProduct.AlgebraTensorModule.lTensor k A (LinearMap.id : L →ₗ[k] L)) := by
      rw [LinearMap.mem_eqLocus]
      simpa [hx] using (hcomm x).symm
    have h := Module.Flat.eqLocus_lTensor_eq (S := k) (M := A) σ.toLinearMap
      (LinearMap.id : L →ₗ[k] L)
    rw [h] at hx'
    obtain ⟨y, hy⟩ := hx'
    rw [TensorProduct.AlgebraTensorModule.coe_lTensor] at hy
    have key (y : A ⊗[k] S) : ∃ a : A, a ⊗ₜ[k] (1 : L) = S.subtype.lTensor A y := by
      induction y using TensorProduct.inductionOn with
      | tmul a l =>
        obtain ⟨c, hc⟩ := hσ.subset (LinearMap.mem_eqLocus.mp l.property)
        exact ⟨c • a, by
          rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hc, TensorProduct.smul_tmul,
            Algebra.algebraMap_eq_smul_one]⟩
      | add y z hy hz =>
        obtain ⟨a, ha⟩ := hy
        obtain ⟨b, hb⟩ := hz
        exact ⟨a + b, by rw [TensorProduct.add_tmul, ha, hb, map_add]⟩
    obtain ⟨a, ha⟩ := key y
    exact ⟨a, (TensorProduct.comm k L A).injective (by rw [TensorProduct.comm_tmul, ha, hy])⟩
  · rintro ⟨a, rfl⟩
    rw [ScalarAut.smul_tmul, map_one]

variable {k L A : Type*} [CommRing k] [CommRing L] [Algebra k L]
variable [AddCommGroup A] [Module k A] [Module.Free k A] [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- Along an extension `L / k` whose automorphism group has only the scalars from `k` as
invariants, for instance a Galois extension of fields, the fixed elements of the scalar extension
of a free module are exactly the image of the original module. -/
theorem tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq (x : L ⊗[k] A) :
    (∀ σ : L ≃ₐ[k] L, TensorProduct.map σ.toLinearMap LinearMap.id x = x) ↔
      ∃ a : A, 1 ⊗ₜ[k] a = x := by
  simpa only [ScalarAut.tensorProductMap_eq_smul] using
    tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq (L ≃ₐ[k] L) x

end TauCeti.GaloisDescent

namespace Algebra.IsPushout

/-- Let a group `G` act on `L` such that every fixed element comes from `k`, and let `B` be the
pushout over `k` of `L` and a `k`-algebra `A` which is free as a `k`-module. An element of `B` comes
from `A` exactly when it is fixed by the endomorphisms `φ g` of `B` which are the identity on `A`
and the action of `g` on `L`. -/
theorem mem_range_algebraMap_iff_forall_apply_eq (k L : Type*) {A B : Type*} [CommSemiring k]
    [CommSemiring L] [CommSemiring A] [CommSemiring B] [Algebra k L] [Algebra k A] [Algebra k B]
    [Algebra L B] [Algebra A B] [IsScalarTower k L B] [IsScalarTower k A B]
    [Algebra.IsPushout k L A B] {G : Type*} [Group G] [MulSemiringAction G L]
    [Algebra.IsInvariant k L G] [Module.Free k A]
    {φ : G → B →+* B} (hA : ∀ g a, φ g (algebraMap A B a) = algebraMap A B a)
    (hL : ∀ g l, φ g (algebraMap L B l) = algebraMap L B (g • l)) {b : B} :
    b ∈ Set.range (algebraMap A B) ↔ ∀ g, φ g b = b := by
  refine ⟨by rintro ⟨a, rfl⟩ g; exact hA g a, fun h ↦ ?_⟩
  cases subsingleton_or_nontrivial B
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Module.Free L B := .of_equiv (equiv k L A B).toLinearEquiv
  have := TauCeti.MulSemiringAction.smulCommClass_of_forall_apply_eq k L A B hA hL
  have : SMulCommClass k G L := .symm _ _ _
  obtain ⟨x, rfl⟩ := (equiv k L A B).surjective b
  obtain ⟨a, rfl⟩ := (TauCeti.GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq
    G x).mp fun g ↦ (equiv k L A B).injective
      ((equiv_smul k L A B (hA g) (hL g) x).trans (h g))
  exact ⟨a, by simp [equiv_tmul]⟩

end Algebra.IsPushout

namespace Submodule

open TauCeti.GaloisDescent

variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module k V]

section Group

variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G k L]
  [Algebra.IsInvariant k L G]

local instance : SMulCommClass k G L := SMulCommClass.symm _ _ _

/-- A subspace of a scalar extension that is stable under a group acting on the extension field
with fixed field `k` and contains no nonzero tensor `1 ⊗ v` is zero. -/
private theorem eq_bot_of_forall_smul_mem (W : Submodule L (L ⊗[k] V))
    (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (h : ∀ v : V, 1 ⊗ₜ[k] v ∈ W → v = 0) : W = ⊥ := by
  classical
  let c := (Module.Free.chooseBasis k V).baseChange L
  by_contra hne
  have hex : ∃ n, ∃ w ∈ W, w ≠ 0 ∧ (c.repr w).support.card = n := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, w, hw, hw0, rfl⟩
  -- Choose a nonzero element of `W` with the fewest nonzero coordinates.
  obtain ⟨w, hw, hw0, hcard⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ : (c.repr w).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact (map_ne_zero_iff _ c.repr.injective).mpr hw0
  have hwi : c.repr w i ≠ 0 := Finsupp.mem_support_iff.mp hi
  -- Normalize its `i`-th coordinate to `1`.
  set u := (c.repr w i)⁻¹ • w
  have hu : u ∈ W := W.smul_mem _ hw
  have hui : c.repr u i = 1 := by simp [u, inv_mul_cancel₀ hwi]
  have hsupp : (c.repr u).support = (c.repr w).support := by
    simp only [u, map_smul]
    exact Finsupp.support_smul_eq (inv_ne_zero hwi)
  -- A translate of `u` differs from `u` by an element of `W` of smaller support, so it
  -- agrees with `u`.
  have hfix (g : G) : g • u = u := by
    by_contra hne'
    set d := g • u - u
    have hrepr (j) : c.repr d j = g • c.repr u j - c.repr u j := by
      simp only [d, c, map_sub, sub_apply, Module.Basis.baseChange_repr_smul]
    have hsub : (c.repr d).support ⊂ (c.repr u).support := by
      refine (Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr ⟨i, by rwa [hsupp], ?_⟩
      · rw [Finsupp.mem_support_iff] at hj ⊢
        intro hu0
        exact hj (by rw [hrepr, hu0, smul_zero, sub_zero])
      · rw [Finsupp.notMem_support_iff, hrepr, hui, smul_one, sub_self]
    have hmin := Nat.find_min' hex ⟨d, W.sub_mem (hW g u hu) hu, sub_ne_zero.mpr hne', rfl⟩
    have := Finset.card_lt_card hsub
    rw [hsupp] at this
    omega
  -- Hence `u` is a fixed tensor `1 ⊗ v`, which forces `u = 0`.
  obtain ⟨v, hv⟩ := (tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq G u).mp hfix
  rw [h v (hv ▸ hu), TensorProduct.tmul_zero] at hv
  simp [← hv] at hui

/-- Let a group `G` act on the field `L` over `k` with fixed field `k`. A subspace of `L ⊗[k] V`
stable under the action of `G` on the scalar factor is the scalar extension of the subspace of `V`
consisting of the vectors `v` with `1 ⊗ v` in it. -/
theorem baseChange_comap_eq_of_forall_smul_mem (W : Submodule L (L ⊗[k] V))
    (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ((W.restrictScalars k).comap (TensorProduct.mk k L V 1)).baseChange L = W := by
  set p := (W.restrictScalars k).comap (TensorProduct.mk k L V 1)
  have hle : p.baseChange L ≤ W := baseChange_le_iff_le_comap.mpr le_rfl
  refine le_antisymm hle fun x hx ↦ ?_
  -- Pass to `L ⊗[k] (V ⧸ p)`, whose kernel from `L ⊗[k] V` is `p.baseChange L` by right
  -- exactness, and where the image of `W` meets the original space trivially.
  let f : L ⊗[k] V →ₗ[L] L ⊗[k] (V ⧸ p) := TensorProduct.AlgebraTensorModule.lTensor L L p.mkQ
  have hf (y : L ⊗[k] V) : f y = p.mkQ.lTensor L y :=
    congrFun (TensorProduct.AlgebraTensorModule.coe_lTensor (A := L) (M := L) p.mkQ) y
  have hker {y : L ⊗[k] V} (hy : f y = 0) : y ∈ p.baseChange L := by
    rw [hf, ← LinearMap.mem_ker, lTensor_mkQ] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [Submodule.baseChange]
    exact LinearMap.mem_range.2 ⟨z, by rw [LinearMap.baseChange_eq_lTensor]⟩
  have hcomm (g : G) (y : L ⊗[k] V) : g • f y = f (g • y) := by
    rw [← TauCeti.tensorProductMap_toLinearMap_eq_smul,
      ← TauCeti.tensorProductMap_toLinearMap_eq_smul, hf, hf, ← LinearMap.rTensor_def,
      ← LinearMap.rTensor_def]
    exact (LinearMap.lTensor_rTensor_comm (DistribSMul.toLinearMap k L g) p.mkQ y).symm
  have hbot : W.map f = ⊥ := by
    refine eq_bot_of_forall_smul_mem G _ ?_ ?_
    · rintro g _ ⟨y, hy, rfl⟩
      exact ⟨_, hW g y hy, (hcomm g y).symm⟩
    · intro v ⟨y, hy, hyv⟩
      obtain ⟨v, rfl⟩ := p.mkQ_surjective v
      have hdiff : y - 1 ⊗ₜ[k] v ∈ W := hle (hker (by rw [map_sub, hyv]; simp [hf]))
      have hv : 1 ⊗ₜ[k] v ∈ W := by simpa using W.sub_mem hy hdiff
      exact (Submodule.Quotient.mk_eq_zero p).mpr hv
  have hfx : f x ∈ W.map f := ⟨x, hx, rfl⟩
  rw [hbot, Submodule.mem_bot] at hfx
  exact hker hfx

end Group

/-- A subspace of `L ⊗[k] V` which an automorphism `σ` of `L` over `k` maps into itself is also
stable under `σ⁻¹`. -/
theorem inv_smul_mem_of_forall_algEquiv_smul_mem {σ : L ≃ₐ[k] L} {W : Submodule L (L ⊗[k] V)}
    (hW : ∀ x ∈ W, σ • x ∈ W) {x : L ⊗[k] V} (hx : x ∈ W) : σ⁻¹ • x ∈ W := by
  -- `x` comes from `L ⊗[k] V'` for a finite-dimensional `V'`, where the preimage `W'` of `W` is
  -- finite-dimensional, so that it contains `y` as soon as it contains `σ • y`
  obtain ⟨V', _, hV'⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {x}
    (Set.finite_singleton x)
  obtain ⟨x, rfl⟩ := hV' rfl
  have hcomm (τ : L ≃ₐ[k] L) (y : L ⊗[k] V') :
      τ • V'.subtype.lTensor L y = V'.subtype.lTensor L (τ • y) := by
    rw [← TauCeti.ScalarAut.rTensor_toLinearMap_eq_smul,
      ← TauCeti.ScalarAut.rTensor_toLinearMap_eq_smul]
    exact (LinearMap.lTensor_rTensor_comm τ.toLinearMap V'.subtype y).symm
  let W' : Submodule L (L ⊗[k] V') := W.comap (V'.subtype.baseChange L)
  have hmem {y : L ⊗[k] V'} : y ∈ W' ↔ V'.subtype.lTensor L y ∈ W := by
    rw [Submodule.mem_comap, LinearMap.baseChange_eq_lTensor]
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  let f : L ⊗[k] V' →ₛₗ[σ.toRingHom] L ⊗[k] V' := TauCeti.ScalarAut.semilinearMap σ
  have hf (y) : f y = σ • y := TauCeti.ScalarAut.semilinearMap_apply σ y
  have hinj : Function.Injective f := fun y z h ↦ smul_left_cancel σ <| by rw [← hf, ← hf, h]
  have hstable : W' ≤ W'.comap f := fun y hy ↦ by
    rw [Submodule.mem_comap, hf, hmem, ← hcomm]
    exact hW _ (hmem.1 hy)
  have hle : W'.comap f ≤ W' :=
    (W'.mapQ_injective_iff W' f hstable).1 (W'.injective_mapQ_of_injectiveₛₗ hstable hinj)
  rw [hcomm, ← hmem]
  exact hle (by rwa [Submodule.mem_comap, hf, TauCeti.ScalarAut.smul_inv_smul_tensor, hmem])

/-- Let `σ` be an automorphism of `L` over `k` with fixed field `k`. A subspace of `L ⊗[k] V` which
`σ` maps into itself is the scalar extension of the subspace of `V` consisting of the vectors `v`
with `1 ⊗ v` in it. -/
theorem baseChange_comap_eq_of_forall_algEquiv_smul_mem {σ : L ≃ₐ[k] L}
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap k L)) (W : Submodule L (L ⊗[k] V))
    (hW : ∀ x ∈ W, σ • x ∈ W) :
    ((W.restrictScalars k).comap (TensorProduct.mk k L V 1)).baseChange L = W := by
  have : Algebra.IsInvariant k L (Subgroup.zpowers σ) :=
    ⟨fun x hx ↦ hσ x (hx ⟨σ, Subgroup.mem_zpowers σ⟩)⟩
  refine W.baseChange_comap_eq_of_forall_smul_mem (Subgroup.zpowers σ) ?_
  rintro ⟨_, n, rfl⟩
  refine zpow_induction_left (g := σ) (P := fun τ ↦ ∀ x ∈ W, τ • x ∈ W)
    (fun x hx ↦ (one_smul (L ≃ₐ[k] L) x).symm ▸ hx) (fun τ hτ x hx ↦ ?_) (fun τ hτ x hx ↦ ?_) n
  · rw [TauCeti.ScalarAut.mul_smul_tensor]
    exact hW _ (hτ x hx)
  · rw [TauCeti.ScalarAut.mul_smul_tensor]
    exact inv_smul_mem_of_forall_algEquiv_smul_mem hW (hτ x hx)

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- **Descent of subspaces.** Along a field extension `L / k` whose automorphism group has fixed
field `k`, for instance a Galois extension, a subspace of `L ⊗[k] V` stable under the scalar-factor
action of the automorphisms is the scalar extension of the subspace of `V` consisting of the
vectors `v` with `1 ⊗ v` in it. -/
theorem baseChange_comap_eq_of_forall_map_mem (W : Submodule L (L ⊗[k] V))
    (hW : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) :
    ((W.restrictScalars k).comap (TensorProduct.mk k L V 1)).baseChange L = W :=
  W.baseChange_comap_eq_of_forall_smul_mem (L ≃ₐ[k] L) fun σ x hx ↦ by
    simpa only [TauCeti.ScalarAut.tensorProductMap_eq_smul] using hW σ x hx

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, a subspace of
`L ⊗[k] V` is the scalar extension of a subspace of `V` exactly when it is stable under the
scalar-factor action of the automorphisms, and that subspace of `V` is then unique. -/
theorem existsUnique_baseChange_eq_iff_forall_map_mem (W : Submodule L (L ⊗[k] V)) :
    (∃! p : Submodule k V, p.baseChange L = W) ↔
      ∀ σ : L ≃ₐ[k] L, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W := by
  constructor
  · rintro ⟨p, rfl, -⟩ σ x hx
    simpa only [Submodule.map_id] using p.map_mem_baseChange σ.toLinearMap LinearMap.id hx
  · intro hW
    exact ⟨_, W.baseChange_comap_eq_of_forall_map_mem hW, fun p hp ↦
      baseChange_injective (hp.trans (W.baseChange_comap_eq_of_forall_map_mem hW).symm)⟩

end Submodule

namespace Ideal

open TauCeti.GaloisDescent

variable {k L A : Type*} [Field k] [Field L] [Algebra k L]
variable [Ring A] [Algebra k A]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G k L]
  [Algebra.IsInvariant k L G]

local instance : SMulCommClass k G L := SMulCommClass.symm _ _ _

/-- Let a group `G` act on the field `L` over `k` with fixed field `k`. An ideal of the scalar
extension `L ⊗[k] A` of an algebra that is stable under the action of `G` on the scalar factor is
extended from its contraction to `A`. -/
theorem map_comap_includeRight_eq_of_forall_smul_mem (I : Ideal (L ⊗[k] A))
    (hI : ∀ g : G, ∀ x ∈ I, g • x ∈ I) :
    (I.comap (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom).map
      (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom = I := by
  -- As subspaces of `A`, the contraction of `I` and the vectors `a` with `1 ⊗ a` in `I` agree.
  have hcomap : (I.comap (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom
      ).restrictScalars k =
        ((I.restrictScalars L).restrictScalars k).comap (TensorProduct.mk k L A 1) := by
    ext a
    simp
  apply Submodule.restrictScalars_injective k
  rw [← Ideal.rightTensorIdeal_def, Ideal.restrictScalars_rightTensorIdeal_eq_baseChange, hcomap,
    Submodule.baseChange_comap_eq_of_forall_smul_mem G _ hI,
    Submodule.restrictScalars_restrictScalars]

/-- Let a group `G` act on the field `L` over `k` with fixed field `k`. An ideal of the scalar
extension `A ⊗[k] L` of an algebra that is stable under the action of `G` on the scalar factor is
extended from its contraction to `A`. -/
theorem map_comap_includeLeft_eq_of_forall_map_mem (I : Ideal (A ⊗[k] L))
    (hI : ∀ g : G, ∀ x ∈ I,
      TensorProduct.map LinearMap.id (DistribSMul.toLinearMap k L g) x ∈ I) :
    (I.comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] L)).map
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] L) = I := by
  -- Exchange the two factors and apply the statement for the right factor.
  let e := Algebra.TensorProduct.comm k L A
  let f : L ⊗[k] A →+* A ⊗[k] L := e.toAlgHom.toRingHom
  have hf : f.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom =
      Algebra.TensorProduct.includeLeftRingHom :=
    RingHom.ext fun a ↦ by simp [f, e]
  have hfe (y : L ⊗[k] A) : f y = e y := by simp [f]
  have hsurj : Function.Surjective f := fun z ↦ by
    obtain ⟨y, hy⟩ := e.surjective z
    exact ⟨y, (hfe y).trans hy⟩
  have hstable (g : G) (y : L ⊗[k] A) (hy : y ∈ I.comap f) : g • y ∈ I.comap f := by
    rw [Ideal.mem_comap, hfe] at hy ⊢
    rw [Algebra.TensorProduct.comm_smul_eq_map]
    exact hI g _ hy
  have h := map_comap_includeRight_eq_of_forall_smul_mem G (I.comap f) hstable
  replace h := congrArg (Ideal.map f) h
  rwa [Ideal.map_map, Ideal.comap_comap, hf, Ideal.map_comap_of_surjective f hsurj] at h

/-- Let a group `G` act on the field `L` with fixed field `k`, and let `B` be the pushout
of `L` and a `k`-algebra `A` over `k`. An ideal of `B` stable under the endomorphisms `φ g` of `B`
which are the identity on `A` and the action of `g` on `L` is extended from its contraction to
`A`. -/
theorem map_comap_algebraMap_eq_of_forall_apply_mem (k L : Type*) {A B : Type*} [Field k] [Field L]
    [CommRing A] [CommRing B] [Algebra k L] [Algebra k A] [Algebra k B] [Algebra L B] [Algebra A B]
    [IsScalarTower k L B] [IsScalarTower k A B] [Algebra.IsPushout k L A B]
    {G : Type*} [Group G] [MulSemiringAction G L] [Algebra.IsInvariant k L G]
    {φ : G → B →+* B} (hA : ∀ g a, φ g (algebraMap A B a) = algebraMap A B a)
    (hL : ∀ g l, φ g (algebraMap L B l) = algebraMap L B (g • l)) (I : Ideal B)
    (hI : ∀ g, ∀ b ∈ I, φ g b ∈ I) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  have := TauCeti.MulSemiringAction.smulCommClass_of_forall_apply_eq k L A B hA hL
  have : SMulCommClass k G L := .symm _ _ _
  let e : L ⊗[k] A →+* B := (Algebra.IsPushout.equiv k L A B : L ⊗[k] A →+* B)
  have he (x) : e x = Algebra.IsPushout.equiv k L A B x := rfl
  have hsurj : Function.Surjective e := (Algebra.IsPushout.equiv k L A B).surjective
  have hinc : e.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom =
      algebraMap A B := RingHom.ext fun a ↦ by simp [he, Algebra.IsPushout.equiv_tmul]
  have h := congrArg (Ideal.map e) (map_comap_includeRight_eq_of_forall_smul_mem G (I.comap e)
    fun g x hx ↦ by
      rw [mem_comap, he, Algebra.IsPushout.equiv_smul k L A B (hA g) (hL g)]
      exact hI g _ hx)
  rwa [map_map, comap_comap, hinc, map_comap_of_surjective e hsurj] at h

end Ideal

namespace LinearMap

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, an `L`-linear map
between scalar extensions descends uniquely exactly when it commutes with the scalar-factor action
of the automorphisms. No finiteness of `L / k`, `V` or `W` is required. -/
theorem existsUnique_baseChange_eq_iff {k L V W : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsInvariant k L (L ≃ₐ[k] L)] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (F : L ⊗[k] V →ₗ[L] L ⊗[k] W) :
    (∃! f : V →ₗ[k] W, f.baseChange L = F) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
        F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
          TensorProduct.map σ.toLinearMap LinearMap.id (F x) := by
  constructor
  · rintro ⟨f, rfl, -⟩ σ x
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro hF
    let c := Module.Free.chooseBasis k V
    choose w hw using fun i ↦
      (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
        (F (1 ⊗ₜ[k] c i))).1 fun σ ↦ by rw [← hF σ]; simp
    have h : (c.constr k w).baseChange L = F := (c.baseChange L).ext fun i ↦ by
      rw [Module.Basis.baseChange_apply, baseChange_tmul, Module.Basis.constr_basis, hw]
    exact ⟨_, h, fun f hf ↦ (LinearMap.baseChange_inj k V L).1 (hf.trans h.symm)⟩

end LinearMap

namespace AlgHom

/-- Along an injective extension `L / k`, an algebra morphism `A → L ⊗ B` whose values are of the
form `1 ⊗ b` comes from an algebra morphism `A → B`, for flat `B`. -/
theorem exists_forall_one_tmul_eq {k L A B : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [FaithfulSMul k L] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B] [Module.Flat k B]
    (φ : A →ₐ[k] L ⊗[k] B) (hφ : ∀ a, ∃ b : B, 1 ⊗ₜ[k] b = φ a) :
    ∃ f : A →ₐ[k] B, ∀ a, 1 ⊗ₜ[k] f a = φ a := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  let e := AlgEquiv.ofInjective (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B)
    (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective k L))
  let g := φ.codRestrict (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B).range hφ
  exact ⟨e.symm.toAlgHom.comp g, fun a ↦ congrArg Subtype.val (e.apply_symm_apply (g a))⟩

variable {k L A B : Type*} [CommRing k] [CommRing L] [Algebra k L] [FaithfulSMul k L]
variable [Semiring A] [Semiring B] [Algebra k A] [Algebra k B] [Module.Free k B]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

variable (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
variable (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
  F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
    TensorProduct.map σ.toLinearMap LinearMap.id (F x))

include hF in
private theorem exists_galoisDescend : ∃ f : A →ₐ[k] B, ∀ a, 1 ⊗ₜ[k] f a = F (1 ⊗ₜ[k] a) := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  refine exists_forall_one_tmul_eq
    ((F.restrictScalars k).comp Algebra.TensorProduct.includeRight) fun a ↦ ?_
  apply (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
    (F (1 ⊗ₜ[k] a))).mp
  intro σ
  simpa using (hF σ (1 ⊗ₜ[k] a)).symm

/-- Descent of an algebra morphism into a free algebra commuting with the scalar-factor action of
the automorphisms of `L`, along an injective extension `L / k` whose automorphism group has only the
scalars from `k` as invariants, for instance a Galois extension of fields.
Its scalar extension is the original morphism. -/
noncomputable def galoisDescend : A →ₐ[k] B :=
  (exists_galoisDescend F hF).choose

/-- The descended morphism is characterized on the original algebra inside its scalar extension. -/
@[simp]
theorem one_tmul_galoisDescend (a : A) :
    1 ⊗ₜ[k] F.galoisDescend hF a = F (1 ⊗ₜ[k] a) :=
  (exists_galoisDescend F hF).choose_spec a

/-- Extending a descended algebra morphism recovers the given equivariant morphism. -/
@[simp]
theorem map_galoisDescend :
    Algebra.TensorProduct.map (AlgHom.id L L) (F.galoisDescend hF) = F := by
  apply Algebra.TensorProduct.ext'
  intro l a
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.tmul_eq_smul_one_tmul l a, map_smul,
    ← one_tmul_galoisDescend F hF, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Along an injective extension `L / k` whose automorphism group has only the scalars from `k` as
invariants, an algebra morphism between scalar extensions, with free target, descends uniquely
exactly when it commutes with the scalar-factor action of the automorphisms. -/
theorem existsUnique_map_eq_iff :
    (∃! f : A →ₐ[k] B, Algebra.TensorProduct.map (AlgHom.id L L) f = F) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
        F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
          TensorProduct.map σ.toLinearMap LinearMap.id (F x) := by
  constructor
  · rintro ⟨f, rfl, _⟩ σ x
    exact TauCeti.ScalarAut.baseChangeMap_smul f σ x
  · intro hF
    let := Module.addCommMonoidToAddCommGroup k (M := B)
    refine ⟨F.galoisDescend hF, F.map_galoisDescend hF, fun f hf ↦ ?_⟩
    ext a
    apply Algebra.TensorProduct.includeRight_injective (A := L)
      (FaithfulSMul.algebraMap_injective k L)
    have h := DFunLike.congr_fun hf (1 ⊗ₜ[k] a)
    simpa using h.trans (F.one_tmul_galoisDescend hF a).symm

end AlgHom

namespace AlgEquiv

variable {k L A B : Type*} [CommRing k] [CommRing L] [Algebra k L] [FaithfulSMul k L]
variable [Semiring A] [Semiring B] [Algebra k A] [Algebra k B] [Module.Free k A] [Module.Free k B]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- Descent of an algebra isomorphism commuting with the scalar-factor action of the automorphisms
of `L`, for free algebras along an injective extension `L / k` whose automorphism group has only the
scalars from `k` as invariants. -/
noncomputable def galoisDescend (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A), e (σ • x) = σ • e x) : A ≃ₐ[k] B := by
  letI := Module.addCommMonoidToAddCommGroup k (M := A)
  letI := Module.addCommMonoidToAddCommGroup k (M := B)
  refine .ofAlgHom ((e : L ⊗[k] A →ₐ[L] L ⊗[k] B).galoisDescend fun σ x ↦ ?_)
    ((e.symm : L ⊗[k] B →ₐ[L] L ⊗[k] A).galoisDescend fun σ x ↦ ?_)
    (AlgHom.ext fun b ↦ Algebra.TensorProduct.includeRight_injective (A := L)
      (FaithfulSMul.algebraMap_injective k L) ?_)
    (AlgHom.ext fun a ↦ Algebra.TensorProduct.includeRight_injective (A := L)
      (FaithfulSMul.algebraMap_injective k L) ?_)
  · rw [TauCeti.ScalarAut.tensorProductMap_eq_smul, TauCeti.ScalarAut.tensorProductMap_eq_smul]
    exact he σ x
  · rw [TauCeti.ScalarAut.tensorProductMap_eq_smul, TauCeti.ScalarAut.tensorProductMap_eq_smul]
    exact e.toAddEquiv.symm_map_smul_of_map_smul he σ x
  · simp
  · simp

/-- The descended isomorphism is characterized on the original algebra inside its scalar
extension. -/
@[simp]
theorem one_tmul_galoisDescend (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A), e (σ • x) = σ • e x) (a : A) :
    1 ⊗ₜ[k] e.galoisDescend he a = e (1 ⊗ₜ[k] a) := by
  simp [galoisDescend]

/-- Extending a descended algebra isomorphism recovers the given equivariant isomorphism. -/
@[simp]
theorem congr_galoisDescend (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A), e (σ • x) = σ • e x) :
    Algebra.TensorProduct.congr .refl (e.galoisDescend he) = e :=
  coe_toAlgHom_injective <| by ext a; simp

/-- The inverse of a descended algebra isomorphism is the descent of the inverse. -/
@[simp]
theorem symm_galoisDescend (e : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A), e (σ • x) = σ • e x) :
    (e.galoisDescend he).symm =
      e.symm.galoisDescend (e.toAddEquiv.symm_map_smul_of_map_smul he) :=
  (rfl)

end AlgEquiv
