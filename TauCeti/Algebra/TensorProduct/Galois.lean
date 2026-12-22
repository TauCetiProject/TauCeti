/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule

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

For an extension of commutative rings and any group acting on the coefficient ring by algebra
automorphisms, the same fixed-tensor criterion holds for free modules when the invariant
scalars are exactly the image of the base ring.

More generally, a subspace of `L ⊗[k] V` stable under the scalar-factor action is the scalar
extension of a unique subspace of `V`, namely of the vectors `v` with `1 ⊗ v` in it. The proof
reduces to the case of a stable subspace meeting the original space trivially, by passing to the
quotient; such a subspace is zero, because a nonzero element with fewest nonzero coordinates can be
normalized to be fixed. No finiteness of `L / k` or of `V` is required. Closed subgroups of an
affine group over `k` are recovered from their scalar extensions in this way.

A linear map between scalar extensions, and likewise an algebra morphism, therefore descends
uniquely if and only if it commutes with the scalar-factor action.
This supplies the underlying algebra map for descent of coordinate bialgebra morphisms.

For integral extensions, each tensor also has an open stabilizer in the Krull topology.

## Main declarations

* `TauCeti.ScalarAut.stabilizer_isOpen_of_isIntegral`: tensors have open stabilizers.
* `TauCeti.GaloisDescent.tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq`: fixed tensors
  in the scalar extension of a free module come from that module when the fixed scalars come
  from the base ring.
* `TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq`: the fixed
  tensors are exactly those coming from the original vector space.
* `Submodule.baseChange_comap_eq_of_forall_smul_mem`: the same for the action of any group with
  fixed field `k`.
* `Submodule.baseChange_comap_eq_of_forall_map_mem`: a stable subspace of a scalar
  extension is the scalar extension of its intersection with the original space.
* `Ideal.map_comap_includeRight_eq_of_forall_smul_mem`: a left ideal of the scalar extension of
  an algebra that is stable under a group with fixed field `k` is extended from its
  contraction.
* `Ideal.map_comap_includeLeft_eq_of_forall_map_mem`: the same for the tensor product with the
  algebra as the left factor.
* `Submodule.existsUnique_baseChange_eq_iff_forall_map_mem`: the subspaces arising by scalar
  extension are exactly the stable ones, and each arises from a unique subspace.
* `LinearMap.existsUnique_baseChange_eq_iff`: a linear map between scalar extensions descends
  uniquely exactly when it is equivariant.
* `AlgHom.galoisDescend`: descent of an equivariant algebra morphism.
* `AlgHom.existsUnique_map_eq_iff`: equivariance characterizes unique descent.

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

end TauCeti.ScalarAut

namespace TauCeti.GaloisDescent

section Invariants

variable {k L A : Type*} [CommRing k] [CommRing L] [Algebra k L] [AddCommGroup A] [Module k A]
  {G : Type*} [Monoid G] [MulSemiringAction G L] [SMulCommClass G k L]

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

variable {k L A : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup A] [Module k A] [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, the fixed
elements of a scalar extension are exactly the image of the original vector space. -/
theorem tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq (x : L ⊗[k] A) :
    (∀ σ : L ≃ₐ[k] L, TensorProduct.map σ.toLinearMap LinearMap.id x = x) ↔
      ∃ a : A, 1 ⊗ₜ[k] a = x := by
  simpa only [ScalarAut.tensorProductMap_eq_smul] using
    tensorProduct_forall_smul_eq_self_iff_exists_one_tmul_eq (L ≃ₐ[k] L) x

end TauCeti.GaloisDescent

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
    have hmap (y : L ⊗[k] V) : g • y =
        TensorProduct.map (DistribSMul.toLinearMap k L g) LinearMap.id y := by
      induction y using TensorProduct.inductionOn with
      | tmul a v => simp [TensorProduct.smul_tmul']
      | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    have hrepr (j) : c.repr d j = g • c.repr u j - c.repr u j := by
      simp only [d, hmap, map_sub, sub_apply, c,
        ← (Module.Free.chooseBasis k V).map_baseChange_repr (DistribSMul.toLinearMap k L g),
        DistribSMul.toLinearMap_apply]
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
    exact ⟨z, rfl⟩
  have hcomm (g : G) (y : L ⊗[k] V) : g • f y = f (g • y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a v => simp [hf, TensorProduct.smul_tmul']
    | add y z hy hz => simp only [smul_add, map_add, hy, hz]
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
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  have hx' : x ∈ I.restrictScalars L := (I.restrictScalars_mem L x).2 hx
  rw [← (I.restrictScalars L).baseChange_comap_eq_of_forall_smul_mem G hI,
    Submodule.baseChange_eq_span] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Ideal.mem_map_of_mem _ ha
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul l y _ hy =>
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hy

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
      Algebra.TensorProduct.includeLeftRingHom := by
    ext a
    simp [f, e]
  have h := map_comap_includeRight_eq_of_forall_smul_mem G (I.comap f) fun g y hy ↦ by
    have hmap (z : L ⊗[k] A) : g • z =
        TensorProduct.map (DistribSMul.toLinearMap k L g) LinearMap.id z := by
      induction z using TensorProduct.inductionOn with
      | tmul a x => simp [TensorProduct.smul_tmul']
      | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    rw [hmap]
    -- `f` is `TensorProduct.comm` as a map, so it exchanges the two factors of `map`.
    exact Ideal.mem_comap.2 ((congrArg (· ∈ I)
      (TensorProduct.map_comm LinearMap.id (DistribSMul.toLinearMap k L g) y)).mp
        (hI g (f y) hy))
  replace h := congrArg (Ideal.map f) h
  rwa [Ideal.map_map, Ideal.comap_comap, hf, Ideal.map_comap_of_surjective f e.surjective] at h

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

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
variable [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

variable (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
variable (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
  F (TensorProduct.map σ.toLinearMap LinearMap.id x) =
    TensorProduct.map σ.toLinearMap LinearMap.id (F x))

include hF in
private theorem galoisDescend_mem_range (a : A) :
    ((F.restrictScalars k).comp Algebra.TensorProduct.includeRight) a ∈
      (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B).range := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  apply (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
    (F (1 ⊗ₜ[k] a))).mp
  intro σ
  simpa using (hF σ (1 ⊗ₜ[k] a)).symm

/-- Descent of an algebra morphism commuting with the scalar-factor action of the automorphisms
of `L`, along a field extension `L / k` whose automorphism group has fixed field `k`.
Its scalar extension is the original morphism. -/
noncomputable def galoisDescend : A →ₐ[k] B := by
  letI := Module.addCommMonoidToAddCommGroup k (M := B)
  exact (AlgEquiv.ofInjective Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)).symm.toAlgHom.comp
      (((F.restrictScalars k).comp Algebra.TensorProduct.includeRight).codRestrict _
        (galoisDescend_mem_range F hF))

/-- The descended morphism is characterized on the original algebra inside its scalar extension. -/
@[simp]
theorem one_tmul_galoisDescend (a : A) :
    1 ⊗ₜ[k] F.galoisDescend hF a = F (1 ⊗ₜ[k] a) := by
  let := Module.addCommMonoidToAddCommGroup k (M := B)
  let e := AlgEquiv.ofInjective (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B)
    (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  let g := ((F.restrictScalars k).comp Algebra.TensorProduct.includeRight).codRestrict _
    (galoisDescend_mem_range F hF)
  have h := congrArg Subtype.val (e.apply_symm_apply (g a))
  simpa only [e, AlgEquiv.ofInjective_apply, Algebra.TensorProduct.includeRight_apply,
    g, AlgHom.coe_codRestrict, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    galoisDescend, AlgEquiv.coe_toAlgHom] using h

/-- Extending a descended algebra morphism recovers the given equivariant morphism. -/
@[simp]
theorem map_galoisDescend :
    Algebra.TensorProduct.map (AlgHom.id L L) (F.galoisDescend hF) = F := by
  apply Algebra.TensorProduct.ext'
  intro l a
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.tmul_eq_smul_one_tmul l a, map_smul,
    ← one_tmul_galoisDescend F hF, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Along a field extension `L / k` whose automorphism group has fixed field `k`, an algebra
morphism between scalar extensions descends uniquely exactly when it commutes with the
scalar-factor action of the automorphisms. -/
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
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    have h := DFunLike.congr_fun hf (1 ⊗ₜ[k] a)
    simpa using h.trans (F.one_tmul_galoisDescend hF a).symm

end AlgHom
