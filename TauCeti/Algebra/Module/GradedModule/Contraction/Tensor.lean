/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Contraction.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import TauCeti.Algebra.DirectSum.Supported

/-!
# The contraction of a tensor product

Let `M` and `N` be graded by an additive monoid `ι`, and let `f : κ →+ ι` be a homomorphism from an
additive group. If the degrees of `N` lie in the range of `f`, the contraction of `M ⊗ N` along `f`
is the tensor product of the contraction of `M` with `N`. If `ι` is commutative, the same holds for
`N ⊗ M`. For injective `f` both isomorphisms preserve degrees. Without the hypothesis on the degrees
of `N` they fail: the sum of two degrees outside the range of `f` can lie in it.

## Main definitions

* `TauCeti.InternalGrading.contractProj`: the projection of `M` onto its contraction.
* `TauCeti.InternalGrading.contractMapEquiv`: the isomorphism of contractions induced by a linear
  equivalence, for the transported grading.
* `TauCeti.InternalGrading.contractTensorEquiv`, `TauCeti.InternalGrading.tensorContractEquiv`: the
  contraction of `M ⊗ N` and of `N ⊗ M`.

## Main results

* `TauCeti.InternalGrading.range_rTensor_subtype_contractSubmodule`: the contraction of `M ⊗ N` as a
  submodule.
* `TauCeti.InternalGrading.contractTensorEquiv_tmul_mem_piece`,
  `TauCeti.InternalGrading.tensorContractEquiv_tmul_mem_piece`: the effect on degrees.
-/

public section

open TensorProduct

namespace TauCeti.InternalGrading

variable {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι]

/-- The projection of `M` onto its contraction along `f`. It kills the pieces `M_i` with `i` outside
the range of `f`. -/
noncomputable def contractProj (G : InternalGrading R M ι) (f : κ → ι) :
    M →ₗ[R] G.contractSubmodule f :=
  (DirectSum.supportedProj G.piece (Set.range f)).codRestrict _ fun x => by
    rw [contractSubmodule_eq_iSup, ← iSup_range' (fun i => G.piece i) f]
    exact DirectSum.supportedProj_mem_iSup _ _ _

/-- The projection fixes the contraction. -/
@[simp]
theorem contractProj_coe (G : InternalGrading R M ι) (f : κ → ι) (x : G.contractSubmodule f) :
    G.contractProj f x = x := by
  refine Subtype.ext (DirectSum.supportedProj_eq_self ?_)
  rw [iSup_range' (fun i => G.piece i) f, ← contractSubmodule_eq_iSup]
  exact x.property

/-- The projection kills the pieces in the degrees outside the range of `f`. -/
theorem contractProj_of_notMem_range (G : InternalGrading R M ι) {f : κ → ι} {i : ι}
    (hi : i ∉ Set.range f) {x : M} (hx : x ∈ G.piece i) : G.contractProj f x = 0 :=
  Subtype.ext (DirectSum.supportedProj_of_notMem hx hi)

/-- A graded module whose degrees lie in the range of `f` is equal to its contraction along `f`. -/
theorem contractSubmodule_eq_top (G : InternalGrading R M ι) {f : κ → ι}
    (hG : ∀ i, i ∉ Set.range f → G.piece i = ⊥) : G.contractSubmodule f = ⊤ :=
  eq_top_iff.2 fun x _ => (G.mem_contractSubmodule_iff f).2 fun i hi => by
    exact (Submodule.mem_bot R).1 ((hG i hi).le (DirectSum.decompose G.piece x i).property)

/-- Contraction commutes with the transport of a grading along a linear equivalence. -/
theorem contractSubmodule_map (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : κ → ι) :
    (G.map e).contractSubmodule f = (G.contractSubmodule f).map e.toLinearMap := by
  simp only [contractSubmodule_eq_iSup, Submodule.map_iSup, map_piece]

/-- A linear equivalence `M ≃ N` restricts to the contractions, for the grading of `N` transported
from `M`. -/
noncomputable def contractMapEquiv (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : κ → ι) :
    G.contractSubmodule f ≃ₗ[R] (G.map e).contractSubmodule f :=
  (e.submoduleMap _).trans (LinearEquiv.ofEq _ _ (G.contractSubmodule_map e f).symm)

@[simp]
theorem coe_contractMapEquiv (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : κ → ι)
    (x : G.contractSubmodule f) : (G.contractMapEquiv e f x : N) = e x :=
  (rfl)

@[simp]
theorem coe_contractMapEquiv_symm (G : InternalGrading R M ι) (e : M ≃ₗ[R] N) (f : κ → ι)
    (x : (G.map e).contractSubmodule f) : ((G.contractMapEquiv e f).symm x : M) = e.symm x := by
  obtain ⟨y, rfl⟩ := (G.contractMapEquiv e f).surjective x
  simp

section AddMonoid

variable [AddMonoid ι] [AddGroup κ] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
  (f : κ →+ ι)

/-- If the degrees of `N` lie in the range of `f`, the contraction of `M ⊗ N` along `f` is the image
of the tensor product of the contraction of `M` with `N`. -/
theorem range_rTensor_subtype_contractSubmodule (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    LinearMap.range ((G.contractSubmodule f).subtype.rTensor N) =
      (G.tensorProduct H).contractSubmodule f := by
  refine le_antisymm ?_ ((contractSubmodule_eq_iSup _ _).trans_le
    (iSup_le fun j => G.tensorProduct_piece_le_of_add_eq H ?_))
  · rintro _ ⟨z, rfl⟩
    induction z with
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
    | tmul x y =>
      have hx : (x : M) ∈ ⨆ j, G.piece (f j) := contractSubmodule_eq_iSup G f ▸ x.property
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      generalize (x : M) = x at hx ⊢
      induction y using DirectSum.Decomposition.inductionOn H.piece with
      | zero => rw [tmul_zero]; exact zero_mem _
      | add y z hy hz => rw [tmul_add]; exact add_mem hy hz
      | @homogeneous q y =>
        by_cases hq : q ∈ Set.range f
        · obtain ⟨q, rfl⟩ := hq
          induction hx using Submodule.iSup_induction' with
          | mem p x hx =>
            refine (G.tensorProduct H).piece_le_contractSubmodule f (p + q) ?_
            rw [map_add]
            exact tmul_mem_tensorProduct G H hx y.property
          | zero => rw [zero_tmul]; exact zero_mem _
          | add x x' _ _ hx hx' => rw [add_tmul]; exact add_mem hx hx'
        · have hy : (y : N) = 0 := by simpa [hH q hq] using y.property
          rw [hy, tmul_zero]
          exact zero_mem _
  · intro p q hpq x hx y hy
    by_cases hq : q ∈ Set.range f
    · obtain ⟨q, rfl⟩ := hq
      have hp : p = f (j + -q) := by
        rw [map_add, ← hpq, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      exact ⟨⟨x, G.piece_le_contractSubmodule f (j + -q) (hp ▸ hx)⟩ ⊗ₜ y, by simp⟩
    · rw [hH q hq, Submodule.mem_bot] at hy
      rw [hy, tmul_zero]
      exact zero_mem _

/-- **The contraction of a tensor product**: if the degrees of `N` lie in the range of `f`, the
contraction of `M ⊗ N` along `f` is the tensor product of the contraction of `M` with `N`. -/
noncomputable def contractTensorEquiv (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    G.contractSubmodule f ⊗[R] N ≃ₗ[R] (G.tensorProduct H).contractSubmodule f :=
  LinearEquiv.ofBijective
    (((G.contractSubmodule f).subtype.rTensor N).codRestrict _ fun z =>
      range_rTensor_subtype_contractSubmodule G H f hH ▸ LinearMap.mem_range_self _ z) (by
    refine ⟨fun z w hzw => ?_, fun ⟨z, hz⟩ => ?_⟩
    · have hp : G.contractProj f ∘ₗ (G.contractSubmodule f).subtype = LinearMap.id :=
        LinearMap.ext (G.contractProj_coe f)
      have h1 := congrArg ((G.contractProj f).rTensor N) (congrArg Subtype.val hzw)
      simpa only [LinearMap.codRestrict_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        hp, LinearMap.rTensor_id, LinearMap.id_apply] using h1
    · rw [← range_rTensor_subtype_contractSubmodule G H f hH] at hz
      obtain ⟨w, rfl⟩ := hz
      exact ⟨w, rfl⟩)

@[simp]
theorem coe_contractTensorEquiv_tmul (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (x : G.contractSubmodule f) (y : N) :
    (contractTensorEquiv G H f hH (x ⊗ₜ y) : M ⊗[R] N) = (x : M) ⊗ₜ y :=
  (rfl)

/-- For injective `f`, the isomorphism from the tensor product of the contraction of `M` with `N` to
the contraction of `M ⊗ N` adds degrees. -/
theorem contractTensorEquiv_tmul_mem_piece [DecidableEq κ] (hf : Function.Injective f)
    (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) {j j' : κ} {x : G.contractSubmodule f} {y : N}
    (hx : x ∈ (G.contract hf).piece j) (hy : y ∈ H.piece (f j')) :
    contractTensorEquiv G H f hH (x ⊗ₜ y) ∈ ((G.tensorProduct H).contract hf).piece (j + j') := by
  rw [mem_contract_piece, coe_contractTensorEquiv_tmul, map_add]
  exact tmul_mem_tensorProduct G H ((G.mem_contract_piece hf).1 hx) hy

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid ι] [AddGroup κ] (G : InternalGrading R M ι) (H : InternalGrading R N ι)
  (f : κ →+ ι)

omit [AddGroup κ] in
/-- The grading of `N ⊗ M` is transported from that of `M ⊗ N` by the exchange of the factors. -/
private theorem tensorProduct_piece_eq_map_comm (i : ι) :
    (H.tensorProduct G).piece i =
      ((G.tensorProduct H).map (TensorProduct.comm R M N)).piece i := by
  rw [map_piece]
  refine le_antisymm (H.tensorProduct_piece_le_of_add_eq G fun q p hqp y hy x hx => ?_)
    (Submodule.map_le_iff_le_comap.2
      (G.tensorProduct_piece_le_of_add_eq H fun p q hpq x hx y hy => ?_))
  · refine ⟨x ⊗ₜ y, ?_, by simp⟩
    rw [← hqp, add_comm]
    exact tmul_mem_tensorProduct G H hx hy
  · rw [← hpq, add_comm, Submodule.mem_comap]
    exact tmul_mem_tensorProduct H G hy hx

/-- **The contraction of a tensor product**, with the factors exchanged: if the degrees of `N` lie
in the range of `f`, the contraction of `N ⊗ M` along `f` is the tensor product of `N` with the
contraction of `M`. -/
noncomputable def tensorContractEquiv (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) :
    N ⊗[R] G.contractSubmodule f ≃ₗ[R] (H.tensorProduct G).contractSubmodule f :=
  (TensorProduct.comm R N _).trans <| (contractTensorEquiv G H f hH).trans <|
    ((G.tensorProduct H).contractMapEquiv (TensorProduct.comm R M N) f).trans <|
      LinearEquiv.ofEq _ _ <| by
        simp only [contractSubmodule_eq_iSup, tensorProduct_piece_eq_map_comm]

@[simp]
theorem coe_tensorContractEquiv_tmul (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥)
    (y : N) (x : G.contractSubmodule f) :
    (tensorContractEquiv G H f hH (y ⊗ₜ x) : N ⊗[R] M) = y ⊗ₜ (x : M) := by
  simp [tensorContractEquiv]

/-- For injective `f`, the isomorphism from the tensor product of `N` with the contraction of `M` to
the contraction of `N ⊗ M` adds degrees. -/
theorem tensorContractEquiv_tmul_mem_piece [DecidableEq κ] (hf : Function.Injective f)
    (hH : ∀ i, i ∉ Set.range f → H.piece i = ⊥) {j j' : κ} {x : G.contractSubmodule f} {y : N}
    (hx : x ∈ (G.contract hf).piece j) (hy : y ∈ H.piece (f j')) :
    tensorContractEquiv G H f hH (y ⊗ₜ x) ∈ ((H.tensorProduct G).contract hf).piece (j' + j) := by
  rw [mem_contract_piece, coe_tensorContractEquiv_tmul, map_add]
  exact tmul_mem_tensorProduct H G hy ((G.mem_contract_piece hf).1 hx)

end AddCommMonoid

end TauCeti.InternalGrading
