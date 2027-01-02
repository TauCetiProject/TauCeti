/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The range of `dualTensorHom`

The range of `dualTensorHom : Dual R M ⊗[R] N → (M →ₗ[R] N)` consists of the linear maps of finite
rank in the strong sense: `mem_range_dualTensorHom_iff` identifies it with the maps that factor
through a finite free module `Rⁿ`. Since it is a submodule, such maps are closed under sums and
scalar multiples, which is not evident from the factorisations themselves.

For a finite projective module `M`, `dualTensorHom` is an isomorphism (`dualTensorHomEquiv`), so
every linear map out of `M` is a finite sum of rank-one maps `φ.smulRight n`; the identification of
the rank-one forms is `dualTensorHom_tmul_eq_smulRight`. This gives an induction principle,
`LinearMap.induction_on_smulRight`, for properties of such maps that are closed under addition.

Contracting a vector with the dual factor of a dual tensor evaluates its associated linear map,
as recorded by `TensorProduct.lid_contractRight_rTensor_assoc_symm`. For an arbitrary pairing,
`LinearMap.dualTensorHom_comm_lTensor_apply` identifies the corresponding dual-tensor map with
contraction after reassociation. Contracting the other factor of a dual tensor against a functional
composes its associated linear map with the functional
(`LinearMap.tensorComponent_apply_eq_dualTensorHom`), and contracting the dual factor against
evaluation at a vector applies the associated linear map to that vector
(`TensorProduct.tensorComponent_eval`).

For a pairing `e` and a tensor `t`, the two composites of the triangle identities are contractions
of `t`: `TensorProduct.rid_lTensor_assoc_tmul` treats `x ↦ (id ⊗ e) (t ⊗ x)`, and
`TensorProduct.apply_lid_rTensor_assoc_symm_tmul` treats `y ↦ (e ⊗ id) (y ⊗ t)`.

The file also records how evaluating dual factors interacts with rearranging a fourfold tensor
product: `TensorProduct.map_lTensor_eval_tensorTensorTensorComm_tmul` evaluates the dual factors
of `tensorTensorTensorComm ((a ⊗ b) ⊗ ψ)` at `x` and `y`, giving `dualDistrib ψ (x ⊗ y) • (a ⊗ b)`.
-/

public section

open Module TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Evaluating the bidual leg of a tensor at a functional contracts its first factor. -/
theorem TensorProduct.dualTensorHom_map_eval_apply (t : M ⊗[R] N) (φ : Module.Dual R M) :
    dualTensorHom R (Module.Dual R M) N
      (TensorProduct.map (Module.Dual.eval R M) LinearMap.id t) φ =
        TensorProduct.lid R N (TensorProduct.map φ LinearMap.id t) := by
  induction t with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul m n => simp

/-- `dualTensorHom` sends the pure tensor `φ ⊗ n` to the rank-one map `x ↦ φ x • n`.
This is not a simp lemma: rewriting `dualTensorHom` of a pure tensor would block Mathlib's simp
lemmas stated for `dualTensorHom`, such as `dualTensorHomEquiv_symm_dualTensorHom`. -/
theorem dualTensorHom_tmul_eq_smulRight (φ : Dual R M) (n : N) :
    dualTensorHom R M N (φ ⊗ₜ n) = φ.smulRight n := by
  ext
  simp

/-- Converting a pairing to dual vectors and applying `dualTensorHom` is contraction after
reassociation, for any tensor and pairing. -/
theorem LinearMap.dualTensorHom_comm_lTensor_apply {P : Type*} [AddCommMonoid P] [Module R P]
    (e : N ⊗[R] M →ₗ[R] R) (t : P ⊗[R] N) (x : M) :
    dualTensorHom R M P (TensorProduct.comm R P (Module.Dual R M)
      (((TensorProduct.mk R N M).compr₂ e).lTensor P t)) x =
        TensorProduct.rid R P (e.lTensor P (TensorProduct.assoc R P N M (t ⊗ₜ x))) := by
  induction t using TensorProduct.inductionOn with
  | tmul m y => simp
  | add c c' hc hc' => simp_all [TensorProduct.add_tmul]

/-- Contracting the right factor of a dual tensor `t ∈ Dual R M ⊗ N` against a functional `f` gives
the composite of the linear map `M → N` associated with `t` and `f`. -/
theorem LinearMap.tensorComponent_apply_eq_dualTensorHom (f : N →ₗ[R] R) (t : Dual R M ⊗[R] N)
    (x : M) : LinearMap.tensorComponent f t x = f (dualTensorHom R M N t x) := by
  induction t using TensorProduct.inductionOn with
  | tmul ψ n => simp [mul_comm]
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']

/-- Contracting the dual factor of `t ∈ N ⊗ Dual R M` against evaluation at `x` applies the linear
map `M → N` associated with `t` to `x`. -/
theorem TensorProduct.tensorComponent_eval (t : N ⊗[R] Dual R M) (x : M) :
    LinearMap.tensorComponent (Dual.eval R M x) t =
      dualTensorHom R M N (TensorProduct.comm R N (Dual R M) t) x := by
  induction t using TensorProduct.inductionOn with
  | tmul n ψ => simp
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']

/-- For a pairing `e` and a tensor `t`, the composite `x ↦ t ⊗ x ↦ (id ⊗ e) (t ⊗ x)` after
reassociation contracts `t` against the functional `y ↦ e (y ⊗ x)`. -/
theorem TensorProduct.rid_lTensor_assoc_tmul {P : Type*} [AddCommMonoid P] [Module R P]
    (e : N ⊗[R] M →ₗ[R] R) (t : P ⊗[R] N) (x : M) :
    TensorProduct.rid R P (e.lTensor P (TensorProduct.assoc R P N M (t ⊗ₜ[R] x))) =
      LinearMap.tensorComponent (e ∘ₗ (TensorProduct.mk R N M).flip x) t := by
  induction t using TensorProduct.inductionOn with
  | tmul p y => simp
  | add t t' ht ht' => simp only [add_tmul, map_add, ht, ht']

/-- For a pairing `e` and a tensor `t`, a functional applied to the composite
`y ↦ y ⊗ t ↦ (e ⊗ id) (y ⊗ t)` after reassociation pairs `y` with the contraction of `t` against
the functional. -/
theorem TensorProduct.apply_lid_rTensor_assoc_symm_tmul {P : Type*} [AddCommMonoid P] [Module R P]
    (e : N ⊗[R] M →ₗ[R] R) (t : M ⊗[R] P) (y : N) (φ : Dual R P) :
    φ (TensorProduct.lid R P
      (e.rTensor P ((TensorProduct.assoc R N M P).symm (y ⊗ₜ[R] t)))) =
      e (y ⊗ₜ[R] LinearMap.tensorComponent φ t) := by
  refine (LinearMap.congr_fun (LinearMap.comp_tensorComponent e φ)
    ((TensorProduct.assoc R N M P).symm (y ⊗ₜ[R] t))).symm.trans ?_
  rw [LinearMap.comp_apply, LinearMap.tensorComponent_assoc_symm, LinearMap.lTensor_tmul]

/-- A linear map lies in the range of `dualTensorHom` if and only if it factors through a finite
free module `Rⁿ`. -/
theorem mem_range_dualTensorHom_iff {f : M →ₗ[R] N} :
    f ∈ LinearMap.range (dualTensorHom R M N) ↔
      ∃ (n : ℕ) (u : M →ₗ[R] Fin n → R) (v : (Fin n → R) →ₗ[R] N), v ∘ₗ u = f := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
    refine ⟨s.card, LinearMap.pi fun i ↦ (s.equivFin.symm i).val.1,
      Fintype.linearCombination R fun i ↦ (s.equivFin.symm i).val.2, LinearMap.ext fun x ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, Fintype.linearCombination_apply,
      map_sum, LinearMap.sum_apply, dualTensorHom_apply]
    rw [← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv s.equivFin.symm _ (fun i ↦ i.val.1 x • i.val.2) fun _ ↦ rfl
  · rintro ⟨n, u, v, rfl⟩
    refine ⟨∑ i, (LinearMap.proj i ∘ₗ u) ⊗ₜ v (Pi.single i 1), LinearMap.ext fun x ↦ ?_⟩
    rw [map_sum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ v (u x)]
    simp_rw [dualTensorHom_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    congr! with i _ j
    simp [Pi.single_apply, eq_comm]

namespace LinearMap

variable [Module.Finite R M] [Module.Projective R M]

/-- Every linear map out of a finite projective module is a finite sum of rank-one maps
`φ.smulRight n`, so a property of linear maps out of `M` that is closed under `+` holds as soon
as it holds for these. -/
theorem induction_on_smulRight {P : (M →ₗ[R] N) → Prop} (f : M →ₗ[R] N)
    (smulRight : ∀ (φ : Dual R M) (n : N), P (φ.smulRight n))
    (add : ∀ f g, P f → P g → P (f + g)) : P f := by
  obtain ⟨x, rfl⟩ := (dualTensorHomEquiv R M N).surjective f
  induction x using TensorProduct.inductionOn with
  | tmul φ n =>
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv,
        dualTensorHom_tmul_eq_smulRight]
    exact smulRight φ n
  | add x y hx hy => simpa using add _ _ hx hy

end LinearMap

namespace TensorProduct

/-- Evaluating the dual factors of `(a ⊗ b) ⊗ ψ`, rearranged by `tensorTensorTensorComm` to
`(a ⊗ _) ⊗ (b ⊗ _)`, at `x` and `y` multiplies `a ⊗ b` by the value of `dualDistrib ψ` at
`x ⊗ y`. -/
theorem map_lTensor_eval_tensorTensorTensorComm_tmul {A B X Y : Type*} [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] (a : A) (b : B) (x : X) (y : Y) (ψ : Dual R X ⊗[R] Dual R Y) :
    map (TensorProduct.rid R A ∘ₗ (Dual.eval R X x).lTensor A)
        (TensorProduct.rid R B ∘ₗ (Dual.eval R Y y).lTensor B)
        (tensorTensorTensorComm R A B (Dual R X) (Dual R Y) ((a ⊗ₜ b) ⊗ₜ ψ)) =
      dualDistrib R X Y ψ (x ⊗ₜ y) • (a ⊗ₜ b) := by
  induction ψ using TensorProduct.inductionOn with
  | add ψ ψ' h h' => rw [tmul_add, map_add, map_add, h, h', map_add, LinearMap.add_apply, add_smul]
  | tmul φ φ' =>
    simp only [tensorTensorTensorComm_tmul, map_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      Dual.eval_apply, LinearEquiv.coe_toLinearMap, rid_tmul, dualDistrib_apply, smul_tmul_smul]

/-- Contraction after reassociation evaluates the linear map associated to a dual tensor. -/
@[simp]
theorem lid_contractRight_rTensor_assoc_symm (t : Module.Dual R M ⊗[R] N) (x : M) :
    TensorProduct.lid R N ((contractRight R M).rTensor N
      ((TensorProduct.assoc R M (Module.Dual R M) N).symm (x ⊗ₜ[R] t))) =
      dualTensorHom R M N t x := by
  induction t using TensorProduct.inductionOn with
  | tmul ℓ y => simp
  | add t t' ht ht' => simp_all [tmul_add]

end TensorProduct
