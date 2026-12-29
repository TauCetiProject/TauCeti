/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Contraction

/-!
# Coevaluation: dinaturality and the triangle identities

For a finite projective module `M` over a commutative semiring `R`, the identity endomorphism
determines a canonical element `TauCeti.coevaluationTensor R M` of `M ⊗ M*`. For a finite
basis `b`, `b.coevaluationTensor_eq_sum` expresses it as `∑ i, b i ⊗ b^i`. Over a field,
`TauCeti.coevaluation_apply_one_eq_coevaluationTensor` identifies Mathlib's `coevaluation K V 1`
with this basis-independent tensor.

For a linear map `f : M → N` between such modules, applying `f` on the vector factor at `M`
equals applying its transpose on the dual factor at `N` (`LinearMap.rTensor_coevaluationTensor`).
After `TensorProduct.comm` swaps the factors to `M* ⊗ N`, `dualTensorHomEquiv` sends both
tensors to `f`. This dinaturality proves invariance under the contragredient action of a
Hopf algebra. The coevaluation tensor of `M*` is the swapped tensor of `M`, read in `M* ⊗ M**`
(`TauCeti.coevaluationTensor_dual`).

The coevaluation tensor and the evaluation `contractLeft R M` satisfy both zigzag equations
(`TauCeti.contractLeft_assoc_coevaluationTensor` and
`TauCeti.contractLeft_assoc_coevaluationTensor'`), as in Mathlib over a field.

A solution of the zigzag equation is a finite dual basis
(`LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag`), so by Mathlib's dual-basis criterion
its module is finitely generated (`Module.Finite.of_zigzag`) and projective
(`Module.Projective.of_zigzag`).

A tensor `t : M ⊗ N` is the coevaluation of a duality between `M` and `N` if some evaluation `e : N
⊗ M → R` satisfies the two triangle identities with it. Such an `e` is unique
(`TensorProduct.evaluation_unique`). If the evaluation of `N` into its double dual is injective, for
example if `N` is projective, it exists if and only if contraction with `t` is a bijection from the
dual of `N` to `M` (`TensorProduct.bijective_tensorComponent_iff_exists_evaluation`).

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 2.10, for the triangle identities.
-/

public section

open TensorProduct

section Zigzag

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {t : M ⊗[R] N} {e : N ⊗[R] M →ₗ[R] R}

/-- A solution `(t, e)` of the zigzag equation `(M ◁ e) ∘ α ∘ (t ⊗ -) = ρ⁻¹` is a finite dual
basis: after each `yᵢ` in `t = ∑ xᵢ ⊗ yᵢ` is sent to the functional `e (yᵢ ⊗ -)`, the tensor
is the identity under `dualTensorHom`. -/
theorem LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M)
      (((TensorProduct.mk R N M).compr₂ e).lTensor M t)) = LinearMap.id :=
  LinearMap.ext fun x ↦ (LinearMap.dualTensorHom_comm_lTensor_apply e t x).trans (h x)

/-- A module with a solution of the zigzag equation is finitely generated: the tensor and
pairing express the identity as a finite sum of rank-one endomorphisms. -/
theorem Module.Finite.of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    Module.Finite R M :=
  Module.Finite.of_one_mem_range_dualTensorHom
    ⟨_, LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag h⟩

/-- A module with a solution of the zigzag equation is projective: the tensor and pairing are a
finite dual basis. -/
theorem Module.Projective.of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    Module.Projective R M :=
  Module.Projective.of_one_mem_range_dualTensorHom
    ⟨_, LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag h⟩

/-- If `e` satisfies the second triangle identity with `t`, it pairs `y` with the contraction of
`t` against `φ` to `φ y`. -/
theorem TensorProduct.apply_tmul_tensorComponent
    (h : ∀ y, TensorProduct.lid R N
      (e.rTensor N ((TensorProduct.assoc R N M N).symm (y ⊗ₜ t))) = y)
    (y : N) (φ : Module.Dual R N) : e (y ⊗ₜ[R] LinearMap.tensorComponent φ t) = φ y := by
  rw [← TensorProduct.apply_lid_rTensor_assoc_symm_tmul, h]

/-- The evaluation of a duality is determined by the coevaluation `t`. The first triangle
identity for `e` and the second one for `e'` suffice. -/
theorem TensorProduct.evaluation_unique {e' : N ⊗[R] M →ₗ[R] R}
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x)
    (h' : ∀ y, TensorProduct.lid R N
      (e'.rTensor N ((TensorProduct.assoc R N M N).symm (y ⊗ₜ t))) = y) : e' = e := by
  refine TensorProduct.ext' fun y x ↦ ?_
  conv_lhs => rw [← h x, TensorProduct.rid_lTensor_assoc_tmul,
    TensorProduct.apply_tmul_tensorComponent h']
  simp

/-- **A tensor contracts isomorphically exactly when it is the unit of a duality.** For a module `N`
whose evaluation into the double dual is injective (for example a projective module) and `t : M ⊗
N`, the contraction `φ ↦ (id ⊗ φ) t` from the dual of `N` to `M` is bijective if and only if there
is an evaluation `e : N ⊗ M → R` that satisfies the two triangle identities with `t`. -/
theorem TensorProduct.bijective_tensorComponent_iff_exists_evaluation
    (hN : Function.Injective (Module.Dual.eval R N)) (t : M ⊗[R] N) :
    Function.Bijective (fun φ : Module.Dual R N ↦ LinearMap.tensorComponent φ t) ↔
      ∃ e : N ⊗[R] M →ₗ[R] R,
        (∀ x, TensorProduct.rid R M
          (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) ∧
        ∀ y, TensorProduct.lid R N
          (e.rTensor N ((TensorProduct.assoc R N M N).symm (y ⊗ₜ t))) = y := by
  constructor
  · intro h
    let T : Module.Dual R N ≃ₗ[R] M := .ofBijective (LinearMap.tensorComponent.flip t) h
    have hT (φ : Module.Dual R N) : T φ = LinearMap.tensorComponent φ t := rfl
    -- The evaluation is the inverse of the contraction, uncurried.
    let e : N ⊗[R] M →ₗ[R] R := TensorProduct.lift T.symm.toLinearMap.flip
    have he (x : M) : e ∘ₗ (TensorProduct.mk R N M).flip x = T.symm x := by
      ext y
      simp [e]
    refine ⟨e, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [TensorProduct.rid_lTensor_assoc_tmul, he, ← hT, T.apply_symm_apply]
    · refine hN (LinearMap.ext fun φ ↦ ?_)
      rw [Module.Dual.eval_apply, Module.Dual.eval_apply,
        TensorProduct.apply_lid_rTensor_assoc_symm_tmul, ← hT]
      simp [e]
  · rintro ⟨e, h₁, h₂⟩
    refine ⟨fun φ ψ h ↦ LinearMap.ext fun y ↦ ?_,
      fun x ↦ ⟨e ∘ₗ (TensorProduct.mk R N M).flip x, ?_⟩⟩
    · rw [← TensorProduct.apply_tmul_tensorComponent h₂ y φ,
        ← TensorProduct.apply_tmul_tensorComponent h₂ y ψ]
      exact congrArg (fun x ↦ e (y ⊗ₜ[R] x)) h
    · exact (TensorProduct.rid_lTensor_assoc_tmul e t x).symm.trans (h₁ x)

end Zigzag

section FiniteProjective

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The tensor corresponding to the identity endomorphism, with the vector factor first. -/
noncomputable def TauCeti.coevaluationTensor : M ⊗[R] Module.Dual R M :=
  TensorProduct.comm R _ _ ((dualTensorHomEquiv R M M).symm LinearMap.id)

open TauCeti

/-- Contracting the dual factor of the coevaluation tensor recovers the identity. -/
@[simp]
theorem TauCeti.dualTensorHom_comm_coevaluationTensor :
    dualTensorHom R M M (TensorProduct.comm R _ _ (coevaluationTensor R M)) = LinearMap.id := by
  simp [coevaluationTensor]

variable {R M}

/-- In any finite basis, the coevaluation tensor pairs each vector with its coordinate map. -/
theorem Module.Basis.coevaluationTensor_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M) :
    coevaluationTensor R M = ∑ i, b i ⊗ₜ[R] b.coord i := by
  apply (TensorProduct.comm R M (Module.Dual R M)).injective
  apply dualTensorHom_bijective.1
  ext m
  simp [b.sum_repr m]

variable (R M) in
/-- The zigzag equation on the dual: inserting the coevaluation tensor on the right of a functional
and evaluating the functional at the vector factor gives back the functional. -/
theorem TauCeti.contractLeft_assoc_coevaluationTensor :
    (contractLeft R M).rTensor (Module.Dual R M) ∘ₗ
        (TensorProduct.assoc R (Module.Dual R M) M (Module.Dual R M)).symm.toLinearMap ∘ₗ
          (LinearMap.toSpanSingleton R _ (coevaluationTensor R M)).lTensor (Module.Dual R M) =
      (TensorProduct.lid R _).symm.toLinearMap ∘ₗ (TensorProduct.rid R _).toLinearMap := by
  have h (φ : Module.Dual R M) (t : M ⊗[R] Module.Dual R M) (m : M) :
      TensorProduct.lid R _ ((contractLeft R M).rTensor (Module.Dual R M)
        ((TensorProduct.assoc R (Module.Dual R M) M (Module.Dual R M)).symm (φ ⊗ₜ t))) m =
          φ (dualTensorHom R M M (TensorProduct.comm R _ _ t) m) := by
    induction t using TensorProduct.inductionOn with
    | tmul x ψ => simp [mul_comm]
    | add t t' ht ht' => simp only [tmul_add, map_add, LinearMap.add_apply, ht, ht']
  refine TensorProduct.ext (LinearMap.ext fun φ ↦ LinearMap.ext_ring ?_)
  apply (TensorProduct.lid R (Module.Dual R M)).injective
  ext m
  simp [h]

variable (R M) in
/-- The zigzag equation on the module: inserting the coevaluation tensor on the left of a vector
and evaluating the dual factor at the vector gives back the vector. -/
theorem TauCeti.contractLeft_assoc_coevaluationTensor' :
    (contractLeft R M).lTensor M ∘ₗ
        (TensorProduct.assoc R M (Module.Dual R M) M).toLinearMap ∘ₗ
          (LinearMap.toSpanSingleton R _ (coevaluationTensor R M)).rTensor M =
      (TensorProduct.rid R _).symm.toLinearMap ∘ₗ (TensorProduct.lid R _).toLinearMap := by
  have h : (TensorProduct.mk R (Module.Dual R M) M).compr₂ (contractLeft R M) = LinearMap.id := by
    ext
    simp
  refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun m ↦ ?_))
  apply (TensorProduct.rid R M).injective
  simpa [h] using
    (LinearMap.dualTensorHom_comm_lTensor_apply (contractLeft R M) (coevaluationTensor R M) m).symm

/-- Applying a map to the vector factor of the source coevaluation tensor agrees with
applying its transpose to the dual factor of the target coevaluation tensor. -/
theorem LinearMap.rTensor_coevaluationTensor {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) :
    f.rTensor (Module.Dual R M) (coevaluationTensor R M) =
      f.dualMap.lTensor N (coevaluationTensor R N) := by
  -- Under contraction the two tensors give f ∘ id and id ∘ f.
  apply (TensorProduct.comm R N (Module.Dual R M)).injective
  rw [← LinearMap.lTensor_comm, ← LinearMap.rTensor_comm]
  apply dualTensorHom_bijective.1
  simp only [← LinearMap.comp_apply, dualTensorHom_comp_lTensor,
    dualTensorHom_comp_rTensor_dualMap]
  ext m
  simp

variable (R M) in
/-- The coevaluation tensor of the dual module is the one of the module with the factors swapped,
where a vector is read as a functional on the dual by evaluation. -/
theorem TauCeti.coevaluationTensor_dual :
    coevaluationTensor R (Module.Dual R M) =
      (Module.Dual.eval R M).lTensor (Module.Dual R M)
        (TensorProduct.comm R _ _ (coevaluationTensor R M)) := by
  have h (t : M ⊗[R] Module.Dual R M) (φ : Module.Dual R M) (m : M) :
      dualTensorHom R (Module.Dual R M) (Module.Dual R M) (TensorProduct.comm R _ _
        ((Module.Dual.eval R M).lTensor (Module.Dual R M) (TensorProduct.comm R _ _ t))) φ m =
          φ (dualTensorHom R M M (TensorProduct.comm R _ _ t) m) := by
    calc
      _ = TensorProduct.lid R (Module.Dual R M)
          (φ.rTensor (Module.Dual R M) (TensorProduct.comm R _ _ (TensorProduct.comm R _ _ t)))
          m := by
        rw [← LinearMap.rTensor_comm, LinearMap.rTensor_def,
          TensorProduct.dualTensorHom_map_eval_apply, LinearMap.rTensor_def]
      _ = LinearMap.tensorComponent φ (TensorProduct.comm R _ _ t) m := by
        rw [LinearMap.rTensor_comm, TensorProduct.lid_comm, LinearMap.tensorComponent_def,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      _ = _ := LinearMap.tensorComponent_apply_eq_dualTensorHom φ _ m
  apply (TensorProduct.comm R _ _).injective
  apply dualTensorHom_bijective.1
  ext φ m
  simp [h]

end FiniteProjective

/-- Mathlib's coevaluation sends `1` to the tensor corresponding to the identity on `V`. -/
theorem TauCeti.coevaluation_apply_one_eq_coevaluationTensor (K V : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    coevaluation K V 1 = TauCeti.coevaluationTensor K V :=
  (coevaluation_apply_one K V).trans
    (Module.Basis.ofVectorSpace K V).coevaluationTensor_eq_sum.symm

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Coevaluation is dinatural.** A linear map applied to the vector factor of the
coevaluation tensor of its source equals its transpose applied to the dual factor of the
coevaluation tensor of its target. -/
theorem LinearMap.rTensor_comp_coevaluation (f : V →ₗ[K] W) :
    f.rTensor (Module.Dual K V) ∘ₗ coevaluation K V =
      f.dualMap.lTensor W ∘ₗ coevaluation K W := by
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, TauCeti.coevaluation_apply_one_eq_coevaluationTensor]
  exact f.rTensor_coevaluationTensor
