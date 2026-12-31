/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.Algebra.CentralSimple.Splitting
public import TauCeti.RingTheory.TotallySplit

import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Finrank
import TauCeti.LinearAlgebra.Matrix.Module.Pi

/-!
# Splitting an algebra with a larger centre

Let `F / K` be a finite extension of fields, `B` an algebra over `F`, and `L` an extension of `K`
which splits `F`, so that `L ⊗[K] F` is the product of copies of `L` indexed by the `K`-embeddings
`σ : F → L`. If `L` splits the `F`-algebra `B` along every `σ`, then `L ⊗[K] B` is the product over
the embeddings `σ` of matrix algebras `M_n(L)`, with `n` the degree of `B` over `F`, and `x ⊗ c`,
for `c` in `F`, is the scalar `x * σ c` in the factor of `σ`. For `F` separable over `K` and `B`
central simple over `F`, every separably closed `L` satisfies the hypotheses
(`TauCeti.Algebra.isSplittingField_of_isSepClosed`,
`TauCeti.Algebra.IsFiniteSplit.isFiniteSplit_tensorProduct_of_isSepClosed`).

If `V` is a `B`-module, finite over `K`, then `L ⊗[K] V` is a product over the embeddings of `n`
copies of one coordinate space `L ^ r`, with `n * r = dim_F V`. The multiplicity `r` is the same for
all the embeddings because `V` is free over `F`.

## Main results

* `TauCeti.Algebra.exists_algEquiv_pi_matrix`: the splitting of `L ⊗[K] B`.
* `TauCeti.Algebra.exists_linearEquiv_pi_embeddings`: the decomposition of `L ⊗[K] V` under `F`, for
  an `F`-vector space `V`.
* `TauCeti.Algebra.exists_linearEquiv_pi_tensorProduct`: the coordinates on `L ⊗[K] V`, for a
  `B`-module `V`.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), 3.23, where this decomposition is used.
* R. S. Pierce, *Associative Algebras*, GTM 88.
-/

public section

open scoped Matrix.Module TensorProduct

namespace TauCeti.Algebra

variable {K F L B : Type*} [Field K] [Field F] [Field L] [Ring B] [Algebra K F] [Algebra K L]
  [Algebra F B] [Algebra K B] [IsScalarTower K F B]

/-- If `L` splits the `F`-algebra `B` along the `K`-embedding `σ : F → L`, there is a surjective map
of `L`-algebras from `L ⊗[K] B` to the matrices of size the degree of `B`, which sends `x ⊗ c`, for
`c` in `F`, to the scalar `x * σ c`. -/
theorem exists_algHom_matrix_of_isSplittingField (σ : F →ₐ[K] L)
    (h : let _ := σ.toRingHom.toAlgebra; IsSplittingField F B L) :
    ∃ ψ : L ⊗[K] B →ₐ[L] Matrix (Fin (deg F B)) (Fin (deg F B)) L,
      Function.Surjective ψ ∧ ∀ x c, ψ (x ⊗ₜ algebraMap F B c) = (x * σ c) • 1 := by
  let _ := σ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  obtain ⟨e⟩ := h.nonempty_algEquiv_matrix_deg
  refine ⟨e.toAlgHom.comp (Algebra.TensorProduct.mapOfCompatibleSMul F K L L B),
    e.surjective.comp (Algebra.TensorProduct.mapOfCompatibleSMul_surjective F K L L B),
    fun x c ↦ ?_⟩
  have : x ⊗ₜ[F] algebraMap F B c = (x * σ c) • (1 : L ⊗[F] B) := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm]
    -- The structure map `F → L` is `σ` by definition.
    rfl
  rw [AlgHom.comp_apply, Algebra.TensorProduct.mapOfCompatibleSMul_tmul, this, map_smul, map_one]

/-- **The splitting of an algebra with a larger centre.** Suppose that `L` splits the extension
`F / K`, and that it splits the `F`-algebra `B` along every `K`-embedding `σ : F → L`. Then
`L ⊗[K] B` is the product over the embeddings `σ` of matrix algebras of size the degree of `B` over
`F`, and `x ⊗ c`, for `c` in `F`, has the components `x * σ c`. -/
theorem exists_algEquiv_pi_matrix [Algebra.IsFiniteSplit L (L ⊗[K] F)]
    (h : ∀ σ : F →ₐ[K] L, let _ := σ.toRingHom.toAlgebra; IsSplittingField F B L) :
    ∃ Φ : L ⊗[K] B ≃ₐ[L] ((F →ₐ[K] L) → Matrix (Fin (deg F B)) (Fin (deg F B)) L),
      ∀ x c σ, Φ (x ⊗ₜ algebraMap F B c) σ = (x * σ c) • 1 := by
  classical
  have := IsFiniteSplit.finite_algHom K L F
  have := Fintype.ofFinite (F →ₐ[K] L)
  choose ψ hψ hψc using fun σ ↦ exists_algHom_matrix_of_isSplittingField (B := B) σ (h σ)
  have hψF (σ : F →ₐ[K] L) (t : L ⊗[K] F) :
      ψ σ (Algebra.TensorProduct.map (.id L L) (IsScalarTower.toAlgHom K F B) t) =
        IsFiniteSplit.tensorProductEquivPi K L F t σ • 1 := by
    induction t with
    | tmul x c => simp [hψc]
    | add t t' ht ht' => simp only [map_add, ht, ht', Pi.add_apply, add_smul]
  have hsurj : Function.Surjective (AlgHom.pi ψ) := fun y ↦ by
    choose b hb using fun σ ↦ hψ σ (y σ)
    refine ⟨∑ τ, Algebra.TensorProduct.map (.id L L) (IsScalarTower.toAlgHom K F B)
      ((IsFiniteSplit.tensorProductEquivPi K L F).symm (Pi.single τ 1)) * b τ, funext fun σ ↦ ?_⟩
    simp [hψF, hb, Pi.single_apply]
  refine ⟨AlgEquiv.ofBijective (AlgHom.pi ψ) ⟨?_, hsurj⟩, fun x c σ ↦ hψc σ x c⟩
  have : Module.Finite K F := .of_finite_tensorProduct_of_faithfullyFlat L
  have hcard : Fintype.card (F →ₐ[K] L) = Module.finrank K F := by
    rw [← Module.finrank_baseChange (R := L),
      (IsFiniteSplit.tensorProductEquivPi K L F).toLinearEquiv.finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  obtain ⟨σ⟩ : Nonempty (F →ₐ[K] L) := Fintype.card_pos_iff.1 (hcard ▸ Module.finrank_pos)
  have hB : Module.finrank F B = deg F B ^ 2 := by
    let _ := σ.toRingHom.toAlgebra
    obtain ⟨e⟩ := (h σ).nonempty_algEquiv_matrix_deg
    exact finrank_eq_sq_of_algEquiv_matrix F B L e
  have : Module.Finite F B := by
    let _ := σ.toRingHom.toAlgebra
    exact (h σ).finiteDimensional
  have : Module.Finite K B := .trans F B
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (AlgHom.pi ψ).toLinearMap) ?_).2 hsurj
  rw [Module.finrank_baseChange, ← Module.finrank_mul_finrank K F B, hB, ← hcard]
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, sq]

/-- If `L` splits the extension `F / K`, the base change `L ⊗[K] V` of a finite-dimensional
`F`-vector space `V` is the product, over the `K`-embeddings `σ : F → L`, of copies of `L ^ dim V`
on which `F` acts through `σ`. -/
theorem exists_linearEquiv_pi_embeddings [Algebra.IsFiniteSplit L (L ⊗[K] F)] (V : Type*)
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower K F V] [Module.Finite F V] :
    ∃ u : L ⊗[K] V ≃ₗ[L] ((F →ₐ[K] L) → Fin (Module.finrank F V) → L), ∀ (c : F) x σ,
      u ((Algebra.lsmul K K V c).baseChange L x) σ = σ c • u x σ := by
  let b := Module.finBasis F V
  let u : L ⊗[K] V ≃ₗ[L] ((F →ₐ[K] L) → Fin (Module.finrank F V) → L) :=
    (b.equivFun.restrictScalars K).baseChange K L _ _ ≪≫ₗ
      TensorProduct.piRight K L L (fun _ : Fin (Module.finrank F V) ↦ F) ≪≫ₗ
      (LinearEquiv.piCongrRight fun _ ↦
        (IsFiniteSplit.tensorProductEquivPi K L F).toLinearEquiv) ≪≫ₗ
      { Equiv.piComm fun _ _ ↦ L with
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hu (x : L) (v : V) (σ : F →ₐ[K] L) (j) : u (x ⊗ₜ v) σ j = x * σ (b.repr v j) := by
    simp [u, Function.swap]
  refine ⟨u, fun c x σ ↦ ?_⟩
  induction x with
  | tmul x v => ext j; simp [hu, mul_left_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add]

/-- If `L ⊗[K] B` embeds into a product of matrix algebras indexed by the `K`-embeddings `F → L`,
with `F` acting on the factor of `σ` through `σ`, then the embeddings separate the elements of
`L ⊗[K] F`. -/
theorem injective_pi_liftEquivRight [Nontrivial B] {n : ℕ}
    {Φ : L ⊗[K] B →ₐ[L] ((F →ₐ[K] L) → Matrix (Fin n) (Fin n) L)} (hinj : Function.Injective Φ)
    (hΦ : ∀ x c σ, Φ (x ⊗ₜ algebraMap F B c) σ = (x * σ c) • 1) :
    Function.Injective
      (AlgHom.pi fun σ : F →ₐ[K] L ↦ Algebra.TensorProduct.liftEquivRight K L F L σ) := by
  let f : L ⊗[K] F →ₗ[L] L ⊗[K] B := (IsScalarTower.toAlgHom K F B).toLinearMap.baseChange L
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L)
      (IsScalarTower.toAlgHom K F B).toLinearMap (algebraMap F B).injective
  have key (t : L ⊗[K] F) (σ : F →ₐ[K] L) :
      Φ (f t) σ = Algebra.TensorProduct.liftEquivRight K L F L σ t • 1 := by
    induction t with
    | tmul x c => simp [f, hΦ]
    | add t t' ht ht' => simp only [map_add, ht, ht', Pi.add_apply, add_smul]
  refine fun t t' h ↦ hf (hinj (funext fun σ ↦ ?_))
  rw [key, key]
  exact congrArg (· • 1) (congrFun h σ)

/-- If a nontrivial algebra is a product of matrix algebras of size `n`, the product has a factor
and `n` is nonzero. -/
theorem nonempty_and_ne_zero_of_algEquiv_pi_matrix {A ι : Type*} [Ring A] [Algebra L A]
    [Nontrivial A] {n : ℕ} (Φ : A ≃ₐ[L] (ι → Matrix (Fin n) (Fin n) L)) : Nonempty ι ∧ n ≠ 0 := by
  have h : Nontrivial (ι → Matrix (Fin n) (Fin n) L) := Φ.toEquiv.symm.nontrivial
  refine ⟨not_isEmpty_iff.1 fun _ ↦ ?_, ?_⟩
  · exact not_subsingleton (ι → Matrix (Fin n) (Fin n) L) inferInstance
  rintro rfl
  exact not_subsingleton (ι → Matrix (Fin 0) (Fin 0) L) inferInstance

/-- **Coordinates on the base change of a module.** Let `Φ` be an isomorphism of `L ⊗[K] B` with a
product of matrix algebras `M_n(L)` indexed by the `K`-embeddings `σ : F → L`, in which `F` acts
through `σ` on the factor of `σ`; see `exists_algEquiv_pi_matrix`. For a `B`-module `V` which is
finite over `K`, the module `L ⊗[K] V` is the product over the embeddings of `n` copies of one
coordinate space `L ^ r`, and `n * r = dim_F V`. -/
theorem exists_linearEquiv_pi_tensorProduct {n : ℕ}
    (Φ : L ⊗[K] B ≃ₐ[L] ((F →ₐ[K] L) → Matrix (Fin n) (Fin n) L))
    (hΦ : ∀ x c σ, Φ (x ⊗ₜ algebraMap F B c) σ = (x * σ c) • 1)
    (V : Type*) [AddCommGroup V] [Module K V] [Module F V] [Module B V] [IsScalarTower F B V]
    [IsScalarTower K B V] [Module.Finite K V] :
    ∃ r, n * r = Module.finrank F V ∧ ∃ E : L ⊗[K] V ≃ₗ[L] ((F →ₐ[K] L) → Fin n → Fin r → L),
      ∀ b x, E ((Algebra.lsmul K K V b).baseChange L x) = Φ (1 ⊗ₜ b) • E x := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, by simp [Module.finrank_zero_of_subsingleton], 0, fun b x ↦ Subsingleton.elim _ _⟩
  have : Nontrivial B := Module.nontrivial B V
  have : IsScalarTower K F V := .of_algebraMap_smul fun a v ↦ by
    rw [← algebraMap_smul B, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have : Module.Finite K F := .left K F V
  have : Module.Finite F V := .right K F V
  have : Algebra.IsFiniteSplit L (L ⊗[K] F) :=
    .of_injective _ (injective_pi_liftEquivRight (Φ := Φ.toAlgHom) Φ.injective hΦ)
  let θ : L ⊗[K] B →ₐ[L] Module.End L (L ⊗[K] V) :=
    (Module.endTensorEndAlgHom (R := K) (S := L) (A := L) (M := L) (N := V)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul L L L) (Algebra.lsmul K K V))
  have hθ (b : B) : θ (1 ⊗ₜ b) = (Algebra.lsmul K K V b).baseChange L := by
    ext v
    simp [θ, Module.endTensorEndAlgHom_apply]
  obtain ⟨r, E, hE, hr⟩ := Matrix.Module.exists_linearEquiv_pi_of_algEquiv Φ θ
    (z := fun c : F ↦ 1 ⊗ₜ algebraMap F B c) (χ := fun σ : F →ₐ[K] L ↦ σ) DFunLike.coe_injective
    fun c σ ↦ by simp [hΦ]
  obtain ⟨u, hu⟩ := exists_linearEquiv_pi_embeddings (K := K) (F := F) (L := L) V
  have hr' (σ : F →ₐ[K] L) : n * r σ = Module.finrank F V := by
    have hF (c : F) : θ (1 ⊗ₜ algebraMap F B c) = (Algebra.lsmul K K V c).baseChange L := by
      rw [hθ]
      congr 1
      ext v
      simp
    have := Module.End.finrank_iInf_eigenspace_of_pi u (χ := fun σ : F →ₐ[K] L ↦ σ)
      DFunLike.coe_injective hu σ
    rw [Module.finrank_fin_fun] at this
    rw [← Fintype.card_fin n, hr σ, ← this]
    exact congrArg (fun P : Submodule L (L ⊗[K] V) ↦ Module.finrank L P)
      (iInf_congr fun c ↦ congrArg (fun f : Module.End L (L ⊗[K] V) ↦ f.eigenspace (σ c)) (hF c))
  obtain ⟨⟨σ⟩, hn⟩ := nonempty_and_ne_zero_of_algEquiv_pi_matrix Φ
  obtain ⟨r, rfl⟩ : ∃ r₀, r = fun _ ↦ r₀ := ⟨r σ, funext fun τ ↦
    Nat.eq_of_mul_eq_mul_left hn.bot_lt ((hr' τ).trans (hr' σ).symm)⟩
  exact ⟨r, hr' σ, E, fun b x ↦ by rw [← hθ, hE]⟩

end TauCeti.Algebra
