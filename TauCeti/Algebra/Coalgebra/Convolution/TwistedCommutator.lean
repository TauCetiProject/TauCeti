/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.WithConv
import TauCeti.LinearAlgebra.LinearIndependent.Semilinear

/-!
# Twisted commutators in a convolution algebra

Let `L / K` be an extension of fields, possibly of infinite degree, and let `σ` be an endomorphism
of `L` over `K` whose fixed elements all lie in `K`. Let `C` be a finite-dimensional coalgebra over
`K` and let `b : C → L` be a linear map that is invertible for the convolution product. This file
describes the linear maps `g : C → A ⊗[K] L`, for a `K`-algebra `A`, that solve the equation

`g * b = b * σ(g)`.

For `A = K` they form a `K`-subspace of `Hom_K(C, L)`. As in Galois descent, elements of this
subspace that are linearly independent over `K` are linearly independent over `L`, so the subspace
has a finite basis `d₁, …, dₙ` over `K`. Since `A` is flat over `K`, the solutions with values in
`A ⊗[K] L` are the maps `∑ aⱼ ⊗ dⱼ` with `aⱼ ∈ A`.

## Main results

* `AlgHom.exists_linearIndependent_forall_exists_sum_tmul_of_isUnit`: the form of the solutions.
-/

public section

open WithConv
open scoped TensorProduct

universe w

namespace AlgHom

variable {K L C : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup C] [Module K C]
  [Coalgebra K C] (σ : L →ₐ[K] L)

/-- For a linear map `b : C → L` on a coalgebra, the `K`-linear endomorphism
`v ↦ v * b - b * σ(v)` of the convolution algebra of linear maps `C → L`. -/
private noncomputable def convTwistedCommutator (b : WithConv (C →ₗ[K] L)) :
    WithConv (C →ₗ[K] L) →ₗ[K] WithConv (C →ₗ[K] L) :=
  LinearMap.mulRight K b - LinearMap.mulLeft K b ∘ₗ σ.convPostcomp.toLinearMap

private theorem convTwistedCommutator_apply (b v : WithConv (C →ₗ[K] L)) :
    convTwistedCommutator σ b v = v * b - b * σ.convPostcomp v := (rfl)

variable {σ}

/-- **Descent.** Linear maps `v` with `v * b = b * σ(v)` that are linearly independent over `K` are
linearly independent over `L`, if `b` is invertible for the convolution product. -/
private theorem linearIndependent_coe_ker_convTwistedCommutator
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (C →ₗ[K] L)}
    (hb : IsUnit b) {ι : Type*} {v : ι → LinearMap.ker (convTwistedCommutator σ b)}
    (hv : LinearIndependent K v) : LinearIndependent L fun i ↦ (v i : WithConv (C →ₗ[K] L)) := by
  let P : WithConv (C →ₗ[K] L) →ₛₗ[(σ : L →+* L)] WithConv (C →ₗ[K] L) :=
    { toFun v := b * σ.convPostcomp v
      map_add' v w := by rw [map_add, mul_add]
      map_smul' l v := by
        have : σ.convPostcomp (l • v) = σ l • σ.convPostcomp v := by ext; simp
        rw [this, mul_smul_comm, AlgHom.coe_toRingHom] }
  exact (hv.map' _ (Submodule.ker_subtype _)).extend_scalars_of_semilinear_eq
    (fun x hx ↦ (hσ x hx).imp fun a ha ↦ by simpa [Algebra.smul_def] using ha) P
    (LinearMap.mulRight L b) hb.mul_left_injective fun i ↦ (sub_eq_zero.1 (v i).property).symm

/-- If `C` is finite-dimensional, then so is the space of the linear maps `v` with
`v * b = b * σ(v)`. -/
private theorem finite_ker_convTwistedCommutator [Module.Finite K C]
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
    {b : WithConv (C →ₗ[K] L)} (hb : IsUnit b) :
    Module.Finite K (LinearMap.ker (convTwistedCommutator σ b)) := by
  have : Module.Finite L (WithConv (C →ₗ[K] L)) :=
    .equiv (WithConv.linearEquiv L (C →ₗ[K] L)).symm
  let B := Module.Basis.ofVectorSpace K (LinearMap.ker (convTwistedCommutator σ b))
  have := (linearIndependent_coe_ker_convTwistedCommutator hσ hb B.linearIndependent).finite
  exact .of_basis B

omit [Coalgebra K C] in
/-- Evaluation at `c`, as a linear map. -/
private noncomputable def convEval (c : C) : WithConv (C →ₗ[K] L) →ₗ[K] L :=
  LinearMap.applyₗ c ∘ₗ (WithConv.linearEquiv K (C →ₗ[K] L)).toLinearMap

/-- Taking linear maps `v` with `v * b = b * σ(v)` commutes with the flat base change from `K` to
`A`: a solution `g` with values in `A ⊗[K] L` comes from a tensor in `A ⊗[K] ker`. -/
private theorem exists_forall_eq_lTensor_convEval [Module.Finite K C] {A : Type*} [Ring A]
    [Algebra K A] {b : WithConv (C →ₗ[K] L)} {g : WithConv (C →ₗ[K] A ⊗[K] L)}
    (hg : g * Algebra.TensorProduct.includeRight.convPostcomp b =
      Algebra.TensorProduct.includeRight.convPostcomp b *
        (Algebra.TensorProduct.map (.id K A) σ).convPostcomp g) :
    ∃ t : A ⊗[K] LinearMap.ker (convTwistedCommutator σ b), ∀ c,
      g c = (convEval c ∘ₗ (LinearMap.ker (convTwistedCommutator σ b)).subtype).lTensor A t := by
  let Φ : A ⊗[K] WithConv (C →ₗ[K] L) ≃ₗ[K] WithConv (C →ₗ[K] A ⊗[K] L) :=
    (WithConv.linearEquiv K (C →ₗ[K] L)).lTensor A ≪≫ₗ
      lTensorHomEquivHomLTensor K C A L ≪≫ₗ (WithConv.linearEquiv K _).symm
  have hΦ (a : A) (v : WithConv (C →ₗ[K] L)) (c : C) : Φ (a ⊗ₜ v) c = a ⊗ₜ[K] v c := by
    simp [Φ]
  have hΦ' (t : A ⊗[K] WithConv (C →ₗ[K] L)) (c : C) : Φ t c = (convEval c).lTensor A t := by
    induction t with
    | tmul a v => simp [hΦ, convEval]
    | add s t hs ht => simp [← hs, ← ht]
  have hδ (t : A ⊗[K] WithConv (C →ₗ[K] L)) : Φ ((convTwistedCommutator σ b).lTensor A t) =
      Φ t * Algebra.TensorProduct.includeRight.convPostcomp b -
      Algebra.TensorProduct.includeRight.convPostcomp b *
        (Algebra.TensorProduct.map (AlgHom.id K A) σ).convPostcomp (Φ t) := by
    induction t with
    | tmul a v =>
      ext c
      let 𝓡 := Coalgebra.Repr.arbitrary K c
      simp [hΦ, convTwistedCommutator_apply, 𝓡.convMul_apply, TensorProduct.tmul_sub,
        TensorProduct.tmul_sum]
    | add s t hs ht =>
      simp only [map_add, hs, ht, add_mul, mul_add]
      abel
  obtain ⟨t, rfl⟩ := Φ.surjective g
  have ht : (convTwistedCommutator σ b).lTensor A t = 0 := by
    rw [← Φ.map_eq_zero_iff, hδ, hg, sub_self]
  rw [← TensorProduct.AlgebraTensorModule.coe_lTensor (A := K), ← LinearMap.mem_ker,
    Module.Flat.ker_lTensor_eq] at ht
  obtain ⟨s, rfl⟩ := ht
  exact ⟨s, fun c ↦ by
    rw [hΦ', LinearMap.lTensor_comp, LinearMap.comp_apply,
      TensorProduct.AlgebraTensorModule.coe_lTensor]⟩

variable (σ) in
/-- **The solutions of `g * b = b * σ(g)` on a finite-dimensional coalgebra.** Suppose that the
elements of `L` fixed by `σ` lie in `K`, and let `b : C → L` be a linear map that is invertible for
the convolution product. There are finitely many functions `d₁, …, dₙ : C → L`, linearly independent
over `L`, such that for every `K`-algebra `A` each linear map `g : C → A ⊗[K] L` with
`g * b = b * σ(g)` is `∑ aⱼ ⊗ dⱼ` for some `aⱼ ∈ A`. -/
theorem exists_linearIndependent_forall_exists_sum_tmul_of_isUnit [Module.Finite K C]
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L)) {b : WithConv (C →ₗ[K] L)}
    (hb : IsUnit b) :
    ∃ (n : ℕ) (d : Fin n → C → L), LinearIndependent L d ∧
      ∀ (A : Type w) [Ring A] [Algebra K A] (g : WithConv (C →ₗ[K] A ⊗[K] L)),
        g * Algebra.TensorProduct.includeRight.convPostcomp b =
          Algebra.TensorProduct.includeRight.convPostcomp b *
            (Algebra.TensorProduct.map (.id K A) σ).convPostcomp g →
        ∃ a : Fin n → A, ∀ c, g c = ∑ j, a j ⊗ₜ[K] d j c := by
  have := finite_ker_convTwistedCommutator hσ hb
  let B := Module.finBasis K (LinearMap.ker (convTwistedCommutator σ b))
  let toFun : WithConv (C →ₗ[K] L) →ₗ[L] C → L :=
    LinearMap.ltoFun K C L L ∘ₗ (WithConv.linearEquiv L (C →ₗ[K] L)).toLinearMap
  refine ⟨_, fun j c ↦ (B j).val c, ?_, fun A _ _ g hg ↦ ?_⟩
  · exact (linearIndependent_coe_ker_convTwistedCommutator hσ hb B.linearIndependent).map'
      toFun (LinearMap.ker_eq_bot.2 fun v w h ↦ WithConv.ext (DFunLike.coe_injective h))
  obtain ⟨t, ht⟩ := exists_forall_eq_lTensor_convEval hg
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_right B t
  exact ⟨a, fun c ↦ by simp [ht, Finsupp.sum_fintype, convEval]⟩

end AlgHom
