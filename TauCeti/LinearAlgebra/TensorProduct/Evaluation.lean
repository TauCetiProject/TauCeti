/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Evaluation on tensor products

For modules `M` and `N` over a commutative semiring `R`, the evaluation `M ⊗ Hom(M, N) → N` is the
linear map `m ⊗ ℓ ↦ ℓ m`. This file shows that the evaluation is additive in a split exact sequence
`A → B → C`. The evaluation of `B` is the sum of the evaluations of `A` and `C` at compatible
elements.

Tensors of module maps can also be evaluated on pure tensors by evaluating one factor at a
time. For a finitely generated source, equivariant maps into a tensor product with a projective
second factor are obtained by tensoring module maps and evaluating.

## Main statements

* `TensorProduct.uncurry_flip_add_uncurry_flip`: the additivity of the evaluation.
* `TensorProduct.homTensorHomMap_map_restrictScalars_tmul`: on a pure input, a tensor of
  maps over two semirings can be evaluated one factor at a time.
* `AddMonoidHom.exists_rTensor_apply_of_finite`: evaluation produces every equivariant map into
  a tensor product with a projective second factor.
-/

public section

namespace TensorProduct

/-- Evaluating a tensor of maps on a pure tensor after restricting both maps to `k` agrees
with tensoring the two evaluation maps successively. -/
theorem homTensorHomMap_map_restrictScalars_tmul
    {k A B M N P Q : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [AddCommMonoid M] [Module k M] [Module A M]
    [AddCommMonoid P] [Module k P] [Module A P] [SMulCommClass A k P]
    [AddCommMonoid N] [Module k N] [Module B N]
    [AddCommMonoid Q] [Module k Q] [Module B Q] [SMulCommClass B k Q]
    [LinearMap.CompatibleSMul M P k A] [LinearMap.CompatibleSMul N Q k B]
    (t : (M →ₗ[A] P) ⊗[k] (N →ₗ[B] Q)) (m : M) (n : N) :
    homTensorHomMap (.id k) M N P Q
        (map (LinearMap.restrictScalarsₗ k A M P k) (LinearMap.restrictScalarsₗ k B N Q k) t)
        (m ⊗ₜ[k] n) =
      (LinearMap.applyₗ' (R := B) (M₂ := Q) k n).lTensor P
        ((LinearMap.applyₗ' (R := A) (M₂ := P) k m).rTensor (N →ₗ[B] Q) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    simp only [map_tmul, homTensorHomMap_apply, LinearMap.restrictScalarsₗ_apply,
      LinearMap.restrictScalars_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.applyₗ'_apply_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

variable {R A B C N : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [AddCommMonoid C] [AddCommMonoid N] [Module R A] [Module R B] [Module R C] [Module R N]

/-- Let `f : A → B` and `g : B → C` be linear maps with a retraction `r` of `f` and a section `s` of
`g` such that `f r + s g = 1`. If `u` in `B ⊗ Hom(B, N)`, `v` in `A ⊗ Hom(A, N)` and `w` in
`C ⊗ Hom(C, N)` are compatible in `B ⊗ Hom(A, N)` and in `C ⊗ Hom(B, N)`, then the evaluation of `u`
is the sum of those of `w` and `v`. -/
theorem uncurry_flip_add_uncurry_flip {f : A →ₗ[R] B} {g : B →ₗ[R] C} {r : B →ₗ[R] A}
    {s : C →ₗ[R] B} (hrf : Function.LeftInverse r f) (hgs : Function.RightInverse s g)
    (hrs : ∀ b, f (r b) + s (g b) = b) {u : TensorProduct R B (B →ₗ[R] N)}
    {v : TensorProduct R A (A →ₗ[R] N)} {w : TensorProduct R C (C →ₗ[R] N)}
    (hv : f.rTensor (A →ₗ[R] N) v = (LinearMap.lcomp R N f).lTensor B u)
    (hw : (LinearMap.lcomp R N g).lTensor C w = g.rTensor (B →ₗ[R] N) u) :
    uncurry (.id R) C (C →ₗ[R] N) N LinearMap.id.flip w +
        uncurry (.id R) A (A →ₗ[R] N) N LinearMap.id.flip v =
      uncurry (.id R) B (B →ₗ[R] N) N LinearMap.id.flip u := by
  have key : uncurry (.id R) C (C →ₗ[R] N) N LinearMap.id.flip ∘ₗ
          (LinearMap.lcomp R N s).lTensor C ∘ₗ g.rTensor (B →ₗ[R] N) +
        uncurry (.id R) A (A →ₗ[R] N) N LinearMap.id.flip ∘ₗ
          r.rTensor (A →ₗ[R] N) ∘ₗ (LinearMap.lcomp R N f).lTensor B =
      uncurry (.id R) B (B →ₗ[R] N) N LinearMap.id.flip :=
    ext' fun b ℓ ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, uncurry_apply, LinearMap.flip_apply, LinearMap.id_apply,
        LinearMap.lcomp_apply]
      rw [← map_add, add_comm, hrs]
  have h₁ : r.rTensor (A →ₗ[R] N) (f.rTensor (A →ₗ[R] N) v) = v := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show r ∘ₗ f = LinearMap.id from LinearMap.ext hrf, LinearMap.rTensor_id, LinearMap.id_apply]
  have h₂ : (LinearMap.lcomp R N s).lTensor C ((LinearMap.lcomp R N g).lTensor C w) = w := by
    have h : LinearMap.lcomp R N s ∘ₗ LinearMap.lcomp R N g = LinearMap.id :=
      LinearMap.lcomp_comp_lcomp_eq_id (LinearMap.ext hgs)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h, LinearMap.lTensor_id,
      LinearMap.id_apply]
  rw [← key]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ← hv, ← hw, h₁, h₂]

end TensorProduct

namespace AddMonoidHom

open TensorProduct LinearMap

variable {k A M P Y : Type*} [CommSemiring k] [Semiring A]
  [AddCommMonoid M] [Module A M]
  [AddCommMonoid P] [Module k P] [Module A P] [SMulCommClass A k P]
  [AddCommMonoid Y] [Module k Y] [Module.Finite A M]

private theorem exists_rTensor_apply_of_finite_of_free [Module.Free k Y]
    (u : M →+ P ⊗[k] Y)
    (h : ∀ (a : A) m, u (a • m) = (DistribSMul.toLinearMap k P a).rTensor Y (u m)) :
    ∃ t : (M →ₗ[A] P) ⊗[k] Y, ∀ m : M,
      ((applyₗ' (R := A) (M := M) (M₂ := P) k m).rTensor Y) t = u m := by
  classical
  let b := Module.Free.chooseBasis k Y
  let e := equivFinsuppOfBasisRight (M := P) b
  let v : M →ₗ[A] _ →₀ P :=
    { toFun := fun m ↦ e (u m)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun a m ↦ Finsupp.ext fun i ↦ by
        simp only [RingHom.id_apply, _root_.smul_apply, e,
          equivFinsuppOfBasisRight_apply_eq_tensorComponent, h, tensorComponent_rTensor,
          DistribSMul.toLinearMap_apply] }
  obtain ⟨f, hf⟩ := (finsuppLinearMap_bijective_of_moduleFinite (R := A) (M := M)
    (N := P) (ι := _) k).surjective v
  refine ⟨(equivFinsuppOfBasisRight b).symm f, fun m ↦ e.injective (Finsupp.ext fun i ↦ ?_)⟩
  dsimp only [e]
  rw [equivFinsuppOfBasisRight_apply_eq_tensorComponent, tensorComponent_rTensor,
    ← equivFinsuppOfBasisRight_apply_eq_tensorComponent, LinearEquiv.apply_symm_apply,
    applyₗ'_apply_apply]
  simpa only [finsuppLinearMap_apply_apply_apply, v, LinearMap.coe_mk, AddHom.coe_mk] using
    DFunLike.congr_fun (LinearMap.congr_fun hf m) i

/-- An additive map from a finitely generated `A`-module into `P ⊗[k] Y` that intertwines the
`A`-action on the source with the action on the first factor is a finite sum of `A`-linear maps
tensored with vectors when `Y` is projective over `k`. The source needs no `k`-module structure. -/
theorem exists_rTensor_apply_of_finite [Module.Projective k Y]
    (u : M →+ P ⊗[k] Y)
    (h : ∀ (a : A) m, u (a • m) = (DistribSMul.toLinearMap k P a).rTensor Y (u m)) :
    ∃ t : (M →ₗ[A] P) ⊗[k] Y, ∀ m : M,
      ((applyₗ' (R := A) (M := M) (M₂ := P) k m).rTensor Y) t = u m := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective k Y›
  obtain ⟨t, ht⟩ := exists_rTensor_apply_of_finite_of_free (A := A)
    ((s.lTensor P).toAddMonoidHom.comp u) (by
      intro a m
      simp only [AddMonoidHom.comp_apply, toAddMonoidHom_coe, h, lTensor_rTensor_comm])
  refine ⟨(Finsupp.linearCombination k (_root_.id : Y → Y)).lTensor _ t, fun m ↦ ?_⟩
  rw [← lTensor_rTensor_comm, ht, AddMonoidHom.comp_apply, toAddMonoidHom_coe,
    ← lTensor_comp_apply, hs, lTensor_id_apply]

end AddMonoidHom
