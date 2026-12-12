/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import TauCeti.Algebra.Category.GradedModuleCat.Projective
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Extending a projective graded module from its fibre

For a nonnegatively graded augmented algebra whose augmentation removes the positive-degree
part, a bounded-below projective graded module is extended from its fibre, provided that
fibre is projective over the coefficient ring. A homogeneous section of the fibre map
induces the isomorphism by scalar extension.

The construction uses the isomorphism criterion of `GradedModuleCat.Reduction` and
`InternalGrading.homogeneousPart` to choose a homogeneous section. All coefficient rings are
commutative; neither freeness nor a field hypothesis is required.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory DirectSum

namespace TauCeti.InternalGrading

universe u

variable {k A M Q : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  (G : InternalGrading k M ℤ) (H : InternalGrading k Q ℤ)
  [SetLike.GradedSMul 𝒜 G.piece]

omit [GradedAlgebra 𝒜] in
/-- After removing its constant tensor, an element of the scalar extension belongs to the
positive-degree action. The constant tensor is computed through the fibre map. -/
theorem sub_one_tmul_liftBaseChange_mem_positive
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (σ : Q →ₗ[k] M)
    (hqσ : q.comp σ = LinearMap.id)
    (hqa : ∀ a x, q (a • x) = ε a • q x)
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (z : A ⊗[k] Q) :
    z - 1 ⊗ₜ[k] q (σ.liftBaseChange A z) ∈
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k (A ⊗[k] Q)) := by
  have hqs (x : Q) : q (σ x) = x := LinearMap.congr_fun hqσ x
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.liftBaseChange_tmul, hqa, hqs, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← TensorProduct.sub_tmul]
    have hm := Submodule.smul_mem_smul (hε a)
      (Submodule.mem_top (x := (1 : A) ⊗ₜ[k] x))
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hm
  | add x y hx hy => simpa only [map_add, TensorProduct.tmul_add, add_sub_add_comm] using
      Submodule.add_mem _ hx hy

/-- A homogeneous section of a fibre map extends to an isomorphism onto a projective module.
The augmentation removes precisely the positive-degree scalar part; the fibre map has kernel
`A₊ M` and is compatible with the augmentation action. -/
theorem bijective_liftBaseChange_of_fibre [Module.Projective A M]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (σ : Q →ₗ[k] M)
    (hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0)
    (hqσ : q.comp σ = LinearMap.id)
    (hqa : ∀ a x, q (a • x) = ε a • q x)
    (hqker : LinearMap.ker q =
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (bM bQ : ℤ)
    (hM : ∀ p < bM, G.piece p = ⊥) (hQ : ∀ p < bQ, H.piece p = ⊥) :
    Function.Bijective (σ.liftBaseChange A) := by
  let GA := ofDecomposition 𝒜
  let T := GA.tensorProduct H
  let : SetLike.GradedSMul 𝒜 T.piece := ⟨fun {i j} a z ha hz => by
    have hmul : LinearMap.IsHomogeneous (Algebra.lsmul k k A a) GA.piece GA.piece i :=
      LinearMap.isHomogeneous_def.mpr fun p c hc => by
        simpa only [GA, Algebra.lsmul_apply, smul_eq_mul, ofDecomposition_piece, add_comm]
          using SetLike.GradedMul.mul_mem ha
            (by simpa only [GA, ofDecomposition_piece] using hc)
    simpa only [T, vadd_eq_add, add_comm,
      TensorProduct.AlgebraTensorModule.smul_eq_lsmul_rTensor] using
      (hmul.rTensor H).map_mem hz⟩
  let X : GradedModuleCat 𝒜 := { carrier := A ⊗[k] Q, grading := T }
  let Y : GradedModuleCat 𝒜 := { carrier := M, grading := G }
  let f : X ⟶ Y := GradedModuleCat.ofHom (σ.liftBaseChange A)
    (hσ.liftBaseChange (𝒜 := 𝒜))
  have hX : ∀ p < bQ, T.piece p = ⊥ := by
    refine fun d hd => bot_unique (GA.tensorProduct_piece_le_of_add_eq H ?_)
    intro p r hpr a ha x hx
    by_cases hp : p < 0
    · have ha0 : a = 0 := by simpa [GA, ofDecomposition_piece, h𝒜 p hp] using ha
      simp [ha0]
    · have hx0 : x = 0 := by simpa [hQ r (by omega)] using hx
      simp [hx0]
  have hqs (x : Q) : q (σ x) = x := LinearMap.congr_fun hqσ x
  have hf : Function.Bijective (GradedModuleCat.positiveReduction f) := by
    constructor
    · refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun z hz => ?_)
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      have hz' : σ.liftBaseChange A z ∈ LinearMap.ker q := by
        rw [hqker]
        exact (Submodule.Quotient.mk_eq_zero _).mp (by
          simpa only [LinearMap.mem_ker, Submodule.mkQ_apply,
            GradedModuleCat.positiveReduction_mk, f, GradedModuleCat.hom_ofHom] using hz)
      have hz0 : q (σ.liftBaseChange A z) = 0 := LinearMap.mem_ker.mp hz'
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      simpa only [hz0, TensorProduct.tmul_zero, sub_zero] using
        sub_one_tmul_liftBaseChange_mem_positive 𝒜 ε q σ hqσ hqa hε z
    · intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      refine ⟨Submodule.Quotient.mk ((1 : A) ⊗ₜ[k] q y), ?_⟩
      rw [GradedModuleCat.positiveReduction_mk]
      apply (Submodule.Quotient.eq _).mpr
      rw [← hqker]
      simp only [LinearMap.mem_ker, map_sub]
      dsimp only [f, GradedModuleCat.hom_ofHom]
      rw [LinearMap.liftBaseChange_tmul, one_smul, hqs, sub_self]
  have : CategoryTheory.Projective Y := GradedModuleCat.projective_of_module_projective Y
  have : IsIso f := GradedModuleCat.isIso_of_bijective_positiveReduction hX hM f hf
  exact (GradedModuleCat.isIso_iff_bijective f).mp inferInstance

/-- A bounded-below projective graded module is a scalar extension of its projective fibre.
The equivalence preserves total degree and induces the identity on the fibre. The fibre is
specified by a surjective homogeneous map with kernel the positive-degree action. -/
theorem exists_tensorProduct_equiv_of_projective_fibre
    [Module.Projective A M] [Module.Projective k Q]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q)
    (hq : LinearMap.IsHomogeneous q G.piece H.piece 0)
    (hsurj : Function.Surjective q)
    (hqa : ∀ a x, q (a • x) = ε a • q x)
    (hqker : LinearMap.ker q =
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
    (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (bM bQ : ℤ)
    (hM : ∀ p < bM, G.piece p = ⊥) (hQ : ∀ p < bQ, H.piece p = ⊥) :
    ∃ e : A ⊗[k] Q ≃ₗ[A] M,
      LinearMap.IsHomogeneous e.toLinearMap
        ((ofDecomposition 𝒜).tensorProduct H).piece G.piece 0 ∧
      ∀ x, q (e (1 ⊗ₜ[k] x)) = x := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let σ := H.homogeneousPart G s 0
  have hσ : LinearMap.IsHomogeneous σ H.piece G.piece 0 :=
    H.isHomogeneous_homogeneousPart G s 0
  have hqσ : q.comp σ = LinearMap.id := by
    rw [H.comp_homogeneousPart G H s 0 hq, hs]
    exact H.homogeneousPart_eq_self H LinearMap.id 0 (LinearMap.isHomogeneous_id H.piece)
  let e := LinearEquiv.ofBijective (σ.liftBaseChange A)
    (bijective_liftBaseChange_of_fibre 𝒜 G H ε q σ hσ hqσ hqa hqker hε h𝒜 bM bQ hM hQ)
  refine ⟨e, hσ.liftBaseChange (𝒜 := 𝒜), fun x => ?_⟩
  simpa only [e, LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul,
    LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hqσ x

end TauCeti.InternalGrading
