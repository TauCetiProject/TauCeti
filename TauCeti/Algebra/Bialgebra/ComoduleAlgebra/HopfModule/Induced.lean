/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Relative Hopf modules induced from the base of a Hopf–Galois extension

Let `A` be a comodule algebra over a bialgebra `H`, and let `B` be a commutative algebra that acts
on `A` by coinvariants. For a `B`-module `M`, the `A`-module `A ⊗[B] M` is a relative Hopf module
with the coaction `a ⊗ m ↦ (a₀ ⊗ m) ⊗ a₁`. Geometrically, it is the pullback of a quasi-coherent
module along the invariant morphism `Spec A → Spec B`, with its canonical equivariant structure.

Let `H` be a commutative Hopf algebra and let `A` be commutative. If `A` is faithfully flat over `B`
and the Galois map of `A` is bijective, then `m ↦ 1 ⊗ m` is an isomorphism from `M` onto the
coinvariants of `A ⊗[B] M`. Together with
`TauCeti.IsRelativeHopfModule.baseChangeCoinvariantsEquiv`,
this gives both isomorphisms of the descent of modules along the torsor `Spec A → Spec B`.

The proof uses the other isomorphism. For `N = A ⊗[B] M`, the composite
`A ⊗[B] M → A ⊗[B] N^{co H} ≃ N` is the identity. So `M → N^{co H}` is bijective after the
faithfully flat base change to `A`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.inducedCoact`, `TauCeti.IsRelativeHopfModule.inducedComodule`:
  the coaction on `A ⊗[B] M` and the comodule structure that it defines.
* `TauCeti.IsRelativeHopfModule.coinvariantsInducedEquiv`: the isomorphism
  `M ≃ₗ[B] (A ⊗[B] M)^{co H}`.

## Main results

* `TauCeti.IsRelativeHopfModule.induced`: `A ⊗[B] M` is a relative Hopf module.
* `TauCeti.IsRelativeHopfModule.inducedCoact_lTensor`: a `B`-linear map `M → M'` induces a map
  `A ⊗[B] M → A ⊗[B] M'` that respects the coactions.

## References

* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195, Theorem I.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS, 1993, Theorem 8.5.6.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact)

section Semiring

variable {R H A B : Type*} (M : Type*) {M' : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring B] [Algebra R B] [Algebra B A] [IsScalarTower R B A]
  [AddCommMonoid M] [Module B M] [AddCommMonoid M'] [Module B M']
  (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A)

/-- The coaction `a ⊗ m ↦ (a₀ ⊗ m) ⊗ a₁` on `A ⊗[B] M`, for an algebra `B` acting on `A` by
coinvariants. -/
noncomputable def inducedCoact : A ⊗[B] M →ₗ[R] (A ⊗[B] M) ⊗[R] H :=
  ((TensorProduct.AlgebraTensorModule.rightComm B R B A H M).toLinearMap ∘ₗ
    (coactLinearMap B A hB).rTensor M).restrictScalars R

/-- The coaction of `a ⊗ m` is the image of the coaction of `a` under the map `a' ↦ a' ⊗ m`. -/
@[simp]
theorem inducedCoact_tmul (a : A) (m : M) :
    inducedCoact M hB (a ⊗ₜ[B] m) =
      (((TensorProduct.mk B A M).flip m).restrictScalars R).rTensor H
        (coact (R := R) (C := H) a) := by
  simp only [inducedCoact, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, coactLinearMap_apply, LinearEquiv.coe_toLinearMap]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a h => simp

/-- The comodule structure on `A ⊗[B] M` with the coaction `a ⊗ m ↦ (a₀ ⊗ m) ⊗ a₁`. It depends on
the proof that `B` acts by coinvariants, so it is not a global instance. -/
@[implicit_reducible]
noncomputable def inducedComodule : Comodule R H (A ⊗[B] M) where
  coact := inducedCoact M hB
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      -- The map `a ↦ a ⊗ m` respects the coactions, so the identity for `A` gives the claim.
      let φ : A →ₗ[R] A ⊗[B] M := ((TensorProduct.mk B A M).flip m).restrictScalars R
      have hφ : inducedCoact M hB ∘ₗ φ = φ.rTensor H ∘ₗ coact (R := R) (C := H) :=
        LinearMap.ext fun a ↦ inducedCoact_tmul M hB a m
      have hassoc (w : (A ⊗[R] H) ⊗[R] H) :
          TensorProduct.assoc R (A ⊗[B] M) H H ((φ.rTensor H).rTensor H w) =
            φ.rTensor (H ⊗[R] H) (TensorProduct.assoc R A H H w) := by
        simp [LinearMap.rTensor_tensor]
      have hcomul (z : A ⊗[R] H) : φ.rTensor (H ⊗[R] H) (Coalgebra.comul.lTensor A z) =
          Coalgebra.comul.lTensor (A ⊗[B] M) (φ.rTensor H z) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          LinearMap.lTensor_comp_rTensor]
      have hA := congrArg (φ.rTensor (H ⊗[R] H))
        (LinearMap.congr_fun (Comodule.coassoc (R := R) (C := H) (M := A)) a)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hA ⊢
      rw [inducedCoact_tmul, ← LinearMap.rTensor_comp_apply, hφ, LinearMap.rTensor_comp_apply,
        hassoc, hA]
      exact hcomul _
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m =>
      have hA := LinearMap.congr_fun
        (Comodule.lTensor_counit_comp_coact (R := R) (C := H) (M := A)) a
      rw [LinearMap.comp_apply] at hA ⊢
      rw [inducedCoact_tmul, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hA]
      simp

/-- The coaction of `TauCeti.IsRelativeHopfModule.inducedComodule` is
`TauCeti.IsRelativeHopfModule.inducedCoact`. -/
@[simp]
theorem coact_inducedComodule (x : A ⊗[B] M) :
    letI := inducedComodule M hB
    coact (R := R) (C := H) x = inducedCoact M hB x :=
  (rfl)

/-- The `A`-module `A ⊗[B] M`, with the coaction `a ⊗ m ↦ (a₀ ⊗ m) ⊗ a₁`, is a relative Hopf
module. -/
theorem induced :
    letI := inducedComodule M hB
    IsRelativeHopfModule R H A (A ⊗[B] M) := by
  let _ := inducedComodule M hB
  refine ⟨fun a x ↦ ?_⟩
  induction x with
  | add x y hx hy => simp only [smul_add, map_add, TensorProduct.tmul_add, hx, hy]
  | tmul a' m =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, Comodule.tensorCoact_tmul,
      coact_inducedComodule, inducedCoact_tmul, ComoduleAlgebra.coact_mul]
    induction coact (R := R) (C := H) a with
    | add u v hu hv => simp only [add_mul, TensorProduct.add_tmul, map_add, hu, hv]
    | tmul a h =>
      induction coact (R := R) (C := H) a' with
      | add u v hu hv => simp only [mul_add, TensorProduct.tmul_add, map_add, hu, hv]
      | tmul a' h' => simp [TensorProduct.smul_tmul']

variable {M} in
/-- A `B`-linear map `f : M → M'` induces a map `A ⊗[B] M → A ⊗[B] M'` that respects the
coactions. -/
theorem inducedCoact_lTensor (f : M →ₗ[B] M') (x : A ⊗[B] M) :
    inducedCoact M' hB (f.lTensor A x) =
      ((f.lTensor A).restrictScalars R).rTensor H (inducedCoact M hB x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    -- `f` commutes with the maps `a ↦ a ⊗ m` and `a ↦ a ⊗ f m`.
    have h : ((TensorProduct.mk B A M').flip (f m)).restrictScalars R =
        (f.lTensor A).restrictScalars R ∘ₗ ((TensorProduct.mk B A M).flip m).restrictScalars R :=
      LinearMap.ext fun a ↦ (LinearMap.lTensor_tmul A f a m).symm
    rw [LinearMap.lTensor_tmul, inducedCoact_tmul, inducedCoact_tmul, h,
      LinearMap.rTensor_comp_apply]

/-- The elements `1 ⊗ m` of `A ⊗[B] M` are coinvariant. -/
theorem one_tmul_mem_coinvariants (m : M) :
    letI := inducedComodule M hB
    haveI := induced M hB
    (1 : A) ⊗ₜ[B] m ∈ coinvariants B (A ⊗[B] M) hB := by
  let _ := inducedComodule M hB
  have := induced M hB
  rw [mem_coinvariants, coact_inducedComodule, inducedCoact_tmul, ComoduleAlgebra.coact_one]
  simp [Algebra.TensorProduct.one_def]

end Semiring

section Descent

variable {R H A B : Type*} (M : Type*) [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup M] [Module B M]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A}

/-- **Descent along a faithfully flat Hopf–Galois extension.** If `A` is faithfully flat over an
algebra `B` acting by coinvariants and the Galois map `A ⊗[B] A → A ⊗[R] H` is bijective, then
`m ↦ 1 ⊗ m` is an isomorphism from a `B`-module `M` onto the coinvariants of `A ⊗[B] M`. -/
noncomputable def coinvariantsInducedEquiv
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB)) :
    letI := inducedComodule M hB
    haveI := induced M hB
    M ≃ₗ[B] coinvariants B (A ⊗[B] M) hB :=
  letI := inducedComodule M hB
  haveI := induced M hB
  LinearEquiv.ofBijective
    ((TensorProduct.mk B A M 1).codRestrict (coinvariants B (A ⊗[B] M) hB)
      (one_tmul_mem_coinvariants M hB)) <| by
    -- After the base change to `A`, this map is a section of the other descent isomorphism.
    set η := (TensorProduct.mk B A M 1).codRestrict (coinvariants B (A ⊗[B] M) hB)
      (one_tmul_mem_coinvariants M hB)
    have hη (m : M) : (η m : A ⊗[B] M) = 1 ⊗ₜ m := LinearMap.codRestrict_apply _ _ m
    have h : baseChangeCoinvariantsEquiv hβ ∘ η.lTensor A = id := by
      funext x
      induction x with
      | add x y hx hy => simp_all
      | tmul a m =>
        rw [Function.comp_apply, LinearMap.lTensor_tmul, baseChangeCoinvariantsEquiv_tmul, hη,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, id_eq]
    have hbij : Function.Bijective (η.lTensor A) := by
      rw [← Function.Bijective.of_comp_iff' (baseChangeCoinvariantsEquiv hβ).bijective, h]
      exact Function.bijective_id
    -- The lemma on faithfully flat modules needs an additive group.
    let : AddCommGroup (coinvariants B (A ⊗[B] M) hB) := Module.addCommMonoidToAddCommGroup B
    exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective B A η).1 hbij

/-- The isomorphism `TauCeti.IsRelativeHopfModule.coinvariantsInducedEquiv` is `m ↦ 1 ⊗ m`. -/
@[simp]
theorem coe_coinvariantsInducedEquiv (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB))
    (m : M) : (coinvariantsInducedEquiv M hβ m : A ⊗[B] M) = 1 ⊗ₜ m :=
  (rfl)

end Descent

end TauCeti.IsRelativeHopfModule
