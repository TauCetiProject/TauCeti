/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Cohomology.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv

/-!
# Frobenius cohomology of internal homs

Let `σ` be a ring automorphism of a commutative ring `R`, and let `N` and `M` be linearized
Frobenius modules over `(R, σ)` with invertible Frobenius maps `Φ_N` and `Φ_M`. The `R`-linear maps
`N →ₗ[R] M` carry the difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f`, linear over the fixed ring
`R^{σ = 1}`.

When `N` is finite projective over `R`, the canonical isomorphism `N^∨ ⊗ M ≃ Hom_R(N, M)`
(`dualTensorHomEquiv`) carries the operator `F^∨ ⊗ F - 1` of the Frobenius module `N.dual ⊗ M`
to this difference operator, so it identifies the kernel and cokernel of the two operators.

## Main definitions

* `TauCeti.FrobeniusModuleCat.homFrobeniusSubOne`: the difference operator
  `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `N →ₗ[R] M`, natural in `M`
  (`TauCeti.FrobeniusModuleCat.comp_homFrobeniusSubOne`).
* `TauCeti.FrobeniusModuleCat.dualTensorHomLinearEquiv`: Mathlib's `dualTensorHomEquiv`, typed on
  the underlying module of `N.dual ⊗ M`.
* `TauCeti.FrobeniusModuleCat.dualTensorEquivKerHom`: `ker (F^∨ ⊗ F - 1) ≃ ker homFrobeniusSubOne`.
* `TauCeti.FrobeniusModuleCat.dualTensorEquivCokerHom`: the corresponding isomorphism of cokernels.

## Main results

* `TauCeti.FrobeniusModuleCat.homFrobeniusSubOne_hom_eq_zero`: the operator vanishes on the
  underlying map of a morphism.
* `TauCeti.FrobeniusModuleCat.toMatrix_homFrobeniusSubOne`: in finite bases with system matrices
  `A_N` and `A_M`, `homFrobeniusSubOne N M` acts on matrices by `X ↦ A_M⁻¹ σ(X) A_N - X`.
* `TauCeti.FrobeniusModuleCat.dualTensorHomLinearEquiv_frobeniusSubOne`:
  `dualTensorHomLinearEquiv` intertwines `(N.dual ⊗ M).frobeniusSubOne` with
  `homFrobeniusSubOne N M`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Appendix A.7.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R] {σ : R ≃+* R}

section HomDiff

/-- The difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `R`-linear maps `N →ₗ[R] M`. -/
def homFrobeniusSubOne (N M : FrobeniusModuleCat (σ : R →+* R)) :
    (N.carrier →ₗ[R] M.carrier) →ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      (N.carrier →ₗ[R] M.carrier) where
  toFun f :=
    { toFun := fun n ↦ M.frobenius (f (N.frobeniusEquiv.symm n)) - f n
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun r n ↦ by
        rw [RingHom.id_apply]
        have hr : (σ : R →+* R) (σ.symm r) = r := σ.apply_symm_apply r
        have hsm : N.frobeniusEquiv.symm (r • n) = σ.symm r • N.frobeniusEquiv.symm n :=
          N.frobeniusEquiv.symm.map_smulₛₗ r n
        rw [hsm, LinearMap.map_smul, LinearMap.map_smulₛₗ, hr, LinearMap.map_smul, smul_sub] }
  map_add' f g := LinearMap.ext fun n ↦ by
    -- Evaluate the bundled maps on `n`.
    change M.frobenius (f (N.frobeniusEquiv.symm n) + g (N.frobeniusEquiv.symm n)) - (f n + g n) =
      (M.frobenius (f (N.frobeniusEquiv.symm n)) - f n) +
        (M.frobenius (g (N.frobeniusEquiv.symm n)) - g n)
    rw [map_add]
    abel
  map_smul' c f := LinearMap.ext fun n ↦ by
    have hc : (σ : R →+* R) (c : R) = c := c.prop
    -- Evaluate the bundled maps on `n`; a fixed scalar acts through its coercion to `R`.
    change M.frobenius ((c : R) • f (N.frobeniusEquiv.symm n)) - (c : R) • f n =
      (c : R) • (M.frobenius (f (N.frobeniusEquiv.symm n)) - f n)
    rw [LinearMap.map_smulₛₗ, hc, smul_sub]

@[simp]
theorem homFrobeniusSubOne_apply {N M : FrobeniusModuleCat (σ : R →+* R)}
    (f : N.carrier →ₗ[R] M.carrier) (n : N.carrier) :
    homFrobeniusSubOne N M f n = M.frobenius (f (N.frobeniusEquiv.symm n)) - f n :=
  (rfl)

/-- `homFrobeniusSubOne` commutes with composition by a morphism of Frobenius modules. -/
theorem comp_homFrobeniusSubOne {N M M' : FrobeniusModuleCat (σ : R →+* R)} (f : M ⟶ M')
    (g : N.carrier →ₗ[R] M.carrier) :
    f.hom.f.hom ∘ₗ homFrobeniusSubOne N M g = homFrobeniusSubOne N M' (f.hom.f.hom ∘ₗ g) := by
  ext n
  rw [LinearMap.comp_apply, homFrobeniusSubOne_apply, homFrobeniusSubOne_apply, map_sub,
    LinearMap.comp_apply, LinearMap.comp_apply, map_frobenius]

/-- The difference operator vanishes on the underlying linear map of a morphism. -/
@[simp]
theorem homFrobeniusSubOne_hom_eq_zero {N M : FrobeniusModuleCat (σ : R →+* R)} (f : N ⟶ M) :
    homFrobeniusSubOne N M f.hom.f.hom = 0 := by
  ext n
  have h := map_frobenius f (N.frobeniusEquiv.symm n)
  rw [frobenius_frobeniusEquiv_symm] at h
  rw [homFrobeniusSubOne_apply, LinearMap.zero_apply, sub_eq_zero]
  exact h.symm

section Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N M : FrobeniusModuleCat (σ : R →+* R)} (b : Module.Basis ι R N.carrier)
  (c : Module.Basis κ R M.carrier)

/-- In finite bases `b` of `N` and `c` of `M`, with system matrices `A_N` and `A_M`, the
difference operator `f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` acts on matrices by `X ↦ A_M⁻¹ σ(X) A_N - X`. -/
theorem toMatrix_homFrobeniusSubOne (f : N.carrier →ₗ[R] M.carrier) :
    LinearMap.toMatrix b c (homFrobeniusSubOne N M f) =
      ((M.systemMatrix c)⁻¹).val * (LinearMap.toMatrix b c f).map σ *
        (N.systemMatrix b).val - LinearMap.toMatrix b c f := by
  set X := LinearMap.toMatrix b c f
  -- Evaluate at `Φ_N x`, whose coordinates are `A_N⁻¹ σ(x)`; these exhaust all vectors.
  have hY : LinearMap.toMatrix b c (homFrobeniusSubOne N M f) * ((N.systemMatrix b)⁻¹).val =
      ((M.systemMatrix c)⁻¹).val * X.map σ - X * ((N.systemMatrix b)⁻¹).val := by
    refine Matrix.ext_iff_mulVec.mpr fun v ↦ ?_
    let x : N.carrier := b.equivFun.symm (σ.symm ∘ v)
    have hx : (σ : R →+* R) ∘ (b.repr x : ι → R) = v := by
      funext i
      rw [Function.comp_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
      exact σ.apply_symm_apply (v i)
    have hfx : (σ : R →+* R) ∘ X.mulVec (b.repr x) = (X.map (σ : R →+* R)).mulVec v := by
      funext i
      rw [Function.comp_apply, RingHom.map_mulVec, hx]
    have h := congrArg (fun y ↦ (c.repr y : κ → R))
      (homFrobeniusSubOne_apply f (N.frobenius x))
    simp only [frobeniusEquiv_symm_frobenius, map_sub, FunLike.coe_sub, repr_frobenius,
      ← LinearMap.toMatrix_mulVec_repr b c] at h
    rw [hfx, hx, RingHom.coe_coe] at h
    simpa only [Matrix.mulVec_mulVec, Matrix.sub_mulVec] using h
  have h := congrArg (· * (N.systemMatrix b).val) hY
  simpa only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.sub_mul] using h

end Matrix

end HomDiff

section DualTensor

variable (N M : FrobeniusModuleCat (σ : R →+* R))
  [Module.Finite R N.carrier] [Module.Projective R N.carrier]

/-- The canonical isomorphism `N^∨ ⊗ M ≃ Hom_R(N, M)` of Mathlib's `dualTensorHomEquiv`, typed on
the underlying module of the Frobenius module `N.dual ⊗ M`. -/
def dualTensorHomLinearEquiv : (N.dual ⊗ M).carrier ≃ₗ[R] (N.carrier →ₗ[R] M.carrier) :=
  dualTensorHomEquiv R N.carrier M.carrier

/-- `dualTensorHomLinearEquiv` agrees with Mathlib's `dualTensorHomEquiv` on elements. -/
theorem dualTensorHomLinearEquiv_apply (x : (N.dual ⊗ M).carrier) :
    dualTensorHomLinearEquiv N M x = dualTensorHomEquiv R N.carrier M.carrier x :=
  (rfl)

@[simp]
theorem dualTensorHomLinearEquiv_tmul (f : Module.Dual R N.carrier) (m : M.carrier)
    (n : N.carrier) :
    dualTensorHomLinearEquiv N M ((f : N.dual.carrier) ⊗ₜ[R] m) n = f n • m :=
  (rfl)

/-- Under `dualTensorHomLinearEquiv`, the operator `F^∨ ⊗ F - 1` on `N^∨ ⊗ M` becomes
`f ↦ Φ_M ∘ f ∘ Φ_N⁻¹ - f` on `N →ₗ[R] M`. -/
theorem dualTensorHomLinearEquiv_frobeniusSubOne (x : (N.dual ⊗ M).carrier) :
    dualTensorHomLinearEquiv N M ((N.dual ⊗ M).frobeniusSubOne x) =
      homFrobeniusSubOne N M (dualTensorHomLinearEquiv N M x) := by
  -- Induction on tensors states each case on `N.dual.carrier ⊗[R] M.carrier`, which is the
  -- carrier of `N.dual ⊗ M` and `Module.Dual R N.carrier` only after unfolding the monoidal
  -- structure and `dual`. `rw` and `simp` reject these motives as ill-typed at reducible
  -- transparency, so the cases use `erw` and `change`.
  induction x using TensorProduct.inductionOn with
  | tmul f m =>
    apply LinearMap.ext
    intro n
    let f' : Module.Dual R N.carrier := f
    erw [frobeniusSubOne_apply, homFrobeniusSubOne_apply, tensor_frobenius_tmul, frobenius_dual,
      map_sub, LinearMap.sub_apply]
    change dualTensorHomLinearEquiv N M ((N.dualFrobenius f' : N.dual.carrier) ⊗ₜ[R]
        M.frobenius m) n - dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m) n =
      M.frobenius (dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m)
        (N.frobeniusEquiv.symm n)) -
        dualTensorHomLinearEquiv N M ((f' : N.dual.carrier) ⊗ₜ[R] m) n
    rw [dualTensorHomLinearEquiv_tmul, dualTensorHomLinearEquiv_tmul,
      dualTensorHomLinearEquiv_tmul, ← N.frobenius_frobeniusEquiv_symm n,
      N.dualFrobenius_apply_frobenius, N.frobenius_frobeniusEquiv_symm, LinearMap.map_smulₛₗ]
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

/-- Linear isomorphism between `ker (F^∨ ⊗ F - 1)` and `ker (homFrobeniusSubOne N M)`. -/
def dualTensorEquivKerHom :
    LinearMap.ker (N.dual ⊗ M).frobeniusSubOne ≃ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      LinearMap.ker (homFrobeniusSubOne N M) where
  toFun x := ⟨dualTensorHomLinearEquiv N M x.val, by
    rw [LinearMap.mem_ker, ← dualTensorHomLinearEquiv_frobeniusSubOne N M,
      LinearMap.mem_ker.mp x.prop, map_zero]⟩
  invFun f := ⟨(dualTensorHomLinearEquiv N M).symm f.val, by
    rw [LinearMap.mem_ker]
    apply (dualTensorHomLinearEquiv N M).injective
    rw [dualTensorHomLinearEquiv_frobeniusSubOne N M, LinearEquiv.apply_symm_apply, map_zero,
      LinearMap.mem_ker.mp f.prop]⟩
  left_inv x := Subtype.ext ((dualTensorHomLinearEquiv N M).symm_apply_apply x.val)
  right_inv f := Subtype.ext ((dualTensorHomLinearEquiv N M).apply_symm_apply f.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (dualTensorHomLinearEquiv N M) (c : R) x.val)

@[simp]
theorem coe_dualTensorEquivKerHom_apply (x : LinearMap.ker (N.dual ⊗ M).frobeniusSubOne) :
    (dualTensorEquivKerHom N M x : N.carrier →ₗ[R] M.carrier) =
      dualTensorHomLinearEquiv N M x.val :=
  (rfl)

/-- Linear isomorphism between `(N^∨ ⊗ M) ⧸ (F^∨ ⊗ F - 1)` and the cokernel of
`homFrobeniusSubOne N M`. -/
def dualTensorEquivCokerHom :
    ((N.dual ⊗ M).carrier ⧸ LinearMap.range (N.dual ⊗ M).frobeniusSubOne)
        ≃ₗ[(σ : R →+* R).eqLocus (RingHom.id R)]
      ((N.carrier →ₗ[R] M.carrier) ⧸ LinearMap.range (homFrobeniusSubOne N M)) :=
  Submodule.Quotient.equiv _ _
    ((dualTensorHomLinearEquiv N M).restrictScalars
      ((σ : R →+* R).eqLocus (RingHom.id R))) <| by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
      LinearEquiv.restrictScalars_apply]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      exact ⟨dualTensorHomLinearEquiv N M y,
        (dualTensorHomLinearEquiv_frobeniusSubOne N M y).symm⟩
    · rintro ⟨g, rfl⟩
      refine ⟨(N.dual ⊗ M).frobeniusSubOne ((dualTensorHomLinearEquiv N M).symm g),
        ⟨_, rfl⟩, ?_⟩
      rw [dualTensorHomLinearEquiv_frobeniusSubOne N M, LinearEquiv.apply_symm_apply]

@[simp]
theorem dualTensorEquivCokerHom_mk (x : (N.dual ⊗ M).carrier) :
    dualTensorEquivCokerHom N M (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (dualTensorHomLinearEquiv N M x) :=
  (rfl)

end DualTensor

end TauCeti.FrobeniusModuleCat
