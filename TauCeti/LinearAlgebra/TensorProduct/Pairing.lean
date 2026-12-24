/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Pairings with coefficients in a tensor product

For an algebra `R` over `A`, a pairing `b : X →ₗ[R] Y →ₗ[R] R` induces a map from
`X ⊗[A] M` to `Hom_R(Y, R ⊗[A] M)`. Even a perfect pairing need not induce an
isomorphism for arbitrary coefficients `M`.

`LinearMap.bijective_tensorPairing_of_exact` gives a criterion using generators and
relations. If the matrix of values on generators sits between the relations for `X`
and the transposed relations for `Y` in a complex that stays exact after tensoring,
the comparison is bijective. This applies in particular to periodic resolutions
arising from matrix factorizations, without requiring either module to be projective.
-/

public section

noncomputable section

open TensorProduct

namespace LinearMap

section

variable {A R X Y : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]
  [AddCommMonoid X] [Module R X] [Module A X] [IsScalarTower A R X]
  [AddCommMonoid Y] [Module R Y] (b : X →ₗ[R] Y →ₗ[R] R)
variable (A) (M : Type*) [AddCommMonoid M] [Module A M]

/-- Extend the first argument of an `R`-valued pairing by coefficients over `A`,
retaining `R`-linearity in both arguments. -/
def tensorPairing : X ⊗[A] M →ₗ[R] Y →ₗ[R] R ⊗[A] M :=
  AlgebraTensorModule.lift
    (LinearMap.lflip.toLinearMap.comp (b.compr₂ (AlgebraTensorModule.mk A R R M)))

variable {M}

@[simp]
theorem tensorPairing_tmul (x : X) (m : M) (y : Y) :
    b.tensorPairing A M (x ⊗ₜ[A] m) y = b x y ⊗ₜ[A] m := (rfl)

/-- The values on pure tensors uniquely characterize the coefficient comparison. -/
theorem eq_tensorPairing_iff (f : X ⊗[A] M →ₗ[R] Y →ₗ[R] R ⊗[A] M) :
    f = b.tensorPairing A M ↔ ∀ x m y, f (x ⊗ₜ[A] m) y = b x y ⊗ₜ[A] m := by
  constructor
  · rintro rfl x m y
    exact b.tensorPairing_tmul A x m y
  · intro h
    exact AlgebraTensorModule.ext fun x m ↦ LinearMap.ext fun y ↦
      (h x m y).trans (b.tensorPairing_tmul A x m y).symm

/-- Naturality in the coefficient module. -/
theorem tensorPairing_lTensor {N : Type*} [AddCommMonoid N] [Module A N]
    (f : M →ₗ[A] N) (z : X ⊗[A] M) (y : Y) :
    b.tensorPairing A N (AlgebraTensorModule.lTensor R X f z) y =
      AlgebraTensorModule.lTensor R R f (b.tensorPairing A M z y) := by
  induction z with
  | tmul => simp
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The right unit identifies the comparison with the original pairing. -/
@[simp]
theorem rid_tensorPairing (z : X ⊗[A] A) (y : Y) :
    AlgebraTensorModule.rid A R R (b.tensorPairing A A z y) =
      b (AlgebraTensorModule.rid A R X z) y := by
  induction z with
  | tmul x a => simp only [tensorPairing_tmul, AlgebraTensorModule.rid_tmul, map_smul_of_tower,
      LinearMap.smul_apply]
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- A bijective coefficient comparison for the base ring gives a perfect pairing
in the first argument. -/
theorem bijective_of_bijective_tensorPairing
    (h : Function.Bijective (b.tensorPairing A A)) : Function.Bijective b := by
  let e : (Y →ₗ[R] R ⊗[A] A) ≃ₗ[R] (Y →ₗ[R] R) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl R Y) (AlgebraTensorModule.rid A R R)
  have he : e ∘ b.tensorPairing A A = b ∘ AlgebraTensorModule.rid A R X := by
    funext z
    ext y
    exact b.rid_tensorPairing A z y
  have hb := e.bijective.comp h
  rw [he] at hb
  exact (Function.Bijective.of_comp_iff _ (AlgebraTensorModule.rid A R X).bijective).mp hb

end

end LinearMap

section

variable {A R M : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]
  [AddCommMonoid M] [Module A M] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- In finite product coordinates, a tensorized matrix acts by the same row sums,
with scalar multiplication in place of multiplication. -/
theorem Matrix.piLeft_rTensor_mulVecLin (P : Matrix κ ι R) (z : (ι → R) ⊗[A] M) (i : κ) :
    piLeft A M (fun _ : κ ↦ R) ((P.mulVecLin.restrictScalars A).rTensor M z) i =
      ∑ j, P i j • piLeft A M (fun _ : ι ↦ R) z j := by
  induction z with
  | tmul x m =>
    simp only [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply,
      piLeft_tmul, Matrix.mulVec, dotProduct, sum_tmul, smul_tmul', smul_eq_mul]
  | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]

end

namespace LinearMap

variable {A R X Y M : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
  [AddCommMonoid Y] [Module R Y] [AddCommGroup M] [Module A M]
  {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Finite σ]

/-- A criterion for the coefficient pairing to be perfect in the first argument.

Let `p` present `X` by generators with relations `T`, and let `y` generate `Y` with
relations given by the rows of `Q`. Neither list of relations needs to be complete.
If the matrix `P` of the pairing on these generators makes `T, P, Q` exact at the two
middle terms after tensoring over `A` with `M`, then the comparison is bijective. -/
theorem bijective_tensorPairing_of_exact (b : X →ₗ[R] Y →ₗ[R] R)
    (p : (ι → R) →ₗ[R] X) (hp : Function.Surjective p)
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (T : Z →ₗ[A] (ι → R))
    (hT : ∀ z, p (T z) = 0)
    (y : κ → Y) (hy : Submodule.span R (Set.range y) = ⊤)
    (P : Matrix κ ι R) (Q : Matrix σ κ R)
    (hP : ∀ z i, P.mulVecLin z i = b (p z) (y i))
    (hQ : ∀ i, ∑ j, Q i j • y j = 0)
    (hTP : Function.Exact (T.rTensor M) ((P.mulVecLin.restrictScalars A).rTensor M))
    (hPQ : Function.Exact ((P.mulVecLin.restrictScalars A).rTensor M)
      ((Q.mulVecLin.restrictScalars A).rTensor M)) :
    Function.Bijective (b.tensorPairing A M) := by
  classical
  let := Fintype.ofFinite σ
  let e := piLeft A M (fun _ : κ ↦ R)
  have coord (z : (ι → R) ⊗[A] M) (i : κ) :
      e ((P.mulVecLin.restrictScalars A).rTensor M z) i =
        b.tensorPairing A M ((p.restrictScalars A).rTensor M z) (y i) := by
    induction z with
    | tmul => simp only [rTensor_tmul, restrictScalars_apply, e, piLeft_tmul, hP,
        tensorPairing_tmul]
    | add _ _ hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  constructor
  · intro x x' hxx
    apply sub_eq_zero.mp
    have hx : b.tensorPairing A M (x - x') = 0 := by rw [map_sub, hxx, sub_self]
    obtain ⟨z, hz⟩ := rTensor_surjective M (g := p.restrictScalars A) hp (x - x')
    rw [← hz] at hx ⊢
    have hz : (P.mulVecLin.restrictScalars A).rTensor M z = 0 := by
      apply e.injective
      funext i
      rw [coord, hx, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    obtain ⟨w, rfl⟩ := (hTP z).mp hz
    have h : (p.restrictScalars A).comp T = 0 := LinearMap.ext hT
    rw [← rTensor_comp_apply, h, rTensor_zero, LinearMap.zero_apply]
  · intro F
    obtain ⟨z, hz⟩ := e.surjective (fun i ↦ F (y i))
    have hcoord (i : κ) : piLeft A M (fun _ : κ ↦ R) z i = F (y i) := congrFun hz i
    have hker : (Q.mulVecLin.restrictScalars A).rTensor M z = 0 := by
      apply (piLeft A M (fun _ : σ ↦ R)).injective
      funext i
      rw [Q.piLeft_rTensor_mulVecLin, map_zero, Pi.zero_apply]
      simp only [hcoord, ← map_smul, ← map_sum, hQ, map_zero]
    obtain ⟨w, rfl⟩ := (hPQ z).mp hker
    exact ⟨(p.restrictScalars A).rTensor M w,
      ext_on_range hy fun i ↦ (coord w i).symm.trans (congrFun hz i)⟩

end LinearMap
