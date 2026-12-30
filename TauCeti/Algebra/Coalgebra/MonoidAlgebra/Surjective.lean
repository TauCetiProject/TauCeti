/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.IdempotentFG
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# Surjectivity of homomorphisms of coalgebras into a monoid algebra

Let `R` be a Noetherian domain and `f : C → R[M]` a homomorphism of coalgebras over `R` into the
monoid algebra of a type `M`. If `f` becomes surjective after base change to one nonzero commutative
`R`-algebra `K`, then `f` is surjective. The algebra `K` need not be flat or faithful: it can be the
fraction field or a residue field of `R`.

For every `m` the `m`-th coefficients of the elements of `f(C)` form an ideal `J_m` of `R`. Since
`f` is comultiplicative, `f(c)_m m = ∑ f(c₂)_m f(c₁)` for all `c`. Hence `J_m` is idempotent, so it
is `0` or `R`, and it is not `0` because `K ⊗ f` is surjective. The same formula then shows that `m`
lies in the image of `f`.

If `C` is the coordinate ring of an affine group and `M` an abelian group, this says that a
homomorphism from a diagonalizable group to an affine group over a Noetherian domain is a closed
immersion if it is one over the fraction field.

## Main results

* `CoalgHom.surjective_of_surjective_baseChange_monoidAlgebra`: the statement above.
-/

public section

open TensorProduct TauCeti.Comodule

namespace CoalgHom

variable {R C M : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- If `f : C → R[M]` is a homomorphism of coalgebras, then `f(c)_m m` is the sum of the
`f(c₂)_m f(c₁)`. -/
private theorem coeff_smul_single (f : C →ₗc[R] MonoidAlgebra R M) (m : M) (c : C) :
    (f c).coeff m • MonoidAlgebra.single m (1 : R) =
      LinearMap.tensorComponent (monoidCoeff R M m)
        (TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul c)) := by
  rw [← tensorComponent_monoidCoeff_comul]
  exact congrArg _ (CoalgHomClass.map_comp_comul_apply f c).symm

/-- **Surjectivity onto a monoid algebra can be tested after one base change.** Let `R` be a
Noetherian domain, `K` a nonzero commutative `R`-algebra, and `f : C → R[M]` a homomorphism of
coalgebras. If `K ⊗ f` is surjective, then so is `f`. -/
theorem surjective_of_surjective_baseChange_monoidAlgebra [IsDomain R] [IsNoetherianRing R]
    {K : Type*} [CommRing K] [Nontrivial K] [Algebra R K] (f : C →ₗc[R] MonoidAlgebra R M)
    (hf : Function.Surjective (f.toLinearMap.baseChange K)) : Function.Surjective f := by
  -- The ideal of the `m`-th coefficients of the elements of the image is idempotent and nonzero.
  have htop (m : M) : LinearMap.range (monoidCoeff R M m ∘ₗ f.toLinearMap) = ⊤ := by
    set J : Ideal R := LinearMap.range (monoidCoeff R M m ∘ₗ f.toLinearMap)
    refine ((Ideal.isIdempotentElem_iff_eq_bot_or_top J (IsNoetherian.noetherian J)).mp
      (le_antisymm Ideal.mul_le_left ?_)).resolve_left fun h ↦ ?_
    · rintro _ ⟨c, rfl⟩
      have hc := congrArg (monoidCoeff R M m) (coeff_smul_single f m c)
      rw [map_smul, monoidCoeff_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, ← monoidCoeff_apply] at hc
      rw [LinearMap.comp_apply]
      refine hc ▸ ?_
      induction Coalgebra.comul (R := R) c with
      | add x y hx hy => simpa only [map_add] using add_mem hx hy
      | tmul x y =>
        rw [TensorProduct.map_tmul, LinearMap.tensorComponent_tmul, map_smul]
        exact Ideal.mul_mem_mul ⟨y, rfl⟩ ⟨x, rfl⟩
    · obtain ⟨t, ht⟩ := hf (1 ⊗ₜ MonoidAlgebra.single m 1)
      have h1 := congrArg ((monoidCoeff R M m).baseChange K) ht
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.range_eq_bot.mp h] at h1
      simpa using congrArg (TensorProduct.rid R K) h1
  suffices h : LinearMap.range f.toLinearMap = ⊤ from LinearMap.range_eq_top.mp h
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single m r =>
    obtain ⟨c, hc⟩ : r ∈ LinearMap.range (monoidCoeff R M m ∘ₗ f.toLinearMap) :=
      htop m ▸ Submodule.mem_top
    have h := coeff_smul_single f m c
    rw [show (f c).coeff m = r from (monoidCoeff_apply ..).symm.trans hc,
      MonoidAlgebra.smul_single', mul_one] at h
    rw [h]
    induction Coalgebra.comul (R := R) c with
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul x y =>
      rw [TensorProduct.map_tmul, LinearMap.tensorComponent_tmul]
      exact Submodule.smul_mem _ _ ⟨x, rfl⟩

end CoalgHom
