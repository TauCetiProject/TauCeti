/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Surjectivity of homomorphisms of coalgebras into a monoid algebra

Let `R` be a Noetherian ring with connected spectrum, for example a Noetherian domain, and
`f : C → R[M]` a homomorphism of coalgebras over `R` into the monoid algebra of a type `M`. If `f`
becomes surjective after base change to one nonzero commutative `R`-algebra `K`, then `f` is
surjective. The algebra `K` need not be flat or faithful: it can be a residue field of `R`, or the
fraction field if `R` is a domain.

For every `m` the `m`-th coefficients of the elements of `f(C)` form an ideal `J_m` of `R`. The
`m`-th coefficient functional is idempotent for the convolution product, so `J_m` is idempotent.
Hence it is `0` or `R`, and it is not `0` because `K ⊗ f` is surjective. Contracting the
comultiplication of `f(c)` against the coefficient functional gives `f(c)_m m`, so `m` lies in the
image of `f`.

If `C` is the coordinate ring of an affine group and `M` an abelian group, this says that a
homomorphism from a diagonalizable group to an affine group over a Noetherian ring with connected
spectrum is a closed immersion if it is one on some fibre.

## Main results

* `CoalgHom.isIdempotentElem_range_monoidCoeff_comp`: the ideals `J_m` are idempotent, over any
  commutative semiring.
* `CoalgHom.surjective_of_surjective_baseChange_monoidAlgebra`: the surjectivity statement above.
-/

public section

open TensorProduct TauCeti.Comodule WithConv

namespace CoalgHom

variable {R C M : Type*}

/-- **The coefficient ideals of a homomorphism of coalgebras into a monoid algebra are idempotent.**
For `f : C → R[M]` and `m : M`, this is the ideal of the `m`-th coefficients of the elements of the
image of `f`. -/
theorem isIdempotentElem_range_monoidCoeff_comp [CommSemiring R] [AddCommMonoid C] [Module R C]
    [CoalgebraStruct R C] (f : C →ₗc[R] MonoidAlgebra R M) (m : M) :
    IsIdempotentElem (LinearMap.range (monoidCoeff R M m ∘ₗ f.toLinearMap) : Ideal R) := by
  let g : WithConv (C →ₗ[R] R) := toConv (monoidCoeff R M m ∘ₗ f.toLinearMap)
  have hg : g * g = g := by
    have h := LinearMap.convMul_comp_coalgHom_distrib (toConv (monoidCoeff R M m))
      (toConv (monoidCoeff R M m)) f
    rw [((orthogonalIdempotents_toConv_monoidCoeff R M).idem m).eq] at h
    exact (ofConv_injective h).symm
  refine le_antisymm Ideal.mul_le_left ?_
  rintro _ ⟨c, rfl⟩
  have h := LinearMap.convMul_apply_mem_mul (f := g) (g := g) (M := LinearMap.range g.ofConv)
    (N := LinearMap.range g.ofConv) (fun c ↦ ⟨c, rfl⟩) (fun c ↦ ⟨c, rfl⟩) c
  rw [hg] at h
  -- The product of two ideals of `R` is by definition their product as submodules of `R`.
  exact h

variable [CommRing R] [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]

/-- **Surjectivity onto a monoid algebra can be tested after one base change.** Let `R` be a
Noetherian ring with connected spectrum, `K` a nonzero commutative `R`-algebra, and `f : C → R[M]` a
homomorphism of coalgebras. If `K ⊗ f` is surjective, then so is `f`. -/
theorem surjective_of_surjective_baseChange_monoidAlgebra [PreconnectedSpace (PrimeSpectrum R)]
    [IsNoetherianRing R] {K : Type*} [CommRing K] [Nontrivial K] [Algebra R K]
    (f : C →ₗc[R] MonoidAlgebra R M)
    (hf : Function.Surjective (f.toLinearMap.baseChange K)) : Function.Surjective f := by
  -- The ideal of the `m`-th coefficients of the elements of the image is idempotent and nonzero.
  have htop (m : M) : LinearMap.range (monoidCoeff R M m ∘ₗ f.toLinearMap) = ⊤ := by
    by_contra hne
    have h := Ideal.eq_bot_of_isIdempotentElem_of_ne_top (IsNoetherian.noetherian _)
      (f.isIdempotentElem_range_monoidCoeff_comp m) hne
    obtain ⟨t, ht⟩ := hf (1 ⊗ₜ MonoidAlgebra.single m 1)
    have h1 := congrArg ((monoidCoeff R M m).baseChange K) ht
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, LinearMap.range_eq_bot.mp h] at h1
    simpa using congrArg (TensorProduct.rid R K) h1
  suffices h : LinearMap.range f.toLinearMap = ⊤ from LinearMap.range_eq_top.mp h
  refine eq_top_iff.mpr fun x _ ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single m r =>
    obtain ⟨c, hc⟩ := LinearMap.range_eq_top.mp (htop m) r
    refine ⟨LinearMap.tensorComponent (monoidCoeff R M m ∘ₗ f.toLinearMap) (Coalgebra.comul c), ?_⟩
    have hcomul : map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) c) =
        Coalgebra.comul (R := R) (f.toLinearMap c) := LinearMap.congr_fun f.map_comp_comul c
    rw [← LinearMap.tensorComponent_map, hcomul, tensorComponent_monoidCoeff_comul,
      ← monoidCoeff_apply, ← LinearMap.comp_apply, hc, MonoidAlgebra.smul_single', mul_one]

end CoalgHom
