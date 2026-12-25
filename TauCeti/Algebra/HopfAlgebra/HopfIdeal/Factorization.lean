/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map

/-!
# Factorization of homomorphisms through a closed subgroup

Let `q : H → K` be a surjective morphism of commutative Hopf algebras, the coordinate morphism of
a closed subgroup `Spec K` of `Spec H`. A homomorphism `Spec L → Spec H` with coordinate morphism
`ρ : H → L` has its image in `Spec K` when `ρ` is zero on the kernel of `q`. This file states that
`ρ` then factors through `q`. Here `L` can be any bialgebra. If `L` is a Hopf algebra, the condition
says that the image under `ρ` of the kernel of `q` is the zero ideal, that is, that the inverse
image of `Spec K` in `Spec L` is everything.

## Main results

* `BialgHom.exists_comp_eq_of_kerOfSurjective_le_ker`: if `ρ` is zero on the kernel of `q`, then
  `ρ = φ ∘ q` for a morphism `φ`.
* `BialgHom.exists_comp_eq_of_map_kerOfSurjective_eq_bot`: if the kernel of `q` has zero image under
  `ρ`, then `ρ = φ ∘ q` for a morphism `φ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.e and §5.a.
-/

public section

open TauCeti

namespace BialgHom

variable {R H K L : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing K]
  [HopfAlgebra R K] [CommRing L]

/-- **Factorization through a closed subgroup.** If a morphism `ρ` to a bialgebra is zero on the
kernel of a surjective morphism `q` of Hopf algebras, then `ρ` factors through `q`. The
factorization is unique because `q` is surjective. -/
theorem exists_comp_eq_of_kerOfSurjective_le_ker [Bialgebra R L] (q : H →ₐc[R] K)
    (hq : Function.Surjective q) (ρ : H →ₐc[R] L)
    (h : (HopfIdeal.kerOfSurjective q hq).toIdeal ≤ RingHom.ker ρ.toAlgHom.toRingHom) :
    ∃ φ : K →ₐc[R] L, φ.comp q = ρ := by
  refine ⟨(Bialgebra.Quotient.liftBialgHom _ ρ h).comp
    (HopfIdeal.kerLiftBialgEquiv q hq).symm.toBialgHom, BialgHom.ext fun x ↦ ?_⟩
  rw [BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom,
    HopfIdeal.kerLiftBialgEquiv_symm_apply, Bialgebra.Quotient.liftBialgHom_mk]

/-- **Factorization through a closed subgroup**, for a homomorphism of affine groups: if the kernel
of a surjective morphism `q` has zero image under `ρ`, then `ρ` factors through `q`. -/
theorem exists_comp_eq_of_map_kerOfSurjective_eq_bot [HopfAlgebra R L] (q : H →ₐc[R] K)
    (hq : Function.Surjective q) (ρ : H →ₐc[R] L)
    (h : (HopfIdeal.kerOfSurjective q hq).map ρ = ⊥) : ∃ φ : K →ₐc[R] L, φ.comp q = ρ :=
  q.exists_comp_eq_of_kerOfSurjective_le_ker hq ρ fun _ hx ↦
    RingHom.mem_ker.mpr ((HopfIdeal.map_eq_bot_iff _ ρ).mp h hx)

end BialgHom
