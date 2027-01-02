/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Flat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Kernel
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading.Free

/-!
# Functions invariant under a closed diagonalizable subgroup

Let `D(X) → G = Spec H` be a closed diagonalizable subgroup, given by a surjective coordinate map
`π : H → R[X]`, over a commutative ring `R`. The functions on `G` that are invariant under right
translation by `D(X)` are the functions of weight `1`. So they are a direct summand of `H`, and if
`H` is flat, then so are the invariant functions and the quotient of `H` by them. These are the
flatness conditions under which the invariant functions of a normal subgroup form a Hopf algebra
(`TauCeti.CommHopfAlgCat.coinvariants`), so the quotient of a flat affine group by a normal closed
diagonalizable subgroup is defined over every commutative ring. The subgroup need not be finite or
smooth.

The action of `D(X)` on `G` by right translation is free. So `G` is a torsor under `D(X)` over the
spectrum `G ⧸ D(X)` of the invariant functions, and `G → G ⧸ D(X)` is faithfully flat
(`TauCeti.ComoduleAlgebra.surjective_galoisMap_monoidAlgebra_iff`). If `D(X)` is normal and `G` is
flat, then the kernel of this homomorphism is `D(X)`, and the sequence
`1 → D(X) → G → G ⧸ D(X) → 1` is exact.

## Main results

* `TauCeti.HopfIdeal.toSubmodule_coinvariants_kerOfSurjective`: the invariant functions are the
  functions of weight `1`.
* `TauCeti.HopfIdeal.flat_quotient_coinvariants_kerOfSurjective`: the quotient by the invariant
  functions is flat. So the invariant functions are flat too
  (`TauCeti.HopfIdeal.flat_coinvariants`).
* `TauCeti.HopfIdeal.projective_coinvariants_kerOfSurjective`,
  `TauCeti.HopfIdeal.faithfullyFlat_coinvariants_kerOfSurjective`: `H` is a projective and
  faithfully flat module over the invariant functions.
* `TauCeti.HopfIdeal.canonicalMap_bijective_kerOfSurjective`: `G` is a torsor under `D(X)` over
  `G ⧸ D(X)`.
* `TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_kerOfSurjective`: the kernel of
  `G → G ⧸ D(X)` is `D(X)`.
* `TauCeti.CommHopfAlgCat.isShortExact_coinvariantsι_monoidAlgebra`: the exact sequence.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé VIII, §5,
  Théorème 5.1.
-/

public section

open CategoryTheory TauCeti.DiagonalizableGroup _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom
open scoped TensorProduct

namespace TauCeti

namespace HopfIdeal

variable {R H X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommGroup X]
  (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)

/-- **The functions invariant under a closed diagonalizable subgroup are the functions of
weight `1`.** -/
theorem toSubmodule_coinvariants_kerOfSurjective :
    Subalgebra.toSubmodule (kerOfSurjective π hπ).coinvariants = weightSpace H π.toCoalgHom 1 := by
  ext h
  rw [Subalgebra.mem_toSubmodule, mem_coinvariants_kerOfSurjective_iff, mem_weightSpace,
    MonoidAlgebra.one_def, LinearMap.lTensor_def, Comodule.instSelf_coact,
    CoalgHom.toLinearMap_eq_ofClass]

/-- The functions on a flat affine group modulo the functions invariant under a closed
diagonalizable subgroup are flat. -/
instance flat_quotient_coinvariants_kerOfSurjective [Module.Flat R H] :
    Module.Flat R (H ⧸ Subalgebra.toSubmodule (kerOfSurjective π hπ).coinvariants) := by
  rw [toSubmodule_coinvariants_kerOfSurjective π hπ]
  infer_instance

/-! ### The quotient by a closed diagonalizable subgroup -/

private theorem coinvariants_corestrict_eq :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ComoduleAlgebra.coinvariants R (MonoidAlgebra R X) H = (kerOfSurjective π hπ).coinvariants := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  ext h
  rw [π.mem_coinvariants_corestrict_iff, mem_coinvariants_kerOfSurjective_iff,
    Comodule.instSelf_coact]
  rfl

/-- The Galois map for the action of `D(X)` on `G` by right translation is the canonical map of the
Hopf ideal of `D(X)`, followed by the isomorphism of `H ⧸ ker π` with `R[X]`. -/
private theorem coe_galoisMap_corestrict :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    ⇑(ComoduleAlgebra.galoisMap (kerOfSurjective π hπ).coinvariants fun b ↦
        (coinvariants_corestrict_eq π hπ).ge b.property) =
      Algebra.TensorProduct.congr (.refl (R := R) (A₁ := H))
        (kerLiftBialgEquiv π hπ : _ ≃ₐ[R] _) ∘
          (kerOfSurjective π hπ).canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  ext z
  induction z with
  | add y z hy hz => simp only [map_add, hy, hz, Function.comp_apply]
  | tmul a b =>
    rw [ComoduleAlgebra.galoisMap_tmul, ComoduleAlgebra.corestrict_coact_apply,
      Comodule.instSelf_coact, Function.comp_apply, canonicalMap_tmul, map_mul]
    congr 1
    · simp
    · generalize Coalgebra.comul (R := R) b = c
      induction c with
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul c d => simp

/-- The action of a closed diagonalizable subgroup by right translation is free. -/
private theorem surjective_galoisMap_corestrict_monoidAlgebra (hπ : Function.Surjective π) :
    letI := ComoduleAlgebra.Corestrict (A := H) π
    Function.Surjective (ComoduleAlgebra.galoisMap R fun r ↦
      (ComoduleAlgebra.coinvariants R (MonoidAlgebra R X) H).algebraMap_mem r) := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  refine ComoduleAlgebra.surjective_galoisMap_of_surjective_galoisMap
    (B := (kerOfSurjective π hπ).coinvariants)
    (fun b ↦ (coinvariants_corestrict_eq π hπ).ge b.property) ?_
  rw [coe_galoisMap_corestrict]
  exact (AlgEquiv.surjective _).comp (kerOfSurjective π hπ).canonicalMap_surjective

/-- `H` is a projective module over the functions invariant under a closed diagonalizable
subgroup. -/
theorem projective_coinvariants_kerOfSurjective :
    Module.Projective (kerOfSurjective π hπ).coinvariants H := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  have h := ComoduleAlgebra.projective_coinvariants_monoidAlgebra
    (surjective_galoisMap_corestrict_monoidAlgebra π hπ)
  rwa [coinvariants_corestrict_eq π hπ] at h

/-- **`G` is faithfully flat over `G ⧸ D(X)`** for a closed diagonalizable subgroup `D(X)`: `H` is a
faithfully flat module over the functions invariant under `D(X)`. -/
theorem faithfullyFlat_coinvariants_kerOfSurjective :
    Module.FaithfullyFlat (kerOfSurjective π hπ).coinvariants H := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  have h := ComoduleAlgebra.faithfullyFlat_coinvariants_monoidAlgebra
    (surjective_galoisMap_corestrict_monoidAlgebra π hπ)
  rwa [coinvariants_corestrict_eq π hπ] at h

/-- **`G → G ⧸ D(X)` is a torsor under `D(X)`** for a closed diagonalizable subgroup `D(X)`: the map
`H ⊗[B] H → H ⊗[R] (H ⧸ ker π)`, with `B` the invariant functions, which describes
`G × D(X) → G ×_{G ⧸ D(X)} G`, `(g, t) ↦ (g, g t)`, is bijective. -/
theorem canonicalMap_bijective_kerOfSurjective :
    Function.Bijective (kerOfSurjective π hπ).canonicalMap := by
  let := ComoduleAlgebra.Corestrict (A := H) π
  -- The two coinvariant subalgebras agree; replace one by the other in the Galois map.
  have h (C : Subalgebra R H) (hC : C = ComoduleAlgebra.coinvariants R (MonoidAlgebra R X) H)
      (hmem : ∀ c : C, algebraMap C H c ∈ ComoduleAlgebra.coinvariants R (MonoidAlgebra R X) H) :
      Function.Bijective (ComoduleAlgebra.galoisMap C hmem) := by
    subst hC
    exact ComoduleAlgebra.bijective_galoisMap_coinvariants_monoidAlgebra
      (surjective_galoisMap_corestrict_monoidAlgebra π hπ)
  have hb := h _ (coinvariants_corestrict_eq π hπ).symm fun b ↦
    (coinvariants_corestrict_eq π hπ).ge b.property
  rwa [coe_galoisMap_corestrict, (AlgEquiv.bijective _).of_comp_iff'] at hb

end HopfIdeal

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} [Module.Flat R H]
  {X : Type*} [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X} {hπ : Function.Surjective π}

/-- The projection `G → G ⧸ D(X)` by a closed normal diagonalizable subgroup is faithfully flat. -/
theorem faithfullyFlat_coinvariantsι_kerOfSurjective
    (hI : (HopfIdeal.kerOfSurjective π hπ).IsNormal) :
    (coinvariantsι hI).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [toRingHom_hopfSubalgebraι]
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    (HopfIdeal.faithfullyFlat_coinvariants_kerOfSurjective π hπ)

/-- **The kernel of `G → G ⧸ D(X)` is `D(X)`**, for a closed normal diagonalizable subgroup. -/
@[simp]
theorem kernelHopfIdeal_coinvariantsι_kerOfSurjective
    (hI : (HopfIdeal.kerOfSurjective π hπ).IsNormal) :
    kernelHopfIdeal (coinvariantsι hI) = HopfIdeal.kerOfSurjective π hπ :=
  (canonicalMap_bijective_iff_kernelHopfIdeal_coinvariantsι_eq hI).mp
    (HopfIdeal.canonicalMap_bijective_kerOfSurjective π hπ)

/-- **The sequence `1 → D(X) → G → G ⧸ D(X) → 1` is exact**, for a closed normal diagonalizable
subgroup `D(X) → G`, with coordinate map `i` and Hopf ideal `I`. -/
theorem isShortExact_coinvariantsι_monoidAlgebra {X : Type w}
    {H : _root_.CommHopfAlgCat.{max u w} R} [Module.Flat R H] [CommGroup X] {I : HopfIdeal R H}
    [Module.Flat R (H ⧸ Subalgebra.toSubmodule I.coinvariants)] (hI : I.IsNormal)
    (i : H ⟶ _root_.CommHopfAlgCat.of R (MonoidAlgebra R X)) (hi : Function.Surjective i.hom)
    (hker : HopfIdeal.kerOfSurjective i.hom hi = I) : IsShortExact (coinvariantsι hI) i := by
  subst hker
  exact ⟨faithfullyFlat_coinvariantsι_kerOfSurjective hI, hi, by
    rw [kernelHopfIdeal_coinvariantsι_kerOfSurjective, HopfIdeal.kerOfSurjective_toIdeal,
      AlgHom.toRingHom_eq_coe]⟩

end CommHopfAlgCat

end TauCeti
