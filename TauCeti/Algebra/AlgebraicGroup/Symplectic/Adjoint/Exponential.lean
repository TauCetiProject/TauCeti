/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootSubgroup.Index
import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.EuclideanGeneration

/-!
# Root elements act by exponentials in the adjoint action of `Sp₂ₘ`

Let `B` be a commutative algebra over a commutative ring `R`, and let `𝔤` be the Lie algebra of
`Sp₂ₘ` over `R`. The root subgroups of `Sp₂ₘ` are homomorphisms `𝔾ₐ → Sp₂ₘ` over `R`. So, if
`B ⊗[R] 𝔤` is a `ℚ`-module, their points over `B` act on it by exponentials of some `ad x`
(`Derivation.adjointLieAut_mapDomain_eq_exp_ad`), and they lie in `Derivation.adjointExpSubgroup`.

Suppose that `B` is a local ring, for instance a field. Then the root subgroups generate `Sp₂ₘ(B)`
(`TauCeti.GLSymplecticFin.eq_top_of_root_subgroups_of_isLocalRing`), so
`Derivation.adjointExpSubgroup` is the whole of `Sp₂ₘ(B)`. In particular the points over a local
ring preserve every invariant form on `𝔤`, and by localization the same holds over every `B`
containing `ℚ`. The corresponding results for `SLₙ` are in
`TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Exponential`.

## Main results

* `TauCeti.Symplectic.rootSubgroupIndex_hom_mem_adjointExpSubgroup`: the elements of the root
  subgroups lie in `Derivation.adjointExpSubgroup`.
* `TauCeti.Symplectic.adjointExpSubgroup_eq_top`: over a local ring, the points acting by
  exponentials generate `Sp₂ₘ(B)`.
* `TauCeti.Symplectic.adjointFormStabilizer_eq_top`: every point of `Sp₂ₘ(B)` preserves every
  invariant form.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.d (the adjoint representation).
-/

public section

open scoped TensorProduct
open Derivation

namespace TauCeti.Symplectic

universe u

variable {R : Type u} [CommRing R] {m : ℕ} {B : Type*} [CommRing B] [Algebra R B]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m))

section Module

variable [Module ℚ (B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m)))]

/-- **Root elements act by exponentials**: the elements of the root subgroups of `Sp₂ₘ(B)` lie in
`Derivation.adjointExpSubgroup`. -/
theorem rootSubgroupIndex_hom_mem_adjointExpSubgroup (root : GLSymplecticFin.RootSubgroupIndex m)
    (b : Multiplicative B) :
    (pointsMulEquiv (R := R) (A := B) m).symm (root.hom b) ∈
      adjointExpSubgroup R (coordinateHopfAlgebra R m) B := by
  refine range_mapDomain_le_adjointExpSubgroup (rootSubgroupCoordinateMap (R := R) root).hom
    ⟨AdditiveGroup.gaPointsMulEquiv.symm b, ?_⟩
  rw [MulEquiv.eq_symm_apply, BialgHom.mapDomain_apply]
  have h := mapPointsFunctor_rootSubgroupCoordinateMap_app (R := R) root (CommAlgCat.of R B)
    (AdditiveGroup.gaPointsMulEquiv.symm b)
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [h, pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply]

variable (R m B) in
/-- **The points acting by exponentials generate `Sp₂ₘ(B)`** over a local ring `B`, in particular
over a field. -/
theorem adjointExpSubgroup_eq_top [IsLocalRing B] :
    adjointExpSubgroup R (coordinateHopfAlgebra R m) B = ⊤ := by
  let e := (pointsMulEquiv (R := R) (A := B) m).symm
  refine Subgroup.comap_injective (f := e.toMonoidHom) e.surjective ?_
  rw [Subgroup.comap_top]
  exact GLSymplecticFin.eq_top_of_root_subgroups_of_isLocalRing _
    rootSubgroupIndex_hom_mem_adjointExpSubgroup

end Module

/-- **Every point of `Sp₂ₘ(B)` preserves every invariant form** on the Lie algebra, for every
commutative `R`-algebra `B` containing `ℚ`. This can be checked in the localizations of `B` at its
maximal ideals, over which the root subgroups generate. -/
theorem adjointFormStabilizer_eq_top [Algebra ℚ B] {Φ : LinearMap.BilinForm R
      (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m)))}
    (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m)))) :
    adjointFormStabilizer B Φ = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g ↦
    mem_adjointFormStabilizer_of_forall_isMaximal fun J _ ↦ ?_
  let _ : Module ℚ (Localization.AtPrime J ⊗[R] 𝔤) :=
    Module.compHom _ (algebraMap ℚ (Localization.AtPrime J))
  refine adjointExpSubgroup_le_adjointFormStabilizer hΦ ?_
  rw [adjointExpSubgroup_eq_top]
  exact Subgroup.mem_top _

end TauCeti.Symplectic
