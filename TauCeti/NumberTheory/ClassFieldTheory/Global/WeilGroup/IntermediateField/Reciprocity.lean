/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IntermediateField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Reciprocity

/-!
# Weil groups of intermediate fields and idele classes

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois. The relative Weil group `W_{L/E}` is a subgroup
of finite index of `W_{L/K}`, so there is a transfer from `W_{L/K}` to the abelianization of
`W_{L/E}`. On the idele class groups `C_K` and `C_E`, through which the homomorphisms to commutative
groups factor, it is the inclusion `C_K → C_E`.

## Main results

* `TauCeti.ClassFieldTheory.transfer_relativeGlobalWeilSubgroupEquiv_symm`: the transfer from
  `W_{L/K}` to `W_{L/E}` on idele classes.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations, and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable {K E L : Type} [Field K] [Field E] [Field L] [NumberField K]
  [NumberField E] [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
  [IsGalois K L] [IsGalois E L]

/-- **The transfer from `W_{L/K}` to `W_{L/E}` is the inclusion `C_K → C_E`** on idele classes. -/
theorem transfer_relativeGlobalWeilSubgroupEquiv_symm (w : RelativeGlobalWeilGroup K L) :
    MonoidHom.transfer ((relativeGlobalWeilToIdeleClass E L).toMonoidHom.comp
      (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom) w =
      ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w) := by
  refine ideleClassExtension_injective E L ?_
  -- In `C_L`, the class of an element of `W_{L/E}` is its transfer.
  have hcomp : (ideleClassExtension E L).comp
        ((relativeGlobalWeilToIdeleClass E L).toMonoidHom.comp
          (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom) =
      ((relativeGlobalWeilExtension E L).transfer (M := IdeleClassGroup (𝓞 L) L)).comp
        (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom :=
    MonoidHom.ext fun x ↦ ideleClassExtension_relativeGlobalWeilToIdeleClass _
  have hinl (c : IdeleClassGroup (𝓞 L) L) :
      (relativeGlobalWeilSubgroupEquiv K L ((relativeGlobalWeilExtension E L).inl c) :
        RelativeGlobalWeilGroup K L) = (relativeGlobalWeilExtension K L).inl c :=
    (coe_relativeGlobalWeilSubgroupEquiv K L _).trans (relativeGlobalWeilInclusion_inl K E L c)
  calc ideleClassExtension E L (MonoidHom.transfer _ w)
      = MonoidHom.transfer ((ideleClassExtension E L).comp _) w :=
        (DFunLike.congr_fun (MonoidHom.transfer_comp (A := IdeleClassGroup (𝓞 E) E)
          (B := IdeleClassGroup (𝓞 L) L) _ (ideleClassExtension E L)) w).symm
    _ = MonoidHom.transfer (((relativeGlobalWeilExtension E L).transfer
          (M := IdeleClassGroup (𝓞 L) L)).comp
            (relativeGlobalWeilSubgroupEquiv K L).toMulEquiv.symm.toMonoidHom) w := by rw [hcomp]
    _ = (relativeGlobalWeilExtension K L).transfer (M := IdeleClassGroup (𝓞 L) L) w :=
        DFunLike.congr_fun (GroupExtension.transfer_transfer_comp_symm _ hinl) w
    _ = ideleClassExtension K L (relativeGlobalWeilToIdeleClass K L w) :=
        (ideleClassExtension_relativeGlobalWeilToIdeleClass w).symm
    _ = ideleClassExtension E L
          (ideleClassExtension K E (relativeGlobalWeilToIdeleClass K L w)) :=
        (DFunLike.congr_fun (ideleClassExtension_comp K E L) _).symm

end TauCeti.ClassFieldTheory
