/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SubspaceStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap

/-!
# The defining subspace as a subgroup representation

Let `I` define a closed subgroup of an affine group with coordinate Hopf algebra `H`, and
let `V` be a regular `H`-subcomodule. The subspace of functions in `V` vanishing on the
subgroup is a subcomodule after corestriction to `H/I`. It is the kernel of restriction
`V → H/I`, viewed as a morphism to the subgroup's regular comodule.

More generally, for a comodule morphism `Φ : M → H` to the regular representation,
`HopfIdeal.restrictionHom I Φ : M → H/I` follows `Φ` by restriction to the subgroup, and its
kernel `HopfIdeal.comapSubcomodule I Φ` is the subspace `HopfIdeal.comapSubspace I Φ` of vectors
that `Φ` sends into `I`. The regular case is `Φ` the inclusion of `V`.

This equips the defining subspace in Chevalley's stabilizer construction with its subgroup
representation. It is intended as input to an exterior-power construction of an invariant
line under additional hypotheses, such as finite-dimensionality over a field. The
subcomodule construction itself requires no reducedness or smoothness.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 4.27 and Lemma 4.28.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}

section Comap

variable {M : Type*} [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- Restrict the functions that a comodule morphism `Φ : M → H` attaches to vectors to a closed
subgroup, as a morphism to the subgroup's regular comodule. -/
noncomputable def restrictionHom (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    Comodule.Hom k (H ⧸ I.toIdeal) M (H ⧸ I.toIdeal) := by
  let f := (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let g := Comodule.corestrictHom f Φ
  letI : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict f
  letI : Comodule k (H ⧸ I.toIdeal) H := Comodule.Corestrict f
  exact f.toComoduleHom.comp g

/-- The linear map underlying restriction is the quotient map after `Φ`. -/
@[simp]
theorem restrictionHom_toLinearMap (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    (I.restrictionHom Φ).toLinearMap =
      (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap.comp Φ.toLinearMap := by
  simp only [restrictionHom, Comodule.Hom.comp_toLinearMap,
    CoalgHom.toComoduleHom_toLinearMap, Comodule.corestrictHom_toLinearMap]
  exact congrArg (fun f : H →ₗ[k] (H ⧸ I.toIdeal) ↦ f.comp Φ.toLinearMap)
    (CommHopfAlgCat.mkQuotient_toLinearMap H I)

/-- Restriction sends a vector to the residue class of its function modulo the defining ideal. -/
@[simp]
theorem restrictionHom_apply (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H) (x : M) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    I.restrictionHom Φ x = Ideal.Quotient.mk I.toIdeal (Φ x) := by
  let : Comodule k (H ⧸ I.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  exact LinearMap.congr_fun (I.restrictionHom_toLinearMap Φ) x

/-- The vectors that a comodule morphism `Φ` to the regular representation sends into the
defining ideal, as a subcomodule of the representation restricted to the closed subgroup. -/
noncomputable def comapSubcomodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (Φ : Comodule.Hom k H M H) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    Subcomodule k (H ⧸ I.toIdeal) M := by
  let : Comodule k (H ⧸ I.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  exact (I.restrictionHom Φ).ker

/-- The subcomodule `comapSubcomodule I Φ` has underlying subspace `comapSubspace I Φ`. -/
@[simp]
theorem comapSubcomodule_toSubmodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (Φ : Comodule.Hom k H M H) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    (I.comapSubcomodule Φ).toSubmodule = I.comapSubspace Φ.toLinearMap := by
  let : Comodule k (H ⧸ I.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  rw [comapSubcomodule, Comodule.Hom.ker_toSubmodule, restrictionHom_toLinearMap]
  ext x
  simp [LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- A vector is in `comapSubcomodule I Φ` precisely when `Φ` sends it into `I`. -/
@[simp]
theorem mem_comapSubcomodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (Φ : Comodule.Hom k H M H) (x : M) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    x ∈ I.comapSubcomodule Φ ↔ Φ x ∈ I := by
  let : Comodule k (H ⧸ I.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  rw [← Subcomodule.mem_toSubmodule, comapSubcomodule_toSubmodule, mem_comapSubspace,
    Comodule.Hom.coe_toLinearMap]

end Comap

variable [Module.Flat k H]

/-- The functions in a regular subcomodule vanishing on a closed subgroup, as a subcomodule
of the representation restricted to that subgroup. -/
noncomputable def definingSubcomodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (V : Subcomodule k H H) :
    letI : Comodule k (H ⧸ I.toIdeal) V :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    Subcomodule k (H ⧸ I.toIdeal) V :=
  I.comapSubcomodule (Subcomodule.subtype V)

/-- The defining subcomodule has exactly the previously defined vanishing subspace. -/
@[simp]
theorem definingSubcomodule_toSubmodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (V : Subcomodule k H H) :
    letI : Comodule k (H ⧸ I.toIdeal) V :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    (I.definingSubcomodule V).toSubmodule = I.definingSubspace V := by
  rw [definingSubcomodule, comapSubcomodule_toSubmodule, definingSubspace_eq_comapSubspace]

/-- A vector is in the defining subcomodule precisely when it vanishes on the subgroup. -/
@[simp]
theorem mem_definingSubcomodule (I : HopfIdeal k H)
    [Module.Flat k (H ⧸ I.toIdeal)] (V : Subcomodule k H H) (x : V) :
    letI : Comodule k (H ⧸ I.toIdeal) V :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    x ∈ I.definingSubcomodule V ↔ (x : H) ∈ I := by
  let : Comodule k (H ⧸ I.toIdeal) V :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  rw [← Subcomodule.mem_toSubmodule, definingSubcomodule_toSubmodule, mem_definingSubspace]

end TauCeti.HopfIdeal
