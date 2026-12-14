/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Automorphisms fixing the conjugacy classes of a family

For a family `p` of elements of a group `G`, `TauCeti.autFixingConjClasses p` is the subgroup of
automorphisms of `G` sending each `p i` to a conjugate of itself. In terms of the action of
`MulAut G` on `ConjClasses G` (`TauCeti.instMulActionMulAutConjClasses`) it is the intersection of
the stabilizers of the classes of the `p i`. It contains every inner automorphism, and it is
everything when the family is empty.

## Main definitions

* `TauCeti.autFixingConjClasses`: the automorphisms fixing the conjugacy class of every member
  of a family.

## Main results

* `TauCeti.autFixingConjClasses_eq_iInf_stabilizer`: the subgroup is the intersection of the
  stabilizers of the classes `ConjClasses.mk (p i)`.
* `TauCeti.range_conj_le_autFixingConjClasses`: inner automorphisms fix every conjugacy class.
* `TauCeti.isConj_apply_iff_of_mem_autFixingConjClasses`: an automorphism in the subgroup does
  not change which elements `p i` is conjugate to.
* `TauCeti.map_apply_of_mem_autFixingConjClasses`: a homomorphism to a commutative monoid takes
  the same value on `p i` and on its image under an automorphism in the subgroup.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {ι : Type*}

/-- The automorphisms of `G` sending each member `p i` of a family to a conjugate of `p i`. -/
def autFixingConjClasses (p : ι → G) : Subgroup (MulAut G) where
  carrier := {φ | ∀ i, IsConj (φ (p i)) (p i)}
  one_mem' _ := IsConj.refl _
  mul_mem' {φ ψ} hφ hψ i := (φ.toMonoidHom.map_isConj (hψ i)).trans (hφ i)
  inv_mem' {φ} hφ i := by
    simpa using ((φ⁻¹ : MulAut G).toMonoidHom.map_isConj (hφ i)).symm

variable {p : ι → G} {φ : MulAut G}

@[simp]
theorem mem_autFixingConjClasses : φ ∈ autFixingConjClasses p ↔ ∀ i, IsConj (φ (p i)) (p i) :=
  Iff.rfl

/-- Membership in `autFixingConjClasses p` through the action of `MulAut G` on conjugacy
classes. -/
theorem mem_autFixingConjClasses_iff_smul :
    φ ∈ autFixingConjClasses p ↔ ∀ i, φ • ConjClasses.mk (p i) = ConjClasses.mk (p i) := by
  simp [ConjClasses.mk_eq_mk_iff_isConj]

/-- `autFixingConjClasses p` is the intersection of the stabilizers of the conjugacy classes of
the `p i`. -/
theorem autFixingConjClasses_eq_iInf_stabilizer (p : ι → G) :
    autFixingConjClasses p = ⨅ i, MulAction.stabilizer (MulAut G) (ConjClasses.mk (p i)) := by
  ext φ
  simp only [mem_autFixingConjClasses_iff_smul, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]

/-- Inner automorphisms send every element to a conjugate. -/
theorem range_conj_le_autFixingConjClasses (p : ι → G) :
    (MulAut.conj : G →* MulAut G).range ≤ autFixingConjClasses p := by
  rintro _ ⟨c, rfl⟩
  exact mem_autFixingConjClasses_iff_smul.2 fun _ ↦ mulAut_conj_smul_conjClasses c _

/-- For the empty family every automorphism fixes all the conjugacy classes. -/
theorem autFixingConjClasses_of_isEmpty [IsEmpty ι] (p : ι → G) :
    autFixingConjClasses p = ⊤ :=
  eq_top_iff.2 fun _ _ i ↦ isEmptyElim i

/-- An automorphism fixing the class of `p i` does not change which elements `p i` is conjugate
to. -/
theorem isConj_apply_iff_of_mem_autFixingConjClasses (hφ : φ ∈ autFixingConjClasses p) (i : ι)
    {x : G} : IsConj (φ (p i)) x ↔ IsConj (p i) x :=
  ⟨(hφ i).symm.trans, (hφ i).trans⟩

/-- A homomorphism to a commutative monoid takes the same value on `p i` and on its image under an
automorphism fixing the class of `p i`. -/
theorem map_apply_of_mem_autFixingConjClasses {K : Type*} [CommMonoid K] (χ : G →* K)
    (hφ : φ ∈ autFixingConjClasses p) (i : ι) : χ (φ (p i)) = χ (p i) :=
  isConj_iff_eq.1 (χ.map_isConj (hφ i))

end TauCeti
