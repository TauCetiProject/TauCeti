/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Admissible
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Parahoric.Basic

/-!
# The admissible set of a cocharacter at parahoric level

Let `P` be a reduced finite root datum with cocharacter lattice `N` and Weyl group `W`, let `b` be
a base, and let `W_J` be the parahoric Weyl group of a set `J` of nodes of the affine Dynkin
diagrams. The *`μ`-admissible set at level `J`* is the image

`Adm_J(μ) = W_J \ W_J Adm(μ) W_J / W_J`

of the `μ`-admissible set in the double cosets of `W_J` (`RootPairing.Base.parahoricAdmissibleSet`).
It consists of the double cosets that lie below the double coset `[t_ν]` of the translation by some
Weyl conjugate `ν` of `μ`, so it is a finite lower set for the Bruhat order and each of its maximal
elements is some `[t_ν]`.

**If `J` is special, then `[t_μ]` is the greatest element of `Adm_J(μ)`, hence its only maximal
element** (`RootPairing.Base.isGreatest_parahoricAdmissibleSet`,
`RootPairing.Base.maximal_mem_parahoricAdmissibleSet_iff`). Indeed each Weyl conjugate `ν` of `μ` is
the image of `μ` under the linear part of some `f ∈ W_J`, and `t_ν = f t_μ f⁻¹` lies in the double
coset of `t_μ`. The set `Adm_J(μ)` indexes the strata of the
special fibre of a local model with parahoric level `J`, and the maximal elements correspond to its
irreducible components, so this is the combinatorial reason for the irreducibility of the special
fibre at very special level.

The hypothesis cannot be dropped. If `W_J` contains no translation, then `[t_ν] = [t_ν']` only if
`ν` and `ν'` are conjugate under the linear parts of the elements of `W_J`
(`RootPairing.Base.parahoricDoubleCosetMk_cocharacterTranslation_eq_iff`). In particular for
`J = ∅`, the Iwahori case, the maximal elements are the translations by all Weyl conjugates of `μ`
(`RootPairing.Base.maximal_mem_parahoricAdmissibleSet_empty_iff`).

## Main definitions

* `RootPairing.Base.parahoricAdmissibleSet`: the `μ`-admissible set at level `J`.

## Main results

* `RootPairing.Base.mem_parahoricAdmissibleSet_iff`: the admissible set at level `J` consists of the
  double cosets below `[t_ν]` for some Weyl conjugate `ν` of `μ`.
* `RootPairing.Base.isLowerSet_parahoricAdmissibleSet` and
  `RootPairing.Base.finite_parahoricAdmissibleSet`: it is a finite lower set.
* `RootPairing.Base.isGreatest_parahoricAdmissibleSet` and
  `RootPairing.Base.maximal_mem_parahoricAdmissibleSet_iff`: **for special `J` the double coset of
  `t_μ` is the greatest element, and the only maximal one.**

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, Theorem 4.4.4 and Section 5.2.1.
* R. Kottwitz and M. Rapoport, *Minuscule alcoves for `GLₙ` and `GSp₂ₙ`*, Manuscripta Math. 102
  (2000).
* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*, §8.
-/

public section

open Module Set

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [Free ℤ N] [Module.Finite ℤ N] [P.IsReduced] (b : P.Base)
  [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] (J : Set b.AffineNode)

/-! ### The admissible set at level `J` -/

/-- The **`μ`-admissible set at level `J`** of a cocharacter `μ`: the set of the double cosets
`W_J x W_J` of the elements `x` of the `μ`-admissible set. -/
noncomputable def parahoricAdmissibleSet (μ : N) : Set (b.ParahoricDoubleCoset J J) :=
  b.parahoricDoubleCosetMk J J '' b.admissibleSet μ

/-- The admissible set at level `J` is the image of the admissible set. -/
theorem parahoricAdmissibleSet_def (μ : N) :
    b.parahoricAdmissibleSet J μ = b.parahoricDoubleCosetMk J J '' b.admissibleSet μ :=
  (rfl)

variable {b J}

/-- The double cosets of the elements of the admissible set lie in the admissible set at level
`J`. -/
theorem parahoricDoubleCosetMk_mem_parahoricAdmissibleSet {μ : N} {x : P.extendedAffineWeylGroup}
    (hx : x ∈ b.admissibleSet μ) :
    b.parahoricDoubleCosetMk J J x ∈ b.parahoricAdmissibleSet J μ := by
  rw [parahoricAdmissibleSet_def]
  exact mem_image_of_mem _ hx

/-- **The admissible set at level `J` consists of the double cosets below `[t_ν]`** for some Weyl
conjugate `ν` of `μ`. -/
theorem mem_parahoricAdmissibleSet_iff {μ : N} {D : b.ParahoricDoubleCoset J J} :
    D ∈ b.parahoricAdmissibleSet J μ ↔
      ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
        D ≤ b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd ν)) := by
  rw [parahoricAdmissibleSet_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ν, hν, hx⟩ := b.mem_admissibleSet_iff.mp hx
    exact ⟨ν, hν, hx.parahoricDoubleCosetMk_le⟩
  · rintro ⟨ν, hν, hD⟩
    obtain ⟨x, rfl⟩ := b.parahoricDoubleCosetMk_surjective J J D
    obtain ⟨x', hx', h⟩ := parahoricDoubleCosetMk_le_iff_exists_le.mp hD
    exact ⟨x', b.mem_admissibleSet_iff.mpr ⟨ν, hν, hx'⟩, h⟩

/-- The admissible set at level `J` contains the double cosets of the translations by the Weyl
conjugates of `μ`. -/
theorem parahoricDoubleCosetMk_cocharacterTranslation_mem_parahoricAdmissibleSet {μ ν : N}
    (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ) :
    b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd ν)) ∈
      b.parahoricAdmissibleSet J μ :=
  parahoricDoubleCosetMk_mem_parahoricAdmissibleSet (b.cocharacterTranslation_mem_admissibleSet hν)

variable (b J)

/-- The admissible set at level `J` contains the double coset of the translation by `μ`. -/
@[simp]
theorem parahoricDoubleCosetMk_cocharacterTranslation_self_mem_parahoricAdmissibleSet (μ : N) :
    b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd μ)) ∈
      b.parahoricAdmissibleSet J μ :=
  parahoricDoubleCosetMk_cocharacterTranslation_mem_parahoricAdmissibleSet
    (MulAction.mem_orbit_self μ)

/-- The admissible set at level `J` is a lower set for the Bruhat order. -/
theorem isLowerSet_parahoricAdmissibleSet (μ : N) : IsLowerSet (b.parahoricAdmissibleSet J μ) := by
  intro D D' h hD
  obtain ⟨ν, hν, hD⟩ := mem_parahoricAdmissibleSet_iff.mp hD
  exact mem_parahoricAdmissibleSet_iff.mpr ⟨ν, hν, h.trans hD⟩

/-- The admissible set at level `J` is finite. -/
theorem finite_parahoricAdmissibleSet (μ : N) : (b.parahoricAdmissibleSet J μ).Finite := by
  rw [parahoricAdmissibleSet_def]
  exact (b.finite_admissibleSet μ).image _

/-- The admissible set at level `J` depends only on the Weyl orbit of the cocharacter. -/
theorem parahoricAdmissibleSet_eq_of_mem_orbit {μ ν : N}
    (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ) :
    b.parahoricAdmissibleSet J ν = b.parahoricAdmissibleSet J μ := by
  rw [parahoricAdmissibleSet_def, parahoricAdmissibleSet_def, b.admissibleSet_eq_of_mem_orbit hν]

variable {b J}

/-! ### The double cosets of the translations -/

/-- The translation by the image of `x` under the linear part of an element of `W_J` has the same
double coset as the translation by `x`. -/
theorem parahoricDoubleCosetMk_cocharacterTranslation_linear_apply {f : P.extendedAffineWeylGroup}
    (hf : f ∈ b.parahoricWeylGroup J) (x : N) :
    b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd (f.val.linear x))) =
      b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd x)) := by
  rw [← mul_cocharacterTranslation_mul_inv, parahoricDoubleCosetMk_mul_right (inv_mem hf),
    parahoricDoubleCosetMk_mul_left hf]

/-- **The double cosets of translations.** If `W_J` contains no translation except the identity,
then the translations by `x` and `y` have the same double coset exactly when `y` is the image of `x`
under the linear part of an element of `W_J`. -/
theorem parahoricDoubleCosetMk_cocharacterTranslation_eq_iff
    (hJ : ∀ x : N, P.cocharacterTranslation (.ofAdd x) ∈ b.parahoricWeylGroup J → x = 0) {x y : N} :
    b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd x)) =
        b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd y)) ↔
      ∃ f ∈ b.parahoricWeylGroup J, f.val.linear x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, h⟩ ↦
    h ▸ (parahoricDoubleCosetMk_cocharacterTranslation_linear_apply hf x).symm⟩
  obtain ⟨f, hf, g, hg, h⟩ := parahoricDoubleCosetMk_eq_iff.mp h
  -- `t_y = f t_x g = t_{f x} (f g)`, so `f g ∈ W_J` is the translation by `y - f x`.
  have hfg : P.cocharacterTranslation (.ofAdd (y - f.val.linear x)) = f * g := by
    rw [sub_eq_neg_add, ofAdd_add, ofAdd_neg, map_mul, map_inv, h,
      ← mul_cocharacterTranslation_mul_inv]
    group
  exact ⟨f, hf, (sub_eq_zero.mp (hJ _ (hfg ▸ mul_mem hf hg))).symm⟩

/-! ### The maximal elements -/

/-- Every maximal element of the admissible set at level `J` is the double coset of the translation
by a Weyl conjugate of `μ`. -/
theorem exists_eq_of_maximal_mem_parahoricAdmissibleSet {μ : N} {D : b.ParahoricDoubleCoset J J}
    (hD : Maximal (· ∈ b.parahoricAdmissibleSet J μ) D) :
    ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
      D = b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd ν)) := by
  obtain ⟨ν, hν, h⟩ := mem_parahoricAdmissibleSet_iff.mp hD.prop
  exact ⟨ν, hν, hD.eq_of_le
    (parahoricDoubleCosetMk_cocharacterTranslation_mem_parahoricAdmissibleSet hν) h⟩

/-- For the empty set of nodes, the Iwahori case, the maximal elements of the admissible set are the
double cosets of the translations by all Weyl conjugates of `μ`. -/
theorem maximal_mem_parahoricAdmissibleSet_empty_iff {μ : N} {D : b.ParahoricDoubleCoset ∅ ∅} :
    Maximal (· ∈ b.parahoricAdmissibleSet ∅ μ) D ↔
      ∃ ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ,
        D = b.parahoricDoubleCosetMk ∅ ∅ (P.cocharacterTranslation (.ofAdd ν)) := by
  refine ⟨exists_eq_of_maximal_mem_parahoricAdmissibleSet, ?_⟩
  rintro ⟨ν, hν, rfl⟩
  refine ⟨parahoricDoubleCosetMk_cocharacterTranslation_mem_parahoricAdmissibleSet hν, ?_⟩
  intro D hD h
  rw [parahoricAdmissibleSet_def] at hD
  obtain ⟨x, hx, rfl⟩ := hD
  rw [parahoricDoubleCosetMk_empty_le_iff] at h ⊢
  rw [← iwahoriWeylBruhatPartialOrder_le_iff] at h ⊢
  exact (b.maximal_mem_admissibleSet_iff.mpr ⟨ν, hν, rfl⟩).2 hx h

section SurjOn

/-! The following results assume that every element of the finite Weyl group is the linear part of
an element of `W_J`. This holds in particular if `J` is special, by
`RootPairing.Base.IsSpecialParahoric.surjOn`. -/

variable (hJ : SurjOn (fun f : P.extendedAffineWeylGroup ↦ f.val.linear) (b.parahoricWeylGroup J)
  (Subgroup.closure (range P.coreflection)))
include hJ

/-- At special level, the translations by the Weyl conjugates of `μ` have the same double coset as
the translation by `μ`. -/
theorem parahoricDoubleCosetMk_cocharacterTranslation_eq_of_mem_orbit {μ ν : N}
    (hν : ν ∈ MulAction.orbit (Subgroup.closure (range P.coreflection)) μ) :
    b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd ν)) =
      b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd μ)) := by
  obtain ⟨w, rfl⟩ := MulAction.mem_orbit_iff.mp hν
  obtain ⟨f, hf, hw⟩ := hJ w.property
  rw [Subgroup.smul_def, LinearEquiv.smul_def, ← hw]
  exact parahoricDoubleCosetMk_cocharacterTranslation_linear_apply hf μ

/-- **The greatest element of the admissible set at special level** is the double coset of the
translation by `μ`. -/
theorem isGreatest_parahoricAdmissibleSet (μ : N) :
    IsGreatest (b.parahoricAdmissibleSet J μ)
      (b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd μ))) := by
  refine ⟨b.parahoricDoubleCosetMk_cocharacterTranslation_self_mem_parahoricAdmissibleSet J μ,
    fun D hD ↦ ?_⟩
  obtain ⟨ν, hν, hD⟩ := mem_parahoricAdmissibleSet_iff.mp hD
  exact hD.trans_eq (parahoricDoubleCosetMk_cocharacterTranslation_eq_of_mem_orbit hJ hν)

/-- **The admissible set at special level has a unique maximal element**, the double coset of the
translation by `μ`. -/
theorem maximal_mem_parahoricAdmissibleSet_iff {μ : N} {D : b.ParahoricDoubleCoset J J} :
    Maximal (· ∈ b.parahoricAdmissibleSet J μ) D ↔
      D = b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd μ)) :=
  (isGreatest_parahoricAdmissibleSet hJ μ).maximal_iff

/-- At special level, a double coset is admissible exactly when it lies below that of the
translation by `μ`. -/
theorem parahoricAdmissibleSet_eq_Iic (μ : N) :
    b.parahoricAdmissibleSet J μ =
      Iic (b.parahoricDoubleCosetMk J J (P.cocharacterTranslation (.ofAdd μ))) :=
  have h := isGreatest_parahoricAdmissibleSet hJ μ
  Subset.antisymm h.2 ((b.isLowerSet_parahoricAdmissibleSet J μ).Iic_subset h.1)

end SurjOn

end RootPairing.Base
