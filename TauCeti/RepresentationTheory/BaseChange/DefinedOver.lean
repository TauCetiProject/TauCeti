/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.CoeffTwist
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.RepresentationTheory.CoeffTwist.Charpoly
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Representations defined over a smaller coefficient ring

Let `K` be an algebra over a commutative semiring `k`. A representation `ρ` of a monoid `G` on a
`K`-module `V` is *defined over `k`* if `V` contains a `G`-stable `k`-submodule `W` with
`K ⊗[k] W → V` bijective. Such a `W` is a `k`-form, or a model over `k`, of `ρ`. Equivalently, `ρ`
is equivalent to the extension of scalars of a representation over `k`. When `k` is a field, a third
form of the condition is that the matrix coefficients of all the `ρ g` in a suitable basis of `V`
lie in `k`.

For an extension `K` of a field `E`, the representation is *defined over a finite extension of `E`*
if it is defined over an intermediate field `F` of `K / E` with `F` finite over `E`. For `E = ℚ`
and `K = ℂ` this says that `ρ` has a model over a number field. The property depends on `E` only up
to finite extensions, and it is preserved by twisting the coefficients by an automorphism of `K`
over `E`.

A representation over `K` with traces in `E` need not be defined over `E` itself. For example, the
standard representation over `ℂ` of the unit group of a quaternion algebra over `ℚ` which is not
split has rational traces, but is only defined over the fields splitting the algebra.

## Main definitions

* `Representation.IsDefinedOver k ρ`: the representation `ρ` is defined over `k`.
* `Subrepresentation.baseChangeEquivOfIsBaseChange`: the equivalence `K ⊗[k] W ≃ V` for a `k`-form
  `W` of `V`.
* `Representation.IsDefinedOverFiniteExtension E ρ`: the representation `ρ` over `K` is defined over
  a finite extension of `E` in `K`.

## Main results

* `Representation.isDefinedOver_iff_exists_equiv`: being defined over `k` means being equivalent to
  an extension of scalars from `k`; `Representation.isDefinedOver_of_equiv` has no restriction on
  universes.
* `Representation.isDefinedOver_iff_exists_basis`: the characterization by matrix coefficients, over
  a field.
* `Representation.IsDefinedOver.tower_top`, `Representation.IsDefinedOver.comp`,
  `Representation.IsDefinedOver.coeffTwist`: change of `k`, of the group, and of the coefficients.
* `Representation.isDefinedOver_comp_iff_of_surjective`: inflation along a surjective homomorphism
  does not change the condition.
* `Representation.isDefinedOverFiniteExtension_iff_of_finiteDimensional`: replacing `E` by a finite
  extension does not change the condition.
* `Representation.isDefinedOverFiniteExtension_coeffTwist_iff`: invariance under twisting by an
  automorphism of `K` over `E`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.2 and §9.1, for models over number fields.
* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  §29.
-/

public section

open TensorProduct Module

namespace Representation

universe u

section Semiring

variable (k : Type*) {K G V : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K] [Monoid G]
  [AddCommMonoid V] [Module K V] [Module k V] [IsScalarTower k K V]

/-- A representation `ρ` over `K` is **defined over `k`** if its space contains a `k`-submodule `W`,
stable under the action, from which it is obtained by extension of scalars: the map
`K ⊗[k] W → V`, `c ⊗ w ↦ c • w`, is bijective. -/
def IsDefinedOver (ρ : Representation K G V) : Prop :=
  ∃ W : Subrepresentation (ρ.restrictScalars k), IsBaseChange K W.toSubmodule.subtype

variable {k} {ρ : Representation K G V}

/-- Unfolding of `Representation.IsDefinedOver`: `ρ` is defined over `k` when it has a `k`-form. -/
theorem isDefinedOver_iff : ρ.IsDefinedOver k ↔
    ∃ W : Subrepresentation (ρ.restrictScalars k), IsBaseChange K W.toSubmodule.subtype :=
  Iff.rfl

/-- A representation obtained by extension of scalars, along an equivariant `k`-linear map, from a
representation over `k` is defined over `k`. -/
theorem isDefinedOver_of_isBaseChange {W : Type*} [AddCommMonoid W] [Module k W]
    (σ : Representation k G W) {f : W →ₗ[k] V} (hf : IsBaseChange K f)
    (hσ : ∀ g w, f (σ g w) = ρ g (f w)) : ρ.IsDefinedOver k := by
  refine ⟨⟨LinearMap.range f, ?_⟩, ?_⟩
  · rintro g _ ⟨w, rfl⟩
    exact ⟨σ g w, by simp [hσ]⟩
  · -- `K ⊗ W → K ⊗ range f` is surjective and `K ⊗ W → V` is bijective.
    have hsurj : Function.Surjective (f.rangeRestrict.baseChange K) := by
      simpa [LinearMap.baseChange_eq_lTensor] using
        LinearMap.lTensor_surjective K f.surjective_rangeRestrict
    have hcomp : (LinearMap.range f).subtype.liftBaseChange K ∘ f.rangeRestrict.baseChange K =
        f.liftBaseChange K := by
      rw [← LinearMap.coe_comp]
      exact congrArg _ (by ext; simp)
    have hbij := hf.liftBaseChange_bijective
    rw [← hcomp] at hbij
    exact IsBaseChange.iff_liftBaseChange_bijective.2
      ⟨hbij.1.of_comp_right hsurj, hbij.2.of_comp⟩

/-- A representation equivalent to an extension of scalars from `k` is defined over `k`. -/
theorem isDefinedOver_of_equiv {W : Type*} [AddCommMonoid W] [Module k W]
    (σ : Representation k G W) (e : (σ.baseChange K).Equiv ρ) : ρ.IsDefinedOver k :=
  isDefinedOver_of_isBaseChange σ (f := e.toLinearEquiv.toLinearMap.restrictScalars k ∘ₗ
      TensorProduct.mk k K W 1)
    (IsBaseChange.of_equiv e.toLinearEquiv fun _ ↦ by simp) fun g w ↦ by
      simpa using LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (1 ⊗ₜ w)

/-- An extension of scalars from `k` is defined over `k`. -/
theorem isDefinedOver_baseChange {W : Type*} [AddCommMonoid W] [Module k W]
    (σ : Representation k G W) : (σ.baseChange K).IsDefinedOver k :=
  isDefinedOver_of_equiv σ (.refl _)

/-- Every representation over `K` is defined over `K`. -/
theorem isDefinedOver_self (ρ : Representation K G V) : ρ.IsDefinedOver K :=
  isDefinedOver_of_equiv ρ ρ.baseChangeSelfEquiv

/-- The extension of scalars of a `k`-form is equivalent to the representation. -/
noncomputable def _root_.Subrepresentation.baseChangeEquivOfIsBaseChange
    (W : Subrepresentation (ρ.restrictScalars k)) (hW : IsBaseChange K W.toSubmodule.subtype) :
    (W.toRepresentation.baseChange K).Equiv ρ :=
  .mk hW.equiv fun g ↦ by
    ext w
    simp [Subrepresentation.toRepresentation_apply]

/-- The identification `K ⊗[k] W ≃ V` for a `k`-form `W` of `V` sends `c ⊗ w` to `c • w`. -/
@[simp]
theorem _root_.Subrepresentation.baseChangeEquivOfIsBaseChange_tmul
    (W : Subrepresentation (ρ.restrictScalars k)) (hW : IsBaseChange K W.toSubmodule.subtype)
    (c : K) (w : W.toSubmodule) : W.baseChangeEquivOfIsBaseChange hW (c ⊗ₜ w) = c • (w : V) :=
  hW.equiv_tmul c w

/-- The inverse of the identification `K ⊗[k] W ≃ V` for a `k`-form `W` of `V` sends `w ∈ W` to
`1 ⊗ w`. -/
@[simp]
theorem _root_.Subrepresentation.baseChangeEquivOfIsBaseChange_symm_coe
    (W : Subrepresentation (ρ.restrictScalars k)) (hW : IsBaseChange K W.toSubmodule.subtype)
    (w : W.toSubmodule) : (W.baseChangeEquivOfIsBaseChange hW).symm (w : V) = 1 ⊗ₜ w :=
  hW.equiv_symm_apply w

/-- A representation is defined over `k` exactly when it is equivalent to the extension of scalars
of a representation over `k`. -/
theorem isDefinedOver_iff_exists_equiv {K G : Type*} {V : Type u} [CommSemiring K] [Algebra k K]
    [Monoid G] [AddCommMonoid V] [Module K V] [Module k V] [IsScalarTower k K V]
    {ρ : Representation K G V} : ρ.IsDefinedOver k ↔
    ∃ (W : Type u) (_ : AddCommMonoid W) (_ : Module k W) (σ : Representation k G W),
      Nonempty ((σ.baseChange K).Equiv ρ) :=
  ⟨fun ⟨W, hW⟩ ↦ ⟨_, _, _, W.toRepresentation, ⟨W.baseChangeEquivOfIsBaseChange hW⟩⟩,
    fun ⟨_, _, _, σ, ⟨e⟩⟩ ↦ isDefinedOver_of_equiv σ e⟩

/-- Being defined over `k` is invariant under equivalence. -/
theorem Equiv.isDefinedOver_iff {V' : Type*} [AddCommMonoid V'] [Module K V'] [Module k V']
    [IsScalarTower k K V'] {ρ' : Representation K G V'} (e : ρ.Equiv ρ') :
    ρ.IsDefinedOver k ↔ ρ'.IsDefinedOver k :=
  ⟨fun ⟨W, hW⟩ ↦ isDefinedOver_of_equiv _ ((W.baseChangeEquivOfIsBaseChange hW).trans e),
    fun ⟨W, hW⟩ ↦ isDefinedOver_of_equiv _ ((W.baseChangeEquivOfIsBaseChange hW).trans e.symm)⟩

/-- A representation defined over `k` is defined over every intermediate ring `k → k' → K`. -/
theorem IsDefinedOver.tower_top {k' : Type*} [CommSemiring k'] [Algebra k k'] [Algebra k' K]
    [IsScalarTower k k' K] [Module k' V] [IsScalarTower k' K V] (h : ρ.IsDefinedOver k) :
    ρ.IsDefinedOver k' := by
  obtain ⟨W, hW⟩ := h
  exact isDefinedOver_of_equiv (W.toRepresentation.baseChange k')
    ((baseChangeTowerEquiv _).trans (W.baseChangeEquivOfIsBaseChange hW))

/-- The restriction along `φ : H →* G` of a representation defined over `k` is defined over `k`. -/
theorem IsDefinedOver.comp {H : Type*} [Monoid H] (h : ρ.IsDefinedOver k) (φ : H →* G) :
    IsDefinedOver k (ρ.comp φ) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨⟨W.toSubmodule, fun g _ hv ↦ by
    simpa using W.apply_mem_toSubmodule (φ g) hv⟩, hW⟩

/-- A representation is defined over `k` if and only if its inflation along a surjective
homomorphism is: the stable submodules are the same. -/
theorem isDefinedOver_comp_iff_of_surjective {H : Type*} [Monoid H] {φ : H →* G}
    (hφ : Function.Surjective φ) : IsDefinedOver k (ρ.comp φ) ↔ ρ.IsDefinedOver k := by
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨⟨W.toSubmodule, fun g v hv ↦ ?_⟩, hW⟩, fun h ↦ h.comp φ⟩
  obtain ⟨h, rfl⟩ := hφ g
  simpa using W.apply_mem_toSubmodule h hv

/-- A representation whose operators have all their matrix coefficients in `k`, for some basis of
the space, is defined over `k`. -/
theorem isDefinedOver_of_basis {ι : Type*} (b : Basis ι K V)
    (h : ∀ g i j, b.repr (ρ g (b i)) j ∈ Set.range (algebraMap k K)) : ρ.IsDefinedOver k := by
  refine ⟨⟨Submodule.span k (Set.range b), fun g v hv ↦ ?_⟩, b.isBaseChange_span⟩
  refine (Submodule.span_le (p := (Submodule.span k (Set.range b)).comap (ρ.restrictScalars k g))).2
    ?_ hv
  rintro _ ⟨i, rfl⟩
  exact (b.mem_span_range_iff_forall_repr_mem _).2 (by simpa using h g i)

end Semiring

section Field

variable {k K G : Type*} [Field k] [Field K] [Algebra k K] [Monoid G]

/-- **Rationality in coordinates.** Over a field `k`, a representation is defined over `k` exactly
when some basis of its space puts all the matrix coefficients of the operators in `k`. -/
theorem isDefinedOver_iff_exists_basis {V : Type u} [AddCommGroup V] [Module K V] [Module k V]
    [IsScalarTower k K V] {ρ : Representation K G V} :
    ρ.IsDefinedOver k ↔ ∃ (ι : Type u) (b : Basis ι K V),
      ∀ g i j, b.repr (ρ g (b i)) j ∈ Set.range (algebraMap k K) := by
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨_, hW.basis (Basis.ofVectorSpace k W.toSubmodule), fun g i j ↦ ?_⟩,
    fun ⟨_, b, h⟩ ↦ isDefinedOver_of_basis b h⟩
  have := hW.basis_repr_comp_apply (Basis.ofVectorSpace k W.toSubmodule)
    (W.toRepresentation g (Basis.ofVectorSpace k W.toSubmodule i)) j
  exact ⟨_, by simpa [hW.basis_apply, Subrepresentation.toRepresentation_apply] using this.symm⟩

end Field

section FiniteExtension

variable (E : Type*) {K G V : Type*} [Field E] [Field K] [Algebra E K] [Monoid G] [AddCommGroup V]
  [Module K V]

/-- A representation over an extension `K` of a field `E` is **defined over a finite extension of
`E`** if it is defined over a subfield of `K` which is finite over `E`. For `E = ℚ` this says that
it has a model over a number field contained in `K`. -/
def IsDefinedOverFiniteExtension (ρ : Representation K G V) : Prop :=
  ∃ F : IntermediateField E K, FiniteDimensional E F ∧ ρ.IsDefinedOver F

variable {E} {ρ : Representation K G V}

/-- Unfolding of `Representation.IsDefinedOverFiniteExtension`: `ρ` is defined over an intermediate
field of `K / E` which is finite over `E`. -/
theorem isDefinedOverFiniteExtension_iff : ρ.IsDefinedOverFiniteExtension E ↔
    ∃ F : IntermediateField E K, FiniteDimensional E F ∧ ρ.IsDefinedOver F :=
  Iff.rfl

/-- A representation defined over a finite extension `F` of `E` is defined over a finite extension
of `E`. The field `F` need not be given as a subfield of `K`. -/
theorem IsDefinedOver.isDefinedOverFiniteExtension {F : Type*} [Field F] [Algebra E F]
    [Algebra F K] [IsScalarTower E F K] [FiniteDimensional E F] [Module F V] [IsScalarTower F K V]
    (h : ρ.IsDefinedOver F) : ρ.IsDefinedOverFiniteExtension E := by
  let i := IsScalarTower.toAlgHom E F K
  let : Algebra F i.fieldRange := i.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower F i.fieldRange K := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨i.fieldRange, LinearMap.finiteDimensional_range i.toLinearMap, h.tower_top⟩

/-- Being defined over a finite extension of `E` is invariant under equivalence. -/
theorem Equiv.isDefinedOverFiniteExtension_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    {ρ' : Representation K G V'} (e : ρ.Equiv ρ') :
    ρ.IsDefinedOverFiniteExtension E ↔ ρ'.IsDefinedOverFiniteExtension E :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ e.isDefinedOver_iff

/-- **Independence of the base field.** For a finite extension `F` of `E`, being defined over a
finite extension of `F` is the same as being defined over a finite extension of `E`. -/
theorem isDefinedOverFiniteExtension_iff_of_finiteDimensional (F : Type*) [Field F] [Algebra E F]
    [Algebra F K] [IsScalarTower E F K] [FiniteDimensional E F] :
    ρ.IsDefinedOverFiniteExtension F ↔ ρ.IsDefinedOverFiniteExtension E := by
  refine ⟨fun ⟨L, _, hL⟩ ↦ ?_, fun ⟨L, _, hL⟩ ↦ ?_⟩
  · have : FiniteDimensional E (L.restrictScalars E) := FiniteDimensional.trans E F L
    exact ⟨L.restrictScalars E, this, hL⟩
  · -- The compositum of `F` and `L` in `K` is finite over `F` and contains `L`.
    let i := IsScalarTower.toAlgHom E F K
    have : FiniteDimensional E i.fieldRange := LinearMap.finiteDimensional_range i.toLinearMap
    let M := i.fieldRange ⊔ L
    let : Algebra F M := ((IntermediateField.inclusion le_sup_left).comp
      i.rangeRestrict).toRingHom.toAlgebra
    have : IsScalarTower F M K := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower E F M := .of_algebraMap_eq fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply E F K x)
    have : FiniteDimensional F M := .right E F M
    let : Algebra L M := (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
    have : IsScalarTower L M K := .of_algebraMap_eq fun _ ↦ rfl
    exact IsDefinedOver.isDefinedOverFiniteExtension (F := M) hL.tower_top

/-- The restriction along `φ : H →* G` of a representation defined over a finite extension of `E`
is defined over a finite extension of `E`. -/
theorem IsDefinedOverFiniteExtension.comp {H : Type*} [Monoid H]
    (h : ρ.IsDefinedOverFiniteExtension E) (φ : H →* G) :
    IsDefinedOverFiniteExtension E (ρ.comp φ) :=
  let ⟨F, hF, hρ⟩ := h
  ⟨F, hF, hρ.comp φ⟩

/-- If `ρ` is defined over the subfield `F` of `K`, its twist by an automorphism `φ` of `K` is
defined over `φ(F)`. -/
theorem IsDefinedOver.coeffTwist {F : IntermediateField E K} (h : ρ.IsDefinedOver F)
    (φ : K ≃ₐ[E] K) :
    (ρ.coeffTwist φ.toRingEquiv).IsDefinedOver (F.map φ.toAlgHom) := by
  obtain ⟨ι, b, hb⟩ := isDefinedOver_iff_exists_basis.1 h
  refine isDefinedOver_of_basis (TauCeti.CoeffTwist.basis φ.toRingEquiv b) fun g i j ↦ ?_
  obtain ⟨a, ha⟩ := hb g i j
  exact ⟨⟨φ a, a, a.property, rfl⟩, by simp [← ha]⟩

/-- **Coefficient twists of a representation defined over a finite extension.** Being defined over
a finite extension of `E` is unchanged by the twist by an `E`-automorphism of `K`. -/
theorem isDefinedOverFiniteExtension_coeffTwist_iff (φ : K ≃ₐ[E] K) :
    (ρ.coeffTwist φ.toRingEquiv).IsDefinedOverFiniteExtension E ↔
      ρ.IsDefinedOverFiniteExtension E := by
  have key {V' : Type _} [AddCommGroup V'] [Module K V'] {ρ' : Representation K G V'}
      (h : ρ'.IsDefinedOverFiniteExtension E) (φ : K ≃ₐ[E] K) :
      (ρ'.coeffTwist φ.toRingEquiv).IsDefinedOverFiniteExtension E := by
    obtain ⟨F, _, hF⟩ := h
    exact ⟨_, inferInstance, hF.coeffTwist φ⟩
  exact ⟨fun h ↦ (ρ.coeffTwistSymmEquiv φ.toRingEquiv).isDefinedOverFiniteExtension_iff.1
    (key h φ.symm), fun h ↦ key h φ⟩

end FiniteExtension

end Representation
