/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.WildInertialParameter.EnhancementGroup.Basic
public import TauCeti.GroupTheory.WildInertialParameter.EnhancementGroup.Parameter
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Restriction of enhancements to wild inertia

Let `π : L →* W` be a homomorphism from a topological group to a group `W` with trivial centre, let
`P` be a normal subgroup of `W` and let `ρ : P →* L` be a wild inertial parameter. Let `ψ : D →* L`
be a homomorphism whose values lie in the twisted centralizer `C_L(ρ)`. The example to have in mind
is a Langlands parameter `ψ : W_F × SL₂(ℂ) →* G^∨ ⋊ W_F` whose restriction to wild inertia is `ρ`;
its values lie in `C_L(ρ)` by `MonoidHom.range_le_twistedCentralizer_of_prod`.

Every element of the centre `Z(C_L(ρ))` commutes with `ψ`, and it lies in the kernel of `π` because
`W` has trivial centre. So `Z(C_L(ρ))` is contained in the centralizer `C(ψ)` of `ψ` in the kernel
of `π`. The inclusion induces a homomorphism

`S_ρ = Z(C_L(ρ)) / (Z(L) ∩ ker π) →* S_ψ = C(ψ) / (C(ψ)° · (Z(L) ∩ ker π))`

from the wild enhancement group of `ρ` to the enhancement group of `ψ`. Restriction along it is a
functor from representations of `S_ψ` to representations of `S_ρ`: inflate a representation of
`S_ψ` to `C(ψ)` and restrict it to `Z(C_L(ρ))`. The result is trivial on `Z(L) ∩ ker π`, which is
`Z(G^∨)^{W_F}` for an L-group. The homomorphism need not be injective: `S_ψ` is trivial
whenever `C(ψ)` is connected (`MonoidHom.subsingleton_enhancementGroup`).

The construction is compatible with conjugation by the kernel of `π`.

## Main definitions

* `TauCeti.WildInertialParameter.centerToCentralizer`: the inclusion of `Z(C_L(ρ))` in `C(ψ)`.
* `TauCeti.WildInertialParameter.toEnhancementGroup`: the homomorphism `S_ρ →* S_ψ`.
* `TauCeti.WildInertialParameter.restrictEnhancement`: the restriction functor from representations
  of `S_ψ` to representations of `S_ρ`.

## Main results

* `TauCeti.WildInertialParameter.toEnhancementGroup_enhancementGroupConj` and
  `TauCeti.WildInertialParameter.resFunctor_comp_restrictEnhancement`: conjugation commutes with
  the homomorphism `S_ρ →* S_ψ` and with the restriction of enhancements.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti.WildInertialParameter

variable {D L W : Type*} [Group D] [Group L] [Group W] {P : Subgroup W} [P.Normal] {π : L →* W}

section Center

variable (ρ : WildInertialParameter π P.subtype) (hW : Subgroup.center W = ⊥)

variable {ψ : D →* L} (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer π)

/-- If the values of `ψ` lie in the twisted centralizer of `ρ` and `W` has trivial centre, the
centre of the twisted centralizer of `ρ` is contained in the centralizer of `ψ` in the kernel of
`π`. -/
def centerToCentralizer :
    Subgroup.center (ρ.toMonoidHom.twistedCentralizer π) →*
      ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) :=
  ((Subgroup.subtype _).comp (Subgroup.subtype _)).codRestrict _ fun z ↦
    ⟨by
      rintro _ ⟨d, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨ψ d, hψ ⟨d, rfl⟩⟩),
    ρ.apply_eq_one_of_mem_center hW z⟩

@[simp]
theorem coe_centerToCentralizer_apply
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    (ρ.centerToCentralizer hW hψ z : L) = (z : ρ.toMonoidHom.twistedCentralizer π) :=
  (rfl)

theorem centerToCentralizer_injective : Function.Injective (ρ.centerToCentralizer hW hψ) :=
  fun z z' h ↦ by
    ext
    simpa using congrArg Subtype.val h

end Center

variable [TopologicalSpace L] [IsTopologicalGroup L]

section Restriction

variable (ρ : WildInertialParameter π P.subtype) (hW : Subgroup.center W = ⊥)
  {ψ : D →* L} (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer π)

/-- If the values of `ψ` lie in the twisted centralizer of `ρ` and `W` has trivial centre, the
inclusion of the centre of the twisted centralizer in the centralizer of `ψ` induces a homomorphism
from the wild enhancement group of `ρ` to the enhancement group of `ψ`. -/
def toEnhancementGroup : ρ.EnhancementGroup →* ψ.EnhancementGroup π :=
  QuotientGroup.map _ _ (ρ.centerToCentralizer hW hψ) fun _ hz ↦
    MonoidHom.mem_enhancementKernel_of_mem_center (mem_dualCenter.mp hz).1

@[simp]
theorem toEnhancementGroup_mk (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    ρ.toEnhancementGroup hW hψ (z : ρ.EnhancementGroup) =
      (ρ.centerToCentralizer hW hψ z : ψ.EnhancementGroup π) :=
  (rfl)

/-- An element of the centre of the twisted centralizer of `ρ` is trivial in the enhancement group
of `ψ` exactly when it is the product of an element of the identity component of the centralizer of
`ψ` and a central element of `L`. -/
theorem toEnhancementGroup_mk_eq_one_iff
    {z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)} :
    ρ.toEnhancementGroup hW hψ (z : ρ.EnhancementGroup) = 1 ↔
      ρ.centerToCentralizer hW hψ z ∈ ψ.enhancementKernel π := by
  rw [toEnhancementGroup_mk, QuotientGroup.eq_one_iff]

/-- The **restriction of enhancements** to wild inertia: the functor from representations of the
enhancement group of `ψ` to representations of the wild enhancement group of `ρ`. -/
noncomputable abbrev restrictEnhancement (k : Type u) [Semiring k] :
    Rep.{v} k (ψ.EnhancementGroup π) ⥤ Rep.{v} k ρ.EnhancementGroup :=
  Rep.resFunctor (ρ.toEnhancementGroup hW hψ)

/-- Restriction of enhancements is inflation from the enhancement group of `ψ` to the centralizer of
`ψ`, followed by restriction to the centre of the twisted centralizer of `ρ`. -/
theorem restrictEnhancement_comp_resFunctor_mk' (k : Type u) [Semiring k] :
    ρ.restrictEnhancement hW hψ k ⋙ Rep.resFunctor (QuotientGroup.mk' ρ.dualCenter) =
      (Rep.resFunctor (QuotientGroup.mk' (ψ.enhancementKernel π)) ⋙
        Rep.resFunctor (ρ.centerToCentralizer hW hψ) :
          Rep.{v} k (ψ.EnhancementGroup π) ⥤ _) := by
  rw [← MonoidHom.resFunctor_comp, ← MonoidHom.resFunctor_comp]
  exact congrArg Rep.resFunctor (MonoidHom.ext (ρ.toEnhancementGroup_mk hW hψ))

end Restriction

/-! ### Conjugation -/

section Conj

variable {ρ ρ' : WildInertialParameter π P.subtype} {ψ ψ' : D →* L}

omit [TopologicalSpace L] [IsTopologicalGroup L] in
/-- If the values of `ψ` lie in the twisted centralizer of `ρ`, then the values of the conjugate of
`ψ` by `x` lie in the twisted centralizer of `x • ρ`. -/
theorem range_le_twistedCentralizer_of_conj {x : π.ker} (h : x • ρ = ρ')
    (hc : (MulAut.conj (x : L)).toMonoidHom.comp ψ = ψ')
    (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer π) :
    ψ'.range ≤ ρ'.toMonoidHom.twistedCentralizer π := by
  rw [← hc, MonoidHom.range_comp, ← map_conj_twistedCentralizer h]
  exact Subgroup.map_mono hψ

variable (hW : Subgroup.center W = ⊥) (x : π.ker) (h : x • ρ = ρ')
  (hc : (MulAut.conj (x : L)).toMonoidHom.comp ψ = ψ')
  (hψ : ψ.range ≤ ρ.toMonoidHom.twistedCentralizer π)

/-- The homomorphism from the wild enhancement group of `ρ` to the enhancement group of `ψ` commutes
with conjugation by the kernel of `π`. -/
theorem toEnhancementGroup_enhancementGroupConj (z : ρ.EnhancementGroup) :
    ρ'.toEnhancementGroup hW (range_le_twistedCentralizer_of_conj h hc hψ)
        (enhancementGroupConj x h z) =
      MonoidHom.enhancementGroupConj π (x : L) hc (ρ.toEnhancementGroup hW hψ z) := by
  induction z using QuotientGroup.induction_on with
  | H z =>
    simp only [enhancementGroupConj_mk, toEnhancementGroup_mk, MonoidHom.enhancementGroupConj_mk]
    exact congrArg _ (Subtype.ext (by simp))

/-- Restriction of enhancements commutes with conjugation by the kernel of `π`. -/
theorem resFunctor_comp_restrictEnhancement (k : Type u) [Semiring k] :
    Rep.resFunctor (MonoidHom.enhancementGroupConj π (x : L) hc).toMonoidHom ⋙
        ρ.restrictEnhancement hW hψ k =
      (ρ'.restrictEnhancement hW (range_le_twistedCentralizer_of_conj h hc hψ) k ⋙
        Rep.resFunctor (enhancementGroupConj x h).toMonoidHom :
          Rep.{v} k (ψ'.EnhancementGroup π) ⥤ _) := by
  rw [← MonoidHom.resFunctor_comp, ← MonoidHom.resFunctor_comp]
  exact congrArg Rep.resFunctor (MonoidHom.ext fun z ↦
    (toEnhancementGroup_enhancementGroupConj hW x h hc hψ z).symm)

end Conj

end TauCeti.WildInertialParameter
