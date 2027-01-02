/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The representation on mirabolic cuspidal functions and its Whittaker functional

Let `K` be a number field with adeles `𝔸`, and let `ψ` be a nontrivial continuous character of `𝔸`
trivial on `K`. The continuous functions on `GLₙ₊₁(𝔸)` which are invariant under the rational
mirabolic subgroup on the left and have vanishing constant terms form a representation
`TauCeti.GlobalNumberFields.mirabolicCuspidalFunctions` of `GLₙ₊₁(𝔸)` by right translation. They are
called cuspidal functions in this file; cusp forms, which are invariant under all of `GLₙ₊₁(K)`, are
examples. A cuspidal function `φ` is determined by its Whittaker coefficient `W_φ`
(`TauCeti.GlobalNumberFields.eq_zero_of_whittakerCoefficient_eq_zero`), and `φ ↦ W_φ(1)` is a
Whittaker functional. This has two consequences for a representation `π` of `GLₙ₊₁(𝔸)`.

* *Genericity.* If `π` has a nonzero equivariant map to the cuspidal functions, it is generic.
* *Multiplicity one.* Let `L` be a space of Whittaker functionals of `π` of dimension at most one.
  Up to scalars there is at most one equivariant map from `π` to the cuspidal functions whose
  Whittaker functional is in `L`, and nonzero ones have the same image. The space `L` is there
  because at the infinite places only continuous Whittaker functionals are unique.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicCuspidalFunctions`: the space of cuspidal functions, as a
  subrepresentation of the right regular representation.
* `TauCeti.GlobalNumberFields.whittakerCoefficientAt`: the linear form `φ ↦ W_φ(x)`.
* `TauCeti.GlobalNumberFields.mirabolicCuspidalWhittakerFunctional`: the Whittaker functional
  `φ ↦ W_φ(1)`.
* `TauCeti.GlobalNumberFields.mirabolicCuspidalToWhittakerFunctionals`: the map from equivariant
  maps `π → mirabolicCuspidalFunctions` to Whittaker functionals of `π`.

## Main results

* `TauCeti.GlobalNumberFields.mirabolicCuspidalToWhittakerFunctionals_injective`: an equivariant map
  to the cuspidal functions is determined by its Whittaker functional.
* `isWhittakerGeneric_of_intertwiningMap_mirabolicCuspidalFunctions_ne_zero`, in the namespace
  `TauCeti.GlobalNumberFields`: genericity.
* `TauCeti.GlobalNumberFields.rank_comap_mirabolicCuspidalToWhittakerFunctionals_le_one`,
  `TauCeti.GlobalNumberFields.exists_units_smul_eq_of_mirabolicCuspidalToWhittakerFunctionals_mem`,
  `TauCeti.GlobalNumberFields.range_eq_of_mirabolicCuspidalToWhittakerFunctionals_mem`: multiplicity
  one.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4,
  §2 and §3.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 209–212.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open Matrix Module NumberField Representation
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

/-- **The mirabolic cuspidal functions on `GLₙ₊₁(𝔸)`**: the continuous functions which are
invariant under left multiplication by the rational mirabolic subgroup and whose constant terms
along the standard maximal parabolic subgroups vanish, with `GLₙ₊₁(𝔸)` acting by right translation.
No growth or finiteness condition is imposed, so cusp forms are examples. -/
def mirabolicCuspidalFunctions : Subrepresentation (rightRegular ℂ (GL (Fin (n + 1)) 𝔸[K]) ℂ) where
  toSubmodule := {
    carrier := {φ | Continuous φ ∧ IsLeftMirabolicInvariant φ ∧ HasVanishingConstantTerms φ}
    add_mem' {φ₁ φ₂} h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2
      h₁.2.1.upperUnitriangularGroupMap_mul h₂.2.1.upperUnitriangularGroupMap_mul h₁.1 h₂.1⟩
    zero_mem' := ⟨continuous_const, isLeftMirabolicInvariant_zero, hasVanishingConstantTerms_zero⟩
    smul_mem' c _ h := ⟨h.1.const_smul c, h.2.1.smul c, h.2.2.smul c⟩ }
  apply_mem_toSubmodule g φ h := by
    have hg : rightRegular ℂ (GL (Fin (n + 1)) 𝔸[K]) ℂ g φ = fun x ↦ φ (x * g) :=
      funext (rightRegular_apply g φ)
    rw [hg]
    exact ⟨h.1.comp (continuous_mul_const g), h.2.1.comp_mul_right g, h.2.2.comp_mul_right g⟩

variable {K n}

/-- The three conditions which define the cuspidal functions. -/
@[simp]
theorem mem_mirabolicCuspidalFunctions_iff {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} :
    φ ∈ mirabolicCuspidalFunctions K n ↔
      Continuous φ ∧ IsLeftMirabolicInvariant φ ∧ HasVanishingConstantTerms φ :=
  Iff.rfl

variable {ψ : AddChar 𝔸[K] Circle}

/-- The Whittaker coefficient of the right translate of `φ` by `g` is the right translate of
`W_φ`. -/
theorem whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply
    (g x : GL (Fin (n + 1)) 𝔸[K]) (φ : (mirabolicCuspidalFunctions K n).toSubmodule) :
    whittakerCoefficient ψ ((mirabolicCuspidalFunctions K n).toRepresentation g φ).val x =
      whittakerCoefficient ψ φ.val (x * g) := by
  rw [Subrepresentation.coe_toRepresentation_apply, whittakerCoefficient_rightRegular_apply]

/-- `W_φ` transforms on the left under an upper unitriangular matrix `u` by `ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
theorem whittakerCoefficient_mirabolicCuspidalFunctions_upperUnitriangularGroup_mul
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (φ : (mirabolicCuspidalFunctions K n).toSubmodule) {u : GL (Fin (n + 1)) 𝔸[K]}
    (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (x : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ.val (u * x) =
      Circle.toUnits (ψ (∑ i : Fin n, u i.castSucc i.succ)) * whittakerCoefficient ψ φ.val x := by
  simpa [UpperUnitriangularGroup.adjacentChar_apply] using
    whittakerCoefficient_upperUnitriangularGroup_mul hK
      φ.property.2.1.upperUnitriangularGroupMap_mul ⟨u, hu⟩ x

/-- The linear form `φ ↦ W_φ(x)` on the cuspidal functions. -/
def whittakerCoefficientAt (hψ : Continuous ψ) (x : GL (Fin (n + 1)) 𝔸[K]) :
    Dual ℂ (mirabolicCuspidalFunctions K n).toSubmodule where
  toFun φ := whittakerCoefficient ψ φ.val x
  map_add' φ₁ φ₂ := by simp [whittakerCoefficient_add hψ φ₁.property.1 φ₂.property.1]
  map_smul' c φ := by simp

/-- The value of the linear form at `φ` is `W_φ(x)`. -/
@[simp]
theorem whittakerCoefficientAt_apply (hψ : Continuous ψ) (x : GL (Fin (n + 1)) 𝔸[K])
    (φ : (mirabolicCuspidalFunctions K n).toSubmodule) :
    whittakerCoefficientAt hψ x φ = whittakerCoefficient ψ φ.val x :=
  (rfl)

/-- **The Whittaker functional `φ ↦ W_φ(1)`** of the representation on the cuspidal functions. -/
def mirabolicCuspidalWhittakerFunctional (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    (mirabolicCuspidalFunctions K n).toRepresentation.whittakerFunctionals
      (Circle.toUnits.compAddChar ψ) :=
  ⟨whittakerCoefficientAt hψ 1, mem_whittakerFunctionals_iff.2 fun u hu φ ↦ by
    rw [whittakerCoefficientAt_apply, whittakerCoefficientAt_apply,
      whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply]
    simpa using
      whittakerCoefficient_mirabolicCuspidalFunctions_upperUnitriangularGroup_mul hK φ hu 1⟩

/-- The value of the Whittaker functional at `φ` is `W_φ(1)`. -/
@[simp]
theorem mirabolicCuspidalWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (φ : (mirabolicCuspidalFunctions K n).toSubmodule) :
    (mirabolicCuspidalWhittakerFunctional (n := n) hψ hK : Dual ℂ _) φ =
      whittakerCoefficient ψ φ.val 1 :=
  (rfl)

/-- The Whittaker realization of the cuspidal functions is `φ ↦ W_φ`. -/
theorem whittakerMap_mirabolicCuspidalWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (φ : (mirabolicCuspidalFunctions K n).toSubmodule) :
    (whittakerMap (mirabolicCuspidalWhittakerFunctional hψ hK) φ).val =
      whittakerCoefficient ψ φ.val := by
  funext g
  rw [whittakerMap_apply_apply, mirabolicCuspidalWhittakerFunctional_apply,
    whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply, one_mul]

/-! ### Representations of `GLₙ₊₁(𝔸)` -/

section Global

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin (n + 1)) 𝔸[K]) V}

variable (π) in
/-- **From maps to cuspidal functions to Whittaker functionals**: an equivariant map `f` from `π` to
the cuspidal functions gives the Whittaker functional `v ↦ W_{f v}(1)` of `π`. -/
def mirabolicCuspidalToWhittakerFunctionals (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation →ₗ[ℂ]
      π.whittakerFunctionals (Circle.toUnits.compAddChar ψ) where
  toFun f := whittakerFunctionalsComap f (mirabolicCuspidalWhittakerFunctional hψ hK)
  map_add' f₁ f₂ := by ext v; simp [whittakerCoefficient_add hψ (f₁ v).property.1 (f₂ v).property.1]
  map_smul' c f := by ext v; simp

/-- The Whittaker functional of `f` is `v ↦ W_{f v}(1)`. -/
@[simp]
theorem mirabolicCuspidalToWhittakerFunctionals_apply_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation) (v : V) :
    (mirabolicCuspidalToWhittakerFunctionals π hψ hK f : Dual ℂ V) v =
      whittakerCoefficient ψ (f v).val 1 := by
  simp [mirabolicCuspidalToWhittakerFunctionals]

/-- **An equivariant map to the cuspidal functions is determined by its Whittaker functional.** -/
theorem mirabolicCuspidalToWhittakerFunctionals_injective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    Function.Injective (mirabolicCuspidalToWhittakerFunctionals (n := n) π hψ hK) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
  refine Subtype.ext (eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK (f v).property.1
    (f v).property.2.1 (f v).property.2.2 (funext fun g ↦ ?_))
  have h := LinearMap.congr_fun (congrArg Subtype.val hf) (π g v)
  rwa [mirabolicCuspidalToWhittakerFunctionals_apply_apply, f.isIntertwining,
    whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply, one_mul] at h

/-- **Cuspidal representations are generic**: a representation of `GLₙ₊₁(𝔸)` with a nonzero
equivariant map to the cuspidal functions has a nonzero Whittaker functional. -/
theorem isWhittakerGeneric_of_intertwiningMap_mirabolicCuspidalFunctions_ne_zero (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {f : IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation} (hf : f ≠ 0) :
    π.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ) :=
  isWhittakerGeneric_iff_exists.2
    ⟨_, (mirabolicCuspidalToWhittakerFunctionals π hψ hK f).property, fun h ↦
      hf ((injective_iff_map_eq_zero _).1
        (mirabolicCuspidalToWhittakerFunctionals_injective hψ h1 hK) f (Subtype.ext h))⟩

/-- **Multiplicity one from uniqueness of Whittaker functionals.** Let `L` be a space of Whittaker
functionals of `π` of dimension at most one, for instance the continuous ones for a suitable
topology on `π`. Then the equivariant maps from `π` to the cuspidal functions whose Whittaker
functional lies in `L` form a space of dimension at most one. -/
theorem rank_comap_mirabolicCuspidalToWhittakerFunctionals_le_one (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1) :
    Module.rank ℂ (L.comap (mirabolicCuspidalToWhittakerFunctionals π hψ hK)) ≤ 1 :=
  Cardinal.lift_le_one_iff.1 <|
    (LinearMap.lift_rank_le_of_injective
      ((mirabolicCuspidalToWhittakerFunctionals π hψ hK).submoduleComap L) fun _ _ h ↦
        Subtype.ext (mirabolicCuspidalToWhittakerFunctionals_injective hψ h1 hK
          (congrArg Subtype.val h))).trans (Cardinal.lift_le_one_iff.2 hL)

/-- Two nonzero equivariant maps from `π` to the cuspidal functions are proportional, if their
Whittaker functionals lie in a space of dimension at most one. -/
theorem exists_units_smul_eq_of_mirabolicCuspidalToWhittakerFunctionals_mem (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1)
    {f f' : IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation}
    (hfL : mirabolicCuspidalToWhittakerFunctionals π hψ hK f ∈ L)
    (hfL' : mirabolicCuspidalToWhittakerFunctionals π hψ hK f' ∈ L) (hf : f ≠ 0) (hf' : f' ≠ 0) :
    ∃ c : ℂˣ, (c : ℂ) • f = f' := by
  have hinj := mirabolicCuspidalToWhittakerFunctionals_injective (π := π) hψ h1 hK
  have hne {g : IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation} (hg : g ≠ 0) :
      mirabolicCuspidalToWhittakerFunctionals π hψ hK g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1
    (Projectivization.mk_eq_mk_of_mem_of_rank_le_one hL hfL' hfL (hne hf') (hne hf))
  exact ⟨c, hinj (by rw [map_smul, ← Units.smul_def, hc])⟩

/-- **Multiplicity one**: two nonzero equivariant maps from `π` to the cuspidal functions have the
same image, if their Whittaker functionals lie in a space of dimension at most one. -/
theorem range_eq_of_mirabolicCuspidalToWhittakerFunctionals_mem (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1)
    {f f' : IntertwiningMap π (mirabolicCuspidalFunctions K n).toRepresentation}
    (hfL : mirabolicCuspidalToWhittakerFunctionals π hψ hK f ∈ L)
    (hfL' : mirabolicCuspidalToWhittakerFunctionals π hψ hK f' ∈ L) (hf : f ≠ 0) (hf' : f' ≠ 0) :
    f.range = f'.range := by
  obtain ⟨c, rfl⟩ :=
    exists_units_smul_eq_of_mirabolicCuspidalToWhittakerFunctionals_mem hψ h1 hK hL hfL hfL' hf hf'
  refine Subrepresentation.toSubmodule_injective ?_
  rw [IntertwiningMap.range_toSubmodule, IntertwiningMap.range_toSubmodule,
    IntertwiningMap.toLinearMap_smul, LinearMap.range_smul _ _ c.ne_zero]

end Global

end TauCeti.GlobalNumberFields
