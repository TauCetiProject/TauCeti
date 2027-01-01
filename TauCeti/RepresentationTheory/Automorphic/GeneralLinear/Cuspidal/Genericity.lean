/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralLinearGroup
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Whittaker.RestrictedTensor
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Genericity of cuspidal representations and factorization of Whittaker functions

Let `K` be a number field with adeles `𝔸 = K_∞ × 𝔸_f`, and let `ψ` be a nontrivial continuous
character of `𝔸` trivial on `K`. The continuous functions on `GLₙ₊₁(𝔸)` which are invariant under
the rational mirabolic subgroup on the left and have vanishing constant terms form a representation
`TauCeti.GlobalNumberFields.cuspidalFunctions` of `GLₙ₊₁(𝔸)` by right translation. It contains the
cusp forms. A function `φ` in it is determined by its Whittaker coefficient `W_φ`
(`TauCeti.GlobalNumberFields.eq_zero_of_whittakerCoefficient_eq_zero`), and `φ ↦ W_φ(1)` is a
Whittaker functional. This file draws three conclusions.

* *Genericity.* A representation of `GLₙ₊₁(𝔸)` with a nonzero equivariant map to the cuspidal
  functions is generic. If `⨂'_v ρ v` is a representation of `GLₙ₊₁(𝔸_f)` with a nonzero
  equivariant map to them, then every `ρ v` is generic.
* *Multiplicity one.* Let `π` be a representation of `GLₙ₊₁(𝔸)`, and `L` a space of Whittaker
  functionals of `π` of dimension at most one. Up to scalars there is at most one equivariant map
  from `π` to the cuspidal functions whose Whittaker functional is in `L`, and nonzero ones have the
  same image. The space `L` is there because at the infinite places only continuous Whittaker
  functionals are unique.
* *Factorization.* Suppose that the Whittaker functionals of each `ρ v` are unique up to scalars,
  and let `f` be an equivariant map from `⨂'_v ρ v` to the cuspidal functions. Then
  `W_{f(⨂ₜ t)}(g) = W_∞(g_∞) ∏_v W_{t v}(g_v)`. Here `W_{t v}` is the Whittaker function of `t v`
  for a fixed Whittaker functional `l v` of `ρ v`, and `W_∞(x) = W_{f(⨂ₜ t₀)}(x, 1)` for a fixed
  pure tensor `⨂ₜ t₀` with `l v (t₀ v) = 1` for all `v`.

An irreducible cuspidal representation `π = π_∞ ⊗ π_f` gives maps `f` as above, one for each vector
of `π_∞`. The uniqueness of the local Whittaker functionals is a hypothesis of the factorization
theorems only. Multiplicity one has the space `L` as a parameter instead, and genericity needs
neither.

## Main definitions

* `TauCeti.GlobalNumberFields.cuspidalFunctions`: the space of cuspidal functions, as a
  subrepresentation of the right regular representation.
* `TauCeti.GlobalNumberFields.cuspidalWhittakerFunctional`: the Whittaker functional `φ ↦ W_φ(1)`.
* `TauCeti.GlobalNumberFields.cuspidalToWhittakerFunctionals`: the map from equivariant maps
  `π → cuspidalFunctions` to Whittaker functionals of `π`.
* `TauCeti.GlobalNumberFields.finiteWhittakerFunctional`: the Whittaker functional
  `v ↦ W_{f v}(x, 1)` of a representation of `GLₙ₊₁(𝔸_f)`, for `x ∈ GLₙ₊₁(K_∞)`.

## Main results

* `TauCeti.GlobalNumberFields.isWhittakerGeneric_of_intertwiningMap_cuspidalFunctions_ne_zero`,
  `TauCeti.GlobalNumberFields.isWhittakerGeneric_localAddChar_of_intertwiningMap_ne_zero`: global
  and local genericity.
* `TauCeti.GlobalNumberFields.rank_comap_cuspidalToWhittakerFunctionals_le_one`,
  `TauCeti.GlobalNumberFields.range_eq_of_cuspidalToWhittakerFunctionals_mem`: multiplicity one.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_tprod_eq_mul_finprod`,
  `TauCeti.GlobalNumberFields.exists_whittakerCoefficient_tprod_eq_mul_finprod`: factorization.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §2.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations and
  L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 209–212.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open Filter IsDedekindDomain FiniteAdeleRing Matrix Module NumberField NumberField.AdeleRing
  Representation
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (n : ℕ)

/-- **The cuspidal functions on `GLₙ₊₁(𝔸)`**: the continuous functions which are invariant under
left multiplication by the rational mirabolic subgroup and whose constant terms along the standard
maximal parabolic subgroups vanish, with `GLₙ₊₁(𝔸)` acting by right translation. No growth or
finiteness condition is imposed, so cusp forms are examples. -/
def cuspidalFunctions : Subrepresentation (rightRegular ℂ (GL (Fin (n + 1)) 𝔸[K]) ℂ) where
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
theorem mem_cuspidalFunctions_iff {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} :
    φ ∈ cuspidalFunctions K n ↔
      Continuous φ ∧ IsLeftMirabolicInvariant φ ∧ HasVanishingConstantTerms φ :=
  Iff.rfl

variable {ψ : AddChar 𝔸[K] Circle}

/-- The Whittaker coefficient of the right translate of `φ` by `g` is the right translate of
`W_φ`. -/
theorem whittakerCoefficient_toRepresentation_cuspidalFunctions_apply
    (g x : GL (Fin (n + 1)) 𝔸[K]) (φ : (cuspidalFunctions K n).toSubmodule) :
    whittakerCoefficient ψ ((cuspidalFunctions K n).toRepresentation g φ).val x =
      whittakerCoefficient ψ φ.val (x * g) := by
  have h : ((cuspidalFunctions K n).toRepresentation g φ).val = fun y ↦ φ.val (y * g) :=
    funext (rightRegular_apply g φ.val)
  rw [h, whittakerCoefficient_comp_mul_right]

/-- `W_φ` transforms on the left under an upper unitriangular matrix `u` by `ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
theorem whittakerCoefficient_cuspidalFunctions_mul (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (φ : (cuspidalFunctions K n).toSubmodule) {u : GL (Fin (n + 1)) 𝔸[K]}
    (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) 𝔸[K]) (x : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ φ.val (u * x) =
      Circle.toUnits (ψ (∑ i : Fin n, u i.castSucc i.succ)) * whittakerCoefficient ψ φ.val x := by
  simpa [UpperUnitriangularGroup.adjacentChar_apply] using
    whittakerCoefficient_upperUnitriangularGroup_mul hK
      φ.property.2.1.upperUnitriangularGroupMap_mul ⟨u, hu⟩ x

/-- The linear form `φ ↦ W_φ(x)` on the cuspidal functions. -/
private def whittakerCoefficientAt (hψ : Continuous ψ) (x : GL (Fin (n + 1)) 𝔸[K]) :
    Dual ℂ (cuspidalFunctions K n).toSubmodule where
  toFun φ := whittakerCoefficient ψ φ.val x
  map_add' φ₁ φ₂ := by simp [whittakerCoefficient_add hψ φ₁.property.1 φ₂.property.1]
  map_smul' c φ := by simp

@[simp]
private theorem whittakerCoefficientAt_apply (hψ : Continuous ψ) (x : GL (Fin (n + 1)) 𝔸[K])
    (φ : (cuspidalFunctions K n).toSubmodule) :
    whittakerCoefficientAt hψ x φ = whittakerCoefficient ψ φ.val x :=
  rfl

/-- **The Whittaker functional `φ ↦ W_φ(1)`** of the representation on the cuspidal functions. -/
def cuspidalWhittakerFunctional (hψ : Continuous ψ) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    (cuspidalFunctions K n).toRepresentation.whittakerFunctionals (Circle.toUnits.compAddChar ψ) :=
  ⟨whittakerCoefficientAt hψ 1, mem_whittakerFunctionals_iff.2 fun u hu φ ↦ by
    refine (whittakerCoefficient_toRepresentation_cuspidalFunctions_apply u 1 φ).trans ?_
    simpa using whittakerCoefficient_cuspidalFunctions_mul hK φ hu 1⟩

/-- The value of the Whittaker functional at `φ` is `W_φ(1)`. -/
@[simp]
theorem cuspidalWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (φ : (cuspidalFunctions K n).toSubmodule) :
    (cuspidalWhittakerFunctional (n := n) hψ hK : Dual ℂ _) φ = whittakerCoefficient ψ φ.val 1 :=
  (rfl)

/-- The Whittaker realization of the cuspidal functions is `φ ↦ W_φ`. -/
theorem whittakerMap_cuspidalWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (φ : (cuspidalFunctions K n).toSubmodule) :
    (whittakerMap (cuspidalWhittakerFunctional hψ hK) φ).val = whittakerCoefficient ψ φ.val := by
  funext g
  rw [whittakerMap_apply_apply, cuspidalWhittakerFunctional_apply,
    whittakerCoefficient_toRepresentation_cuspidalFunctions_apply, one_mul]

/-! ### Representations of `GLₙ₊₁(𝔸)` -/

section Global

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin (n + 1)) 𝔸[K]) V}

variable (π) in
/-- **From maps to cuspidal functions to Whittaker functionals**: an equivariant map `f` from `π` to
the cuspidal functions gives the Whittaker functional `v ↦ W_{f v}(1)` of `π`. -/
def cuspidalToWhittakerFunctionals (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    IntertwiningMap π (cuspidalFunctions K n).toRepresentation →ₗ[ℂ]
      π.whittakerFunctionals (Circle.toUnits.compAddChar ψ) where
  toFun f := whittakerFunctionalsComap f (cuspidalWhittakerFunctional hψ hK)
  map_add' f₁ f₂ := by ext v; simp [whittakerCoefficient_add hψ (f₁ v).property.1 (f₂ v).property.1]
  map_smul' c f := by ext v; simp

/-- The Whittaker functional of `f` is `v ↦ W_{f v}(1)`. -/
@[simp]
theorem cuspidalToWhittakerFunctionals_apply_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap π (cuspidalFunctions K n).toRepresentation) (v : V) :
    (cuspidalToWhittakerFunctionals π hψ hK f : Dual ℂ V) v =
      whittakerCoefficient ψ (f v).val 1 := by
  simp [cuspidalToWhittakerFunctionals]

/-- **An equivariant map to the cuspidal functions is determined by its Whittaker functional.** -/
theorem cuspidalToWhittakerFunctionals_injective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    Function.Injective (cuspidalToWhittakerFunctionals (n := n) π hψ hK) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_)
  refine Subtype.ext (eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK (f v).property.1
    (f v).property.2.1 (f v).property.2.2 (funext fun g ↦ ?_))
  have h := LinearMap.congr_fun (congrArg Subtype.val hf) (π g v)
  rwa [cuspidalToWhittakerFunctionals_apply_apply, f.isIntertwining,
    whittakerCoefficient_toRepresentation_cuspidalFunctions_apply, one_mul] at h

/-- **Cuspidal representations are generic**: a representation of `GLₙ₊₁(𝔸)` with a nonzero
equivariant map to the cuspidal functions has a nonzero Whittaker functional. -/
theorem isWhittakerGeneric_of_intertwiningMap_cuspidalFunctions_ne_zero (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {f : IntertwiningMap π (cuspidalFunctions K n).toRepresentation} (hf : f ≠ 0) :
    π.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ) :=
  isWhittakerGeneric_iff_exists.2 ⟨_, (cuspidalToWhittakerFunctionals π hψ hK f).property, fun h ↦
    hf ((injective_iff_map_eq_zero _).1 (cuspidalToWhittakerFunctionals_injective hψ h1 hK) f
      (Subtype.ext h))⟩

/-- **Multiplicity one from uniqueness of Whittaker functionals.** Let `L` be a space of Whittaker
functionals of `π` of dimension at most one, for instance the continuous ones for a suitable
topology on `π`. Then the equivariant maps from `π` to the cuspidal functions whose Whittaker
functional lies in `L` form a space of dimension at most one. -/
theorem rank_comap_cuspidalToWhittakerFunctionals_le_one (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1) :
    Module.rank ℂ (L.comap (cuspidalToWhittakerFunctionals π hψ hK)) ≤ 1 :=
  Cardinal.lift_le_one_iff.1 <|
    (LinearMap.lift_rank_le_of_injective
      ((cuspidalToWhittakerFunctionals π hψ hK).submoduleComap L) fun _ _ h ↦
        Subtype.ext (cuspidalToWhittakerFunctionals_injective hψ h1 hK
          (congrArg Subtype.val h))).trans (Cardinal.lift_le_one_iff.2 hL)

/-- Two nonzero equivariant maps from `π` to the cuspidal functions are proportional, if their
Whittaker functionals lie in a space of dimension at most one. -/
theorem exists_units_smul_eq_of_cuspidalToWhittakerFunctionals_mem (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1)
    {f f' : IntertwiningMap π (cuspidalFunctions K n).toRepresentation}
    (hfL : cuspidalToWhittakerFunctionals π hψ hK f ∈ L)
    (hfL' : cuspidalToWhittakerFunctionals π hψ hK f' ∈ L) (hf : f ≠ 0) (hf' : f' ≠ 0) :
    ∃ c : ℂˣ, (c : ℂ) • f = f' := by
  have hinj := cuspidalToWhittakerFunctionals_injective (π := π) hψ h1 hK
  have hne {g : IntertwiningMap π (cuspidalFunctions K n).toRepresentation} (hg : g ≠ 0) :
      cuspidalToWhittakerFunctionals π hψ hK g ≠ 0 := (map_ne_zero_iff _ hinj).2 hg
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1
    (Projectivization.mk_eq_mk_of_mem_of_rank_le_one hL hfL' hfL (hne hf') (hne hf))
  exact ⟨c, hinj (by rw [map_smul, ← Units.smul_def, hc])⟩

/-- **Multiplicity one**: two nonzero equivariant maps from `π` to the cuspidal functions have the
same image, if their Whittaker functionals lie in a space of dimension at most one. -/
theorem range_eq_of_cuspidalToWhittakerFunctionals_mem (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {L : Submodule ℂ (π.whittakerFunctionals (Circle.toUnits.compAddChar ψ))}
    (hL : Module.rank ℂ L ≤ 1)
    {f f' : IntertwiningMap π (cuspidalFunctions K n).toRepresentation}
    (hfL : cuspidalToWhittakerFunctionals π hψ hK f ∈ L)
    (hfL' : cuspidalToWhittakerFunctionals π hψ hK f' ∈ L) (hf : f ≠ 0) (hf' : f' ≠ 0) :
    f.range = f'.range := by
  obtain ⟨c, rfl⟩ :=
    exists_units_smul_eq_of_cuspidalToWhittakerFunctionals_mem hψ h1 hK hL hfL hfL' hf hf'
  refine SetLike.ext fun φ ↦ ?_
  rw [IntertwiningMap.mem_range, IntertwiningMap.mem_range]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨(↑c⁻¹ : ℂ) • v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨(c : ℂ) • v, ?_⟩⟩
  · simp [← hv]
  · simp [← hv]

end Global

/-! ### Representations of `GLₙ₊₁(𝔸_f)` -/

section Finite

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 K) K)) V}

/-- **The Whittaker functional `v ↦ W_{f v}(x, 1)`** of a representation `σ` of `GLₙ₊₁(𝔸_f)`, for
an equivariant map `f` from `σ` to the cuspidal functions and `x ∈ GLₙ₊₁(K_∞)`. Its character is the
finite part of `ψ`. -/
def finiteWhittakerFunctional (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((cuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) : σ.whittakerFunctionals (finiteAddChar ψ) :=
  ⟨whittakerCoefficientAt hψ (ofInfiniteGL (𝓞 K) x) ∘ₗ f.toLinearMap,
    mem_whittakerFunctionals_iff.2 fun u hu v ↦ by
      have hsum : ∑ i : Fin n, (ofFiniteGL u : GL (Fin (n + 1)) 𝔸[K]) i.castSucc i.succ =
          AddMonoidHom.inr _ _ (∑ i : Fin n, u i.castSucc i.succ) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [one_apply_ne i.castSucc_lt_succ.ne]
      simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, f.isIntertwining,
        MonoidHom.comp_apply, whittakerCoefficientAt_apply, finiteAddChar_apply,
        whittakerCoefficient_toRepresentation_cuspidalFunctions_apply]
      rw [(commute_ofInfiniteGL_ofFiniteGL x u).eq, whittakerCoefficient_cuspidalFunctions_mul hK _
        (ofFiniteGL_mem_upperUnitriangularGroup_iff.2 hu), hsum, AddMonoidHom.inr_apply]⟩

/-- The value of the functional at `v` is `W_{f v}(x, 1)`. -/
@[simp]
theorem finiteWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((cuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) (v : V) :
    (finiteWhittakerFunctional hψ hK f x : Dual ℂ V) v =
      whittakerCoefficient ψ (f v).val (ofInfiniteGL (𝓞 K) x) :=
  (rfl)

/-- The Whittaker function of `v` for the functional of `x` is `y ↦ W_{f v}(x, y)`. -/
theorem whittakerMap_finiteWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((cuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) (v : V)
    (y : GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 K) K)) :
    (whittakerMap (finiteWhittakerFunctional hψ hK f x) v).val y =
      whittakerCoefficient ψ (f v).val (ofInfiniteGL (𝓞 K) x * ofFiniteGL y) := by
  rw [whittakerMap_apply_apply, finiteWhittakerFunctional_apply, f.isIntertwining,
    MonoidHom.comp_apply, whittakerCoefficient_toRepresentation_cuspidalFunctions_apply]

/-- If `f ≠ 0`, the functional `v ↦ W_{f v}(x, 1)` is nonzero for some `x`. -/
theorem exists_finiteWhittakerFunctional_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {f : IntertwiningMap σ ((cuspidalFunctions K n).toRepresentation.comp ofFiniteGL)}
    (hf : f ≠ 0) : ∃ x, finiteWhittakerFunctional hψ hK f x ≠ 0 := by
  by_contra! h
  refine hf (IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext ?_))
  refine eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK (f v).property.1
    (f v).property.2.1 (f v).property.2.2 (funext fun g ↦ ?_)
  rw [IntertwiningMap.toLinearMap_apply, ← ofInfiniteGL_mul_ofFiniteGL g,
    ← whittakerMap_finiteWhittakerFunctional_apply hψ hK, h]
  simp

section RestrictedTensor

variable [DecidableEq (HeightOneSpectrum (𝓞 K))] {W : HeightOneSpectrum (𝓞 K) → Type*}
  [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
  {ρ : ∀ v : HeightOneSpectrum (𝓞 K),
    Representation ℂ (GL (Fin (n + 1)) (v.adicCompletion K)) (W v)}
  {w : ∀ v, W v}
  {hw : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ g ∈ (GeneralLinearGroup.map
    (n := Fin (n + 1)) (v.adicCompletionIntegers K).subtype).range, ρ v g (w v) = w v}
  {f : IntertwiningMap (restrictedTensorGL ρ w hw)
    ((cuspidalFunctions K n).toRepresentation.comp ofFiniteGL)}

/-- **The local components of a cuspidal representation are generic**: if `⨂'_v ρ v` has a nonzero
equivariant map to the cuspidal functions, then every `ρ v` is generic. -/
theorem isWhittakerGeneric_localAddChar_of_intertwiningMap_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hf : f ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    (ρ v).IsWhittakerGeneric (localAddChar (finiteAddChar ψ) v) := by
  obtain ⟨x, hx⟩ := exists_finiteWhittakerFunctional_ne_zero hψ h1 hK hf
  exact (isWhittakerGeneric_iff_exists.2
    ⟨_, Subtype.property _, fun h ↦ hx (Subtype.ext h)⟩).of_restrictedTensorGL v

/-- **Factorization of the Whittaker coefficient over the finite places.** Suppose that the
Whittaker functionals of each `ρ v` are unique up to scalars. Let `l v` be Whittaker functionals of
`ρ v` and `⨂ₜ t₀` a pure tensor with `l v (t₀ v) = 1` for all `v`. For an equivariant map `f` from
`⨂'_v ρ v` to the cuspidal functions, `W_{f(⨂ₜ t)}(g)` is `W_{f(⨂ₜ t₀)}(g_∞, 1)` times the product
over `v` of the Whittaker functions of the `t v` for `l v`, at the components `g_v`. -/
theorem whittakerCoefficient_tprod_eq_mul_finprod (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hρ : ∀ v, Module.rank ℂ
      ((ρ v).whittakerFunctionals (localAddChar (finiteAddChar ψ) v)) ≤ 1)
    (l : ∀ v, (ρ v).whittakerFunctionals (localAddChar (finiteAddChar ψ) v)) {t₀ : ∀ v, W v}
    (ht₀ : {v | t₀ v ≠ w v}.Finite) (h₀ : ∀ v, (l v : Dual ℂ (W v)) (t₀ v) = 1) (t : ∀ v, W v)
    (ht : {v | t v ≠ w v}.Finite) (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t ht)).val g =
      whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
          (ofInfiniteGL (𝓞 K) (GeneralLinearGroup.map (RingHom.fst _ _) g)) *
        ∏ᶠ v, (whittakerMap (l v) (t v)).val
          (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
            (GeneralLinearGroup.map (RingHom.snd _ _) g)) := by
  rw [← finiteWhittakerFunctional_apply hψ hK, ← whittakerMap_restrictedTensorGL_tprod hρ _ l ht₀ h₀
    t ht, whittakerMap_finiteWhittakerFunctional_apply, ofInfiniteGL_mul_ofFiniteGL]

/-- **Existence of a factorization.** If `f ≠ 0` and the Whittaker functionals of each `ρ v` are
unique up to scalars, there are `l v` and `t₀` as in `whittakerCoefficient_tprod_eq_mul_finprod`,
and the factor `x ↦ W_{f(⨂ₜ t₀)}(x, 1)` at the infinite places is not identically zero. -/
theorem exists_whittakerCoefficient_tprod_eq_mul_finprod (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hρ : ∀ v, Module.rank ℂ
      ((ρ v).whittakerFunctionals (localAddChar (finiteAddChar ψ) v)) ≤ 1) (hf : f ≠ 0) :
    ∃ (l : ∀ v, (ρ v).whittakerFunctionals (localAddChar (finiteAddChar ψ) v)) (t₀ : ∀ v, W v)
      (ht₀ : {v | t₀ v ≠ w v}.Finite), (∀ v, (l v : Dual ℂ (W v)) (t₀ v) = 1) ∧
      (∃ x, whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
        (ofInfiniteGL (𝓞 K) x) ≠ 0) ∧
      ∀ t ht g, whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t ht)).val g =
        whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
            (ofInfiniteGL (𝓞 K) (GeneralLinearGroup.map (RingHom.fst _ _) g)) *
          ∏ᶠ v, (whittakerMap (l v) (t v)).val
            (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
              (GeneralLinearGroup.map (RingHom.snd _ _) g)) := by
  obtain ⟨x, hx⟩ := exists_finiteWhittakerFunctional_ne_zero hψ h1 hK hf
  obtain ⟨l, t₀, ht₀, h₀⟩ := exists_whittakerFunctionals_apply_eq_one
    (finiteWhittakerFunctional hψ hK f x).property fun h ↦ hx (Subtype.ext h)
  have hfac := whittakerCoefficient_tprod_eq_mul_finprod (f := f) hψ hK hρ l ht₀ h₀
  refine ⟨l, t₀, ht₀, h₀, ⟨x, fun h ↦ hx (Subtype.ext (RestrictedTensor.hom_ext_tprod
    fun t ht ↦ ?_))⟩, hfac⟩
  have h' := whittakerMap_restrictedTensorGL_tprod hρ (finiteWhittakerFunctional hψ hK f x) l ht₀ h₀
    t ht 1
  rw [finiteWhittakerFunctional_apply, h, zero_mul, whittakerMap_apply_apply, map_one] at h'
  simpa using h'

end RestrictedTensor

end Finite

end TauCeti.GlobalNumberFields
