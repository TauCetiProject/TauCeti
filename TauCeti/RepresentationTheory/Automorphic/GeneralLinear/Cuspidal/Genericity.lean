/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralLinearGroup
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Functions
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Whittaker.RestrictedTensor
import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual
import TauCeti.RepresentationTheory.Whittaker.Uniqueness
import TauCeti.Topology.Algebra.AddChar

/-!
# Genericity of local components and factorization of Whittaker functions

Let `K` be a number field with adeles `𝔸 = K_∞ × 𝔸_f`, and let `ψ` be a nontrivial continuous
character of `𝔸` trivial on `K`. Let `⨂'_v ρ v` be a representation of `GLₙ₊₁(𝔸_f)` on a restricted
tensor product, and `f` an equivariant map from it to the cuspidal functions on `GLₙ₊₁(𝔸)`
(`TauCeti.GlobalNumberFields.mirabolicCuspidalFunctions`). An irreducible cuspidal representation
`π = π_∞ ⊗ π_f` gives such maps `f`, one for each vector of `π_∞`. Write `W_φ` for the Whittaker
coefficient of a cuspidal function `φ`.

* *Genericity.* If `f ≠ 0`, then every `ρ v` is generic. This assumes no uniqueness of Whittaker
  functionals.
* *Uniqueness.* The Whittaker functionals of an irreducible admissible representation of
  `GLₙ₊₁(K_v)`, for the local component of `ψ` at `v`, are unique up to scalars. This uses that the
  local components of `ψ` are nontrivial.
* *Factorization.* Suppose that the Whittaker functionals of each `ρ v` are unique up to scalars.
  Then `W_{f(⨂ₜ t)}(g) = W_∞(g_∞) ∏_v W_{t v}(g_v)`. Here `W_{t v}` is the Whittaker function of
  `t v` for a fixed Whittaker functional `l v` of `ρ v`, and `W_∞(x) = W_{f(⨂ₜ t₀)}(x, 1)` for a
  fixed pure tensor `⨂ₜ t₀` with `l v (t₀ v) = 1` for all `v`. In particular `W_∞` determines `f`.

## Main definitions

* `TauCeti.GlobalNumberFields.finiteWhittakerFunctional`: the Whittaker functional
  `v ↦ W_{f v}(x, 1)` of a representation of `GLₙ₊₁(𝔸_f)`, for `x ∈ GLₙ₊₁(K_∞)`.

## Main results

* `isWhittakerGeneric_localAddChar_of_intertwiningMap_mirabolicCuspidalFunctions_ne_zero`, in the
  namespace `TauCeti.GlobalNumberFields`: genericity of the local components.
* `TauCeti.GlobalNumberFields.rank_whittakerFunctionals_localAddChar_le_one`: uniqueness of the
  local Whittaker functionals, the hypothesis of the following results.
* `TauCeti.GlobalNumberFields.eq_of_forall_whittakerCoefficient_tprod_ofInfiniteGL_eq`: an
  equivariant map `f` is determined by the factor `W_∞`.
* `TauCeti.GlobalNumberFields.whittakerCoefficient_tprod_eq_mul_finprod`,
  `TauCeti.GlobalNumberFields.exists_whittakerCoefficient_tprod_eq_mul_finprod`: factorization.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §2.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open Filter IsDedekindDomain FiniteAdeleRing Matrix Module NumberField NumberField.AdeleRing
  Representation
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {ψ : AddChar 𝔸[K] Circle}

/-- **Uniqueness of Whittaker functionals at the finite places of a number field.** Let `σ` be an
irreducible admissible representation of `GLₙ₊₁(K_v)`, and `ψ_v` the local component of a nontrivial
continuous character `ψ` of `𝔸` trivial on `K`. Then the `ψ_v`-Whittaker functionals of `σ` form a
space of dimension at most one. -/
theorem rank_whittakerFunctionals_localAddChar_le_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : HeightOneSpectrum (𝓞 K)} {σ : Representation ℂ (GL (Fin (n + 1)) (v.adicCompletion K)) V}
    [IsAdmissible σ] (hσ : σ.IsIrreducible) (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    Module.rank ℂ (σ.whittakerFunctionals (Circle.toUnits.compAddChar
      (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v))) ≤ 1 :=
  hσ.rank_whittakerFunctionals_le_one (AddChar.circleToUnits_compAddChar_eq_one_iff.not.2
    (localAddChar_ne_one_of_forall_algebraMap_eq_one hψ h1 hK v))

/-! ### Representations of `GLₙ₊₁(𝔸_f)` -/

section Finite

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 K) K)) V}

/-- **The Whittaker functional `v ↦ W_{f v}(x, 1)`** of a representation `σ` of `GLₙ₊₁(𝔸_f)`, for
an equivariant map `f` from `σ` to the cuspidal functions and `x ∈ GLₙ₊₁(K_∞)`. Its character is the
finite part of `ψ`. -/
def finiteWhittakerFunctional (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) :
    σ.whittakerFunctionals
      (Circle.toUnits.compAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _))) :=
  ⟨whittakerCoefficientAt hψ (ofInfiniteGL (𝓞 K) x) ∘ₗ f.toLinearMap,
    mem_whittakerFunctionals_iff.2 fun u hu v ↦ by
      have hsum : ∑ i : Fin n, (ofFiniteGL u : GL (Fin (n + 1)) 𝔸[K]) i.castSucc i.succ =
          AddMonoidHom.inr _ _ (∑ i : Fin n, u i.castSucc i.succ) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [one_apply_ne i.castSucc_lt_succ.ne]
      simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, f.isIntertwining,
        MonoidHom.comp_apply, whittakerCoefficientAt_apply, MonoidHom.coe_compAddChar,
        Function.comp_apply, AddChar.compAddMonoidHom_apply,
        whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply]
      rw [(commute_ofInfiniteGL_ofFiniteGL x u).eq,
        whittakerCoefficient_mirabolicCuspidalFunctions_upperUnitriangularGroup_mul hK _
        (ofFiniteGL_mem_upperUnitriangularGroup_iff.2 hu), hsum, AddMonoidHom.inr_apply]⟩

/-- The value of the functional at `v` is `W_{f v}(x, 1)`. -/
@[simp]
theorem finiteWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) (v : V) :
    (finiteWhittakerFunctional hψ hK f x : Dual ℂ V) v =
      whittakerCoefficient ψ (f v).val (ofInfiniteGL (𝓞 K) x) := by
  rw [finiteWhittakerFunctional, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
    whittakerCoefficientAt_apply]

/-- The Whittaker function of `v` for the functional of `x` is `y ↦ W_{f v}(x, y)`. -/
theorem whittakerMap_finiteWhittakerFunctional_apply (hψ : Continuous ψ)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (f : IntertwiningMap σ ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL))
    (x : GL (Fin (n + 1)) (InfiniteAdeleRing K)) (v : V)
    (y : GL (Fin (n + 1)) (FiniteAdeleRing (𝓞 K) K)) :
    (whittakerMap (finiteWhittakerFunctional hψ hK f x) v).val y =
      whittakerCoefficient ψ (f v).val (ofInfiniteGL (𝓞 K) x * ofFiniteGL y) := by
  rw [whittakerMap_apply_apply, finiteWhittakerFunctional_apply, f.isIntertwining,
    MonoidHom.comp_apply, whittakerCoefficient_toRepresentation_mirabolicCuspidalFunctions_apply]

/-- If `f ≠ 0`, the functional `v ↦ W_{f v}(x, 1)` is nonzero for some `x`. -/
theorem exists_finiteWhittakerFunctional_ne_zero (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {f : IntertwiningMap σ ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL)}
    (hf : f ≠ 0) : ∃ x, finiteWhittakerFunctional hψ hK f x ≠ 0 := by
  by_contra! h
  refine hf (IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext ?_))
  obtain ⟨hcont, hinv, hconst⟩ := mem_mirabolicCuspidalFunctions_iff.1 (f v).property
  refine eq_zero_of_whittakerCoefficient_eq_zero hψ h1 hK hcont hinv hconst (funext fun g ↦ ?_)
  rw [IntertwiningMap.toLinearMap_apply, ← ofInfiniteGL_map_fst_mul_ofFiniteGL_map_snd g,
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
    ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL)}

/-- **The local components of a cuspidal representation are generic**: if `⨂'_v ρ v` has a nonzero
equivariant map to the cuspidal functions, then every `ρ v` is generic. -/
theorem isWhittakerGeneric_localAddChar_of_intertwiningMap_mirabolicCuspidalFunctions_ne_zero
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (hf : f ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    (ρ v).IsWhittakerGeneric
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v)) := by
  rw [← localAddChar_compAddChar]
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
    (hρ : ∀ v, Module.rank ℂ ((ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v))) ≤ 1)
    (l : ∀ v, (ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v)))
    {t₀ : ∀ v, W v}
    (ht₀ : {v | t₀ v ≠ w v}.Finite) (h₀ : ∀ v, (l v : Dual ℂ (W v)) (t₀ v) = 1) (t : ∀ v, W v)
    (ht : {v | t v ≠ w v}.Finite) (g : GL (Fin (n + 1)) 𝔸[K]) :
    whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t ht)).val g =
      whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
          (ofInfiniteGL (𝓞 K) (GeneralLinearGroup.map (RingHom.fst _ _) g)) *
        ∏ᶠ v, (whittakerMap (l v) (t v)).val
          (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
            (GeneralLinearGroup.map (RingHom.snd _ _) g)) := by
  have h := whittakerMap_restrictedTensorGL_tprod_apply_eq_mul_finprod
    (fun v ↦ by rw [localAddChar_compAddChar]; exact hρ v)
    (finiteWhittakerFunctional hψ hK f (GeneralLinearGroup.map (RingHom.fst _ _) g))
    (fun v ↦ ⟨l v, by rw [localAddChar_compAddChar]; exact (l v).property⟩) ht₀ h₀ t ht
    (GeneralLinearGroup.map (RingHom.snd _ _) g)
  rw [whittakerMap_finiteWhittakerFunctional_apply,
    ofInfiniteGL_map_fst_mul_ofFiniteGL_map_snd] at h
  simpa only [finiteWhittakerFunctional_apply, whittakerMap_apply_apply] using h

/-- **Reduction of multiplicity one to the infinite places.** Suppose that the Whittaker functionals
of each `ρ v` are unique up to scalars, and let `⨂ₜ t₀` be a pure tensor with `l v (t₀ v) = 1` for
all `v`, for Whittaker functionals `l v` of `ρ v`. Then an equivariant map `f` from `⨂'_v ρ v` to
the cuspidal functions is determined by the function `x ↦ W_{f(⨂ₜ t₀)}(x, 1)` on `GLₙ₊₁(K_∞)`. -/
theorem eq_of_forall_whittakerCoefficient_tprod_ofInfiniteGL_eq (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hρ : ∀ v, Module.rank ℂ ((ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v))) ≤ 1)
    (l : ∀ v, (ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v)))
    {t₀ : ∀ v, W v} (ht₀ : {v | t₀ v ≠ w v}.Finite) (h₀ : ∀ v, (l v : Dual ℂ (W v)) (t₀ v) = 1)
    {f' : IntertwiningMap (restrictedTensorGL ρ w hw)
      ((mirabolicCuspidalFunctions K n).toRepresentation.comp ofFiniteGL)}
    (h : ∀ x, whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
        (ofInfiniteGL (𝓞 K) x) =
      whittakerCoefficient ψ (f' (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
        (ofInfiniteGL (𝓞 K) x)) : f = f' := by
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨x, hx⟩ := exists_finiteWhittakerFunctional_ne_zero hψ h1 hK hne
  have h0 : whittakerCoefficient ψ ((f - f') (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
      (ofInfiniteGL (𝓞 K) x) = 0 := by
    rw [← whittakerCoefficientAt_apply hψ, IntertwiningMap.coe_sub, Pi.sub_apply, map_sub,
      whittakerCoefficientAt_apply, whittakerCoefficientAt_apply, h, sub_self]
  refine hx (Subtype.ext (RestrictedTensor.hom_ext_tprod fun t ht ↦ ?_))
  rw [finiteWhittakerFunctional_apply,
    whittakerCoefficient_tprod_eq_mul_finprod hψ hK hρ l ht₀ h₀, map_fst_ofInfiniteGL, h0, zero_mul]
  simp

/-- **Existence of a factorization.** If `f ≠ 0` and the Whittaker functionals of each `ρ v` are
unique up to scalars, there are `l v` and `t₀` as in `whittakerCoefficient_tprod_eq_mul_finprod`,
and the factor `x ↦ W_{f(⨂ₜ t₀)}(x, 1)` at the infinite places is not identically zero. -/
theorem exists_whittakerCoefficient_tprod_eq_mul_finprod (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hρ : ∀ v, Module.rank ℂ ((ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v))) ≤ 1) (hf : f ≠ 0) :
    ∃ (l : ∀ v, (ρ v).whittakerFunctionals
        (Circle.toUnits.compAddChar
          (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v)))
      (t₀ : ∀ v, W v) (ht₀ : {v | t₀ v ≠ w v}.Finite), (∀ v, (l v : Dual ℂ (W v)) (t₀ v) = 1) ∧
      (∃ x, whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
        (ofInfiniteGL (𝓞 K) x) ≠ 0) ∧
      ∀ t ht g, whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t ht)).val g =
        whittakerCoefficient ψ (f (RestrictedTensor.tprod ℂ w t₀ ht₀)).val
            (ofInfiniteGL (𝓞 K) (GeneralLinearGroup.map (RingHom.fst _ _) g)) *
          ∏ᶠ v, (whittakerMap (l v) (t v)).val
            (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
              (GeneralLinearGroup.map (RingHom.snd _ _) g)) := by
  obtain ⟨x, hx⟩ := exists_finiteWhittakerFunctional_ne_zero hψ h1 hK hf
  obtain ⟨l', t₀, ht₀, h₀⟩ := exists_whittakerFunctionals_apply_eq_one_of_restrictedTensorGL
    (finiteWhittakerFunctional hψ hK f x).property fun h ↦ hx (Subtype.ext h)
  let l (v) : (ρ v).whittakerFunctionals
      (Circle.toUnits.compAddChar
        (localAddChar (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) v)) :=
    ⟨l' v, by rw [← localAddChar_compAddChar]; exact (l' v).property⟩
  refine ⟨l, t₀, ht₀, h₀, not_forall.1 fun h ↦ hf ?_,
    whittakerCoefficient_tprod_eq_mul_finprod hψ hK hρ l ht₀ h₀⟩
  refine eq_of_forall_whittakerCoefficient_tprod_ofInfiniteGL_eq hψ h1 hK hρ l ht₀ h₀ fun x ↦ ?_
  simp [h x]

end RestrictedTensor

end Finite

end TauCeti.GlobalNumberFields
