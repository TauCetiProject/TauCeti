/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.NumberTheory.RamificationInertia.SeparableDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# The decomposition group acts on the completion

Let `L/K` be an extension of number fields, `v` a finite place of `K`, and `w` a finite place of
`L` above `v`. An automorphism `σ ∈ Aut(L/K)` carries `w` to the place `σ • w`, and extends by
continuity to an isomorphism of completions `L_w ≃ₐ[K_v] L_{σ • w}`. This file constructs that
isomorphism, `completionCongr`, and restricts it to the decomposition group, the stabilizer of
`w`, to obtain the homomorphism

```text
decompositionHom v w : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal →* (L_w ≃ₐ[K_v] L_w).
```

When `L/K` is Galois this homomorphism is an isomorphism, `decompositionEquiv`: the
decomposition group of `w` *is* the Galois group of the local extension `L_w/K_v`. Injectivity
is density of `L` in `L_w`; surjectivity is a count. The decomposition group has `e(w ∣ v) ·
f(w ∣ v)` elements, that product is the local degree `[L_w : K_v]`, and a finite extension of
fields has at most `[L_w : K_v]` automorphisms, so the embedding is already onto. The same count
shows that `L_w/K_v` is itself Galois.

The target place of `completionCongr` is an arbitrary `w'` together with the equation
`w'.asIdeal = σ • w.asIdeal`, so that no transport along an equality of places is needed.
Both completions carry the canonical `K_v`-algebra structure of `completionAlgHom`, which is
available in the `AdicCompletionExtension` scope.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.adicCompletionGaloisEquiv`: the ring isomorphism
  `L_{σ⁻¹ • w} ≃+* L_w` extending `σ`, for any place `w` of `L` (no place of `K` is fixed).
* `IsDedekindDomain.HeightOneSpectrum.completionCongr`: the isomorphism `L_w ≃ₐ[K_v] L_{w'}`
  induced by `σ` when `w' = σ • w`.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom`: the action of the decomposition group
  of `w` on `L_w`.
* `IsDedekindDomain.HeightOneSpectrum.decompositionEquiv`: that action, as an isomorphism onto
  the local Galois group, when `L/K` is Galois.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul`: `σ` carries the
  `w`-adic valuation to the `σ • w`-adic valuation, and
  `IsDedekindDomain.HeightOneSpectrum.finitePlace_mk_apply_eq_of_asIdeal_eq_smul` the normalised
  absolute value at `w` to the one at `σ • w`.
* `IsDedekindDomain.HeightOneSpectrum.mem_stabilizer_asIdeal_iff_forall_valuation_eq`: the
  decomposition group of `w` consists of the automorphisms preserving the `w`-adic valuation.
* `IsDedekindDomain.HeightOneSpectrum.completionCongr_algebraMap` and
  `IsDedekindDomain.HeightOneSpectrum.eq_completionCongr_of_continuous`: `completionCongr`
  extends `σ`, uniquely among continuous ring homomorphisms.
* `IsDedekindDomain.HeightOneSpectrum.completionCongr_apply_eq_adicCompletionCongr` and
  `IsDedekindDomain.HeightOneSpectrum.decompositionHom_apply_eq_adicCompletionCongr`: as maps,
  `completionCongr` and the action of the decomposition group are `adicCompletionCongr`.
* `IsDedekindDomain.HeightOneSpectrum.valued_completionCongr`: `completionCongr` preserves the
  completion valuations.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom_algebraMap`: the defining property
  `decompositionHom v w τ x = τ x` for `x ∈ L`; `decompositionHom_algebraMap_ringOfIntegers` is
  its form on `𝓞 L`, and `valued_decompositionHom` says the action preserves the valuation;
  `restrictNormalHom_restrictScalarsHom_decompositionHom` says that restricting the action back
  to `L` recovers the automorphism.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom_injective`: the decomposition group
  embeds into `Aut(L_w/K_v)`.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom_conj`: compatibility with the action of
  `Aut(L/K)` on the places above `v`; conjugating by `σ` corresponds to transporting along
  `completionCongr σ`.
* `IsDedekindDomain.HeightOneSpectrum.forall_pow_ne_algebraMap_adicCompletion_of_apply_ne`: if
  `K_v` contains the `n`-th roots of unity and an element of the decomposition group of `w` moves an
  `n`-th root in `L` of `a ∈ K`, then `a` is not an `n`-th power in `K_v`.
* `IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_bot_of_adjoin_eq_top`: the decomposition
  group is trivial when `L` is generated over `K` by elements whose images in `L_w` come from
  `K_v`; for `L/K` Galois the local degree is then one
  (`IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_one_of_adjoin_eq_top`).
* `AlgHom.stabilizer_eq_bot_of_algHom_adicCompletion`: if the normal
  extension `L/K` embeds into `K_v` over `K`, then its decomposition groups above `v` are trivial.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_one_of_stabilizer_eq_bot`,
  `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension_bijective_of_stabilizer_eq_bot`, and
  `HeightOneSpectrum.adicCompletionIntegersExtension_surjective_of_stabilizer_eq_bot`: for `L/K`
  Galois, a place with trivial decomposition group has local degree `1`, a bijective completion
  map, and a surjective completed-integer map.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom_surjective` and
  `IsDedekindDomain.HeightOneSpectrum.decompositionEquiv`: for `L/K` Galois the decomposition
  group of `w` is the Galois group of `L_w/K_v`.
* `IsDedekindDomain.HeightOneSpectrum.restrictNormalHom_comp_restrictScalarsHom_injective`: for
  `L/K` Galois an automorphism of `L_w/K_v` is determined by its restriction to `L`, and
  `IsDedekindDomain.HeightOneSpectrum.range_restrictNormalHom_comp_restrictScalarsHom`: these
  restrictions form the decomposition group of `w`.
* `IsDedekindDomain.HeightOneSpectrum.algebraMap_mem_range_adicCompletion_iff`: for `L/K` Galois, an
  element of `L` lies in `K_v` exactly when the decomposition group of `w` fixes it.
* `IsDedekindDomain.HeightOneSpectrum.exists_pow_eq_algebraMap_adicCompletion_iff` and
  `IsDedekindDomain.HeightOneSpectrum.isSquare_algebraMap_adicCompletion_iff`: for `L/K` Galois, if
  `K_v` contains the `n`-th roots of unity, an element of `K` with an `n`-th root in `L` is an
  `n`-th power in `K_v` exactly when the decomposition group of `w` fixes that root; for `n = 2`
  there is no condition on `K_v`.
* `IsDedekindDomain.HeightOneSpectrum.isGalois_adicCompletion`: for `L/K` Galois the local
  extension `L_w/K_v` is Galois, and
  `IsDedekindDomain.HeightOneSpectrum.isAbelianGalois_adicCompletion`: for `L/K` abelian it is
  abelian; and
  `IsDedekindDomain.HeightOneSpectrum.card_algEquiv_adicCompletion`: a locally Galois completion
  has `e(w ∣ v) · f(w ∣ v)` automorphisms.
* `HeightOneSpectrum.mem_range_adicCompletionExtension_of_adicCompletionCongr_eq` and
  `IsDedekindDomain.HeightOneSpectrum.adicCompletionExtension_norm_eq_prod`: for `L/K` Galois and
  `τ` generating the decomposition group of `w`, the elements of `L_w` fixed by the action of `τ`
  come from `K_v`, and the local norm is the product of the conjugates under the powers of that
  action.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_fixedField`: for a subgroup `H` of
  `Gal(L/K)`, the local degree of `L ^ H` at the place below `w` is `[D(w) : D(w) ∩ H]`; and
  `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_fixedField_eq_one_iff`: it is one
  exactly when `D(w) ≤ H`.
* `IsDedekindDomain.HeightOneSpectrum.isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt`: at an
  unramified place the local Galois group is cyclic of order `f(w ∣ v)`.

## Provenance

`mem_range_adicCompletionExtension_of_adicCompletionCongr_eq` and
`adicCompletionExtension_norm_eq_prod` are adapted from `New.mem_range_locMap_of_locMap_eq_self` and
`New.locMap_localNorm_eq_prod` in `src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There `L / K`
is a step of CM fields and the places are the source's `FinPlace`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §9.
-/

public section
noncomputable section

open IsDedekindDomain Module NumberField
open scoped NumberField Pointwise AdicCompletionExtension

namespace IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- An automorphism `σ` of `L/K` carries the `w`-adic valuation to the `w'`-adic valuation
when `w' = σ • w`. -/
theorem valuation_apply_eq_of_asIdeal_eq_smul (σ : L ≃ₐ[K] L)
    {w w' : HeightOneSpectrum (𝒪 L)} (h : w'.asIdeal = σ • w.asIdeal) (x : L) :
    w'.valuation L (σ x) = w.valuation L x := by
  let e := MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) (𝒪 L) σ
  have hσ : (IsFractionRing.ringEquivOfRingEquiv e : L ≃+* L) = σ.toRingEquiv := by
    apply RingEquiv.toRingHom_injective
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝒪 L)) (S := L) (RingHom.ext fun r ↦ ?_)
    simp [e]
  have hw : w'.asIdeal = Ideal.map e w.asIdeal := by
    rw [h, Ideal.pointwise_smul_def]
    -- `e` and `MulSemiringAction.toRingHom _ _ σ` bundle the same map, as an equivalence and as
    -- a homomorphism respectively
    rfl
  rw [← valuation_ringEquivOfRingEquiv (K := L) (K' := L) e hw x, hσ, AlgEquiv.coe_toRingEquiv]

/-- **The decomposition group consists of the automorphisms preserving the valuation.** An
automorphism `σ` of `L/K` stabilizes `w` exactly when it preserves the `w`-adic valuation. -/
theorem mem_stabilizer_asIdeal_iff_forall_valuation_eq {σ : L ≃ₐ[K] L}
    {w : HeightOneSpectrum (𝒪 L)} :
    σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal ↔
      ∀ x, w.valuation L (σ x) = w.valuation L x := by
  rw [← stabilizer_eq_stabilizer_asIdeal, MulAction.mem_stabilizer_iff, eq_comm,
    eq_smul_iff_forall_valuation_eq]

open Classical in
/-- If `a` generates the `n`th power of the prime ideal `w.asIdeal`, the valuation of
its conjugate by `σ` at `w` is `WithZero.exp (-(n : ℤ))` when `σ` stabilizes that ideal
and is one otherwise. -/
theorem valuation_algEquiv_algebraMap_eq_ite_of_span_singleton_eq_pow
    {k L : Type*} [Field k] [Field L] [NumberField L] [Algebra k L]
    (w : HeightOneSpectrum (𝓞 L)) {a : 𝓞 L} {n : ℕ}
    (ha : Ideal.span {a} = w.asIdeal ^ n) (σ : L ≃ₐ[k] L) :
    w.valuation L (σ (algebraMap (𝓞 L) L a)) =
      if σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal
      then WithZero.exp (-(n : ℤ)) else 1 := by
  classical
  have he : σ⁻¹ • w = w ↔ σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal := by
    rw [← stabilizer_eq_stabilizer_asIdeal, MulAction.mem_stabilizer_iff, inv_smul_eq_iff,
      eq_comm]
  rw [valuation_apply_eq_of_asIdeal_eq_smul σ (w := σ⁻¹ • w)
    (w' := w) (by rw [asIdeal_smul, smul_inv_smul]), valuation_of_algebraMap]
  split_ifs with h
  · rw [he.mpr h]
    exact w.intValuation_eq_exp_neg_of_span_singleton_eq_pow ha
  · exact (σ⁻¹ • w).intValuation_eq_one_of_span_singleton_eq_pow (fun h' ↦ h (he.mp h')) ha

variable (K) in
/-- The isomorphism `L_{σ⁻¹ • w} ≃+* L_w` of completions extending an automorphism `σ` of `L/K`. -/
abbrev adicCompletionGaloisEquiv (σ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝒪 L)) :
    (σ⁻¹ • w).adicCompletion L ≃+* w.adicCompletion L :=
  adicCompletionCongr (σ⁻¹ • w) w σ.toRingEquiv
    (valuation_apply_eq_of_asIdeal_eq_smul σ (by rw [asIdeal_smul, smul_inv_smul]))

/-- An automorphism `σ` of `L/K` carries the normalised absolute value at `w` to the normalised
absolute value at `w'` when `w' = σ • w`. -/
theorem finitePlace_mk_apply_eq_of_asIdeal_eq_smul (σ : L ≃ₐ[K] L)
    {w w' : HeightOneSpectrum (𝒪 L)} (h : w'.asIdeal = σ • w.asIdeal) (x : L) :
    FinitePlace.mk w' (σ x) = FinitePlace.mk w x := by
  have hnorm : Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by
    rw [h, Ideal.absNorm_smul]
  simp only [FinitePlace.mk_apply, FinitePlace.norm_embedding,
    _root_.NumberField.HeightOneSpectrum.adicAbv_def, valuation_apply_eq_of_asIdeal_eq_smul σ h,
    hnorm]

variable [NumberField K] (v : HeightOneSpectrum (𝒪 K))

/-- The isomorphism of completions `L_w ≃ₐ[K_v] L_{w'}` induced by an automorphism `σ` of `L/K`
carrying `w` to `w'`: the continuous extension of `σ`. -/
def completionCongr (σ : L ≃ₐ[K] L) {w w' : HeightOneSpectrum (𝒪 L)}
    [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
    (h : w'.asIdeal = σ • w.asIdeal) :
    w.adicCompletion L ≃ₐ[v.adicCompletion K] w'.adicCompletion L :=
  AlgEquiv.ofCommutes (e := adicCompletionCongr w w' σ.toRingEquiv
    (valuation_apply_eq_of_asIdeal_eq_smul σ h)) fun a ↦ by
    -- both sides are continuous in `a` and extend `K → L`, so they are the canonical map
    have := eq_completionAlgHom_of_continuous v w'
      ((adicCompletionCongr w w' σ.toRingEquiv
        (valuation_apply_eq_of_asIdeal_eq_smul σ h)).toRingHom.comp
          (completionAlgHom v w).toRingHom)
      ((continuous_adicCompletionCongr _).comp (continuous_completionAlgHom v w)) fun x ↦ by
        simp [IsScalarTower.algebraMap_apply K L (w.adicCompletion L)]
    rw [algebraMap_eq_completionAlgHom, algebraMap_eq_completionAlgHom]
    exact congr($this a)

variable {v}

section completionCongr

variable {w w' : HeightOneSpectrum (𝒪 L)} [w.asIdeal.LiesOver v.asIdeal]
  [w'.asIdeal.LiesOver v.asIdeal]

/-- As a map, `completionCongr v σ h` is `adicCompletionCongr` along `σ`. -/
theorem completionCongr_apply_eq_adicCompletionCongr (σ : L ≃ₐ[K] L)
    (h : w'.asIdeal = σ • w.asIdeal) (x : w.adicCompletion L) :
    completionCongr v σ h x =
      adicCompletionCongr w w' σ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul σ h) x := by
  rw [completionCongr, AlgEquiv.ofCommutes_apply]

/-- `completionCongr v σ h` extends `σ`. -/
@[simp]
theorem completionCongr_algebraMap (σ : L ≃ₐ[K] L) (h : w'.asIdeal = σ • w.asIdeal) (x : L) :
    completionCongr v σ h (algebraMap L (w.adicCompletion L) x) =
      algebraMap L (w'.adicCompletion L) (σ x) := by
  rw [completionCongr, AlgEquiv.ofCommutes_apply, adicCompletionCongr_algebraMap,
    AlgEquiv.coe_toRingEquiv]

variable (v) in
/-- `completionCongr` is continuous. -/
theorem continuous_completionCongr (σ : L ≃ₐ[K] L) (h : w'.asIdeal = σ • w.asIdeal) :
    Continuous (completionCongr v σ h) :=
  continuous_adicCompletionCongr _

/-- `completionCongr` is the only continuous ring homomorphism `L_w →+* L_{w'}` extending `σ`. -/
theorem eq_completionCongr_of_continuous (σ : L ≃ₐ[K] L)
    (h : w'.asIdeal = σ • w.asIdeal) {f : w.adicCompletion L →+* w'.adicCompletion L}
    (hf : Continuous f)
    (hfL : ∀ x : L, f (algebraMap L _ x) = algebraMap L (w'.adicCompletion L) (σ x)) :
    f = (completionCongr v σ h).toRingEquiv.toRingHom := by
  apply eq_adicCompletionCongr_of_continuous
  · exact hf
  · exact hfL

/-- `completionCongr` preserves the valuations of the completions. -/
@[simp]
theorem valued_completionCongr (σ : L ≃ₐ[K] L) (h : w'.asIdeal = σ • w.asIdeal)
    (x : w.adicCompletion L) :
    Valued.v (completionCongr v σ h x) = Valued.v x :=
  valued_adicCompletionCongr _ x

/-- `completionCongr` depends only on the automorphism, not on the proof that it carries `w`
to `w'`. -/
private theorem completionCongr_congr {σ σ' : L ≃ₐ[K] L} (hσσ' : σ = σ')
    (h : w'.asIdeal = σ • w.asIdeal) (h' : w'.asIdeal = σ' • w.asIdeal) :
    completionCongr v σ h = completionCongr v σ' h' := by
  subst hσσ'
  rfl

/-- `completionCongr` of the identity is the identity. -/
@[simp]
theorem completionCongr_one :
    completionCongr (w := w) (w' := w) v (1 : L ≃ₐ[K] L)
      (by simp) = AlgEquiv.refl :=
  AlgEquiv.toRingEquiv_injective adicCompletionCongr_one

/-- `completionCongr` is multiplicative: transporting along `σ` and then along `τ` is
transporting along `τ * σ`. -/
@[simp]
theorem completionCongr_trans {w'' : HeightOneSpectrum (𝒪 L)} [w''.asIdeal.LiesOver v.asIdeal]
    (σ τ : L ≃ₐ[K] L) (hσ : w'.asIdeal = σ • w.asIdeal) (hτ : w''.asIdeal = τ • w'.asIdeal) :
    (completionCongr v σ hσ).trans (completionCongr v τ hτ) =
      completionCongr v (τ * σ) (by rw [hτ, hσ, mul_smul]) :=
  AlgEquiv.toRingEquiv_injective (adicCompletionCongr_trans _ _ _ _)

/-- The inverse of `completionCongr v σ h` is `completionCongr` of `σ⁻¹`. -/
@[simp]
theorem completionCongr_symm (σ : L ≃ₐ[K] L) (h : w'.asIdeal = σ • w.asIdeal) :
    (completionCongr v σ h).symm =
      completionCongr v σ⁻¹
        (by rw [h, inv_smul_smul]) :=
  AlgEquiv.toRingEquiv_injective (adicCompletionCongr_symm _)

end completionCongr

variable (v) (w : HeightOneSpectrum (𝒪 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- The action of the decomposition group of `w` on the completion `L_w`: each element of the
stabilizer of `w` extends by continuity to a `K_v`-algebra automorphism of `L_w`. -/
def decompositionHom :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal →* (w.adicCompletion L ≃ₐ[v.adicCompletion K]
      w.adicCompletion L) where
  toFun τ := completionCongr v (τ : L ≃ₐ[K] L) (MulAction.mem_stabilizer_iff.mp τ.property).symm
  map_one' := completionCongr_one
  map_mul' σ τ := (completionCongr_trans (τ : L ≃ₐ[K] L) (σ : L ≃ₐ[K] L)
      (MulAction.mem_stabilizer_iff.mp τ.property).symm
      (MulAction.mem_stabilizer_iff.mp σ.property).symm).symm

variable {v w}

/-- An element of the decomposition group acts on `L_w` by `completionCongr`. -/
theorem decompositionHom_apply (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :
    decompositionHom v w τ =
      completionCongr v (τ : L ≃ₐ[K] L) (MulAction.mem_stabilizer_iff.mp τ.property).symm :=
  (rfl)

/-- An element of the decomposition group acts on `L_w` by `adicCompletionCongr`. -/
theorem decompositionHom_apply_eq_adicCompletionCongr
    (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) (x : w.adicCompletion L) :
    decompositionHom v w τ x =
      adicCompletionCongr w w (τ : L ≃ₐ[K] L).toRingEquiv
        (mem_stabilizer_asIdeal_iff_forall_valuation_eq.1 τ.property) x := by
  rw [decompositionHom_apply, completionCongr_apply_eq_adicCompletionCongr]

/-- The defining property of `decompositionHom`: on `L` it is the action of the automorphism. -/
@[simp]
theorem decompositionHom_algebraMap (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) (x : L) :
    decompositionHom v w τ (algebraMap L (w.adicCompletion L) x) =
      algebraMap L (w.adicCompletion L) ((τ : L ≃ₐ[K] L) x) := by
  rw [decompositionHom_apply, completionCongr_algebraMap]

/-- Restricting the action of an element of the decomposition group on `L_w` back to `L` recovers
the element: composing `decompositionHom` with restriction `Aut(L_w/K_v) → Aut(L/K)` recovers the
inclusion of the decomposition subgroup into `Aut(L/K)`. -/
@[simp]
theorem restrictNormalHom_restrictScalarsHom_decompositionHom [Normal K L]
    (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) (decompositionHom v w τ) =
      τ := by
  ext x
  exact (algebraMap L (w.adicCompletion L)).injective <|
    (AlgEquiv.restrictNormal_commutes ((decompositionHom v w τ).restrictScalars K) L x).trans
      (decompositionHom_algebraMap (v := v) τ x)

/-- On the ring of integers of `L`, `decompositionHom` is the action of the automorphism. -/
theorem decompositionHom_algebraMap_ringOfIntegers
    (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) (x : 𝒪 L) :
    decompositionHom v w τ (algebraMap (𝒪 L) (w.adicCompletion L) x) =
      algebraMap (𝒪 L) (w.adicCompletion L) ((τ : L ≃ₐ[K] L) • x) := by
  rw [IsScalarTower.algebraMap_apply (𝒪 L) L (w.adicCompletion L) x,
    IsScalarTower.algebraMap_apply (𝒪 L) L (w.adicCompletion L) (_ • x),
    decompositionHom_algebraMap, NumberField.algebraMap_smul_eq_apply]

/-- The action of the decomposition group on `L_w` preserves the valuation of `L_w`. -/
@[simp]
theorem valued_decompositionHom (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal)
    (x : w.adicCompletion L) :
    Valued.v (decompositionHom v w τ x) = Valued.v x := by
  rw [decompositionHom_apply, valued_completionCongr]

variable (v) in
/-- Each element of the decomposition group acts continuously on `L_w`. -/
theorem continuous_decompositionHom (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :
    Continuous (decompositionHom v w τ) := by
  rw [decompositionHom_apply]
  exact continuous_completionCongr v _ _

variable (v w) in
/-- The decomposition group of `w` acts faithfully on `L_w`. -/
theorem decompositionHom_injective : Function.Injective (decompositionHom v w) := by
  rw [injective_iff_map_eq_one]
  intro τ hτ
  ext x
  have := congr($hτ (algebraMap L (w.adicCompletion L) x))
  rw [decompositionHom_algebraMap, AlgEquiv.one_apply] at this
  exact (algebraMap L (w.adicCompletion L)).injective this

/-- **Compatibility of `decompositionHom` with the action on places.** If `σ` carries `w` to
`w'` and `τ` stabilizes `w`, then the action of `σ τ σ⁻¹` on `L_{w'}` is the action of `τ` on
`L_w` transported along `completionCongr σ`. -/
theorem decompositionHom_conj {w' : HeightOneSpectrum (𝒪 L)} [w'.asIdeal.LiesOver v.asIdeal]
    (σ : L ≃ₐ[K] L) (h : w'.asIdeal = σ • w.asIdeal)
    (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal)
    (τ' : MulAction.stabilizer (L ≃ₐ[K] L) w'.asIdeal)
    (hτ : (τ' : L ≃ₐ[K] L) = σ * τ * σ⁻¹) :
    decompositionHom v w' τ' =
      (completionCongr v σ h).symm.trans
        ((decompositionHom v w τ).trans (completionCongr v σ h)) := by
  rw [decompositionHom_apply, decompositionHom_apply, completionCongr_symm, completionCongr_trans,
    completionCongr_trans]
  exact completionCongr_congr (by rw [hτ, mul_assoc]) _ _

/-- An element of the decomposition group of `w` fixes every `x ∈ L` whose image in `L_w` comes
from `K_v`: its action on `L_w` is `K_v`-linear and extends its action on `L`. -/
theorem apply_eq_self_of_algebraMap_mem_range (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal)
    {x : L} (hx : algebraMap L (w.adicCompletion L) x ∈
      (algebraMap (v.adicCompletion K) (w.adicCompletion L)).range) :
    (τ : L ≃ₐ[K] L) x = x := by
  obtain ⟨c, hc⟩ := hx
  apply (algebraMap L (w.adicCompletion L)).injective
  rw [← decompositionHom_algebraMap (v := v), ← hc, AlgEquiv.commutes]

/-- **Local power obstruction from a decomposition automorphism.** If `K_v` contains the `n`-th
roots of unity, `τ` lies in the decomposition group of a prime `w` of `L` above `v`, and `τ`
moves an `n`-th root `r ∈ L` of `a ∈ K`, then `a` is not an `n`-th power in `K_v`. -/
theorem forall_pow_ne_algebraMap_adicCompletion_of_apply_ne
    (τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (v.adicCompletion K) n] {a : K} {r : L} (hr : r ^ n = algebraMap K L a)
    (hτ : (τ : L ≃ₐ[K] L) r ≠ r) (c : v.adicCompletion K) :
    c ^ n ≠ algebraMap K (v.adicCompletion K) a := fun hc ↦
  hτ <| apply_eq_self_of_algebraMap_mem_range (v := v) (w := w) τ <|
    TauCeti.mem_range_algebraMap_of_pow_eq (K := v.adicCompletion K) (R := v.adicCompletion K)
      (a := algebraMap K (v.adicCompletion K) a)
      (by rw [← map_pow, hr, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
      (by rw [hc, Algebra.algebraMap_self_apply])

/-- **The decomposition group is trivial when `L` is generated by elements of `K_v`.** If `L` is
generated over `K` by elements whose images in `L_w` come from `K_v`, then the decomposition group
of `w` is trivial. -/
theorem stabilizer_eq_bot_of_adjoin_eq_top {s : Set L} (hs : IntermediateField.adjoin K s = ⊤)
    (h : ∀ x ∈ s, algebraMap L (w.adicCompletion L) x ∈
      (algebraMap (v.adicCompletion K) (w.adicCompletion L)).range) :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥ := by
  rw [eq_bot_iff, ← IntermediateField.fixingSubgroup_top, ← hs,
    ← IntermediateField.le_fixedField_iff_le_fixingSubgroup, IntermediateField.adjoin_le_iff]
  exact fun x hx τ ↦ apply_eq_self_of_algebraMap_mem_range τ (h x hx)

/-- **An extension that embeds into `K_v` splits completely at `v`.** If the normal extension `L/K`
has a `K`-embedding `L → K_v`, then the decomposition group of every place `w` of `L` above `v` is
trivial. -/
theorem _root_.AlgHom.stabilizer_eq_bot_of_algHom_adicCompletion [Normal K L]
    (j : L →ₐ[K] v.adicCompletion K) :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥ := by
  -- The embeddings of `L` into `L_w` through `K_v` and through `L` differ by an automorphism.
  obtain ⟨h, hh⟩ :=
    ((IsScalarTower.toAlgHom K (v.adicCompletion K) (w.adicCompletion L)).comp
      j).exists_comp_eq_of_normal (IsScalarTower.toAlgHom K L (w.adicCompletion L))
  exact stabilizer_eq_bot_of_adjoin_eq_top (v := v) (IntermediateField.adjoin_univ K L)
    fun x _ ↦ ⟨j (h x), DFunLike.congr_fun hh x⟩

/-! ### The decomposition group is the local Galois group -/

section IsGalois

variable (v w) [IsGalois K L]

/-- **The decomposition group of `w` has order the local degree.** For `L/K` Galois the
decomposition group of `w` has `e(w ∣ v) · f(w ∣ v)` elements, and that product is the degree
of `L_w` over `K_v`. -/
theorem card_stabilizer_eq_finrank_adicCompletion :
    Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) =
      finrank (v.adicCompletion K) (w.adicCompletion L) := by
  have : Finite (𝒪 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [finrank_adicCompletion v w,
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg
      (R := 𝒪 K) (G := L ≃ₐ[K] L) w.asIdeal]

/-- **Local degree one from trivial decomposition group.** For `L/K` Galois, if the
decomposition group of `w` in `Gal(L/K)` is trivial, then the local completion extension
`L_w / K_v` has degree `1`. -/
theorem finrank_adicCompletion_eq_one_of_stabilizer_eq_bot
    (h : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥) :
    finrank (v.adicCompletion K) (w.adicCompletion L) = 1 := by
  rw [← card_stabilizer_eq_finrank_adicCompletion v w, h, Subgroup.card_bot]

/-- **Local degree one.** If the Galois extension `L/K` is generated by elements whose images in
`L_w` come from `K_v`, then `L_w = K_v`: the local degree `[L_w : K_v]` is one. -/
theorem finrank_adicCompletion_eq_one_of_adjoin_eq_top {s : Set L}
    (hs : IntermediateField.adjoin K s = ⊤)
    (h : ∀ x ∈ s, algebraMap L (w.adicCompletion L) x ∈
      (algebraMap (v.adicCompletion K) (w.adicCompletion L)).range) :
    finrank (v.adicCompletion K) (w.adicCompletion L) = 1 :=
  finrank_adicCompletion_eq_one_of_stabilizer_eq_bot v w (stabilizer_eq_bot_of_adjoin_eq_top hs h)

/-- For `L/K` Galois, if the decomposition group of `w` in `Gal(L/K)` is trivial, then the
canonical completion map `K_v →+* L_w` is bijective. -/
theorem adicCompletionExtension_bijective_of_stabilizer_eq_bot
    (h : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥) :
    Function.Bijective (adicCompletionExtension K L v w) :=
  adicCompletionExtension_bijective_of_finrank_eq_one v w
    (finrank_adicCompletion_eq_one_of_stabilizer_eq_bot v w h)

/-- For `L/K` Galois, if the decomposition group of `w` in `Gal(L/K)` is trivial, then the
canonical map `𝒪_v →+* 𝒪_w` on completed rings of integers is surjective. -/
theorem adicCompletionIntegersExtension_surjective_of_stabilizer_eq_bot
    (h : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal = ⊥) :
    Function.Surjective (adicCompletionIntegersExtension K L v w) :=
  adicCompletionIntegersExtension_surjective_of_surjective K L v w
    (adicCompletionExtension_bijective_of_stabilizer_eq_bot v w h).2

omit [w.asIdeal.LiesOver v.asIdeal] in
/-- **The local degree of a fixed field.** Let `L/K` be Galois, `H` a subgroup of `Gal(L/K)` and
`E = L ^ H`. For a place `u` of `E` between `v` and `w`, the local degree `[E_u : K_v]` is the
index `[D(w) : D(w) ∩ H]` of `D(w) ∩ H` in the decomposition group of `w`. In particular `u` has
local degree one over `v` exactly when `D(w) ≤ H` (`finrank_adicCompletion_fixedField_eq_one_iff`).
-/
theorem finrank_adicCompletion_fixedField (H : Subgroup (L ≃ₐ[K] L))
    (u : HeightOneSpectrum (𝒪 (IntermediateField.fixedField H))) [u.asIdeal.LiesOver v.asIdeal]
    [w.asIdeal.LiesOver u.asIdeal] :
    finrank (v.adicCompletion K) (u.adicCompletion (IntermediateField.fixedField H)) =
      H.relIndex (MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) := by
  have : Finite (𝒪 (IntermediateField.fixedField H) ⧸ u.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
  rw [finrank_adicCompletion v u, Ideal.LiesOver.over (P := w.asIdeal) (p := u.asIdeal),
    Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex]

omit [w.asIdeal.LiesOver v.asIdeal] in
/-- **A fixed field has local degree one exactly when its defining subgroup contains the
decomposition group.** Let `L/K` be Galois, `H` a subgroup of `Gal(L/K)` and `E = L ^ H`. For a
place `u` of `E` between `v` and `w`, the local degree `[E_u : K_v]` is one if and only if
`D(w) ≤ H`. -/
theorem finrank_adicCompletion_fixedField_eq_one_iff (H : Subgroup (L ≃ₐ[K] L))
    (u : HeightOneSpectrum (𝒪 (IntermediateField.fixedField H))) [u.asIdeal.LiesOver v.asIdeal]
    [w.asIdeal.LiesOver u.asIdeal] :
    finrank (v.adicCompletion K) (u.adicCompletion (IntermediateField.fixedField H)) = 1 ↔
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal ≤ H := by
  rw [finrank_adicCompletion_fixedField v w H u, Subgroup.relIndex_eq_one]

/-- **The decomposition group of `w` exhausts `Aut(L_w/K_v)`.** For `L/K` Galois every
`K_v`-algebra automorphism of `L_w` is the continuous extension of an automorphism of `L/K`
stabilizing `w`. -/
-- The decomposition group has `[L_w : K_v]` elements and a finite extension of fields has at
-- most that many automorphisms, so the injection of the previous lemma is already onto.
theorem decompositionHom_surjective : Function.Surjective (decompositionHom v w) := by
  refine ((Nat.bijective_iff_injective_and_card (decompositionHom v w)).mpr
    ⟨decompositionHom_injective v w, le_antisymm ?_ ?_⟩).surjective
  · exact Nat.card_le_card_of_injective _ (decompositionHom_injective v w)
  · rw [card_stabilizer_eq_finrank_adicCompletion v w]
    exact Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le

/-- **The decomposition group of `w` is the Galois group of `L_w/K_v`.** -/
def decompositionEquiv :
    MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal ≃*
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  MulEquiv.ofBijective (decompositionHom v w)
    ⟨decompositionHom_injective v w, decompositionHom_surjective v w⟩

@[simp]
theorem coe_decompositionEquiv : ⇑(decompositionEquiv v w) = decompositionHom v w := (rfl)

/-- **An automorphism of `L_w/K_v` is determined by its restriction to `L`.** -/
theorem restrictNormalHom_comp_restrictScalarsHom_injective :
    Function.Injective ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) :
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) →* (L ≃ₐ[K] L)) := by
  intro σ σ' h
  obtain ⟨g, rfl⟩ := decompositionHom_surjective v w σ
  obtain ⟨g', rfl⟩ := decompositionHom_surjective v w σ'
  simp only [restrictNormalHom_restrictScalarsHom_decompositionHom] at h
  rw [Subtype.ext h]

/-- **The restrictions to `L` of the automorphisms of `L_w/K_v` form the decomposition group of
`w`.** -/
theorem range_restrictNormalHom_comp_restrictScalarsHom :
    ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K) :
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) →* (L ≃ₐ[K] L)).range =
      MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal := by
  refine le_antisymm ?_ fun σ hσ ↦
    ⟨_, restrictNormalHom_restrictScalarsHom_decompositionHom (v := v) ⟨σ, hσ⟩⟩
  rintro _ ⟨τ, rfl⟩
  obtain ⟨g, rfl⟩ := decompositionHom_surjective v w τ
  rw [restrictNormalHom_restrictScalarsHom_decompositionHom]
  exact g.property

/-- **A completion of a Galois extension is Galois.** For `L/K` Galois the local extension
`L_w/K_v` at a finite place `w` of `L` is a Galois extension. -/
-- The decomposition group of `w` already supplies `[L_w : K_v]` automorphisms.
theorem isGalois_adicCompletion : IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
  IsGalois.of_card_aut_eq_finrank _ _
    ((Nat.card_congr (decompositionEquiv v w).toEquiv).symm.trans
      (card_stabilizer_eq_finrank_adicCompletion v w))

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.isGalois_adicCompletion

/-- **Elements of `L` in `K_v`.** For `L/K` Galois, the image in `L_w` of `x ∈ L` comes from `K_v`
exactly when the decomposition group of `w` fixes `x`. -/
theorem algebraMap_mem_range_adicCompletion_iff {x : L} :
    algebraMap L (w.adicCompletion L) x ∈
        (algebraMap (v.adicCompletion K) (w.adicCompletion L)).range ↔
      ∀ τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, τ x = x := by
  refine ⟨fun hx τ hτ ↦ apply_eq_self_of_algebraMap_mem_range (v := v) (w := w) ⟨τ, hτ⟩ hx,
    fun h ↦ (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun f ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := decompositionHom_surjective v w f
  rw [decompositionHom_algebraMap, h τ τ.property]

/-- **Local powers and the decomposition group.** Let `L/K` be Galois, and let `K_v` contain the
`n`-th roots of unity. For `r ∈ L` with `r ^ n = a ∈ K`, the element `a` is an `n`-th power in `K_v`
exactly when the decomposition group of `w` fixes `r`. -/
theorem exists_pow_eq_algebraMap_adicCompletion_iff {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity (v.adicCompletion K) n] {a : K} {r : L} (hr : r ^ n = algebraMap K L a) :
    (∃ c : v.adicCompletion K, c ^ n = algebraMap K (v.adicCompletion K) a) ↔
      ∀ τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, τ r = r := by
  refine ⟨fun ⟨c, hc⟩ τ hτ ↦ by_contra fun h ↦
    forall_pow_ne_algebraMap_adicCompletion_of_apply_ne (v := v) (w := w) ⟨τ, hτ⟩ hr h c hc,
    fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := (algebraMap_mem_range_adicCompletion_iff v w).mpr h
  refine ⟨c, (algebraMap (v.adicCompletion K) (w.adicCompletion L)).injective ?_⟩
  rw [map_pow, hc, ← map_pow, hr, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- **Local squares and the decomposition group.** For `L/K` Galois and `r ∈ L` with
`r ^ 2 = a ∈ K`, the element `a` is a square in `K_v` exactly when the decomposition group of `w`
fixes `r`. -/
theorem isSquare_algebraMap_adicCompletion_iff {a : K} {r : L} (hr : r ^ 2 = algebraMap K L a) :
    IsSquare (algebraMap K (v.adicCompletion K) a) ↔
      ∀ τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, τ r = r := by
  rw [← exists_pow_eq_algebraMap_adicCompletion_iff v w hr, isSquare_iff_exists_sq]
  simp only [eq_comm]

variable {w}

/-- If `τ` generates the decomposition group of `w`, its action on `L_w` generates the local Galois
group. -/
private theorem forall_mem_zpowers_decompositionHom
    {τ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal}
    (hτ : ∀ g ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, g ∈ Subgroup.zpowers (τ : L ≃ₐ[K] L))
    (f : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :
    f ∈ Subgroup.zpowers (decompositionHom v w τ) := by
  obtain ⟨g, rfl⟩ := decompositionHom_surjective v w f
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hτ g g.property)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by rw [← map_zpow, Subtype.ext (a1 := τ ^ k) hk]⟩

/-- **Fixed points of the local action come from below.** Let `L/K` be Galois, and let `τ` fix the
place `w` of `L` and generate its decomposition group. Then every `x ∈ L_w` fixed by the action of
`τ` on `L_w` lies in the image of the completion `K_v → L_w` at the place `v` below `w`. -/
theorem mem_range_adicCompletionExtension_of_adicCompletionCongr_eq {τ : L ≃ₐ[K] L}
    (hτ : ∀ g ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, g ∈ Subgroup.zpowers τ)
    (hs : ∀ x, w.valuation L (τ x) = w.valuation L x) {x : w.adicCompletion L}
    (hx : adicCompletionCongr w w τ.toRingEquiv hs x = x) :
    x ∈ (adicCompletionExtension K L v w).range := by
  let τ' : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal :=
    ⟨τ, mem_stabilizer_asIdeal_iff_forall_valuation_eq.2 hs⟩
  have h_fix : decompositionHom v w τ' ∈ MulAction.stabilizer _ x := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def,
      decompositionHom_apply_eq_adicCompletionCongr]
    exact hx
  rw [← algebraMap_adicCompletionExtensionAlgebra]
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun f ↦
    (Subgroup.zpowers_le.2 h_fix) (forall_mem_zpowers_decompositionHom v (τ := τ') hτ f)

/-- **The local norm as a product of conjugates.** Let `L/K` be Galois, and let `τ` fix the place
`w` of `L` and generate its decomposition group. Then the local norm `N_{L_w/K_v}(y)` of `y ∈ L_w`,
mapped into `L_w`, is the product of the conjugates of `y` under the powers of the action of `τ` on
`L_w`. -/
theorem adicCompletionExtension_norm_eq_prod {τ : L ≃ₐ[K] L}
    (hτ : ∀ g ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal, g ∈ Subgroup.zpowers τ)
    (hs : ∀ x, w.valuation L (τ x) = w.valuation L x) (y : w.adicCompletion L) :
    adicCompletionExtension K L v w (Algebra.norm (v.adicCompletion K) y) =
      ∏ i ∈ Finset.range (orderOf τ), (adicCompletionCongr w w τ.toRingEquiv hs ^ i) y := by
  let τ' : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal :=
    ⟨τ, mem_stabilizer_asIdeal_iff_forall_valuation_eq.2 hs⟩
  have h_order : orderOf (decompositionHom v w τ') = orderOf τ :=
    (orderOf_injective _ (decompositionHom_injective v w) τ').trans (Subgroup.orderOf_mk _ _)
  have h_coe : ⇑(decompositionHom v w τ') = ⇑(adicCompletionCongr w w τ.toRingEquiv hs) :=
    funext (decompositionHom_apply_eq_adicCompletionCongr τ')
  rw [← algebraMap_adicCompletionExtensionAlgebra, Algebra.norm_eq_prod_automorphisms,
    ← TauCeti.prod_range_orderOf_eq_prod _ (forall_mem_zpowers_decompositionHom v (τ := τ') hτ),
    h_order]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [AlgEquiv.coe_pow, RingAut.coe_pow, h_coe]

end IsGalois

section IsAbelianGalois

variable (v w) [IsAbelianGalois K L]

/-- **A completion of an abelian extension is abelian.** For `L/K` abelian the local extension
`L_w/K_v` at a finite place `w` of `L` is an abelian Galois extension. -/
-- The Galois group of `L_w/K_v` is the decomposition group of `w`, a subgroup of `Gal(L/K)`.
theorem isAbelianGalois_adicCompletion :
    IsAbelianGalois (v.adicCompletion K) (w.adicCompletion L) :=
  have := (decompositionEquiv v w).surjective.isMulCommutative
  ⟨⟩

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.isAbelianGalois_adicCompletion

end IsAbelianGalois

section IsGaloisAdicCompletion

variable (v w) [IsGalois (v.adicCompletion K) (w.adicCompletion L)]

/-- **The local Galois group at `w` has order `e(w ∣ v) · f(w ∣ v)`.** -/
theorem card_algEquiv_adicCompletion :
    Nat.card (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) =
      w.asIdeal.ramificationIdx (𝒪 K) * w.asIdeal.inertiaDeg (𝒪 K) := by
  rw [IsGalois.card_aut_eq_finrank, finrank_adicCompletion v w]

end IsGaloisAdicCompletion

/-! ### The local Galois group at an unramified place -/

section IsUnramifiedAt

variable (v w) [IsGalois (v.adicCompletion K) (w.adicCompletion L)]
  [Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal]

/-- **The local Galois group at an unramified place has order `f(w ∣ v)`.** -/
theorem card_algEquiv_adicCompletion_of_isUnramifiedAt :
    Nat.card (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) =
      w.asIdeal.inertiaDeg (𝒪 K) := by
  rw [card_algEquiv_adicCompletion v w, Ideal.ramificationIdx_eq_one w.asIdeal (𝒪 K), one_mul]

end IsUnramifiedAt

section IsGaloisUnramifiedAt

variable (v w) [IsGalois K L] [Algebra.IsUnramifiedAt (𝒪 K) w.asIdeal]

/-- **The local Galois group at an unramified place is cyclic.** -/
-- It is the image of the decomposition group of `w`, which an arithmetic Frobenius generates.
theorem isCyclic_algEquiv_adicCompletion_of_isUnramifiedAt :
    IsCyclic (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  have := Ideal.isCyclic_stabilizer_of_isUnramifiedAt (K := K) w.asIdeal w.ne_bot
  isCyclic_of_surjective _ (decompositionHom_surjective v w)

end IsGaloisUnramifiedAt

end IsDedekindDomain.HeightOneSpectrum
