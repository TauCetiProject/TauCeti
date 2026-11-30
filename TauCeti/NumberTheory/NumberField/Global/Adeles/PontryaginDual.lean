/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.Topology.Algebra.PontryaginDual.MulShift

import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.PontryaginDual.Pairing
import TauCeti.Topology.Algebra.RestrictedProduct.PontryaginDual

/-!
# Pontryagin self-duality of the adeles

Let `K` be a number field with adele ring `𝔸 = K∞ × 𝔸ᶠ` and standard additive character
`ψ = adeleAddChar K`, `ψ (x) = ψ_∞ (x_∞) · ψ_f (x_f)`. This file proves that `y ↦ ψ (· y)` is an
isomorphism of topological groups from `𝔸` onto its Pontryagin dual, and likewise for the
infinite adeles with `ψ_∞` and the finite adeles with `ψ_f`. Together with `K^⊥ = K`
(`forall_adeleAddChar_algebraMap_mul_eq_one_iff`) this gives the self-duality of `𝔸` for every
nontrivial continuous character trivial on `K` in place of `ψ`, since such a character is
`ψ (a ·)` for some `a ∈ Kˣ`.

* **Infinite adeles.** Read in the mixed space `ℝ^{r₁} × ℂ^{r₂}`, the trace pairing
  `(x, y) ↦ -Tr_∞ (x y)` is a real bilinear form; it is nondegenerate because `ψ_∞` is
  primitive, so every continuous character of the finite-dimensional real vector space is
  `𝐞 (-Tr_∞ (· y))` (`AddChar.pairingDual_surjective`).
* **Finite adeles.** A continuous character `χ` of the restricted product `𝔸ᶠ = Πʳ_v [K_v, 𝒪_v]`
  is the finite product of its restrictions `χ_v` to the factors, and `χ_v` is trivial on `𝒪_v`
  for all but finitely many `v` (`PontryaginDual.restrictedProductMulEquiv`). By the local
  self-duality, `χ_v = ψ_v (a_v ·)`, and `a_v ∈ 𝒪_v` whenever `χ_v` is trivial on `𝒪_v` and `v`
  does not divide the different, since the annihilator of `𝒪_v` is the local inverse different.
  So `a = (a_v)` is a finite adele and `χ = ψ_f (a ·)`, as `ψ_f = ∏_v ψ_v`.
* **Topology.** The map `y ↦ ψ (· y)` is continuous, injective because `ψ` is primitive, and
  surjective by the two previous steps; it is open by the open mapping theorem, the adeles
  being locally compact and σ-compact (`AddChar.mulShiftContinuousMulEquiv`).

## Main results

* `TauCeti.GlobalNumberFields.exists_eq_infiniteAdeleAddChar_mulShift`,
  `TauCeti.GlobalNumberFields.exists_eq_finiteAdeleAddChar_mulShift`,
  `TauCeti.GlobalNumberFields.existsUnique_eq_adeleAddChar_mulShift`: every continuous additive
  character is `ψ (a ·)`, for exactly one `a` in the case of the adeles.
* `TauCeti.GlobalNumberFields.infiniteAdeleContinuousMulEquiv`,
  `TauCeti.GlobalNumberFields.finiteAdeleContinuousMulEquiv`,
  `TauCeti.GlobalNumberFields.adeleContinuousMulEquiv`: Pontryagin self-duality of the infinite
  adeles, the finite adeles and the adeles.
* `TauCeti.GlobalNumberFields.exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap`: a nontrivial
  continuous character of `𝔸` trivial on `K` is `ψ (a ·)` for some `a ∈ Kˣ`.
* `TauCeti.GlobalNumberFields.adeleRing_selfDual`: the self-duality of `𝔸` and `K^⊥ = K` for every
  nontrivial continuous character of `𝔸` trivial on `K`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§3.2, 4.1.
* A. Weil, *Basic Number Theory*, Chapter IV, §2.

The Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo, commit
6dfe34ef2e) proves the Plancherel self-duality of the adelic Tamagawa measure
(`additiveTamagawaMeasure_selfDual`) and the annihilator statement `K^⊥ = K`
(`adeleCharacter_annihilator_diagonal`) in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`, through
rational coordinates and the local self-dualities of `ℝ`, `ℂ` and `ℚ_p`
(`exists_padicPontryaginDualEquiv` there). The topological self-duality of the adeles is not
stated there; here it is assembled from the local self-duality at every place and the duality of
restricted products.
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField NumberField.mixedEmbedding AddChar TauCeti
open scoped NumberField.AdeleRing nonZeroDivisors RestrictedProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Primitivity of the infinite and finite characters -/

/-- The standard character of the finite adeles is primitive: if `ψ_f (x z) = 1` for every finite
adele `x`, then `z = 0`. -/
theorem isPrimitive_finiteAdeleAddChar : (finiteAdeleAddChar K).IsPrimitive := fun z hz h ↦
  hz (eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one fun ξ ↦ by
    rw [mul_comm, ← mulShift_apply, h, _root_.one_apply])

/-- The standard character of the infinite adeles is primitive: if `ψ_∞ (x y) = 1` for every
infinite adele `x`, then `y = 0`. -/
theorem isPrimitive_infiniteAdeleAddChar : (infiniteAdeleAddChar K).IsPrimitive := by
  intro y hy h
  refine isPrimitive_adeleAddChar (a := ((y, 0) : 𝔸[K])) (fun h0 ↦ hy (congrArg Prod.fst h0))
    (DFunLike.ext _ _ fun u ↦ ?_)
  rw [mulShift_apply, adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul, zero_mul, map_zero_eq_one,
    mul_one, ← mulShift_apply, h, _root_.one_apply, _root_.one_apply]

/-! ### The infinite adeles -/

variable (K) in
/-- The trace of the infinite adeles, read on the mixed space, as a continuous real linear form. -/
private def mixedTrace : mixedSpace K →L[ℝ] ℝ :=
  ((infiniteAdeleTrace K).comp
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toAddEquiv.toAddMonoidHom).toRealLinearMap
    (continuous_infiniteAdeleTrace.comp (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K))

variable (K) in
/-- The real bilinear form `(x, y) ↦ -Tr_∞ (x y)` on the mixed space. -/
private def mixedTraceForm : mixedSpace K →ₗ[ℝ] mixedSpace K →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ (mixedSpace K)).compr₂ (-(mixedTrace K).toLinearMap)

private theorem mixedTraceForm_apply (x : InfiniteAdeleRing K) (y : mixedSpace K) :
    mixedTraceForm K (InfiniteAdeleRing.ringEquiv_mixedSpace K x) y =
      -infiniteAdeleTrace K (x * (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm y) := by
  change -infiniteAdeleTrace K ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    (InfiniteAdeleRing.ringEquiv_mixedSpace K x * y)) = _
  rw [map_mul, RingEquiv.symm_apply_apply]

/-- **Every continuous additive character of the infinite adeles is `ψ_∞ (a ·)`.** -/
theorem exists_eq_infiniteAdeleAddChar_mulShift {χ : AddChar (InfiniteAdeleRing K) Circle}
    (hχ : Continuous χ) : ∃ a, χ = (infiniteAdeleAddChar K).mulShift a := by
  set Φ := InfiniteAdeleRing.ringEquiv_mixedSpace K
  have hB : Continuous fun p : mixedSpace K × mixedSpace K ↦ mixedTraceForm K p.1 p.2 := by
    change Continuous fun p : mixedSpace K × mixedSpace K ↦ -mixedTrace K (p.1 * p.2)
    exact ((mixedTrace K).continuous.comp continuous_mul).neg
  -- The form is nondegenerate because `ψ_∞` is primitive.
  have hinj : Injective (mixedTraceForm K).flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    by_contra hne
    refine isPrimitive_infiniteAdeleAddChar ((map_ne_zero_iff _ Φ.symm.injective).2 hne)
      (DFunLike.ext _ _ fun x ↦ ?_)
    have := LinearMap.congr_fun hy (Φ x)
    rw [LinearMap.flip_apply, mixedTraceForm_apply, LinearMap.zero_apply, neg_eq_zero] at this
    rw [mulShift_apply, infiniteAdeleAddChar_apply, mul_comm, this, neg_zero,
      map_zero_eq_one, _root_.one_apply]
  obtain ⟨y, hy⟩ := pairingDual_surjective (ψ := Real.fourierChar) Real.continuous_fourierChar hB
    (fun _ ↦ Real.exists_eq_mulShift_fourierChar)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj)
    ((χ.compAddMonoidHom Φ.symm.toAddEquiv.toAddMonoidHom).toPontryaginDual
      (by exact hχ.comp (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K)))
  refine ⟨Φ.symm y.toAdd, DFunLike.ext _ _ fun x ↦ ?_⟩
  have := DFunLike.congr_fun hy (.ofAdd (Φ x))
  rw [← ofAdd_toAdd y, pairingDual_apply_apply] at this
  change Real.fourierChar (mixedTraceForm K (Φ x) y.toAdd) = χ (Φ.symm (Φ x)) at this
  rw [RingEquiv.symm_apply_apply, mixedTraceForm_apply] at this
  rw [← this, mulShift_apply, infiniteAdeleAddChar_apply, mul_comm]

/-! ### The finite adeles -/

/-- `ψ_f` is the product of the local characters `ψ_v` over all finite places, all but finitely
many factors being `1`. -/
theorem finiteAdeleAddChar_eq_finprod (a : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleAddChar K a = ∏ᶠ v, adicCompletionAddChar K v (a v) := by
  have hfin : {v | a v ∉ v.adicCompletionIntegers K}.Finite :=
    Filter.eventually_cofinite.mp a.property
  rw [finiteAdeleAddChar_eq_prod a hfin.toFinset fun w hw ↦ by simpa using hw]
  exact (finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ hfin.mem_toFinset.2 fun h ↦
    hv (adicCompletionAddChar_apply_of_mem h)).symm

variable (K) in
/-- The local integers `𝒪_v`, as a subgroup of `Multiplicative K_v`. -/
private abbrev integersSubgroup (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (Multiplicative (v.adicCompletion K)) :=
  AddSubgroup.toSubgroup (v.adicCompletionIntegers K).toSubring.toAddSubgroup

variable (K) in
/-- The finite adeles as the restricted product of the groups `Multiplicative K_v`. -/
private def ofMulRestrictedProduct :
    (Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v]) →ₜ*
      Multiplicative (FiniteAdeleRing (𝓞 K) K) where
  toFun x := .ofAdd (RestrictedProduct.mapAlong _ (fun v : HeightOneSpectrum (𝓞 K) ↦
    v.adicCompletion K) id Filter.tendsto_id (fun _ ↦ Multiplicative.toAdd)
    (.of_forall fun _ _ h ↦ h) x)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_ofAdd.comp (RestrictedProduct.mapAlong_continuous
    (fun v : HeightOneSpectrum (𝓞 K) ↦ Multiplicative (v.adicCompletion K))
    (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) id Filter.tendsto_id _ _
    fun _ ↦ continuous_toAdd)

variable (K) in
/-- A finite adele, as an element of the restricted product of the groups `Multiplicative K_v`. -/
private def toMulRestrictedProduct (y : FiniteAdeleRing (𝓞 K) K) :
    Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v] :=
  RestrictedProduct.mapAlong (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) _ id
    Filter.tendsto_id
    (fun _ ↦ Multiplicative.ofAdd) (.of_forall fun _ _ h ↦ h) y

/-- **Every continuous additive character of the finite adeles is `ψ_f (a ·)`.** -/
theorem exists_eq_finiteAdeleAddChar_mulShift {χ : AddChar (FiniteAdeleRing (𝓞 K) K) Circle}
    (hχ : Continuous χ) : ∃ a, χ = (finiteAdeleAddChar K).mulShift a := by
  classical
  set χ' : PontryaginDual (Πʳ v, [Multiplicative (v.adicCompletion K), integersSubgroup K v]) :=
    (χ.toPontryaginDual hχ).comp (ofMulRestrictedProduct K)
  -- The restriction of `χ` to `K_v` is `ψ_v (a_v ·)`.
  have hloc (v : HeightOneSpectrum (𝓞 K)) : ∃ a : v.adicCompletion K, ∀ x,
      PontryaginDual.restrictMulSingle (integersSubgroup K) v χ' (.ofAdd x) =
        adicCompletionAddChar K v (x * a) := by
    obtain ⟨a, ha⟩ := (adicCompletionContinuousMulEquiv (K := K) (v := v)).surjective
      (PontryaginDual.restrictMulSingle (integersSubgroup K) v χ')
    exact ⟨a.toAdd, fun x ↦ by rw [← ha, ← adicCompletionContinuousMulEquiv_apply_apply,
      ofAdd_toAdd]⟩
  choose a ha using hloc
  -- `a_v ∈ 𝒪_v` wherever `χ_v` is trivial on `𝒪_v` and `v` does not divide the different.
  have hint : ∀ᶠ v in Filter.cofinite, a v ∈ v.adicCompletionIntegers K := by
    filter_upwards [PontryaginDual.eventually_restrictMulSingle_mem_pontryaginAnnihilator
      (integersSubgroup K) χ', FractionalIdeal.finite_factors
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)] with v hv hd
    rw [mem_adicCompletionIntegers, ← WithZero.exp_zero, ← hd,
      ← forall_adicCompletionAddChar_mul_eq_one_iff]
    intro x hx
    rw [← ha]
    exact Subgroup.mem_pontryaginAnnihilator.mp hv _ hx
  let a' : FiniteAdeleRing (𝓞 K) K := ⟨a, hint⟩
  refine ⟨a', DFunLike.ext _ _ fun y ↦ ?_⟩
  rw [mulShift_apply, finiteAdeleAddChar_eq_finprod]
  have hy : χ y = χ' (toMulRestrictedProduct K y) := rfl
  rw [hy]
  rw [← (PontryaginDual.restrictedProductMulEquiv (integersSubgroup K)).symm_apply_apply χ',
    PontryaginDual.restrictedProductMulEquiv_symm_apply_apply]
  refine finprod_congr fun v ↦ ?_
  rw [PontryaginDual.restrictedProductMulEquiv_apply]
  change PontryaginDual.restrictMulSingle (integersSubgroup K) v χ' (.ofAdd (y v)) = _
  rw [ha, FiniteAdeleRing.mul_apply, mul_comm]
  rfl

/-! ### The adeles -/

/-- **Every continuous additive character of the adeles is `ψ (a ·)`.** -/
theorem exists_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) :
    ∃ a, χ = (adeleAddChar K).mulShift a := by
  obtain ⟨b, hb⟩ := exists_eq_infiniteAdeleAddChar_mulShift
    (χ := χ.compAddMonoidHom (AddMonoidHom.inl _ _))
    (hχ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨c, hc⟩ := exists_eq_finiteAdeleAddChar_mulShift
    (χ := χ.compAddMonoidHom (AddMonoidHom.inr _ _))
    (hχ.comp (continuous_const.prodMk continuous_id))
  refine ⟨(b, c), DFunLike.ext _ _ fun x ↦ ?_⟩
  have h1 := DFunLike.congr_fun hb x.1
  have h2 := DFunLike.congr_fun hc x.2
  simp only [compAddMonoidHom_apply, mulShift_apply] at h1 h2
  rw [mulShift_apply, adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul, ← h1, ← h2,
    ← map_add_eq_mul]
  congr 1
  refine Prod.ext ?_ ?_
  · exact (add_zero x.1).symm
  · exact (zero_add x.2).symm

/-- **Pontryagin duality of the adeles, as a statement about characters**: every continuous
additive character of `𝔸` is `ψ (a ·)` for exactly one adele `a`. -/
theorem existsUnique_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) :
    ∃! a, χ = (adeleAddChar K).mulShift a := by
  obtain ⟨a, rfl⟩ := exists_eq_adeleAddChar_mulShift hχ
  exact ⟨a, rfl, fun b hb ↦ (to_mulShift_inj_of_isPrimitive isPrimitive_adeleAddChar hb).symm⟩

/-! ### Self-duality as topological groups -/

variable (K)

/-- **Pontryagin self-duality of the infinite adeles**: `a ↦ ψ_∞ (· a)` is an isomorphism of
topological groups from `K∞` onto its Pontryagin dual. -/
def infiniteAdeleContinuousMulEquiv :
    Multiplicative (InfiniteAdeleRing K) ≃ₜ*
      PontryaginDual (Multiplicative (InfiniteAdeleRing K)) :=
  mulShiftContinuousMulEquiv (infiniteAdeleAddChar K) continuous_infiniteAdeleAddChar
    isPrimitive_infiniteAdeleAddChar fun _ ↦ exists_eq_infiniteAdeleAddChar_mulShift

/-- **Pontryagin self-duality of the finite adeles**: `a ↦ ψ_f (· a)` is an isomorphism of
topological groups from `𝔸ᶠ` onto its Pontryagin dual. -/
def finiteAdeleContinuousMulEquiv :
    Multiplicative (FiniteAdeleRing (𝓞 K) K) ≃ₜ*
      PontryaginDual (Multiplicative (FiniteAdeleRing (𝓞 K) K)) :=
  mulShiftContinuousMulEquiv (finiteAdeleAddChar K) continuous_finiteAdeleAddChar
    isPrimitive_finiteAdeleAddChar fun _ ↦ exists_eq_finiteAdeleAddChar_mulShift

/-- **Pontryagin self-duality of the adeles**: `a ↦ ψ (· a)` is an isomorphism of topological
groups from `𝔸` onto its Pontryagin dual. -/
def adeleContinuousMulEquiv : Multiplicative 𝔸[K] ≃ₜ* PontryaginDual (Multiplicative 𝔸[K]) :=
  mulShiftContinuousMulEquiv (adeleAddChar K) continuous_adeleAddChar isPrimitive_adeleAddChar
    fun _ ↦ exists_eq_adeleAddChar_mulShift

variable {K}

/-- `infiniteAdeleContinuousMulEquiv` sends `a` to the character `x ↦ ψ_∞ (x a)`. -/
@[simp]
theorem infiniteAdeleContinuousMulEquiv_apply_apply (a x : InfiniteAdeleRing K) :
    infiniteAdeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = infiniteAdeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-- `finiteAdeleContinuousMulEquiv` sends `a` to the character `x ↦ ψ_f (x a)`. -/
@[simp]
theorem finiteAdeleContinuousMulEquiv_apply_apply (a x : FiniteAdeleRing (𝓞 K) K) :
    finiteAdeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = finiteAdeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-- `adeleContinuousMulEquiv` sends `a` to the character `x ↦ ψ (x a)`. -/
@[simp]
theorem adeleContinuousMulEquiv_apply_apply (a x : 𝔸[K]) :
    adeleContinuousMulEquiv K (.ofAdd a) (.ofAdd x) = adeleAddChar K (x * a) :=
  mulShiftContinuousMulEquiv_apply_apply ..

/-! ### Other characters trivial on `K` -/

/-- **A nontrivial continuous character of `𝔸` trivial on `K` is `ψ (a ·)` for some `a ∈ Kˣ`.** -/
theorem exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) :
    ∃ a : K, a ≠ 0 ∧ ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a) := by
  obtain ⟨b, rfl⟩ := exists_eq_adeleAddChar_mulShift hψ
  obtain ⟨a, rfl⟩ := (forall_adeleAddChar_algebraMap_mul_eq_one_iff b).1 fun ξ ↦ by
    simpa [mul_comm] using hK ξ
  refine ⟨a, fun ha ↦ h1 ?_, rfl⟩
  rw [ha, map_zero, mulShift_zero]

/-- **`K` is its own annihilator for every nontrivial continuous character trivial on `K`**: for
such a character `ψ'` of `𝔸`, an adele `y` satisfies `ψ' (ξ y) = 1` for every `ξ ∈ K` exactly
when `y ∈ K`. -/
theorem forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (y : 𝔸[K]) :
    (∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ * y) = 1) ↔ y ∈ Set.range (algebraMap K 𝔸[K]) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  simp only [mulShift_apply, mul_left_comm (algebraMap K 𝔸[K] a)]
  rw [forall_adeleAddChar_algebraMap_mul_eq_one_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨a⁻¹ * b, by rw [map_mul, hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one,
      one_mul]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨a * b, map_mul _ _ _⟩

variable (K) in
/-- **Self-duality of the adeles**: `𝔸_K` has a nontrivial continuous character trivial on `K`,
namely the standard character `ψ`, and for every such character `ψ'` the map `y ↦ ψ' (· y)` is a
homeomorphism of `𝔸_K` onto its Pontryagin dual under which the annihilator of `K` is `K`. -/
theorem adeleRing_selfDual :
    (∃ ψ : PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)), ψ ≠ 1 ∧
      ∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ)) = 1) ∧
    ∀ ψ : PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)), ψ ≠ 1 →
      (∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ)) = 1) →
      ∃ e : AdeleRing (𝓞 K) K ≃ₜ PontryaginDual (Multiplicative (AdeleRing (𝓞 K) K)),
        (∀ x y, e y (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd (x * y))) ∧
        ∀ y, (∀ ξ : K, ψ (Multiplicative.ofAdd (algebraMap K (AdeleRing (𝓞 K) K) ξ * y)) = 1) ↔
          y ∈ Set.range (algebraMap K (AdeleRing (𝓞 K) K)) := by
  refine ⟨⟨(adeleAddChar K).toPontryaginDual continuous_adeleAddChar, fun h ↦ ?_,
    fun ξ ↦ by simp⟩, fun ψ h1 hK ↦ ?_⟩
  · have : Nontrivial 𝔸[K] := inferInstanceAs (Nontrivial (InfiniteAdeleRing K × _))
    exact (isPrimitive_adeleAddChar (K := K)).ne_one (DFunLike.ext _ _ fun x ↦ by
      simpa using DFunLike.congr_fun h (.ofAdd x))
  set ψ' : AddChar 𝔸[K] Circle := toMonoidHomEquiv.symm ψ.toMonoidHom
  have hψ' : Continuous ψ' := ψ.continuous.comp continuous_ofAdd
  have h1' : ψ' ≠ 1 := fun h ↦ h1 (PontryaginDual.ext fun x ↦ DFunLike.congr_fun h x.toAdd)
  obtain ⟨a, ha, hψa⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ' h1' hK
  have hu : IsUnit (algebraMap K 𝔸[K] a) := (Ne.isUnit ha).map _
  have hprim : ψ'.IsPrimitive := hψa ▸ isPrimitive_adeleAddChar.mulShift_of_isUnit hu
  have hsurj (χ : AddChar 𝔸[K] Circle) (hχ : Continuous χ) : ∃ b, χ = ψ'.mulShift b :=
    hψa ▸ exists_eq_mulShift_mulShift_of_isUnit (fun _ ↦ exists_eq_adeleAddChar_mulShift) hu χ hχ
  exact ⟨(mulShiftContinuousMulEquiv ψ' hψ' hprim hsurj).toHomeomorph,
    fun x y ↦ mulShiftContinuousMulEquiv_apply_apply hψ' hprim hsurj y x,
    forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one hψ' h1' hK⟩

end TauCeti.GlobalNumberFields
