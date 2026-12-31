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

import TauCeti.Algebra.Group.AddChar.Prod
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Infinite.Basic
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
  `(x, y) ↦ -Tr_∞ (x y)` is the Euclidean pairing `mixedInnerBilin` with its second argument
  changed by `-traceToEuclidean K` (`infiniteAdeleTrace_mul`), hence a nondegenerate real
  bilinear form, so every continuous character of the finite-dimensional real vector space is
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
* `TauCeti.GlobalNumberFields.isIntegral_mul_of_forall_adeleAddChar_mulShift_eq_one`,
  `TauCeti.GlobalNumberFields.exists_adeleAddChar_mulShift_eq_neg_one`: for `c ∈ K`, the values of
  such a character on `c` times small finite adeles bound the denominator of `c`, and its values on
  `c` times small infinite adeles detect the archimedean absolute values of `c`.
* `TauCeti.GlobalNumberFields.isPrimitive_of_forall_algebraMap_eq_one`,
  `TauCeti.GlobalNumberFields.exists_eq_mulShift_of_forall_algebraMap_eq_one`: such a character
  `ψ'` is primitive, and every continuous character of `𝔸` is `ψ' (a ·)`.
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
  NumberField NumberField.mixedEmbedding AddChar TauCeti TauCeti.NumberField.mixedEmbedding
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

/-- **Every continuous additive character of the infinite adeles is `ψ_∞ (a ·)`.** -/
theorem exists_eq_infiniteAdeleAddChar_mulShift {χ : AddChar (InfiniteAdeleRing K) Circle}
    (hχ : Continuous χ) : ∃ a, χ = (infiniteAdeleAddChar K).mulShift a := by
  set Φ := InfiniteAdeleRing.continuousAddEquivMixedSpace K
  -- The pairing `(x, y) ↦ -Tr_∞ (x y)` read on the mixed space.
  set B := (mixedInnerBilin K).compl₂ (-(traceToEuclidean K).toLinearMap)
  have hB_apply (x y : mixedSpace K) : B x y = -infiniteAdeleTrace K (Φ.symm x * Φ.symm y) := by
    rw [infiniteAdeleTrace_mul, ContinuousAddEquiv.apply_symm_apply,
      ContinuousAddEquiv.apply_symm_apply]
    simp [B]
  have hB : Continuous fun p : mixedSpace K × mixedSpace K ↦ B p.1 p.2 := by
    simp_rw [hB_apply]
    exact (continuous_infiniteAdeleTrace.comp
      ((Φ.symm.continuous.comp continuous_fst).mul (Φ.symm.continuous.comp continuous_snd))).neg
  have hinj : Injective B.flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have hz (u : mixedSpace K) : mixedInner K u 0 = 0 := by rw [← mixedInnerBilin_apply, map_zero]
    have h0 : -traceToEuclidean K y = 0 := eq_of_forall_mixedInner_eq K (Module.finBasis ℝ _)
      fun i ↦ by simpa [B, hz] using LinearMap.congr_fun hy (Module.finBasis ℝ _ i)
    simpa using h0
  obtain ⟨y, hy⟩ := pairingDual_surjective (ψ := Real.fourierChar) Real.continuous_fourierChar hB
    (fun _ ↦ Real.exists_eq_mulShift_fourierChar)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj)
    ((χ.compAddMonoidHom Φ.symm.toAddMonoidHom).toPontryaginDual (hχ.comp Φ.symm.continuous))
  refine ⟨Φ.symm y.toAdd, DFunLike.ext _ _ fun x ↦ ?_⟩
  have := DFunLike.congr_fun hy (.ofAdd (Φ x))
  rw [← ofAdd_toAdd y, pairingDual_apply_apply, hB_apply, ContinuousAddEquiv.symm_apply_apply]
    at this
  rw [mulShift_apply, infiniteAdeleAddChar_apply, mul_comm, this]
  simp

/-! ### The finite adeles -/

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

/-- `ofMulRestrictedProduct` undoes `toMulRestrictedProduct`. -/
private theorem ofMulRestrictedProduct_toMulRestrictedProduct (y : FiniteAdeleRing (𝓞 K) K) :
    ofMulRestrictedProduct K (toMulRestrictedProduct K y) = .ofAdd y :=
  (rfl)

/-- The `v`-component of `toMulRestrictedProduct K y` is `y v`. -/
private theorem toMulRestrictedProduct_apply (y : FiniteAdeleRing (𝓞 K) K)
    (v : HeightOneSpectrum (𝓞 K)) : toMulRestrictedProduct K y v = .ofAdd (y v) :=
  (rfl)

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
  -- The finite adele with components `a v`.
  obtain ⟨a', ha'⟩ : ∃ a' : FiniteAdeleRing (𝓞 K) K, ∀ v, a' v = a v := ⟨⟨a, hint⟩, fun _ ↦ rfl⟩
  refine ⟨a', DFunLike.ext _ _ fun y ↦ ?_⟩
  have hfin : {v | (a' * y) v ∉ v.adicCompletionIntegers K}.Finite :=
    Filter.eventually_cofinite.mp (a' * y).property
  rw [mulShift_apply, finiteAdeleAddChar_eq_prod _ hfin.toFinset fun w hw ↦ by simpa using hw,
    ← finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ hfin.mem_toFinset.2 fun h ↦
      hv (adicCompletionAddChar_apply_of_mem h)]
  have hy : χ y = χ' (toMulRestrictedProduct K y) := by
    rw [← toPontryaginDual_apply χ hχ, ← ofMulRestrictedProduct_toMulRestrictedProduct]
    exact (ContinuousMonoidHom.comp_toFun _ _ _).symm
  rw [hy, ← (PontryaginDual.restrictedProductMulEquiv (integersSubgroup K)).symm_apply_apply χ',
    PontryaginDual.restrictedProductMulEquiv_symm_apply_apply]
  refine finprod_congr fun v ↦ ?_
  rw [PontryaginDual.restrictedProductMulEquiv_apply, toMulRestrictedProduct_apply, ha,
    FiniteAdeleRing.mul_apply, mul_comm]
  rw [ha']

/-! ### The adeles -/

/-- **Every continuous additive character of the adeles is `ψ (a ·)`.** -/
theorem exists_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) :
    ∃ a, χ = (adeleAddChar K).mulShift a := by
  -- `𝔸[K]` is by definition the product `K∞ × 𝔸ᶠ`; `χ'` is `χ` seen on that product, so that
  -- `AddChar.coprodEquiv` applies.
  let χ' : AddChar (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K) Circle := χ
  have h1 : ⇑(coprodEquiv.symm χ').1 = fun x ↦ χ (x, 0) := funext (coprodEquiv_symm_apply_fst χ')
  have h2 : ⇑(coprodEquiv.symm χ').2 = fun x ↦ χ (0, x) := funext (coprodEquiv_symm_apply_snd χ')
  obtain ⟨b, hb⟩ := exists_eq_infiniteAdeleAddChar_mulShift (χ := (coprodEquiv.symm χ').1)
    (h1 ▸ hχ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨c, hc⟩ := exists_eq_finiteAdeleAddChar_mulShift (χ := (coprodEquiv.symm χ').2)
    (h2 ▸ hχ.comp (continuous_const.prodMk continuous_id))
  refine ⟨(b, c), DFunLike.ext _ _ fun x ↦ ?_⟩
  change χ' x = _
  rw [← coprodEquiv.apply_symm_apply χ', coprodEquiv_apply, hb, hc, mulShift_apply,
    mulShift_apply, mulShift_apply, adeleAddChar_apply, Prod.fst_mul, Prod.snd_mul]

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

/-- Let `ψ' = ψ (a ·)` with `a ∈ K`, and let `m` lie in the different of `K`. If `ψ' (t c) = 1` for
all adeles `t` which are zero at the infinite places and lie in `b Ô` at the finite places, then
`m a b c` is an algebraic integer. -/
theorem isIntegral_mul_of_forall_adeleAddChar_mulShift_eq_one {ψ : AddChar 𝔸[K] Circle} {a : K}
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a)) {m : 𝓞 K}
    (hm : m ∈ differentIdeal ℤ (𝓞 K)) {b c : K}
    (h : ∀ t : 𝔸[K], t.1 = 0 → (∃ u ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K,
      t.2 = algebraMap K 𝔸ᶠ[K] b * u) → ψ (t * algebraMap K 𝔸[K] c) = 1) :
    IsIntegral ℤ (m * (a * b * c)) := by
  have h' := algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal
    (z := algebraMap K 𝔸ᶠ[K] (a * b * c)) (fun u hu ↦ ?_) hm
  · rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
      FiniteAdeleRing.algebraMap_mem_integralAdeles_iff] at h'
    exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).2 h'
  · let t : 𝔸[K] := (0, algebraMap K 𝔸ᶠ[K] b * u)
    have h1 := h t rfl ⟨u, hu, rfl⟩
    rw [hψ, AddChar.mulShift_apply, adeleAddChar_algebraMap_mul] at h1
    rw [← h1, AdeleRing.fst_mul, zero_mul, mul_zero, AddChar.map_zero_eq_one, one_mul,
      AdeleRing.snd_mul, AdeleRing.algebraMap_snd_def]
    congr 1
    simp only [map_mul]
    ring

/-- Let `ψ' = ψ (a ·)` with `a ∈ K`, let `c ∈ K` with `a c ≠ 0` and let `w` be an infinite place of
`K`. There is an adele `t`, zero at the finite places and of norm at most `|a c|_w⁻¹` at every
infinite place, with `ψ' (t c) = -1`. -/
theorem exists_adeleAddChar_mulShift_eq_neg_one {ψ : AddChar 𝔸[K] Circle} {a : K}
    (hψ : ψ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] a)) {c : K} (hc : a * c ≠ 0)
    (w : InfinitePlace K) :
    ∃ t : 𝔸[K], t.2 = 0 ∧ (∀ w', ‖t.1 w'‖ ≤ (w (a * c))⁻¹) ∧
      ψ (t * algebraMap K 𝔸[K] c) = -1 := by
  classical
  have hw : 0 < w (a * c) := InfinitePlace.pos_iff.2 hc
  let t : 𝔸[K] :=
    (Pi.single w (algebraMap K (InfiniteAdeleRing K) (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹) w), 0)
  have ht : t.1 w = algebraMap K (InfiniteAdeleRing K) (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹) w :=
    Pi.single_eq_same _ _
  have ht' {w' : InfinitePlace K} (h : w' ≠ w) : t.1 w' = 0 := Pi.single_eq_of_ne h _
  refine ⟨t, rfl, fun w' ↦ ?_, ?_⟩
  · rcases eq_or_ne w' w with rfl | h
    · rw [ht, InfiniteAdeleRing.norm_algebraMap_apply, map_mul, map_inv₀]
      refine mul_le_of_le_one_left (inv_nonneg.2 hw.le) ?_
      have h1 : (1 : ℝ) ≤ 2 * w'.mult := by
        have : (1 : ℝ) ≤ w'.mult := by exact_mod_cast w'.mult_pos
        linarith
      rw [← InfinitePlace.norm_embedding_eq, map_ratCast]
      simpa [abs_of_pos (zero_lt_one.trans_le h1)] using inv_le_one_of_one_le₀ h1
    · rw [ht' h, norm_zero]
      positivity
  · -- the only component of `a t c` that is not zero is the one at `w`, which is `(2 [K_w : ℝ])⁻¹`
    have hmul : algebraMap K (InfiniteAdeleRing K) a w *
        (t.1 w * algebraMap K (InfiniteAdeleRing K) c w) =
          algebraMap K (InfiniteAdeleRing K) ((2 * w.mult : ℚ)⁻¹ : ℚ) w := by
      have h : a * (((2 * w.mult : ℚ)⁻¹ : ℚ) * (a * c)⁻¹ * c) = ((2 * w.mult : ℚ)⁻¹ : ℚ) := by
        have ha := left_ne_zero_of_mul hc
        have hc' := right_ne_zero_of_mul hc
        field_simp
      simpa only [ht, map_mul, InfiniteAdeleRing.mul_apply] using
        congrArg (fun x : K ↦ algebraMap K (InfiniteAdeleRing K) x w) h
    have htrace : infiniteAdeleTrace K
        (algebraMap K (InfiniteAdeleRing K) a * (t.1 * algebraMap K (InfiniteAdeleRing K) c)) =
          1 / 2 := by
      have hm : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_ne_zero
      rw [infiniteAdeleTrace_apply, Finset.sum_eq_single w (fun w' _ h ↦ by simp [ht' h]) (by simp)]
      simp only [InfiniteAdeleRing.mul_apply, hmul,
        InfiniteAdeleRing.extensionEmbedding_algebraMap_apply, map_ratCast, Complex.ratCast_re]
      push_cast
      field_simp
    have hhalf := fourierChar_halfInteger 1 (x := -(1 / 2)) ⟨-1, by norm_num⟩
    have hψt : ψ (t * algebraMap K 𝔸[K] c) = Real.fourierChar (-(1 / 2)) := by
      rw [hψ, AddChar.mulShift_apply, adeleAddChar_algebraMap_mul, ← htrace,
        ← infiniteAdeleAddChar_apply]
      simp [t]
    exact hψt.trans (Circle.ext (by simpa using hhalf))

/-- **`K` is its own annihilator for every nontrivial continuous character trivial on `K`**: for
such a character `ψ'` of `𝔸`, an adele `y` satisfies `ψ' (ξ y) = 1` for every `ξ ∈ K` exactly
when `y ∈ K`. -/
theorem forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) (y : 𝔸[K]) :
    (∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ * y) = 1) ↔ y ∈ Set.range (algebraMap K 𝔸[K]) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  simp only [mulShift_apply, mul_left_comm (algebraMap K 𝔸[K] a)]
  rw [forall_adeleAddChar_algebraMap_mul_eq_one_iff, ← Algebra.smul_def]
  simpa using ((Algebra.linearMap K 𝔸[K]).range).smul_mem_iff (x := y) ha

/-- **A nontrivial continuous character of `𝔸` trivial on `K` is primitive**: `ψ' (a ·)` is
nontrivial for every nonzero adele `a`. -/
theorem isPrimitive_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle} (hψ : Continuous ψ)
    (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1) : ψ.IsPrimitive := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  intro c hc
  rw [mulShift_mulShift]
  refine isPrimitive_adeleAddChar fun h ↦ hc ?_
  exact (((isUnit_iff_ne_zero.2 ha).map (algebraMap K 𝔸[K])).mul_right_eq_zero).1 h

/-- **Every continuous character of `𝔸` is `ψ' (a ·)`** for a nontrivial continuous character `ψ'`
trivial on `K` in place of the standard character. -/
theorem exists_eq_mulShift_of_forall_algebraMap_eq_one {ψ : AddChar 𝔸[K] Circle}
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) : ∃ a, χ = ψ.mulShift a := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hψ h1 hK
  obtain ⟨b, rfl⟩ := exists_eq_adeleAddChar_mulShift hχ
  refine ⟨algebraMap K 𝔸[K] a⁻¹ * b, ?_⟩
  rw [mulShift_mulShift, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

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
  · exact (isPrimitive_adeleAddChar (K := K)).ne_one ((toPontryaginDual_eq_one_iff _).1 h)
  have h1' : ψ.toAddChar ≠ 1 := by rwa [Ne, PontryaginDual.toAddChar_eq_one_iff]
  have hK' (ξ : K) : ψ.toAddChar (algebraMap K 𝔸[K] ξ) = 1 := by
    rw [PontryaginDual.toAddChar_apply, hK]
  obtain ⟨a, ha, hψa⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap
    ψ.continuous_toAddChar h1' hK'
  refine ⟨((Homeomorph.smulOfNeZero a ha).trans (Homeomorph.ofAdd)).trans
    (adeleContinuousMulEquiv K).toHomeomorph, fun x y ↦ ?_, fun y ↦ ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.ofAdd_apply,
      ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass]
    rw [adeleContinuousMulEquiv_apply_apply, ← PontryaginDual.toAddChar_apply, hψa,
      mulShift_apply, Algebra.smul_def, mul_left_comm]
  · simpa only [PontryaginDual.toAddChar_apply] using
      forall_algebraMap_mul_eq_one_iff_of_forall_algebraMap_eq_one ψ.continuous_toAddChar h1' hK' y

end TauCeti.GlobalNumberFields
