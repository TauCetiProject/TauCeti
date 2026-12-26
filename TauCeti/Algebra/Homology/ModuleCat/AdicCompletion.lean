/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Homology and reduction by powers of a regular scalar

For a complex `K` of modules on which `r` acts injectively termwise, the homology of
`K / rⁿ K` differs from `H(K) / rⁿ H(K)` by torsion in the next degree. As `n` decreases,
the transition on this error term is multiplication by `r`. Thus if the terms are derived
`(r)`-complete, the error disappears in the inverse limit: the next homology is itself
derived complete and admits no nonzero compatible sequence of `r`-power roots.

This gives the control argument of Lue Pan, *On locally analytic vectors of the completed
cohomology of modular curves*, Lemma 4.4.4, using `TauCeti.IsDerivedComplete` and the
homology sequence of the cokernel of scalar multiplication. We index powers starting at
zero (the zero quotient). No boundedness of the complex is required.
-/

public noncomputable section

open CategoryTheory Limits Pointwise TauCeti

universe v u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

namespace CategoryTheory.ShortComplex

/-- Derived complete modules are closed under homology of short complexes. -/
theorem isDerivedComplete_homology (S : ShortComplex (ModuleCat.{v} R)) {I : Ideal R}
    (h₁ : IsDerivedComplete I S.X₁) (h₂ : IsDerivedComplete I S.X₂)
    (h₃ : IsDerivedComplete I S.X₃) : IsDerivedComplete I S.homology :=
  (h₁.quotient_range (h₂.ker h₃ S.g.hom) S.moduleCatToCycles).of_linearEquiv
    S.moduleCatHomologyIso.symm.toLinearEquiv

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable (K : HomologicalComplex (ModuleCat.{v} R) c) (r : R)

/-- The reduction from exponent `n + 1` to exponent `n` on quotient complexes. -/
def reductionSucc (n : ℕ) : cokernel (r ^ (n + 1) • 𝟙 K) ⟶ cokernel (r ^ n • 𝟙 K) :=
  cokernel.map _ _ (r • 𝟙 K) (𝟙 K) (by simp [pow_succ, mul_smul])

/-- Reduction is compatible with the quotient maps from the integral complex. -/
@[reassoc (attr := simp)]
theorem π_reductionSucc (n : ℕ) :
    cokernel.π (r ^ (n + 1) • 𝟙 K) ≫ K.reductionSucc r n = cokernel.π (r ^ n • 𝟙 K) := by
  simp [reductionSucc]

/-- The homology of the reductions of `K`, with the maps induced by reduction. The
abbreviation lets `Functor.ofOpSequence_obj` simplify each level to the homology of the
corresponding cokernel. -/
abbrev homologyReductionTower (i : ι) : ModuleTower.{v} R :=
  Functor.ofOpSequence (X := fun n ↦ (cokernel (r ^ n • 𝟙 K)).homology i)
    (fun n ↦ homologyMap (K.reductionSucc r n) i)

/-- The transition on homology is induced by `reductionSucc`. -/
@[simp]
theorem homologyReductionTower_transition (i : ι) (n : ℕ) :
    (K.homologyReductionTower r i).transition n = (homologyMap (K.reductionSucc r n) i).hom := by
  rw [ModuleTower.transition_def]
  exact congrArg ModuleCat.Hom.hom (Functor.ofOpSequence_map_homOfLE_succ _ n)

namespace Hom

open Opposite

variable {K} {L P : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L)

/-- A chain map acts on the tower of homology groups of the reductions. -/
def homologyReductionTowerMap (r : R) (i : ι) :
    K.homologyReductionTower r i ⟶ L.homologyReductionTower r i :=
  NatTrans.ofOpSequence
    (fun n ↦ homologyMap (cokernel.map (r ^ n • 𝟙 K) (r ^ n • 𝟙 L) f f (by simp)) i)
    fun n ↦ by
      simp only [homologyReductionTower, Functor.ofOpSequence_map_homOfLE_succ]
      refine (homologyMap_comp _ _ i).symm.trans (Eq.trans ?_ (homologyMap_comp _ _ i))
      congr 1
      apply (cancel_epi (cokernel.π (r ^ (n + 1) • 𝟙 K))).mp
      simp

/-- On each component the map is induced by the map of cokernels. -/
@[simp]
theorem homologyReductionTowerMap_app (r : R) (i : ι) (n : ℕ) :
    (f.homologyReductionTowerMap r i).app (op n) =
      homologyMap (cokernel.map (r ^ n • 𝟙 K) (r ^ n • 𝟙 L) f f (by simp)) i :=
  (rfl)

@[simp]
theorem homologyReductionTowerMap_id (r : R) (i : ι) :
    homologyReductionTowerMap (𝟙 K) r i = 𝟙 (K.homologyReductionTower r i) := by
  ext ⟨n⟩ : 2
  rw [homologyReductionTowerMap_app, NatTrans.id_app, cokernel.map_id]
  exact homologyMap_id _ i

@[simp]
theorem homologyReductionTowerMap_comp (g : L ⟶ P) (r : R) (i : ι) :
    (f ≫ g).homologyReductionTowerMap r i =
      f.homologyReductionTowerMap r i ≫ g.homologyReductionTowerMap r i := by
  ext ⟨n⟩ : 2
  rw [NatTrans.comp_app, homologyReductionTowerMap_app, homologyReductionTowerMap_app,
    homologyReductionTowerMap_app]
  refine Eq.trans ?_ (homologyMap_comp _ _ i)
  congr 1
  apply (cancel_epi (cokernel.π (r ^ n • 𝟙 K))).mp
  simp

end Hom

/-- The comparison from integral homology to the limit of the homology of reductions. -/
def homologyToLimReduction (i : ι) : K.homology i →ₗ[R] (K.homologyReductionTower r i).lim :=
  (K.homologyReductionTower r i).limLift (fun n ↦ (homologyMap (cokernel.π (r ^ n • 𝟙 K)) i).hom)
    fun n ↦ by
      rw [homologyReductionTower_transition]
      exact congrArg ModuleCat.Hom.hom ((homologyMap_comp _ _ i).symm.trans
        (congrArg (fun f ↦ homologyMap f i) (K.π_reductionSucc r n)))

/-- The comparison at coordinate `n` is induced by the quotient map. -/
@[simp]
theorem coe_homologyToLimReduction_apply (i : ι) (x : K.homology i) (n : ℕ) :
    (K.homologyToLimReduction r i x).val n =
      (homologyMap (cokernel.π (r ^ n • 𝟙 K)) i).hom x :=
  (K.homologyReductionTower r i).coe_limLift_apply _ _ x n

/-- Reduction modulo any scalar `r` kills the multiples of `r` in homology. -/
theorem smul_top_le_ker_homologyMap_cokernel_π_smul_id (i : ι) :
    r • (⊤ : Submodule R (K.homology i)) ≤ (homologyMap (cokernel.π (r • 𝟙 K)) i).hom.ker := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top, LinearMap.range_le_ker_iff]
  have hz := congrArg (fun f ↦ homologyMap f i) (cokernel.condition (r • 𝟙 K))
  simp only [homologyMap_comp, homologyMap_smul, homologyMap_id, homologyMap_zero] at hz
  have hsmul (a : R) : DistribSMul.toLinearMap R (K.homology i) a = a • LinearMap.id := by
    ext x
    simp
  simpa only [hsmul, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero]
    using congrArg ModuleCat.Hom.hom hz

variable {r} (h : ∀ i, IsSMulRegular (K.X i) r)

include h in
/-- The short exact sequence defining the Bockstein for a regular scalar. -/
theorem shortExact_smul_id_cokernel :
    (ShortComplex.mk _ _ (cokernel.condition (r • 𝟙 K))).ShortExact := by
  have : Mono (r • 𝟙 K) := mono_of_mono_f _ fun i ↦ by
    rw [smul_f_apply, id_f, ModuleCat.mono_iff_injective]
    exact h i
  exact TauCeti.cokernelSequence_shortExact (r • 𝟙 K)

include h in
/-- The kernel of reduction on homology is exactly the scalar multiples. -/
theorem ker_homologyMap_cokernel_π_smul_id (i : ι) :
    (homologyMap (cokernel.π (r • 𝟙 K)) i).hom.ker = r • (⊤ : Submodule R (K.homology i)) := by
  have he := ((K.shortExact_smul_id_cokernel h).homology_exact₂ i).moduleCat_range_eq_ker
  simp only [homologyMap_smul, homologyMap_id,
    ModuleCat.hom_smul, ModuleCat.hom_id] at he
  rw [← he, Submodule.pointwise_smul_def]
  -- The linear map for the pointwise action is `r • LinearMap.id`.
  exact (Submodule.map_top _).symm

/-- The image of the Bockstein connecting map consists precisely of the `r`-torsion. -/
theorem range_δ_smul_id_cokernel (i j : ι) (hij : c.Rel i j) :
    ((K.shortExact_smul_id_cokernel h).δ i j hij).hom.range =
      Submodule.torsionBy R (K.homology j) r := by
  have he := ((K.shortExact_smul_id_cokernel h).homology_exact₁ i j hij).moduleCat_range_eq_ker
  simp only [homologyMap_smul, homologyMap_id, ModuleCat.hom_smul, ModuleCat.hom_id] at he
  exact he

/-- The transition on the torsion terms of the Bockstein sequences is multiplication by
`r`, not inclusion. -/
@[reassoc]
theorem homologyMap_reductionSucc_δ (i j : ι) (hij : c.Rel i j) (n : ℕ) :
    homologyMap (K.reductionSucc r n) i ≫
        (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n).δ i j hij =
      r • (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow (n + 1)).δ i j hij := by
  let φ : ShortComplex.mk _ _ (cokernel.condition (r ^ (n + 1) • 𝟙 K)) ⟶
      ShortComplex.mk _ _ (cokernel.condition (r ^ n • 𝟙 K)) :=
    { τ₁ := r • 𝟙 K
      τ₂ := 𝟙 K
      τ₃ := K.reductionSucc r n
      comm₁₂ := by simp [pow_succ, mul_smul]
      comm₂₃ := by simp }
  simpa only [φ, homologyMap_smul, homologyMap_id, Linear.comp_smul, Category.comp_id]
    using (HomologySequence.δ_naturality φ (K.shortExact_smul_id_cokernel
      (fun a ↦ (h a).pow (n + 1))) (K.shortExact_smul_id_cokernel (fun a ↦ (h a).pow n))
        i j hij).symm

include h in
/-- The kernel of the comparison is exactly the kernel of classical completion. -/
theorem ker_homologyToLimReduction (i : ι) :
    (K.homologyToLimReduction r i).ker =
      (AdicCompletion.of (Ideal.span {r}) (K.homology i)).ker := by
  rw [AdicCompletion.ker_of_span_singleton]
  refine ((K.homologyReductionTower r i).ker_limLift _ _).trans ?_
  exact iInf_congr fun n ↦ K.ker_homologyMap_cokernel_π_smul_id (fun a ↦ (h a).pow n) i

include h in
/-- Two classes agree at level `n` of the comparison exactly when they are congruent
modulo the `n`th power of the principal ideal `(r)`. -/
theorem limπ_homologyToLimReduction_eq_iff_smodEq (i : ι) (n : ℕ) (u v : K.homology i) :
    (K.homologyReductionTower r i).limπ n (K.homologyToLimReduction r i u) =
      (K.homologyReductionTower r i).limπ n (K.homologyToLimReduction r i v) ↔
    u ≡ v [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R (K.homology i))] := by
  simp only [ModuleTower.limπ_apply, coe_homologyToLimReduction_apply]
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    ← K.ker_homologyMap_cokernel_π_smul_id (fun a ↦ (h a).pow n)]
  exact LinearMap.sub_mem_ker_iff.symm

variable {i j : ι} (hij : c.Rel i j)

/-- If `r` acts injectively on each term of `K` and `telescope (K.homology j) r` is injective,
the Bockstein connecting map at each level sends the corresponding class of any compatible
family in the homology of the reductions to zero. -/
theorem δ_limπ_homologyReductionTower_eq_zero (hj : Function.Injective (telescope (K.homology j) r))
    (x : (K.homologyReductionTower r i).lim) (n : ℕ) :
    ((K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n).δ i j hij).hom
      ((K.homologyReductionTower r i).limπ n x) = 0 := by
  let δ (m : ℕ) := ((K.shortExact_smul_id_cokernel fun a ↦ (h a).pow m).δ i j hij).hom
  let y : ℕ → K.homology j := fun m ↦ δ m ((K.homologyReductionTower r i).limπ m x)
  have hy : telescope (K.homology j) r y = 0 := by
    ext m
    rw [telescope_apply, Pi.zero_apply, sub_eq_zero]
    have hx := LinearMap.congr_fun
      ((K.homologyReductionTower r i).transition_comp_limπ m) x
    rw [LinearMap.comp_apply, homologyReductionTower_transition] at hx
    have he := congrArg ModuleCat.Hom.hom (K.homologyMap_reductionSucc_δ h i j hij m)
    rw [ModuleCat.hom_comp, ModuleCat.hom_smul] at he
    exact (congrArg (δ m) hx.symm).trans (LinearMap.congr_fun he _)
  exact congrFun (hj (hy.trans (map_zero _).symm)) n

include hij h in
/-- Precompleteness in the current degree and absence of compatible roots in the next
suffice to lift any compatible family of homology classes. -/
theorem homologyToLimReduction_surjective
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hj : Function.Injective (telescope (K.homology j) r)) :
    Function.Surjective (K.homologyToLimReduction r i) := by
  intro x
  let F := K.homologyReductionTower r i
  -- First lift each coordinate to integral homology using the Bockstein sequence.
  have hlift (n : ℕ) : ∃ z, F.limπ n (K.homologyToLimReduction r i z) = F.limπ n x := by
    have hx := K.δ_limπ_homologyReductionTower_eq_zero h hij hj x n
    have he := (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n).homology_exact₃ i j hij
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp he _ hx
    refine ⟨z, ?_⟩
    rw [ModuleTower.limπ_apply, coe_homologyToLimReduction_apply]
    exact hz
  choose z hz using hlift
  -- The kernel calculation makes these lifts Cauchy, regardless of the choices.
  have he := K.limπ_homologyToLimReduction_eq_iff_smodEq h i
  have hz' : AdicCompletion.IsAdicCauchy (Ideal.span {r}) (K.homology i) z := by
    intro m n hmn
    rw [← he, hz]
    rw [← F.transitionOfLE_comp_limπ hmn, LinearMap.comp_apply, LinearMap.comp_apply, hz]
  obtain ⟨y, hy⟩ := hi.prec' z hz'
  exact ⟨y, F.lim_ext fun n ↦ ((he n _ _).mpr (hy n)).symm.trans (hz n)⟩

/-- Suppose `r` acts injectively on each term of `K` and `c.Rel i j`. If `H_i(K)` is
`(r)`-adically precomplete and `telescope (K.homology j) r` is injective, the comparison
identifies the `(r)`-adic completion of `H_i(K)` with the inverse limit of `H_i(K / rⁿ K)`.

Termwise derived `(r)`-completeness implies precompleteness and telescope injectivity via
`ShortComplex.isDerivedComplete_homology`, `IsDerivedComplete.isPrecomplete` and
`IsDerivedComplete.bijective`. -/
def adicCompletionHomologyEquiv (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hj : Function.Injective (telescope (K.homology j) r)) :
    AdicCompletion (Ideal.span {r}) (K.homology i) ≃ₗ[R] (K.homologyReductionTower r i).lim :=
  LinearMap.equivOfSurjectiveOfKerEq (AdicCompletion.of _ _) (K.homologyToLimReduction r i)
    (AdicCompletion.of_surjective _ _) (K.homologyToLimReduction_surjective h hij hi hj)
    (K.ker_homologyToLimReduction h i).symm

/-- The comparison sends an integral class to its family of reductions. -/
@[simp]
theorem adicCompletionHomologyEquiv_of (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hj : Function.Injective (telescope (K.homology j) r)) (x : K.homology i) :
    K.adicCompletionHomologyEquiv h hij hi hj (AdicCompletion.of _ _ x) =
      K.homologyToLimReduction r i x :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ x

include h hij in
/-- **Integral control** (Pan, Lemma 4.4.4). Suppose `c.Rel i j` and each term of `K` is
derived `(r)`-complete with `r` acting injectively. If the inverse limit of `H_i(K / rⁿ K)`
has bounded `r`-power torsion, then `H_i(K)` is classically `(r)`-adically complete.
The torsion bound is only needed in degree `i`. -/
theorem isAdicComplete_homology_of_bounded_torsion
    (hc : ∀ a, IsDerivedComplete (Ideal.span {r}) (K.X a)) {k : ℕ}
    (ht : ∀ x : (K.homologyReductionTower r i).lim, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    IsAdicComplete (Ideal.span {r}) (K.homology i) := by
  have hH (a : ι) : IsDerivedComplete (Ideal.span {r}) (K.homology a) :=
    (K.sc a).isDerivedComplete_homology (hc _) (hc _) (hc _)
  have hi := (hH i).isPrecomplete (Submodule.fg_span_singleton r)
  have hj := ((hH j).bijective (Ideal.mem_span_singleton_self r)).injective
  let e := K.adicCompletionHomologyEquiv h hij hi hj
  refine (hH i).isAdicComplete_span_singleton_of_bounded_torsion_adicCompletion (k := k)
    fun x hx ↦ ?_
  apply e.injective
  rw [map_smul, map_zero]
  apply ht
  rw [← map_smul, hx, map_zero]

include h hij in
/-- Suppose `c.Rel i j` and each term of `K` is derived `(r)`-complete with `r` acting
injectively. If the inverse limit of `H_i(K / rⁿ K)` has bounded `r`-power torsion,
reduction maps `H_i(K)` bijectively onto that limit (Pan, Lemma 4.4.4). -/
theorem homologyToLimReduction_bijective_of_bounded_torsion
    (hc : ∀ a, IsDerivedComplete (Ideal.span {r}) (K.X a)) {k : ℕ}
    (ht : ∀ x : (K.homologyReductionTower r i).lim, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    Function.Bijective (K.homologyToLimReduction r i) := by
  have hcomplete := K.isAdicComplete_homology_of_bounded_torsion h hij hc ht
  have hi := hcomplete.toIsPrecomplete
  have hHj := (K.sc j).isDerivedComplete_homology (hc _) (hc _) (hc _)
  have hj := (hHj.bijective (Ideal.mem_span_singleton_self r)).injective
  let e := K.adicCompletionHomologyEquiv h hij hi hj
  have he : K.homologyToLimReduction r i = e.toLinearMap ∘ₗ AdicCompletion.of _ _ :=
    LinearMap.ext fun x ↦ (K.adicCompletionHomologyEquiv_of h hij hi hj x).symm
  rw [he]
  exact e.bijective.comp (AdicCompletion.of_bijective _ _)

end HomologicalComplex
