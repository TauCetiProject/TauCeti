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
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import TauCeti.Algebra.Homology.ModuleCat.Cokernel
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Homology and reduction by powers of a regular scalar

Derived complete modules are closed under homology. For a complex `K` of modules, the
groups `Hᵢ(K / rⁿ K)` form a tower functorial in `K`, starting at the zero quotient
for `n = 0`. The map `HomologicalComplex.homologyToLimReduction` sends a homology class
to its family of reductions.

If `r` acts injectively on each term, the kernel of reduction at level `n` is
`rⁿ Hᵢ(K)`, so the comparison with the inverse limit has the same kernel as the map
to `(r)`-adic completion. The Bockstein map has image `Hⱼ(K)[rⁿ]` in the next degree,
and the transition from level `n + 1` to `n` on these images is multiplication by `r`.

See `TauCeti.Algebra.Homology.ModuleCat.Bockstein` for the integral control theorem
of Lue Pan, *On locally analytic vectors of the completed cohomology of modular curves*,
Lemma 4.4.4.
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

/-- The composite transition between any two exponents is induced by the quotient map
between the two complexes. -/
theorem homologyReductionTower_transitionOfLE (i : ι) {n m : ℕ} (h : n ≤ m)
    (f : cokernel (r ^ m • 𝟙 K) ⟶ cokernel (r ^ n • 𝟙 K))
    (hf : cokernel.π (r ^ m • 𝟙 K) ≫ f = cokernel.π (r ^ n • 𝟙 K)) :
    (K.homologyReductionTower r i).transitionOfLE h = (homologyMap f i).hom := by
  induction h with
  | refl =>
    have : f = 𝟙 _ := (cancel_epi (cokernel.π _)).mp (by rw [hf, Category.comp_id])
    rw [this, homologyMap_id, ModuleCat.hom_id, ModuleTower.transitionOfLE_refl]
    rfl
  | @step m h ih =>
    let g := cokernel.map (r ^ m • 𝟙 K) (r ^ n • 𝟙 K) (r ^ (m - n) • 𝟙 K) (𝟙 K)
      (by simp [← mul_smul, ← pow_add, Nat.add_sub_of_le h])
    have hg : cokernel.π _ ≫ g = cokernel.π (r ^ n • 𝟙 K) := by simp [g]
    have : f = K.reductionSucc r m ≫ g := (cancel_epi (cokernel.π _)).mp
      (by rw [hf, ← Category.assoc, π_reductionSucc, hg])
    rw [this, homologyMap_comp, ModuleCat.hom_comp, ← ih g hg,
      ← homologyReductionTower_transition, ← ModuleTower.transitionOfLE_succ]
    exact ((K.homologyReductionTower r i).transitionOfLE_comp_transitionOfLE h
      (Nat.le_succ m)).symm

/-- The entire homology of a reduction is killed by the defining ideal, including
classes that do not lift to integral homology. -/
theorem pow_smul_top_homologyReductionTower_eq_bot (i : ι) (n : ℕ) :
    Ideal.span {r} ^ n •
      (⊤ : Submodule R ((K.homologyReductionTower r i).obj (Opposite.op n))) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
  refine ((cokernel (r ^ n • 𝟙 K)).forall_smul_homology_eq_zero_iff
    (n := i) rfl rfl (r ^ n)).mpr ?_
  intro z _
  obtain ⟨x, rfl⟩ := cokernel_π_f_surjective _ i z
  refine ⟨0, ?_⟩
  rw [map_zero, eq_comm, ← map_smul, cokernel_π_f_apply_eq_zero_iff]
  exact ⟨x, by simp⟩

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

/-- If every coordinate of a compatible family lifts to integral homology and the
reduction kernels at level `n + a` lie in `r^n Hᵢ`, adic precompleteness gives a single
lift of the family. This adapts the original Cauchy lifting proof of
`HomologicalComplex.homologyToLimReduction_surjective` to a fixed shift `a`. -/
theorem homologyToLimReduction_surjective_of_ker_le {r : R} {i : ι} {a : ℕ}
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hker : ∀ n : ℕ, (homologyMap (cokernel.π (r ^ (n + a) • 𝟙 K)) i).hom.ker ≤
      Ideal.span {r} ^ n • (⊤ : Submodule R (K.homology i)))
    (hlift : ∀ (x : (K.homologyReductionTower r i).lim) (n : ℕ), ∃ z,
      (K.homologyReductionTower r i).limπ n (K.homologyToLimReduction r i z) =
        (K.homologyReductionTower r i).limπ n x) :
    Function.Surjective (K.homologyToLimReduction r i) := by
  intro x
  let F := K.homologyReductionTower r i
  let f := K.homologyToLimReduction r i
  choose z hz using hlift x
  have hle (m n : ℕ) (h : m ≤ n) : F.limπ m (f (z n)) = F.limπ m x := by
    rw [← F.transitionOfLE_comp_limπ h, LinearMap.comp_apply, LinearMap.comp_apply, hz]
  -- The shifted sequence of lifts is Cauchy in the intrinsic filtration.
  have hc : AdicCompletion.IsAdicCauchy (Ideal.span {r}) (K.homology i) (fun n ↦ z (n + a)) := by
    intro m n h
    rw [SModEq.sub_mem]
    apply hker m
    rw [LinearMap.sub_mem_ker_iff]
    have he := (hz (m + a)).trans (hle _ _ (Nat.add_le_add_right h a)).symm
    simp only [ModuleTower.limπ_apply, f, coe_homologyToLimReduction_apply] at he
    exact he
  obtain ⟨y, hy⟩ := hi.prec' _ hc
  refine ⟨y, F.lim_ext fun n ↦ Eq.trans ?_ (hle n _ (Nat.le_add_right n a))⟩
  have h := Submodule.smul_top_le_comap_smul_top _ (F.limπ n ∘ₗ f) (SModEq.sub_mem.mp (hy n))
  rw [Submodule.mem_comap, K.pow_smul_top_homologyReductionTower_eq_bot r i n,
    Submodule.mem_bot, map_sub, sub_eq_zero] at h
  exact h.symm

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

end HomologicalComplex
