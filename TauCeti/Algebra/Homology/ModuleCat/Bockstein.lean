/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.PowerKernel
public import TauCeti.Algebra.Category.ModuleCat.Tower.Reduction
public import TauCeti.Algebra.Category.ModuleCat.Tower.Subsequence
public import TauCeti.Algebra.Homology.ModuleCat.AdicCompletion
import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BoundedTorsion

/-!
# The Bockstein sequence of towers

Let `r` act injectively on each term of a complex `K`. For adjacent degrees `i, j`
in the direction of the differential, the short exact sequences

`0 → Hᵢ(K) / rⁿ → Hᵢ(K / rⁿ) → Hⱼ(K)[rⁿ] → 0`

form a short exact sequence of towers. The right transition is multiplication by `r`.
The quotient tower on the left has surjective transitions, so the sequence stays
short exact on passing to limits. Thus the obstruction to computing the middle limit
by adic completion of homology is exactly the adic Tate module in degree `j`.

For integral control, suppose in addition that the terms of `K` are derived
`(r)`-complete and that the inverse limit of `Hᵢ(K / rⁿ K)` has bounded `r`-power
torsion. Then `Hᵢ(K)` is `(r)`-adically complete. If `c.Rel i j`, reduction maps
`Hᵢ(K)` bijectively onto that limit.

We use the homology maps of `HomologicalComplex.homologyReductionTower` and the
power-kernel description of the Tate module. The tower `TauCeti.ModuleTower.reduction`
starts at exponent one, so we restrict the other two towers to positive exponents
when forming the short complex. The comparison maps from reduced and completed
homology are defined for every scalar. Regularity is used for injectivity and for
the Bockstein map.

## References

* Lue Pan, *On locally analytic vectors of the completed cohomology of modular curves*,
  Lemma 4.4.4.
* Frank Calegari and Matthew Emerton, *Completed cohomology — a survey*, equation (1.1).
-/

public noncomputable section

open CategoryTheory Opposite TauCeti ModuleTower
open CategoryTheory.Limits hiding limMap

universe v u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) {r : R}
  (h : ∀ a, IsSMulRegular (K.X a) r) {i j : ι} (hij : c.Rel i j)

local notation "σ" => (OrderHom.mk Nat.succ (@Nat.succ_le_succ))

private def reductionToHomologyReductionApp (r : R) (i : ι) (n : ℕ) :
    (reduction (Ideal.span {r}) (K.homology i)).obj (op n) →ₗ[R]
      (K.homologyReductionTower r i).obj (op (n + 1)) :=
  quotientsLift _ _ n (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom
    (by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      exact K.smul_top_le_ker_homologyMap_cokernel_π_smul_id (r ^ (n + 1)) i)

private theorem reductionToHomologyReductionApp_apply (r : R) (i : ι) (n : ℕ) (x : K.homology i) :
    K.reductionToHomologyReductionApp r i n (reductionπ (Ideal.span {r}) _ n x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom x :=
  quotientsLift_quotientsπ _ _ n _ _ x

-- Bundle the map with the module structures of the tower terms, as for reductionMap.
private def reductionToHomologyReductionHom (r : R) (i : ι) (n : ℕ) :
    (reduction (Ideal.span {r}) (K.homology i)).obj (op n) ⟶
      (K.homologyReductionTower r i).obj (op (n + 1)) :=
  @ModuleCat.ofHom R _ _ _ _ ((reduction (Ideal.span {r}) (K.homology i)).obj (op n)).isModule _
    ((K.homologyReductionTower r i).obj (op (n + 1))).isModule
      (K.reductionToHomologyReductionApp r i n)

private theorem hom_reductionToHomologyReductionHom (r : R) (i : ι) (n : ℕ) :
    (K.reductionToHomologyReductionHom r i n).hom = K.reductionToHomologyReductionApp r i n :=
  ModuleCat.hom_ofHom _

/-- Reduction of integral homology classes, factored through their quotients by
positive powers of `r`. -/
def reductionToHomologyReduction (r : R) (i : ι) :
    reduction (Ideal.span {r}) (K.homology i) ⟶ (K.homologyReductionTower r i).subsequence σ :=
  NatTrans.ofOpSequence (K.reductionToHomologyReductionHom r i) fun n ↦ by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ← transition_def, ← transition_def]
    apply quotients_hom_ext
    ext x
    simp only [LinearMap.comp_apply, transition_quotientsπ, subsequence_transition]
    rw [hom_reductionToHomologyReductionHom, hom_reductionToHomologyReductionHom,
      reductionToHomologyReductionApp_apply, reductionToHomologyReductionApp_apply]
    rw [transitionOfLE_succ, homologyReductionTower_transition]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((congrArg (fun f ↦ homologyMap f i) (K.π_reductionSucc r (n + 1))).symm.trans
        (homologyMap_comp _ _ i))) x

/-- At exponent `n + 1` the map on a representative is induced by the quotient of complexes. -/
@[simp]
theorem reductionToHomologyReduction_app_reductionπ (r : R) (i : ι) (n : ℕ) (x : K.homology i) :
    ModuleCat.Hom.hom (B := (K.homologyReductionTower r i).obj (op (σ n)))
      ((K.reductionToHomologyReduction r i).app (op n)) (reductionπ (Ideal.span {r}) _ n x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom x := by
  rw [reductionToHomologyReduction, NatTrans.ofOpSequence_app, hom_reductionToHomologyReductionHom,
    reductionToHomologyReductionApp_apply]

include h in
/-- Reduction embeds each quotient of integral homology into homology of the reduction. -/
theorem reductionToHomologyReduction_app_injective (i : ι) (n : ℕ) :
    Function.Injective ((K.reductionToHomologyReduction r i).app (op n)).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := quotientsπ_surjective _ _ n x
  rw [reductionToHomologyReduction_app_reductionπ] at hx
  rw [quotientsπ_eq_zero_iff, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    ← K.ker_homologyMap_cokernel_π_smul_id (fun a ↦ (h a).pow (n + 1)) i]
  exact hx

private def bocksteinApp (n : ℕ) :
    (K.homologyReductionTower r i).obj (op n) ⟶
      (Algebra.lsmul R R (K.homology j) r).powerKernelTower.obj (op n) :=
  ModuleCat.ofHom <|
    ((K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n).δ i j hij).hom.codRestrict
      (LinearMap.ker (Algebra.lsmul R R (K.homology j) r ^ n)) fun x ↦ by
        rw [LinearMap.mem_ker, ← map_pow, Algebra.lsmul_apply]
        apply (Submodule.mem_torsionBy_iff _ _).mp
        rw [← K.range_δ_smul_id_cokernel (fun a ↦ (h a).pow n) i j hij]
        exact LinearMap.mem_range_self _ x

/-- The Bockstein maps into the tower of kernels of powers of multiplication by `r`
on the next homology. -/
def homologyReductionBockstein :
    K.homologyReductionTower r i ⟶
      (Algebra.lsmul R R (K.homology j) r).powerKernelTower :=
  NatTrans.ofOpSequence (K.bocksteinApp h hij) fun n ↦ by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ← transition_def, ← transition_def]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.powerKernelTower_transition_apply,
      homologyReductionTower_transition]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (K.homologyMap_reductionSucc_δ h i j hij n)) x

/-- Forgetting the torsion condition recovers the homology connecting map. -/
@[simp]
theorem homologyReductionBockstein_app_apply (n : ℕ)
    (x : (K.homologyReductionTower r i).obj (op n)) :
    (((K.homologyReductionBockstein h hij).app (op n)).hom x : K.homology j) =
      ((K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n).δ i j hij).hom x :=
  (rfl)

/-- Every class killed by `rⁿ` occurs as a Bockstein. -/
theorem homologyReductionBockstein_app_surjective (n : ℕ) :
    Function.Surjective ((K.homologyReductionBockstein h hij).app (op n)).hom := by
  rintro ⟨y, hy⟩
  rw [LinearMap.mem_ker, ← map_pow, Algebra.lsmul_apply] at hy
  have hmem : y ∈ Submodule.torsionBy R (K.homology j) (r ^ n) :=
    (Submodule.mem_torsionBy_iff _ _).mpr hy
  rw [← K.range_δ_smul_id_cokernel (fun a ↦ (h a).pow n) i j hij] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, Subtype.ext ((K.homologyReductionBockstein_app_apply h hij n x).trans hx)⟩

/-- A class modulo a positive power of `r` lifts to integral homology exactly when its
Bockstein vanishes. -/
theorem exact_reductionToHomologyReduction_homologyReductionBockstein (n : ℕ) :
    Function.Exact ((K.reductionToHomologyReduction r i).app (op n)).hom
      ((Functor.whiskerLeft (σ).monotone.functor.op
        (K.homologyReductionBockstein h hij)).app (op n)).hom := by
  rw [Functor.whiskerLeft_app]
  have he := (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow (n + 1)).homology_exact₃ i j hij
  intro x
  -- Whiskering by successor evaluates the Bockstein in the kernel at exponent n + 1.
  change ((K.homologyReductionBockstein h hij).app (op (n + 1))).hom x = 0 ↔ _
  rw [← Subtype.coe_inj, homologyReductionBockstein_app_apply, Submodule.coe_zero]
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he x).trans ?_
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, K.reductionToHomologyReduction_app_reductionπ r i n y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := quotientsπ_surjective _ _ n y
    exact ⟨z, (K.reductionToHomologyReduction_app_reductionπ r i n z).symm⟩

/-- The short exact Bockstein sequence of towers, indexed by positive exponents. -/
theorem shortExact_reductionToHomologyReduction_homologyReductionBockstein :
    (ShortComplex.mk (K.reductionToHomologyReduction r i)
      (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij))
      (ModuleTower.comp_eq_zero_of_exact
        (K.exact_reductionToHomologyReduction_homologyReductionBockstein h hij))).ShortExact := by
  apply ShortComplex.shortExact_of_forall_evaluation
  intro n
  exact ModuleCat.shortComplex_shortExact _
    (K.exact_reductionToHomologyReduction_homologyReductionBockstein h hij n.unop)
    (K.reductionToHomologyReduction_app_injective h i n.unop)
    (K.homologyReductionBockstein_app_surjective h hij (n.unop + 1))

/-- The natural comparison from the completion of integral homology to the limit
of homology of reductions. It requires no completeness hypothesis on the complex. -/
def adicCompletionToLimReduction (r : R) (i : ι) :
    AdicCompletion (Ideal.span {r}) (K.homology i) →ₗ[R] (K.homologyReductionTower r i).lim :=
  ((K.homologyReductionTower r i).limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)).symm.toLinearMap ∘ₗ
      limMap (K.reductionToHomologyReduction r i) ∘ₗ (limReductionEquiv _ _).symm.toLinearMap

/-- Restricting the completion comparison to positive exponents gives the limit map
of the comparison between the two reduction towers. -/
theorem limSubsequenceEquiv_comp_adicCompletionToLimReduction (r : R) (i : ι) :
    ((K.homologyReductionTower r i).limSubsequenceEquiv σ
      (fun n ↦ ⟨n, n.le_succ⟩)).toLinearMap ∘ₗ K.adicCompletionToLimReduction r i =
      limMap (K.reductionToHomologyReduction r i) ∘ₗ (limReductionEquiv _ _).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  simp [adicCompletionToLimReduction]

/-- At each positive exponent the comparison reduces a representative of the
corresponding component of the completion. -/
theorem limπ_adicCompletionToLimReduction (i : ι) {n : ℕ}
    {x : AdicCompletion (Ideal.span {r}) (K.homology i)} {y : K.homology i}
    (hx : x.val (n + 1) = Submodule.Quotient.mk y) :
    (K.homologyReductionTower r i).limπ (n + 1) (K.adicCompletionToLimReduction r i x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom y := by
  have he := (K.homologyReductionTower r i).coe_limSubsequenceEquiv_apply σ
    (fun m ↦ ⟨m, m.le_succ⟩) (K.adicCompletionToLimReduction r i x) n
  rw [limπ_apply]
  refine he.symm.trans ?_
  rw [adicCompletionToLimReduction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_limMap_apply, productMap_apply]
  have hy := limπ_limReductionEquiv_symm_apply _ _ hx
  rw [limπ_apply] at hy
  rw [hy, reductionToHomologyReduction_app_reductionπ]

/-- The comparison extends the canonical map from homology. -/
@[simp]
theorem adicCompletionToLimReduction_of (r : R) (i : ι) (x : K.homology i) :
    K.adicCompletionToLimReduction r i (AdicCompletion.of _ _ x) =
      K.homologyToLimReduction r i x := by
  apply ((K.homologyReductionTower r i).limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)).injective
  apply Subtype.ext
  funext n
  rw [coe_limSubsequenceEquiv_apply, coe_limSubsequenceEquiv_apply]
  rw [← limπ_apply]
  exact (K.limπ_adicCompletionToLimReduction (r := r) i (n := n)
    (x := AdicCompletion.of _ _ x) (y := x) rfl).trans
    (K.coe_homologyToLimReduction_apply r i x (n + 1)).symm

include h in
/-- The completion of homology embeds in the limit of homology of reductions. -/
theorem adicCompletionToLimReduction_injective (i : ι) :
    Function.Injective (K.adicCompletionToLimReduction r i) := by
  simp only [adicCompletionToLimReduction, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp ((limMap_injective
    (K.reductionToHomologyReduction_app_injective h i)).comp (LinearEquiv.injective _))

/-- Exactness of the completion–Tate sequence at the limit of homology of reductions. -/
theorem exact_adicCompletionToLimReduction_limMap_homologyReductionBockstein :
    Function.Exact (K.adicCompletionToLimReduction r i)
      (limMap (K.homologyReductionBockstein h hij)) := by
  let e := (K.homologyReductionTower r i).limSubsequenceEquiv σ (fun n ↦ ⟨n, n.le_succ⟩)
  let d := (Algebra.lsmul R R (K.homology j) r).powerKernelTower.limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)
  exact (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _
    (limMap (K.reductionToHomologyReduction r i))
    (limMap (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij)))
    (limReductionEquiv _ _).symm.toLinearMap e.toLinearMap d.toLinearMap
    (K.limSubsequenceEquiv_comp_adicCompletionToLimReduction r i).symm
    (limSubsequenceEquiv_naturality σ _ _).symm (LinearEquiv.surjective _)
    e.bijective d.injective).mpr (exact_limMap (K.reductionToHomologyReduction_app_injective h i)
      (K.exact_reductionToHomologyReduction_homologyReductionBockstein h hij))

/-- The limit Bockstein maps onto the entire adic Tate module of the next homology. -/
theorem limMap_homologyReductionBockstein_surjective :
    Function.Surjective (limMap (K.homologyReductionBockstein h hij)) := by
  have := (reduction (Ideal.span {r}) (K.homology i)).subsingleton_limOne_of_surjective
    (transition_quotients_surjective _ _)
  have hs : Function.Surjective
      (limMap (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij))) :=
    limMap_surjective_of_subsingleton_limOne
      (K.exact_reductionToHomologyReduction_homologyReductionBockstein h hij)
      (fun n ↦ K.homologyReductionBockstein_app_surjective h hij (n + 1))
  let d := (Algebra.lsmul R R (K.homology j) r).powerKernelTower.limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)
  intro y
  obtain ⟨x, hx⟩ := hs (d y)
  let e := (K.homologyReductionTower r i).limSubsequenceEquiv σ (fun n ↦ ⟨n, n.le_succ⟩)
  refine ⟨e.symm x, d.injective ?_⟩
  exact (LinearMap.congr_fun (limSubsequenceEquiv_naturality σ _
    (K.homologyReductionBockstein h hij)) (e.symm x)).trans
      ((congrArg _ (e.apply_symm_apply x)).trans hx)

include h hij in
/-- The comparison is bijective exactly when the adic Tate module of the next
homology vanishes. -/
theorem adicCompletionToLimReduction_bijective_iff :
    Function.Bijective (K.adicCompletionToLimReduction r i) ↔
      Subsingleton (Algebra.lsmul R R (K.homology j) r).powerKernelTower.lim := by
  rw [Function.Bijective, and_iff_right (K.adicCompletionToLimReduction_injective h i),
    LinearMap.surjective_iff_eq_zero_of_exact
      (K.exact_adicCompletionToLimReduction_limMap_homologyReductionBockstein h hij)]
  constructor
  · intro hz
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨x, rfl⟩ := K.limMap_homologyReductionBockstein_surjective h hij y
    rw [hz, LinearMap.zero_apply]
  · intro ht
    exact Subsingleton.elim _ _

include h hij in
/-- A uniform bound on the power torsion in the next homology suffices for the
comparison to be an isomorphism, even for complexes with incomplete terms. -/
theorem adicCompletionToLimReduction_bijective_of_bounded_torsion {k : ℕ}
    (ht : ∀ (n : ℕ) (x : K.homology j), r ^ n • x = 0 → r ^ k • x = 0) :
    Function.Bijective (K.adicCompletionToLimReduction r i) := by
  let t := Algebra.lsmul R R (K.homology j) r
  have hz : t.powerKernelTower.IsProZero := by
    refine t.isProZero_powerKernelTower_iff.mpr ⟨k, fun n x hx ↦ ?_⟩
    simp only [t, LinearMap.mem_ker, ← map_pow, Algebra.lsmul_apply] at hx ⊢
    exact ht n x hx
  exact (K.adicCompletionToLimReduction_bijective_iff h hij).mpr
    (Submodule.subsingleton_iff_eq_bot.mpr (lim_eq_bot_of_isProZero hz))

/-! ### Integral control -/

/-- If `r` acts injectively on each term of `K` and the `r`-adic Tate module of the next
homology vanishes, the completion of homology identifies with the limit of the homology
of the reductions. -/
def adicCompletionHomologyEquiv
    (hj : Subsingleton (Algebra.lsmul R R (K.homology j) r).powerKernelTower.lim) :
    AdicCompletion (Ideal.span {r}) (K.homology i) ≃ₗ[R] (K.homologyReductionTower r i).lim :=
  LinearEquiv.ofBijective (K.adicCompletionToLimReduction r i)
    ((K.adicCompletionToLimReduction_bijective_iff h hij).mpr hj)

/-- The linear map underlying the equivalence is the completion comparison. -/
@[simp]
theorem adicCompletionHomologyEquiv_toLinearMap
    (hj : Subsingleton (Algebra.lsmul R R (K.homology j) r).powerKernelTower.lim) :
    (K.adicCompletionHomologyEquiv h hij hj).toLinearMap = K.adicCompletionToLimReduction r i :=
  (rfl)

/-- The comparison sends an integral class to its family of reductions. -/
@[simp]
theorem adicCompletionHomologyEquiv_of
    (hj : Subsingleton (Algebra.lsmul R R (K.homology j) r).powerKernelTower.lim)
    (x : K.homology i) :
    K.adicCompletionHomologyEquiv h hij hj (AdicCompletion.of _ _ x) =
      K.homologyToLimReduction r i x := by
  rw [← LinearEquiv.coe_toLinearMap, adicCompletionHomologyEquiv_toLinearMap,
    adicCompletionToLimReduction_of]

include h hij in
/-- Precompleteness in the current degree and vanishing of the `r`-adic Tate module in
the next suffice to lift any compatible family of homology classes. -/
theorem homologyToLimReduction_surjective
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hj : Subsingleton (Algebra.lsmul R R (K.homology j) r).powerKernelTower.lim) :
    Function.Surjective (K.homologyToLimReduction r i) := by
  simpa only [Function.comp_def, adicCompletionHomologyEquiv_of] using
    (K.adicCompletionHomologyEquiv h hij hj).surjective.comp
      (AdicCompletion.of_surjective (Ideal.span {r}) (K.homology i))

include h in
/-- **Integral control** (Pan, Lemma 4.4.4). Suppose each term of `K` is
derived `(r)`-complete with `r` acting injectively. If the inverse limit of `H_i(K / rⁿ K)`
has bounded `r`-power torsion, then `H_i(K)` is classically `(r)`-adically complete.
The torsion bound is only needed in degree `i`. -/
theorem isAdicComplete_homology_of_bounded_torsion (i : ι)
    (hc : ∀ a, IsDerivedComplete (Ideal.span {r}) (K.X a)) {k : ℕ}
    (ht : ∀ x : (K.homologyReductionTower r i).lim, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    IsAdicComplete (Ideal.span {r}) (K.homology i) := by
  have hH := (K.sc i).isDerivedComplete_homology (hc _) (hc _) (hc _)
  refine hH.isAdicComplete_span_singleton_of_bounded_torsion_adicCompletion (k := k)
    fun x hx ↦ ?_
  apply K.adicCompletionToLimReduction_injective h i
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
  have hcomplete := K.isAdicComplete_homology_of_bounded_torsion h i hc ht
  have hHj := (K.sc j).isDerivedComplete_homology (hc _) (hc _) (hc _)
  have hj := (hHj.bijective (Ideal.mem_span_singleton_self r)).injective
    |>.subsingleton_lim_powerKernelTower
  simpa only [Function.comp_def, adicCompletionHomologyEquiv_of] using
    (K.adicCompletionHomologyEquiv h hij hj).bijective.comp
      (AdicCompletion.of_bijective_iff.mpr hcomplete)

/-! ### Naturality in the complex -/

namespace Hom

variable {K} {L : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L)

/-- The map on reduced homology classes is natural in the complex. -/
theorem reductionToHomologyReduction_naturality (r : R) (i : ι) :
    reductionMap (Ideal.span {r}) (homologyMap f i).hom ≫ L.reductionToHomologyReduction r i =
      K.reductionToHomologyReduction r i ≫
        Functor.whiskerLeft (σ).monotone.functor.op (f.homologyReductionTowerMap r i) := by
  ext ⟨n⟩ : 2
  apply ModuleCat.hom_ext
  apply quotients_hom_ext
  ext x
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.whiskerLeft_app]
  rw [reductionMap_app_reductionπ, reductionToHomologyReduction_app_reductionπ,
    reductionToHomologyReduction_app_reductionπ, homologyReductionTowerMap_app]
  have hc : homologyMap f i ≫ homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 L)) i =
      homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i ≫
        homologyMap (cokernel.map _ _ f f (by simp)) i := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    simp
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x

/-- Naturality of the comparison for arbitrary completed classes. -/
theorem adicCompletionToLimReduction_naturality (r : R) (i : ι)
    (x : AdicCompletion (Ideal.span {r}) (K.homology i)) :
    L.adicCompletionToLimReduction r i (AdicCompletion.map _ (homologyMap f i).hom x) =
      limMap (f.homologyReductionTowerMap r i) (K.adicCompletionToLimReduction r i x) := by
  obtain ⟨y, rfl⟩ := (limReductionEquiv (Ideal.span {r}) (K.homology i)).surjective x
  have hc := LinearMap.congr_fun (limSubsequenceEquiv_naturality σ
    (fun n ↦ ⟨n, n.le_succ⟩) (f.homologyReductionTowerMap r i))
    (K.adicCompletionToLimReduction r i (limReductionEquiv _ _ y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  rw [← limReductionEquiv_limMap_reductionMap, adicCompletionToLimReduction,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hc]
  simp only [adicCompletionToLimReduction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  simpa only [limMap_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg limMap (f.reductionToHomologyReduction_naturality r i)) y

variable (h' : ∀ a, IsSMulRegular (L.X a) r)

/-- The Bockstein square commutes as a diagram of towers. -/
theorem homologyReductionBockstein_naturality :
    f.homologyReductionTowerMap r i ≫ L.homologyReductionBockstein h' hij =
      K.homologyReductionBockstein h hij ≫
        (Algebra.lsmul R R (K.homology j) r).powerKernelTowerMap
          (Algebra.lsmul R R (L.homology j) r) (homologyMap f j).hom (by ext; simp) := by
  ext ⟨n⟩ x
  let φ : ShortComplex.mk _ _ (cokernel.condition (r ^ n • 𝟙 K)) ⟶
      ShortComplex.mk _ _ (cokernel.condition (r ^ n • 𝟙 L)) :=
    { τ₁ := f
      τ₂ := f
      τ₃ := cokernel.map _ _ f f (by simp)
      comm₁₂ := by simp
      comm₂₃ := by simp }
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Module.End.powerKernelTowerMap_app_apply, homologyReductionTowerMap_app,
    homologyReductionBockstein_app_apply, homologyReductionBockstein_app_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologySequence.δ_naturality φ (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n)
      (L.shortExact_smul_id_cokernel fun a ↦ (h' a).pow n) i j hij).symm) x

/-- The limit Bockstein is natural for the induced map of adic Tate modules. -/
theorem limMap_homologyReductionBockstein_naturality :
    limMap (L.homologyReductionBockstein h' hij) ∘ₗ limMap (f.homologyReductionTowerMap r i) =
      limMap ((Algebra.lsmul R R (K.homology j) r).powerKernelTowerMap
        (Algebra.lsmul R R (L.homology j) r) (homologyMap f j).hom (by ext; simp)) ∘ₗ
          limMap (K.homologyReductionBockstein h hij) := by
  rw [← limMap_comp, ← limMap_comp, f.homologyReductionBockstein_naturality h hij h']

end Hom

end HomologicalComplex
