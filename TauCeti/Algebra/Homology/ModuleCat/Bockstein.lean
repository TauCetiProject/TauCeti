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

/-!
# The Bockstein sequence of towers

Let `r` act injectively on each term of a complex `K`. For adjacent degrees `i, j`
in the direction of the differential, the short exact sequences

`0 → Hᵢ(K) / rⁿ → Hᵢ(K / rⁿ) → Hⱼ(K)[rⁿ] → 0`

form a short exact sequence of towers. The right transition is multiplication by `r`.
The quotient tower on the left has surjective transitions, so the sequence stays
short exact on passing to limits. Thus the obstruction to computing the middle limit
by adic completion of homology is exactly the adic Tate module in degree `j`.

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

private def reductionToHomologyApp (r : R) (i : ι) (n : ℕ) :
    (reduction (Ideal.span {r}) (K.homology i)).obj (op n) ⟶
      (K.homologyReductionTower r i).obj (op (n + 1)) :=
  ModuleCat.ofHom (quotientsLift _ ((Ideal.span {r}).pow_succ_smul_top_antitone (K.homology i)) n
    (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom
    (by
      erw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.pointwise_smul_def, Submodule.map_top, LinearMap.range_le_ker_iff]
      have hz := congrArg (fun f ↦ homologyMap f i) (cokernel.condition (r ^ (n + 1) • 𝟙 K))
      simp only [homologyMap_comp, homologyMap_smul, homologyMap_id, homologyMap_zero] at hz
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero]
        using! congrArg ModuleCat.Hom.hom hz))

private theorem reductionToHomologyApp_apply (r : R) (i : ι) (n : ℕ) (x : K.homology i) :
    (K.reductionToHomologyApp r i n).hom (reductionπ (Ideal.span {r}) _ n x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom x := by
  unfold reductionToHomologyApp reductionπ
  erw [ModuleCat.hom_ofHom, quotientsLift_quotientsπ]
  rfl

/-- Reduction of integral homology classes, factored through their quotients by
positive powers of `r`. -/
def reductionToHomology (r : R) (i : ι) :
    reduction (Ideal.span {r}) (K.homology i) ⟶ (K.homologyReductionTower r i).subsequence σ :=
  NatTrans.ofOpSequence (K.reductionToHomologyApp r i) fun n ↦ by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ← transition_def, ← transition_def]
    apply quotients_hom_ext
    ext x
    simp only [LinearMap.comp_apply, transition_quotientsπ, subsequence_transition]
    erw [reductionToHomologyApp_apply, reductionToHomologyApp_apply,
      transitionOfLE_succ, homologyReductionTower_transition]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((congrArg (fun f ↦ homologyMap f i) (K.π_reductionSucc r (n + 1))).symm.trans
        (homologyMap_comp _ _ i))) x

/-- At exponent `n + 1` the map on a representative is induced by the quotient of complexes. -/
@[simp]
theorem reductionToHomology_app_reductionπ (r : R) (i : ι) (n : ℕ) (x : K.homology i) :
    ModuleCat.Hom.hom (B := (K.homologyReductionTower r i).obj (op (σ n)))
      ((K.reductionToHomology r i).app (op n)) (reductionπ (Ideal.span {r}) _ n x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom x :=
  K.reductionToHomologyApp_apply r i n x

include h in
/-- Reduction embeds each quotient of integral homology into homology of the reduction. -/
theorem reductionToHomology_app_injective (i : ι) (n : ℕ) :
    Function.Injective ((K.reductionToHomology r i).app (op n)).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := quotientsπ_surjective _ _ n x
  rw [reductionToHomology_app_reductionπ] at hx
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
  have hmem : y ∈ Submodule.torsionBy R (K.homology j) (r ^ n) := hy
  rw [← K.range_δ_smul_id_cokernel (fun a ↦ (h a).pow n) i j hij] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, Subtype.ext ((K.homologyReductionBockstein_app_apply h hij n x).trans hx)⟩

/-- A class modulo a positive power of `r` lifts to integral homology exactly when its
Bockstein vanishes. -/
theorem exact_reductionToHomology_bockstein (n : ℕ) :
    Function.Exact ((K.reductionToHomology r i).app (op n)).hom
      ((Functor.whiskerLeft (σ).monotone.functor.op
        (K.homologyReductionBockstein h hij)).app (op n)).hom := by
  rw [Functor.whiskerLeft_app]
  have he := (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow (n + 1)).homology_exact₃ i j hij
  intro x
  erw [← Subtype.coe_inj, homologyReductionBockstein_app_apply, Submodule.coe_zero]
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he x).trans ?_
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, K.reductionToHomology_app_reductionπ r i n y⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := quotientsπ_surjective _ _ n y
    exact ⟨z, (K.reductionToHomology_app_reductionπ r i n z).symm⟩

/-- The short exact Bockstein sequence of towers, indexed by positive exponents. -/
theorem bocksteinTower_shortExact :
    (ShortComplex.mk (K.reductionToHomology r i)
      (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij))
      (ModuleTower.comp_eq_zero_of_exact
        (K.exact_reductionToHomology_bockstein h hij))).ShortExact := by
  apply ShortComplex.shortExact_of_forall_evaluation
  intro n
  exact ModuleCat.shortComplex_shortExact _ (K.exact_reductionToHomology_bockstein h hij n.unop)
    (K.reductionToHomology_app_injective h i n.unop)
    (K.homologyReductionBockstein_app_surjective h hij (n.unop + 1))

/-- The natural comparison from the completion of integral homology to the limit
of homology of reductions. It requires no completeness hypothesis on the complex. -/
def adicCompletionToLimHomology (r : R) (i : ι) :
    AdicCompletion (Ideal.span {r}) (K.homology i) →ₗ[R] (K.homologyReductionTower r i).lim :=
  ((K.homologyReductionTower r i).limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)).symm.toLinearMap ∘ₗ
      limMap (K.reductionToHomology r i) ∘ₗ (limReductionEquiv _ _).symm.toLinearMap

/-- At each positive exponent the comparison reduces a representative of the
corresponding component of the completion. -/
theorem limπ_adicCompletionToLimHomology (i : ι) {n : ℕ}
    {x : AdicCompletion (Ideal.span {r}) (K.homology i)} {y : K.homology i}
    (hx : x.val (n + 1) = Submodule.Quotient.mk y) :
    (K.homologyReductionTower r i).limπ (n + 1) (K.adicCompletionToLimHomology r i x) =
      (homologyMap (cokernel.π (r ^ (n + 1) • 𝟙 K)) i).hom y := by
  have he := (K.homologyReductionTower r i).coe_limSubsequenceEquiv_apply σ
    (fun m ↦ ⟨m, m.le_succ⟩) (K.adicCompletionToLimHomology r i x) n
  rw [limπ_apply]
  refine he.symm.trans ?_
  rw [adicCompletionToLimHomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_limMap_apply, productMap_apply]
  have hy := limπ_limReductionEquiv_symm_apply _ _ hx
  rw [limπ_apply] at hy
  rw [hy, reductionToHomology_app_reductionπ]

/-- The comparison extends the canonical map from homology. -/
@[simp]
theorem adicCompletionToLimHomology_of (r : R) (i : ι) (x : K.homology i) :
    K.adicCompletionToLimHomology r i (AdicCompletion.of _ _ x) =
      K.homologyToLimReduction r i x := by
  apply ((K.homologyReductionTower r i).limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)).injective
  apply Subtype.ext
  funext n
  rw [coe_limSubsequenceEquiv_apply, coe_limSubsequenceEquiv_apply]
  rw [← limπ_apply]
  exact (K.limπ_adicCompletionToLimHomology (r := r) i (n := n)
    (x := AdicCompletion.of _ _ x) (y := x) rfl).trans
    (K.coe_homologyToLimReduction_apply r i x (n + 1)).symm

/-- When integral classes already cover the completion and compatible roots vanish
in the next homology, the comparison agrees with the integral control equivalence. -/
theorem adicCompletionHomologyEquiv_toLinearMap
    (hi : IsPrecomplete (Ideal.span {r}) (K.homology i))
    (hj : Function.Injective (telescope (K.homology j) r)) :
    (K.adicCompletionHomologyEquiv h hij hi hj).toLinearMap =
      K.adicCompletionToLimHomology r i := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.of_surjective _ _ x
  rw [LinearEquiv.coe_toLinearMap, adicCompletionHomologyEquiv_of, adicCompletionToLimHomology_of]

include h in
/-- The completion of homology embeds in the limit of homology of reductions. -/
theorem adicCompletionToLimHomology_injective (i : ι) :
    Function.Injective (K.adicCompletionToLimHomology r i) := by
  simp only [adicCompletionToLimHomology, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp ((limMap_injective
    (K.reductionToHomology_app_injective h i)).comp (LinearEquiv.injective _))

/-- Exactness of the completion–Tate sequence at the limit of homology of reductions. -/
theorem exact_adicCompletionToLimHomology_limMap_bockstein :
    Function.Exact (K.adicCompletionToLimHomology r i)
      (limMap (K.homologyReductionBockstein h hij)) := by
  let e := (K.homologyReductionTower r i).limSubsequenceEquiv σ (fun n ↦ ⟨n, n.le_succ⟩)
  let d := (Algebra.lsmul R R (K.homology j) r).powerKernelTower.limSubsequenceEquiv σ
    (fun n ↦ ⟨n, n.le_succ⟩)
  refine (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _
    (limMap (K.reductionToHomology r i))
    (limMap (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij)))
    (limReductionEquiv _ _).symm.toLinearMap e.toLinearMap d.toLinearMap ?_
    (limSubsequenceEquiv_naturality σ _ _).symm (LinearEquiv.surjective _)
    e.bijective d.injective).mpr (exact_limMap (K.reductionToHomology_app_injective h i)
      (K.exact_reductionToHomology_bockstein h hij))
  apply LinearMap.ext
  intro x
  simp [adicCompletionToLimHomology, e]

/-- The limit Bockstein maps onto the entire adic Tate module of the next homology. -/
theorem limMap_homologyReductionBockstein_surjective :
    Function.Surjective (limMap (K.homologyReductionBockstein h hij)) := by
  have := (reduction (Ideal.span {r}) (K.homology i)).subsingleton_limOne_of_surjective
    (transition_quotients_surjective _ _)
  have hs : Function.Surjective
      (limMap (Functor.whiskerLeft (σ).monotone.functor.op (K.homologyReductionBockstein h hij))) :=
    limMap_surjective_of_subsingleton_limOne (K.exact_reductionToHomology_bockstein h hij)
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
/-- A uniform bound on the power torsion in the next homology suffices for the
comparison to be an isomorphism, even for complexes with incomplete terms. -/
theorem adicCompletionToLimHomology_bijective_of_bounded_torsion {k : ℕ}
    (ht : ∀ (n : ℕ) (x : K.homology j), r ^ n • x = 0 → r ^ k • x = 0) :
    Function.Bijective (K.adicCompletionToLimHomology r i) := by
  let t := Algebra.lsmul R R (K.homology j) r
  have hz : t.powerKernelTower.IsProZero := by
    refine t.isProZero_powerKernelTower_iff.mpr ⟨k, fun n x hx ↦ ?_⟩
    simp only [t, LinearMap.mem_ker, ← map_pow, Algebra.lsmul_apply] at hx ⊢
    exact ht n x hx
  have : Subsingleton t.powerKernelTower.lim :=
    Submodule.subsingleton_iff_eq_bot.mpr (lim_eq_bot_of_isProZero hz)
  exact ⟨K.adicCompletionToLimHomology_injective h i,
    (LinearMap.surjective_iff_eq_zero_of_exact
      (K.exact_adicCompletionToLimHomology_limMap_bockstein h hij)).mpr (Subsingleton.elim _ _)⟩

/-! ### Naturality in the complex -/

namespace Hom

variable {K} {L P : HomologicalComplex (ModuleCat.{v} R) c} (f : K ⟶ L)

/-- A chain map acts on the tower of homology groups of the reductions. -/
def homologyReductionTowerMap (r : R) (i : ι) :
    K.homologyReductionTower r i ⟶ L.homologyReductionTower r i :=
  NatTrans.ofOpSequence
    (fun n ↦ homologyMap (cokernel.map (r ^ n • 𝟙 K) (r ^ n • 𝟙 L) f f (by simp)) i)
    fun n ↦ by
      simp only [homologyReductionTower, Functor.ofOpSequence_map_homOfLE_succ]
      erw [← homologyMap_comp, ← homologyMap_comp]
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
  apply NatTrans.ext
  funext n
  erw [← op_unop n, homologyReductionTowerMap_app, NatTrans.id_app,
    ← homologyMap_id (cokernel (r ^ n.unop • 𝟙 K)) i]
  congr 1
  apply (cancel_epi (cokernel.π (r ^ n.unop • 𝟙 K))).mp
  simp

@[simp]
theorem homologyReductionTowerMap_comp (g : L ⟶ P) (r : R) (i : ι) :
    (f ≫ g).homologyReductionTowerMap r i =
      f.homologyReductionTowerMap r i ≫ g.homologyReductionTowerMap r i := by
  apply NatTrans.ext
  funext n
  erw [← op_unop n, NatTrans.comp_app, homologyReductionTowerMap_app,
    homologyReductionTowerMap_app, homologyReductionTowerMap_app, ← homologyMap_comp]
  congr 1
  apply (cancel_epi (cokernel.π (r ^ n.unop • 𝟙 K))).mp
  simp

/-- The map on reduced homology classes is natural in the complex. -/
theorem reductionToHomology_naturality (r : R) (i : ι) :
    reductionMap (Ideal.span {r}) (homologyMap f i).hom ≫ L.reductionToHomology r i =
      K.reductionToHomology r i ≫
        Functor.whiskerLeft (σ).monotone.functor.op (f.homologyReductionTowerMap r i) := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  apply quotients_hom_ext
  ext x
  simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, Functor.whiskerLeft_app]
  erw [reductionMap_app_reductionπ, reductionToHomology_app_reductionπ,
    reductionToHomology_app_reductionπ, homologyReductionTowerMap_app]
  have hc : homologyMap f i ≫ homologyMap (cokernel.π (r ^ (n.unop + 1) • 𝟙 L)) i =
      homologyMap (cokernel.π (r ^ (n.unop + 1) • 𝟙 K)) i ≫
        homologyMap (cokernel.map _ _ f f (by simp)) i := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    simp
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x

/-- Naturality of the comparison for arbitrary completed classes. -/
theorem adicCompletionToLimHomology_naturality (r : R) (i : ι)
    (x : AdicCompletion (Ideal.span {r}) (K.homology i)) :
    L.adicCompletionToLimHomology r i (AdicCompletion.map _ (homologyMap f i).hom x) =
      limMap (f.homologyReductionTowerMap r i) (K.adicCompletionToLimHomology r i x) := by
  obtain ⟨y, rfl⟩ := (limReductionEquiv (Ideal.span {r}) (K.homology i)).surjective x
  have hc := LinearMap.congr_fun (limSubsequenceEquiv_naturality σ
    (fun n ↦ ⟨n, n.le_succ⟩) (f.homologyReductionTowerMap r i))
    (K.adicCompletionToLimHomology r i (limReductionEquiv _ _ y))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  rw [← limReductionEquiv_limMap_reductionMap, adicCompletionToLimHomology,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq, hc]
  simp only [adicCompletionToLimHomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  simpa only [limMap_comp, LinearMap.comp_apply] using
    LinearMap.congr_fun (congrArg limMap (f.reductionToHomology_naturality r i)) y

variable (h' : ∀ a, IsSMulRegular (L.X a) r)

/-- Bockstein commutes with the map on the next homology induced by a chain map. -/
theorem homologyReductionBockstein_naturality (n : ℕ)
    (x : (K.homologyReductionTower r i).obj (op n)) :
    (((L.homologyReductionBockstein h' hij).app (op n)).hom
      (((f.homologyReductionTowerMap r i).app (op n)).hom x) : L.homology j) =
      (homologyMap f j).hom (((K.homologyReductionBockstein h hij).app (op n)).hom x) := by
  let φ : ShortComplex.mk _ _ (cokernel.condition (r ^ n • 𝟙 K)) ⟶
      ShortComplex.mk _ _ (cokernel.condition (r ^ n • 𝟙 L)) :=
    { τ₁ := f
      τ₂ := f
      τ₃ := cokernel.map _ _ f f (by simp)
      comm₁₂ := by simp
      comm₂₃ := by simp }
  rw [homologyReductionTowerMap_app, homologyReductionBockstein_app_apply,
    homologyReductionBockstein_app_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologySequence.δ_naturality φ (K.shortExact_smul_id_cokernel fun a ↦ (h a).pow n)
      (L.shortExact_smul_id_cokernel fun a ↦ (h' a).pow n) i j hij).symm) x

end Hom

end HomologicalComplex
