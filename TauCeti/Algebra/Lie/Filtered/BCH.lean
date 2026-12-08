/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Action
public import TauCeti.Algebra.Lie.Filtered.Exponential
public import TauCeti.Algebra.Lie.Filtered.Module
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.Graded.RestrictScalars
public import TauCeti.Algebra.Lie.UniversalEnveloping.BCH.Representation
public import TauCeti.RingTheory.FilteredAlgebra.Action.Algebra

/-!
# BCH actions on filtered coefficients

A filtration-raising action of a positively graded Lie algebra integrates to the
completed BCH group. At order `k` a product of `k + 1` Lie operators vanishes,
so the associative exponential respects multiplication in the truncated BCH group.
The finite actions commute with truncation and therefore act on the completion.
For an action by derivations, this gives algebra automorphisms, including for
noncommutative coefficient algebras. Use `PositiveDegrees.completedBCHAction` for
modules and `AlgFiltration.completedBCHAction` for algebras. Each is faithful if
the coefficient filtration detects the Lie action, possibly at an order above the one
at which a Lie element first survives.

Adapted from `Mei/Algebra/Lie/Filtered/BCH.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The filtration detection criterion and the scalar comparison follow
`Mei/Algebra/Lie/Filtered/Faithful.lean` and `Mei/Algebra/Lie/Filtered/RestrictScalars.lean`
at the same revision.
See also T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
§2.1, for the action of the completed group on coefficients.
-/

public noncomputable section

open CategoryTheory Opposite
open scoped Pointwise

attribute [local instance] LieRing.ofAssociativeRing

namespace TauCeti

/-- The filtration detects the Lie action when each element surviving order `k` acts
nontrivially on some term of order `b` modulo order `b + k + 2`. -/
class IsFiltrationDetected {N R L M : Type*} [AddCommMonoid N] [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    (d : PositiveDegrees N) (ℒ : N → Submodule R L) (F : ℕ → Submodule R M) : Prop where
  /-- A coefficient at some order detects a Lie element outside the specified degree ideal. -/
  exists_lie_not_mem {k : ℕ} {x : L} (hx : x ∉ d.degreeSubmodule ℒ k) :
    ∃ (b : ℕ) (m : M), m ∈ F b ∧ ⁅x, m⁆ ∉ F (b + k + 2)

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "Gₜ" => d.bchTower ℒℚ
local notation "logₖ" => fun k g =>
  d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k (BCHGroup.log g)

private theorem truncationMap_bchLog {k l : ℕ} (h : k ≤ l) (g : BCHGroup (d.truncatedLie ℒℚ l)) :
    d.truncationMap ℒ h (logₖ l g) =
      logₖ k (BCHGroup.truncationMap d ℒℚ h g) := by
  simpa only [BCHGroup.log_truncationMap, LieHom.comp_apply, LieHom.restrictScalars_apply,
    LieEquiv.coe_toLieHom] using
    (LieHom.congr_fun (d.truncatedRestrictScalarsEquiv_comp_truncationMap ℒ h)
      (BCHGroup.log g)).symm

namespace PositiveDegrees

variable {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (F : ℕ → Submodule R M) (hF : Antitone F) (hF0 : F 0 = ⊤)
  [IsFiltrationRaising d ℒ F]

omit [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
include hF0 in
private theorem pow_range_quotientLieAction_subset_zero (k : ℕ) :
    Set.range (d.quotientLieAction ℒ F hF k) ^ (k + 1) ⊆ {0} := by
  have step (n b : ℕ) (u : Module.End R (M ⧸ F (k + 1)))
      (hu : u ∈ Set.range (d.quotientLieAction ℒ F hF k) ^ n) {m : M} (hm : m ∈ F b) :
      ∃ m' ∈ F (b + n), u (Submodule.Quotient.mk m) = Submodule.Quotient.mk m' := by
    induction n generalizing b u m with
    | zero =>
      rw [pow_zero, Set.mem_one] at hu
      exact ⟨m, by simpa using hm, by simp [hu]⟩
    | succ n ih =>
      rw [pow_succ', Set.mem_mul] at hu
      obtain ⟨_, ⟨x, rfl⟩, v, hv, rfl⟩ := hu
      obtain ⟨m', hm', he⟩ := ih b v hv hm
      refine ⟨⁅x, m'⁆, ?_, ?_⟩
      · simpa only [Nat.add_succ] using d.lie_mem_succ ℒ F x hm'
      · rw [mul_apply_eq_comp, he, quotientLieAction_mk]
  intro u hu
  rw [Set.mem_singleton_iff]
  apply LinearMap.ext
  intro q
  obtain ⟨m, rfl⟩ := (F (k + 1)).mkQ_surjective q
  obtain ⟨m', hm', he⟩ := step (k + 1) 0 u hu (by simp [hF0] : m ∈ F 0)
  rw [Submodule.mkQ_apply, he, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  simpa using hm'

/-- The endomorphism algebra uses the rational scalars from the coefficient ring. -/
local instance endRatAlgebra (k : ℕ) : Algebra ℚ (Module.End R (M ⧸ F (k + 1))) :=
  Algebra.compHom _ (algebraMap ℚ R)

private theorem exp_truncatedLieAction_log_mul (k : ℕ) (g h : BCHGroup (d.truncatedLie ℒℚ k)) :
    IsNilpotent.exp (d.truncatedLieAction ℒ F hF hF0 k (logₖ k (g * h))) =
      IsNilpotent.exp (d.truncatedLieAction ℒ F hF hF0 k (logₖ k g)) *
        IsNilpotent.exp (d.truncatedLieAction ℒ F hF hF0 k (logₖ k h)) := by
  let e := d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k
  let ρ := d.truncatedLieAction ℒ F hF hF0 k
  let f := (ρ.restrictScalars ℚ).comp e.toLieHom
  have hrange : Set.range f = Set.range (d.quotientLieAction ℒ F hF k) := by
    calc
      Set.range f = Set.range ρ := by
        simpa only [f, LieHom.coe_comp, LieHom.restrictScalars_apply, Function.comp_def] using
          e.surjective.range_comp ρ
      _ = Set.range (fun x => ρ (LieIdeal.mkQ (d.degreeIdeal ℒ k) x)) :=
        ((d.degreeIdeal ℒ k).surjective_mkQ.range_comp ρ).symm
      _ = _ := by simp only [ρ, LieIdeal.mkQ_apply, truncatedLieAction_mk]
  simpa only [BCHGroup.log_mul, LieHom.comp_apply, LieHom.restrictScalars_apply,
    LieEquiv.coe_toLieHom, e, ρ, f] using
    f.exp_map_bch (by rw [hrange]; exact d.pow_range_quotientLieAction_subset_zero ℒ F hF hF0 k)
      (BCHGroup.log g) (BCHGroup.log h)

/-- The finite BCH group acts on the filtered-module quotient of the same order. -/
def truncatedBCHAction (k : ℕ) :
    BCHGroup (d.truncatedLie ℒℚ k) →* ((M ⧸ F (k + 1)) ≃ₗ[R] (M ⧸ F (k + 1))) where
  toFun g := d.truncatedExpLieAction ℒ F hF hF0 k (logₖ k g)
  map_one' := by
    simp [LinearEquiv.one_eq_refl]
  map_mul' g h := by
    ext m : 1
    have hm := LinearMap.congr_fun (d.exp_truncatedLieAction_log_mul ℒ F hF hF0 k g h) m
    simpa only [← truncatedExpLieAction_toLinearMap, LinearEquiv.coe_toLinearMap,
      mul_apply_eq_comp] using hm

/-- The order-`k` action is the finite exponential of the order-`k` logarithm. -/
@[simp]
theorem truncatedBCHAction_apply (k : ℕ) (g : BCHGroup (d.truncatedLie ℒℚ k)) (m : M ⧸ F (k + 1)) :
    d.truncatedBCHAction ℒ F hF hF0 k g m =
      d.truncatedExpLieAction ℒ F hF hF0 k (logₖ k g) m := (rfl)

/-- Lowering the coefficient order intertwines the finite BCH actions. -/
theorem factor_truncatedBCHAction {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie ℒℚ l)) (m : M ⧸ F (l + 1)) :
    Submodule.factor (hF (Nat.add_le_add_right h 1)) (d.truncatedBCHAction ℒ F hF hF0 l g m) =
      d.truncatedBCHAction ℒ F hF hF0 k (BCHGroup.truncationMap d ℒℚ h g)
        (Submodule.factor (hF (Nat.add_le_add_right h 1)) m) := by
  rw [truncatedBCHAction_apply, truncatedBCHAction_apply, factor_truncatedExpLieAction _ _ _ _ _ h,
    truncationMap_bchLog]

local notation "J" => (fun k : ℕ => F (k + 1))
local notation "hJ" => (hF.comp_monotone (monotone_id.add_const 1))
local notation "T" => (ModuleTower.quotients J hJ)
local notation "q" => (ModuleTower.quotientsObjEquiv J hJ)

private def towerBCHAction (k : ℕ) :
    BCHGroup (d.truncatedLie ℒℚ k) →* ((T).obj (op k) ≃ₗ[R] (T).obj (op k)) where
  toFun g := (((q) k).trans (d.truncatedBCHAction ℒ F hF hF0 k g)).trans ((q) k).symm
  map_one' := by
    ext x : 1
    simp [LinearEquiv.one_eq_refl]
  map_mul' g h := by
    ext x : 1
    simp [mul_apply_eq_comp]

private theorem towerBCHAction_compatible (k : ℕ) (g : (Gₜ).obj (op (k + 1)))
    (x : (T).obj (op (k + 1))) :
    (T).transition k (d.towerBCHAction ℒ F hF hF0 (k + 1) g x) =
      d.towerBCHAction ℒ F hF hF0 k ((Gₜ).map (homOfLE (Nat.le_succ k)).op g)
        ((T).transition k x) := by
  apply ((q) k).injective
  simp only [towerBCHAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply,
    ModuleTower.quotientsObjEquiv_transition, LinearEquiv.apply_symm_apply]
  rw [bchTower_map]
  exact d.factor_truncatedBCHAction ℒ F hF hF0 (Nat.le_succ k) g ((q) (k + 1) x)

/-- A filtration-raising Lie module action integrates to a linear action of the completed
BCH group on the module completion. -/
def completedBCHAction : d.completedBCHGroup ℒℚ →* ((T).lim ≃ₗ[R] (T).lim) :=
  ((T).limAction (G := (Gₜ)) (d.towerBCHAction ℒ F hF hF0)
    (d.towerBCHAction_compatible ℒ F hF hF0)).comp
    (CompletedGroup.sectionsSubgroupEquiv (Gₜ)).toMonoidHom

/-- In the order-`k` quotient, the completed action evaluates by the order-`k` BCH action. -/
@[simp]
theorem quotientsObjEquiv_coe_completedBCHAction (g : d.completedBCHGroup ℒℚ)
    (m : (T).lim) (k : ℕ) :
    (q) k ((d.completedBCHAction ℒ F hF hF0 g m : (T).Product) k) =
      d.truncatedBCHAction ℒ F hF hF0 k (CompletedGroup.projection k g)
        ((q) k ((m : (T).Product) k)) := by
  let s : ((Gₜ) ⋙ forget GrpCat).sections := CompletedGroup.sectionsSubgroupEquiv (Gₜ) g
  have h := (T).coe_limAction_apply (G := (Gₜ)) (d.towerBCHAction ℒ F hF hF0)
    (d.towerBCHAction_compatible ℒ F hF hF0) s m k
  have hproj : s.val (op k) = CompletedGroup.projection k g :=
    CompletedGroup.sectionsSubgroupEquiv_apply_val _ _ _
  refine (congrArg ((q) k) h).trans ?_
  rw [hproj]
  exact ((q) k).apply_symm_apply _

/-- The orderwise quotient formula uniquely determines the completed module action. -/
theorem completedBCHAction_unique
    (σ : d.completedBCHGroup ℒℚ →* ((T).lim ≃ₗ[R] (T).lim))
    (hσ : ∀ g m k, (q) k ((T).limπ k (σ g m)) =
      d.truncatedBCHAction ℒ F hF hF0 k (CompletedGroup.projection k g)
        ((q) k ((T).limπ k m))) :
    σ = d.completedBCHAction ℒ F hF hF0 := by
  ext g m : 2
  apply (T).lim_ext
  intro k
  apply ((q) k).injective
  simpa only [ModuleTower.limπ_apply, quotientsObjEquiv_coe_completedBCHAction] using hσ g m k

-- A higher-order representative still represents the lower-order logarithm.
private theorem mkQ_eq_bchLog_of_le {k l : ℕ} (h : k ≤ l) (g : d.completedBCHGroup ℒℚ)
    {x : L} (hx : LieIdeal.mkQ (d.degreeIdeal ℒ l) x = logₖ l (CompletedGroup.projection l g)) :
    LieIdeal.mkQ (d.degreeIdeal ℒ k) x = logₖ k (CompletedGroup.projection k g) := by
  calc
    _ = d.truncationMap ℒ h (LieIdeal.mkQ (d.degreeIdeal ℒ l) x) :=
      (d.truncationMap_mk ℒ h x).symm
    _ = d.truncationMap ℒ h (logₖ l (CompletedGroup.projection l g)) :=
      congrArg (d.truncationMap ℒ h) hx
    _ = _ := (truncationMap_bchLog d ℒ h _).trans
      (congrArg (logₖ k) (BCHGroup.truncationMap_projection d ℒℚ h g))

private theorem quotientLieAction_eq_zero_of_truncatedBCHAction_eq_one (k : ℕ)
    (g : BCHGroup (d.truncatedLie ℒℚ k))
    (hg : d.truncatedBCHAction ℒ F hF hF0 k g = 1) {x : L}
    (hx : LieIdeal.mkQ (d.degreeIdeal ℒ k) x = logₖ k g) :
    d.quotientLieAction ℒ F hF k x = 0 := by
  have he := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := R)
    (M := M ⧸ F (k + 1))) hg
  have he' : IsNilpotent.exp (d.quotientLieAction ℒ F hF k x) = 1 := by
    simpa only [truncatedBCHAction, MonoidHom.coe_mk, OneHom.coe_mk,
      truncatedExpLieAction_toLinearMap, ← hx, LieIdeal.mkQ_apply, truncatedLieAction_mk,
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply, map_one] using he
  simpa only [IsNilpotent.log_exp (d.isNilpotent_quotientLieAction ℒ F hF hF0 k x),
    IsNilpotent.log_one] using congrArg IsNilpotent.log he'

private theorem eq_one_of_truncatedBCHAction_eq_one [IsFiltrationDetected d ℒ F]
    (g : d.completedBCHGroup ℒℚ)
    (hg : ∀ k, d.truncatedBCHAction ℒ F hF hF0 k (CompletedGroup.projection k g) = 1) :
    g = 1 := by
  apply CompletedGroup.ext
  intro k
  rw [map_one]
  suffices h : logₖ k (CompletedGroup.projection k g) = 0 by
    apply BCHGroup.log.injective
    apply (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k).injective
    exact h.trans (by simp : logₖ k (1 : BCHGroup (d.truncatedLie ℒℚ k)) = 0).symm
  by_contra hk
  obtain ⟨x, hx⟩ := (d.degreeIdeal ℒ (k + 1)).surjective_mkQ
    (logₖ (k + 1) (CompletedGroup.projection (k + 1) g))
  have hxnot : x ∉ d.degreeSubmodule ℒ k := by
    intro hm
    apply hk
    rw [← mkQ_eq_bchLog_of_le d ℒ (Nat.le_succ k) g hx, LieIdeal.mkQ_eq_zero,
      ← LieSubmodule.mem_toSubmodule, degreeIdeal_toSubmodule]
    exact hm
  obtain ⟨b, m, hm, hdet⟩ := IsFiltrationDetected.exists_lie_not_mem (F := F) hxnot
  -- The detecting coefficient can require a finer quotient than the chosen Lie cutoff.
  let l := b + (k + 1)
  have hl : k + 1 ≤ l := Nat.le_add_left _ _
  obtain ⟨y, hy⟩ := (d.degreeIdeal ℒ l).surjective_mkQ
    (logₖ l (CompletedGroup.projection l g))
  have hxy : y - x ∈ d.degreeSubmodule ℒ (k + 1) := by
    rw [← degreeIdeal_toSubmodule, LieSubmodule.mem_toSubmodule, ← LieIdeal.mkQ_eq_zero, map_sub,
      mkQ_eq_bchLog_of_le d ℒ hl g hy, hx, sub_self]
  have hdiff : ⁅y - x, m⁆ ∈ F (b + k + 2) := by
    simpa only [Nat.add_comm (k + 1) b, Nat.add_assoc] using
      IsFiltrationRaising.lie_mem (d := d) (ℒ := ℒ) hxy hm
  have hz := d.quotientLieAction_eq_zero_of_truncatedBCHAction_eq_one ℒ F hF hF0 l
    (CompletedGroup.projection l g) (hg l) hy
  have hyact : ⁅y, m⁆ ∈ F (l + 1) := by
    simpa only [quotientLieAction_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] using
      LinearMap.congr_fun hz (Submodule.Quotient.mk m)
  exact hdet (by simpa only [sub_lie, sub_sub_cancel] using (F (b + k + 2)).sub_mem hyact hdiff)

/-- A filtration-detected Lie action gives a faithful action on the completed module. -/
theorem completedBCHAction_injective [IsFiltrationDetected d ℒ F] :
    Function.Injective (d.completedBCHAction ℒ F hF hF0) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply d.eq_one_of_truncatedBCHAction_eq_one ℒ F hF hF0 g
  intro k
  ext m : 1
  obtain ⟨z, rfl⟩ := (((q) k).surjective.comp
    (ModuleTower.limπ_quotients_surjective J hJ k)) m
  have h := congrArg (fun e : (T).lim ≃ₗ[R] (T).lim => (q) k ((T).limπ k (e z))) hg
  simpa only [ModuleTower.limπ_apply, quotientsObjEquiv_coe_completedBCHAction, Function.comp_apply,
    LinearEquiv.one_eq_refl, LinearEquiv.refl_apply] using h

end PositiveDegrees

namespace AlgFiltration

variable {A : Type*} [Ring A] [Algebra R A] [Module ℚ A]
  [LieRingModule L A] [LieModule R L A]
  (F : AlgFiltration A) [IsFiltrationRaising d ℒ (F.toSubmodule R)] [IsDerivationAction L A]

-- Use the quotient equivalence with its source written as the filtered-module quotient.
local notation "qA" => (fun k : ℕ => (Submodule.Quotient.restrictScalarsEquiv R (F.ideal (k + 1)) :
  (A ⧸ F.toSubmodule R (k + 1)) ≃ₗ[R] A ⧸ F.ideal (k + 1)))

/-- The rational module structure on the coefficient module quotient comes from
the coefficient ring, as in the module exponential. -/
local instance moduleQuotientRatModule (k : ℕ) : Module ℚ (A ⧸ F.toSubmodule R (k + 1)) :=
  Module.compHom _ (algebraMap ℚ R)

omit [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
private theorem truncatedExpLieAction_quotientEquiv (k : ℕ) (x : d.truncatedLie ℒ k)
    (m : A ⧸ F.toSubmodule R (k + 1)) :
    F.truncatedExpLieAction d ℒ k x ((qA) k m) =
      (qA) k
        (d.truncatedExpLieAction ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
          (F.toSubmodule_zero R) k x m) := by
  let f := d.truncatedLieAction ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
    (F.toSubmodule_zero R) k x
  have hn : IsNilpotent f := ⟨k + 1, d.truncatedLieAction_pow_eq_zero ℒ _ _ _ k x⟩
  have he : Function.Semiconj ((qA) k) f
      (F.truncatedLieAction d ℒ k x) := by
    intro a
    let e := (qA) k
    have hc := LinearMap.congr_fun (F.truncatedLieAction_eq_conjAlgEquiv d ℒ k x) (e a)
    exact (hc.trans ((LinearEquiv.conjAlgEquiv_apply_apply R e f (e a)).trans
      (congrArg (fun z => e (f z)) (e.symm_apply_apply a)))).symm
  let e := (qA) k
  have h := Module.End.map_exp f hn (F.isNilpotent_truncatedLieAction d ℒ k x) e he m
  have hm := LinearMap.congr_fun
    (d.truncatedExpLieAction_toLinearMap ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
      (F.toSubmodule_zero R) k x) m
  exact (F.truncatedExpLieAction_apply d ℒ k x (e m)).trans
    (h.symm.trans (congrArg e hm.symm))

/-- The finite BCH group acts on the matching coefficient quotient by algebra automorphisms. -/
def truncatedBCHAction (k : ℕ) :
    BCHGroup (d.truncatedLie ℒℚ k) →* ((A ⧸ F.ideal (k + 1)) ≃ₐ[R] (A ⧸ F.ideal (k + 1))) where
  toFun g := F.truncatedExpLieAction d ℒ k (logₖ k g)
  map_one' := by
    ext a
    simp [AlgEquiv.one_apply]
  map_mul' g h := by
    ext a
    let e : (A ⧸ F.toSubmodule R (k + 1)) ≃ₗ[R] A ⧸ F.ideal (k + 1) := (qA) k
    let ρ := d.truncatedBCHAction ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
      (F.toSubmodule_zero R) k
    obtain ⟨m, rfl⟩ := e.surjective a
    have he (u : BCHGroup (d.truncatedLie ℒℚ k)) (z : A ⧸ F.toSubmodule R (k + 1)) :
        F.truncatedExpLieAction d ℒ k (logₖ k u) (e z) = e (ρ u z) :=
      (F.truncatedExpLieAction_quotientEquiv d ℒ k (logₖ k u) z).trans
        (congrArg e (d.truncatedBCHAction_apply ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
          (F.toSubmodule_zero R) k u z).symm)
    rw [AlgEquiv.mul_apply, he, he h, he g, map_mul, mul_apply_eq_comp]

/-- The finite algebra action is the exponential of the logarithm on the coefficient quotient. -/
@[simp]
theorem truncatedBCHAction_apply (k : ℕ) (g : BCHGroup (d.truncatedLie ℒℚ k))
    (a : A ⧸ F.ideal (k + 1)) :
    F.truncatedBCHAction d ℒ k g a = F.truncatedExpLieAction d ℒ k (logₖ k g) a := (rfl)

/-- The finite algebra actions commute with both group and coefficient truncation. -/
theorem factor_truncatedBCHAction {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie ℒℚ l)) (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (F.truncatedBCHAction d ℒ l g a) =
      F.truncatedBCHAction d ℒ k (BCHGroup.truncationMap d ℒℚ h g)
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) := by
  rw [truncatedBCHAction_apply, truncatedBCHAction_apply, F.factor_truncatedExpLieAction d ℒ h,
    truncationMap_bchLog]

private theorem truncatedBCHAction_compatible {k l : ℕ} (h : k ≤ l) (g : (Gₜ).obj (op l))
    (a : A ⧸ F.ideal (l + 1)) :
    Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1))
        (F.truncatedBCHAction d ℒ l g a) =
      F.truncatedBCHAction d ℒ k ((Gₜ).map (homOfLE h).op g)
        (Ideal.Quotient.factor (F.antitone (Nat.add_le_add_right h 1)) a) := by
  rw [PositiveDegrees.bchTower_map]
  exact F.factor_truncatedBCHAction d ℒ h g a

/-- A filtration-raising derivation action integrates to algebra automorphisms of the
coefficient completion. -/
def completedBCHAction :
    d.completedBCHGroup ℒℚ →* (F.completion ≃ₐ[R] F.completion) :=
  F.completedAlgebraAction (F.truncatedBCHAction d ℒ) (F.truncatedBCHAction_compatible d ℒ)

/-- The order-`k` component of the completed action is the finite action at order `k`. -/
@[simp]
theorem projection_completedBCHAction (g : d.completedBCHGroup ℒℚ) (a : F.completion) (k : ℕ) :
    F.projection k (F.completedBCHAction d ℒ g a) =
      F.truncatedBCHAction d ℒ k (CompletedGroup.projection k g) (F.projection k a) :=
  F.projection_completedAlgebraAction _ (F.truncatedBCHAction_compatible d ℒ) _ _ _

/-- The finite-order actions uniquely determine the action by algebra automorphisms. -/
theorem completedBCHAction_unique
    (σ : d.completedBCHGroup ℒℚ →* (F.completion ≃ₐ[R] F.completion))
    (hσ : ∀ g a k, F.projection k (σ g a) =
      F.truncatedBCHAction d ℒ k (CompletedGroup.projection k g) (F.projection k a)) :
    σ = F.completedBCHAction d ℒ :=
  F.completedAlgebraAction_unique _ (F.truncatedBCHAction_compatible d ℒ) σ hσ

/-- A filtration-detected derivation action gives a faithful action on the completed algebra. -/
theorem completedBCHAction_injective [IsFiltrationDetected d ℒ (F.toSubmodule R)] :
    Function.Injective (F.completedBCHAction d ℒ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply d.eq_one_of_truncatedBCHAction_eq_one ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
    (F.toSubmodule_zero R) g
  intro k
  ext m : 1
  let e := (qA) k
  apply e.injective
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e m)
  have he := congrArg (fun σ : F.completion ≃ₐ[R] F.completion =>
    F.projection k (σ (F.toCompletion a))) hg
  rw [projection_completedBCHAction, AlgEquiv.one_apply, projection_toCompletion, ha] at he
  let gk : BCHGroup (d.truncatedLie ℒℚ k) := CompletedGroup.projection k g
  have he' := (F.truncatedBCHAction_apply d ℒ k gk (e m)).symm.trans he
  have hx := F.truncatedExpLieAction_quotientEquiv d ℒ k (logₖ k gk) m
  exact (congrArg e (d.truncatedBCHAction_apply ℒ (F.toSubmodule R) (F.toSubmodule_antitone R)
    (F.toSubmodule_zero R) k gk m)).trans (hx.symm.trans he')

section RestrictScalars

variable {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra S R] [Algebra S A]
  [IsScalarTower S R A] [LieAlgebra S L] [IsScalarTower S R L] [IsScalarTower ℚ S L]

local notation "ℒₛ" => (fun n => Submodule.restrictScalars S (ℒ n))

local instance restrictedRaising : IsFiltrationRaising d ℒₛ (F.toSubmodule S) where
  lie_mem {a b x m} hx hm := by
    have hx' : x ∈ d.degreeSubmodule ℒ a := by
      simpa only [PositiveDegrees.degreeSubmodule_restrictScalars, Submodule.restrictScalars_mem]
        using hx
    exact IsFiltrationRaising.lie_mem (d := d) (ℒ := ℒ) (F := F.toSubmodule R) hx' hm

/-- At each finite order, restricting the scalars of the Lie action restricts the scalars
of the integrated algebra automorphism. -/
theorem truncatedBCHAction_restrictScalars (k : ℕ) (g : BCHGroup (d.truncatedLie ℒℚ k)) :
    let _ : LieModule S L A := LieModule.restrictScalars S R L A
    F.truncatedBCHAction d ℒₛ k g = (F.truncatedBCHAction d ℒ k g).restrictScalars S := by
  let _ : LieModule S L A := LieModule.restrictScalars S R L A
  apply AlgEquiv.ext
  intro a
  let ℒₛℚ := fun n => Submodule.restrictScalars ℚ (ℒₛ n)
  let g' : BCHGroup (d.truncatedLie ℒₛℚ k) := g
  obtain ⟨x, hx⟩ := (d.degreeIdeal ℒℚ k).surjective_mkQ (BCHGroup.log g)
  have hx' : LieIdeal.mkQ (d.degreeIdeal ℒₛℚ k) x = BCHGroup.log g' := hx
  have hr := congrArg (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒ k) hx
  have hs := congrArg (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒₛ k) hx'
  simp only [LieIdeal.mkQ_apply, PositiveDegrees.truncatedRestrictScalarsEquiv_mk] at hr hs
  rw [AlgEquiv.restrictScalars_apply]
  refine (F.truncatedBCHAction_apply d ℒₛ k g' a).trans
    (?_ : F.truncatedExpLieAction d ℒₛ k
      (d.truncatedRestrictScalarsEquiv (R := ℚ) ℒₛ k (BCHGroup.log g')) a =
        F.truncatedBCHAction d ℒ k g a)
  refine Eq.trans ?_ (F.truncatedBCHAction_apply d ℒ k g a).symm
  dsimp only
  rw [← hs, ← hr, truncatedExpLieAction_mk, truncatedExpLieAction_mk,
    quotientExpLieAction_apply, quotientExpLieAction_apply]
  have h : Function.Semiconj (AddMonoidHom.id (A ⧸ F.ideal (k + 1)))
      (F.quotientLieAction d ℒₛ k x) (F.quotientLieAction d ℒ k x) := by
    intro m
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    simp only [AddMonoidHom.id_apply, quotientLieAction_mk]
  exact Module.End.map_exp _ (F.isNilpotent_quotientLieAction d ℒₛ k x)
    (F.isNilpotent_quotientLieAction d ℒ k x) (AddMonoidHom.id _) h a

/-- Restricting scalars in the completed derivation action commutes with integration. -/
theorem completedBCHAction_restrictScalars (g : d.completedBCHGroup ℒℚ) :
    let _ : LieModule S L A := LieModule.restrictScalars S R L A
    F.completedBCHAction d ℒₛ g = (F.completedBCHAction d ℒ g).restrictScalars S := by
  let _ : LieModule S L A := LieModule.restrictScalars S R L A
  apply AlgEquiv.ext
  intro a
  apply F.completion_ext
  intro k
  rw [AlgEquiv.restrictScalars_apply]
  let g' : d.completedBCHGroup (fun n => Submodule.restrictScalars ℚ (ℒₛ n)) := g
  have hS := F.projection_completedBCHAction d ℒₛ g' a k
  have hR := F.projection_completedBCHAction d ℒ g a k
  let gk : BCHGroup (d.truncatedLie ℒℚ k) := CompletedGroup.projection k g
  have h := congrArg (fun e : (A ⧸ F.ideal (k + 1)) ≃ₐ[S] (A ⧸ F.ideal (k + 1)) =>
    e (F.projection k a)) (F.truncatedBCHAction_restrictScalars d ℒ k gk)
  exact hS.trans (h.trans hR.symm)

end RestrictScalars

end AlgFiltration

end TauCeti
