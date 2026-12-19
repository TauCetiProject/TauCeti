/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.Milnor
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags

/-!
# A nonzero derived limit in Tate's inverse-limit sequence

For any base `p > 1`, take the product of the cyclic groups of orders `p^n`, with trivial
coefficients `ℤ/p^n`. The sequence of coordinate characters represents a nonzero class in
`lim¹ H¹`. Indeed, a solution of the difference equation would give a continuous
character modulo `p` taking value one on every coordinate generator of positive index.
These generators tend to zero. Thus some nonzero classes in degree two with coefficients
in the inverse limit vanish at every finite level.

We use the character description of first cohomology and the Milnor injection of
`TauCeti.ContinuousCohomology` (K. Rubin, *Euler Systems*, Appendix B, §2).
-/

public section

noncomputable section

open CategoryTheory Opposite Filter Topology

namespace TauCeti.ContinuousCohomology.TateLimit

open ContCohomology

variable (p : ℕ)

private abbrev A := ∀ n : ℕ, ZMod (p ^ n)

private abbrev G := Multiplicative (A p)

/-- The trivial action used to present the coefficient modules. -/
local instance instDistribMulActionZMod (n : ℕ) :
    DistribMulAction (Multiplicative (∀ j : ℕ, ZMod (p ^ j))) (ZMod n) :=
  .compHom (ZMod n)
    (Representation.trivial ℤ (Multiplicative (∀ j : ℕ, ZMod (p ^ j))) (ZMod n))

private local instance (n : ℕ) : ContinuousSMul (G p) (ZMod n) := ⟨continuous_snd⟩

/-- Reduction modulo `p ^ n` as an equivariant additive homomorphism for the trivial actions. -/
def reduction (n : ℕ) :
    ZMod (p ^ (n + 1)) →+[Multiplicative (∀ j : ℕ, ZMod (p ^ j))] ZMod (p ^ n) :=
  { (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom with
    map_smul' := fun _ _ ↦ rfl }

/-- Evaluation of the equivariant reduction is the canonical residue ring map. -/
@[simp] theorem reduction_apply (n : ℕ) (x : ZMod (p ^ (n + 1))) :
    reduction p n x = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := (rfl)

-- The public transition equality identifies both endpoints with discrete modules by reduction.
/-- The tower of trivial discrete coefficients on the product of cyclic groups,
with reduction modulo successive powers of `p` as transition maps. -/
@[expose] def coefficients : ℕᵒᵖ ⥤ TopRep ℤ (Multiplicative (∀ n : ℕ, ZMod (p ^ n))) :=
  Functor.ofOpSequence (X := fun n ↦
    ofDiscreteModule ℤ (Multiplicative (∀ j : ℕ, ZMod (p ^ j))) (ZMod (p ^ n))) fun n ↦
      ofDiscreteModuleMap (reduction p n).toAddMonoidHom.toIntLinearMap
        (fun g m ↦ (reduction p n).map_smul g m)

/-- The coefficient module at level `n` is the residue ring modulo `p ^ n`. -/
@[simp] theorem coefficients_obj_V (n : ℕ) :
    ((coefficients p).obj (op n)).V = ZMod (p ^ n) := (rfl)

/-- Each coefficient module carries the discrete topology. -/
instance (i : ℕᵒᵖ) : DiscreteTopology ((coefficients p).obj i).V :=
  inferInstanceAs (DiscreteTopology (ZMod (p ^ i.unop)))

/-- The action at each level is trivial. -/
@[simp] theorem coefficients_obj_ρ_apply (i : ℕᵒᵖ) (g : Multiplicative (∀ n : ℕ, ZMod (p ^ n)))
    (x : ((coefficients p).obj i).V) : ((coefficients p).obj i).ρ g x = x := (rfl)

/-- The transition from level `n + 1` to level `n` is reduction modulo `p ^ n`. -/
@[simp] theorem coefficients_map_homOfLE_succ (n : ℕ) :
    (coefficients p).map (homOfLE (Nat.le_succ n)).op =
      ofDiscreteModuleMap (reduction p n).toAddMonoidHom.toIntLinearMap
        (fun g m ↦ (reduction p n).map_smul g m) := by
  unfold coefficients
  rw [Functor.ofOpSequence_map_homOfLE_succ]

/-- All successive coefficient transitions are surjective. -/
theorem coefficients_map_surjective (n : ℕ) :
    Function.Surjective ((coefficients p).map (homOfLE (Nat.le_succ n)).op).hom := by
  rw [coefficients_map_homOfLE_succ]
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n)) y
  exact ⟨x, (ofDiscreteModuleMap_hom_apply _ _ x).trans hx⟩

private abbrev T := cohomologyTower (coefficients p) 1

private def character (n : ℕ) :
    (T p).obj (op n) ≃+ (A p →ₜ+ ZMod (p ^ n)) :=
  (explicitH1AddEquivContinuousCohomology (G p) (ZMod (p ^ n))).symm.trans
    ((H1EquivOfSmulEqSelf (G := G p) (M := ZMod (p ^ n)) fun _ _ ↦ rfl).trans
      ContinuousAddMonoidHom.toMultiplicativeAddEquiv.symm)

private theorem character_comparison (n : ℕ) (y : H1 (G p) (ZMod (p ^ n))) (a : A p) :
    character p n (explicitH1AddEquivContinuousCohomology (G p) (ZMod (p ^ n)) y) a =
      (Additive.toMul (H1EquivOfSmulEqSelf (fun _ _ ↦ rfl) y) (Multiplicative.ofAdd a)).toAdd := by
  -- The forgotten tower instances prevent simp from matching the discrete comparison.
  change ContinuousAddMonoidHom.toMultiplicativeAddEquiv.symm
    (H1EquivOfSmulEqSelf (fun _ _ ↦ rfl)
      ((explicitH1AddEquivContinuousCohomology (G p) (ZMod (p ^ n))).symm
        (explicitH1AddEquivContinuousCohomology (G p) (ZMod (p ^ n)) y))) a = _
  simp only [AddEquiv.symm_apply_apply,
    ContinuousAddMonoidHom.toMultiplicativeAddEquiv_symm_apply,
    ContinuousAddMonoidHom.toMultiplicative_symm_apply_apply]

private theorem character_transition (n : ℕ) (x : (T p).obj (op (n + 1))) (a : A p) :
    character p n ((T p).transition n x) a =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (character p (n + 1) x a) := by
  obtain ⟨y, rfl⟩ :=
    (explicitH1AddEquivContinuousCohomology (G p) (ZMod (p ^ (n + 1)))).surjective x
  -- The forgotten tower objects and discrete modules agree at default transparency.
  erw [cohomologyTower_transition_apply (coefficients p) 1 n, coefficients_map_homOfLE_succ,
    explicitH1AddEquivContinuousCohomology_coeffMap (G p) _ _ (reduction p n)]
  simp only [character_comparison]
  rw [← reduction_apply]
  exact H1EquivOfSmulEqSelf_explicitCoeff1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (reduction p n) continuous_of_discreteTopology y (Multiplicative.ofAdd a)

private def diagonal : (T p).Product := fun n ↦
  (character p n).symm ⟨Pi.evalAddMonoidHom _ n, continuous_apply n⟩

private theorem difference (x : (T p).Product) (hx : (T p).shift x = diagonal p)
    (n : ℕ) (a : A p) :
    character p n (x n) a -
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (character p (n + 1) (x (n + 1)) a) = a n := by
  have h := congrArg (fun y ↦ character p n y a) (congrFun hx n)
  rw [ModuleTower.shift_apply, map_sub] at h
  -- Evaluation of pointwise subtraction has no rewrite lemma on continuous additive maps.
  change character p n (x n) a - character p n ((T p).transition n (x (n + 1))) a = _ at h
  rw [character_transition, diagonal, AddEquiv.apply_symm_apply] at h
  exact h

private theorem diagonal_value [NeZero p] (x : (T p).Product) (hx : (T p).shift x = diagonal p)
    (j : ℕ) (n : ℕ) (hn : 0 < n) (hnj : n ≤ j) :
    ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
      (character p n (x n) (Pi.single j 1)) = 1 := by
  induction hnj using Nat.decreasingInduction with
  | self =>
    have hz : p ^ j • (Pi.single j 1 : A p) = 0 := by
      rw [← Pi.single_smul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.single_zero]
    have ht := congrArg (character p (j + 1) (x (j + 1))) hz
    rw [map_nsmul, _root_.map_zero, nsmul_eq_mul,
      ZMod.natCast_mul_eq_zero_iff p (pow_succ p j).symm (NeZero.ne _)] at ht
    have h := difference p x hx j (Pi.single j 1)
    rw [Pi.single_eq_same] at h
    apply_fun ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) at h
    rw [_root_.map_sub, ← RingHom.comp_apply, ZMod.castHom_comp, ht, sub_zero, map_one] at h
    exact h
  | of_succ n h ih =>
    have he := difference p x hx n (Pi.single j 1)
    rw [Pi.single_eq_of_ne (Nat.ne_of_lt h), sub_eq_zero] at he
    rw [he, ← RingHom.comp_apply, ZMod.castHom_comp]
    exact ih (by omega)

/-- The first cohomology tower has nonzero derived limit, even though the coefficient
tower consists of finite groups with surjective transitions. -/
theorem nontrivial_limOne (hp : 1 < p) :
    Nontrivial (cohomologyTower (coefficients p) 1).limOne := by
  have : NeZero p := ⟨by omega⟩
  refine not_subsingleton_iff_nontrivial.mp fun h ↦ ?_
  obtain ⟨x, hx⟩ := ((T p).subsingleton_limOne_iff.mp h) (diagonal p)
  have ht : Tendsto (fun j ↦ (Pi.single j 1 : A p)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with j hij
    simp [Pi.single_eq_of_ne hij.ne]
  have he := (Continuous.tendsto (f := ⇑(character p 1 (x 1)))
    (character p 1 (x 1)).continuous 0).comp ht
  rw [_root_.map_zero, nhds_discrete] at he
  obtain ⟨j, hj, hz⟩ := ((eventually_gt_atTop 0).and (tendsto_pure.mp he)).exists
  have hv := diagonal_value p x hx j 1 Nat.one_pos hj
  rw [Function.comp_apply] at hz
  rw [hz, _root_.map_zero] at hv
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne'
  exact zero_ne_one hv

/-- The first cohomology images in the finite-coefficient tower do not stabilize. -/
theorem not_isMittagLeffler (hp : 1 < p) :
    ¬ (cohomologyTower (coefficients p) 1).IsMittagLeffler := by
  intro h
  exact (not_subsingleton_iff_nontrivial.mpr (nontrivial_limOne p hp))
    (ModuleTower.subsingleton_limOne_of_isMittagLeffler _ h)

/-- A nonzero degree-two class with inverse-limit coefficients can vanish under every
finite coefficient projection. -/
theorem exists_ne_zero_coeffMap_eq_zero (hp : 1 < p) :
    ∃ c : continuousCohomology 2 (Limits.limit (coefficients p)), c ≠ 0 ∧
      ∀ n : ℕ, coeffMap (Limits.limit.π (coefficients p) (op n)) 2 c = 0 := by
  have := nontrivial_limOne p hp
  exact exists_ne_zero_coeffMap_eq_zero_of_nontrivial_limOne (coefficients p)
    (fun i ↦ by simp only [coefficients_obj_ρ_apply]; exact continuous_snd)
    (coefficients_map_surjective p) 1

end TauCeti.ContinuousCohomology.TateLimit
