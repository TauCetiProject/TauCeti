/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.UniversalEnveloping.CompletedLie

/-!
# Completed BCH groups and group-like units of completed enveloping algebras

For a positively graded Lie algebra with compatible rational scalars, levelwise exponential and
logarithm identify `d.completedLie ℒ` with `d.completedBCHGroup ℒ` (`completedBCHExp`).

When `U(L)` is a rational algebra, `truncatedLieToU` integrates via `LieHom.exp_map_bch` to
`truncatedBCHToUnits`, and passage to completions gives a canonical group isomorphism
`completedBCHGroupLikeEquiv` identifying `d.completedBCHGroup ℒ` with the subgroup of completed
group-like units of the degree-completed enveloping algebra, compatibly with `completedExp` and
`completedLog`, without a PBW basis or freeness assumption.

## Attribution

Adapted from `Mei/Algebra/Lie/BCH/Coordinates.lean`,
`Mei/Algebra/Lie/UniversalEnveloping/BCH/Basic.lean`, and
`Mei/Algebra/Lie/UniversalEnveloping/BCH/Completion.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original copyright and author credit are
retained.
-/

public section

namespace TauCeti.PositiveDegrees

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "π" => LieIdeal.completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

omit [SMul ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
private theorem truncationMap_eq_factor {k l : ℕ} (h : k ≤ l) :
    d.truncationMap ℒ h = LieIdeal.factor (d.degreeIdeal_antitone ℒ h) :=
  (d.degreeIdeal ℒ l).lieHom_qext fun y => by simp [LieIdeal.mkQ_apply]

/-- Assemble levelwise BCH logarithms of a completed BCH element into a completed Lie element. -/
private noncomputable def completedBCHLog (g : d.completedBCHGroup ℒ) : d.completedLie ℒ :=
  LieIdeal.completionLift (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)
    (fun k =>
      { toLinearMap := LinearMap.toSpanSingleton R (d.truncatedLie ℒ k)
          (BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g))
        map_lie' := fun {r s} => by
          simp only [LinearMap.toFun_eq_coe, LinearMap.toSpanSingleton_apply,
            LieRing.of_associative_ring_bracket, mul_comm r s, sub_self, zero_smul, smul_lie,
            lie_smul, lie_self, smul_zero] })
    (fun k => by
      ext r; rw [LieHom.comp_apply, ← truncationMap_eq_factor d ℒ (Nat.le_succ k)]
      exact (map_smul (d.truncationMap ℒ (Nat.le_succ k)) r _).trans <| congrArg (r • ·) <|
        (BCHGroup.log_truncationMap d ℒ (Nat.le_succ k)
          (CompletedGroup.projection (k + 1) g)).symm.trans
            (congrArg (BCHGroup.log (L := d.truncatedLie ℒ k))
              (BCHGroup.truncationMap_projection d ℒ (Nat.le_succ k) g)))
    (1 : R)

private theorem completionProjection_completedBCHLog (k : ℕ) (g : d.completedBCHGroup ℒ) :
    π k (completedBCHLog d ℒ g) =
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g) := by
  rw [completedBCHLog, LieIdeal.completionProjection_lift]; exact one_smul R _

/-- Levelwise exponential identifies the completed Lie algebra with the completed BCH group as
sets, with inverse given by levelwise logarithms. -/
noncomputable def completedBCHExp : d.completedLie ℒ ≃ d.completedBCHGroup ℒ where
  toFun x := ⟨fun k => BCHGroup.exp (π k x),
    (mem_completedGroup_iff _ _).mpr fun k l h => by
      rw [bchTower_map]
      exact (BCHGroup.truncationMap_exp d ℒ h (π l x)).trans <| congrArg BCHGroup.exp <| by
        rw [truncationMap_eq_factor d ℒ h]
        exact LieIdeal.factor_completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) h x⟩
  invFun := completedBCHLog d ℒ
  left_inv x := LieIdeal.completion_ext (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) fun k => by
    rw [completionProjection_completedBCHLog, CompletedGroup.projection_apply]
    exact BCHGroup.log_exp (L := d.truncatedLie ℒ k) (π k x)
  right_inv g := CompletedGroup.ext fun k => by
    rw [CompletedGroup.projection_apply]
    exact (congrArg BCHGroup.exp (completionProjection_completedBCHLog d ℒ k g)).trans
      (BCHGroup.exp_log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k g))

/-- The order-`k` projection of `completedBCHExp` is the BCH exponential of the order-`k` Lie
projection. -/
@[simp] theorem projection_completedBCHExp (k : ℕ) (x : d.completedLie ℒ) :
    CompletedGroup.projection k (d.completedBCHExp ℒ x) = BCHGroup.exp (π k x) := by
  rw [CompletedGroup.projection_apply]; rfl

/-- The order-`k` Lie projection of `(completedBCHExp).symm` is the BCH logarithm of the order-`k`
group projection. -/
@[simp] theorem completionProjection_completedBCHExp_symm (k : ℕ) (g : d.completedBCHGroup ℒ) :
    π k ((d.completedBCHExp ℒ).symm g) = BCHGroup.log (CompletedGroup.projection k g) :=
  completionProjection_completedBCHLog d ℒ k g

/-- Zero exponentiates to the identity of the completed BCH group. -/
@[simp] theorem completedBCHExp_zero : d.completedBCHExp ℒ 0 = 1 :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, map_zero, map_one]; exact BCHGroup.exp_zero

/-- Negation in the completed Lie algebra exponentiates to inversion in the completed BCH group. -/
@[simp] theorem completedBCHExp_neg (x : d.completedLie ℒ) :
    d.completedBCHExp ℒ (-x) = (d.completedBCHExp ℒ x)⁻¹ :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, map_neg, map_inv, projection_completedBCHExp]
    exact BCHGroup.exp_neg _

/-- Commuting completed Lie elements exponentiate additively. -/
theorem completedBCHExp_add_of_lie_eq_zero {x y : d.completedLie ℒ} (h : ⁅x, y⁆ = 0) :
    d.completedBCHExp ℒ (x + y) = d.completedBCHExp ℒ x * d.completedBCHExp ℒ y :=
  CompletedGroup.ext fun k => by
    rw [map_mul, projection_completedBCHExp, projection_completedBCHExp,
      projection_completedBCHExp, map_add]
    exact BCHGroup.exp_add_of_lie_eq_zero (by rw [← LieHom.map_lie, h, map_zero])

/-- Integer multiples of a completed Lie element exponentiate to integer powers. -/
theorem completedBCHExp_zsmul (x : d.completedLie ℒ) (n : ℤ) :
    d.completedBCHExp ℒ (n • x) = d.completedBCHExp ℒ x ^ n :=
  CompletedGroup.ext fun k => by
    rw [map_zpow, projection_completedBCHExp, projection_completedBCHExp, map_zsmul]
    exact BCHGroup.exp_zsmul n (π k x)

/-- The identity of the completed BCH group has logarithmic coordinate zero. -/
@[simp] theorem completedBCHExp_symm_one : (d.completedBCHExp ℒ).symm 1 = 0 :=
  (d.completedBCHExp ℒ).injective (by simp)

/-- Inversion in the completed BCH group negates logarithmic coordinates. -/
@[simp] theorem completedBCHExp_symm_inv (g : d.completedBCHGroup ℒ) :
    (d.completedBCHExp ℒ).symm g⁻¹ = -(d.completedBCHExp ℒ).symm g :=
  (d.completedBCHExp ℒ).injective (by simp)

/-- On elements of `L`, `completedBCHExp` agrees with `expToCompletion`. -/
@[simp] theorem completedBCHExp_toCompletion (x : L) :
    d.completedBCHExp ℒ (LieIdeal.toCompletion (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) x) =
      d.expToCompletion ℒ x :=
  CompletedGroup.ext fun k => by
    rw [projection_completedBCHExp, LieIdeal.completionProjection_toCompletion,
      projection_expToCompletion]

end TauCeti.PositiveDegrees

namespace TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  [Algebra ℚ (_root_.UniversalEnvelopingAlgebra R L)]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "hneg" => (fun n hn => d.eq_bot_of_degree_nonpos ℒ n (le_of_lt hn))
local notation "hpos" => (fun n hn => d.eq_bot_of_degree_nonpos ℒ n hn)
local notation "F" => degreeFiltration ℒ d.degree hneg
local notation "hΔ" => degreeFiltration_le_comap_comul ℒ d.degree hneg
local notation "hε" => counit_eq_zero_of_mem_degreeFiltration_one ℒ d.degree hneg
local notation "G" => AlgFiltration.completedGroupLikeSubgroup R (F) hΔ hε

open scoped Pointwise in
private theorem range_truncatedLieToU_pow_subset_zero (k : ℕ) :
    Set.range (truncatedLieToU d ℒ k).toRatLieHom ^ (k + 1) ⊆ {0} := by
  have hrep : ∀ m u, u ∈ Set.range (truncatedLieToU d ℒ k).toRatLieHom ^ m →
      ∃ a ∈ (F).ideal m, Ideal.Quotient.mk ((F).ideal (k + 1)) a = u := by
    intro m; induction m with
    | zero => rintro u hu; rw [pow_zero, Set.mem_one] at hu; subst hu; exact ⟨1, by simp, map_one _⟩
    | succ m ih =>
      rintro _ ⟨v, hv, _, ⟨x, rfl⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := ih v hv; obtain ⟨b, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
      refine ⟨a * _root_.UniversalEnvelopingAlgebra.ι R b, (F).mul_mem ha
        (ι_mem_degreeFiltration_one ℒ d.degree hpos b), by simp [map_mul, LieIdeal.mkQ_apply]⟩
  intro u hu; obtain ⟨a, ha, rfl⟩ := hrep (k + 1) u hu
  exact Set.mem_singleton_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr ha)

omit [SMul ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [Algebra ℚ U] in
private theorem isNilpotent_truncatedLieToU (k : ℕ) (x : d.truncatedLie ℒ k) :
    IsNilpotent (truncatedLieToU d ℒ k x) :=
  ⟨k + 1, truncatedLieToU_pow_eq_zero d ℒ k x⟩

/-- Integrate `truncatedLieToU` to a group homomorphism from the truncated BCH group into the units
of the corresponding finite enveloping quotient. -/
noncomputable def truncatedBCHToUnits (k : ℕ) :
    BCHGroup (d.truncatedLie ℒ k) →* (U ⧸ (F).ideal (k + 1))ˣ where
  toFun g := nilpotentExpUnit (isNilpotent_truncatedLieToU d ℒ k (BCHGroup.log g))
  map_one' := Units.ext (by simp [IsNilpotent.exp_zero])
  map_mul' g h := Units.ext <| by
    rw [Units.val_mul, coe_nilpotentExpUnit, coe_nilpotentExpUnit, coe_nilpotentExpUnit,
      BCHGroup.log_mul]
    simpa only [LieHom.toRatLieHom_apply] using
      (truncatedLieToU d ℒ k).toRatLieHom.exp_map_bch
        (range_truncatedLieToU_pow_subset_zero d ℒ k) (BCHGroup.log g) (BCHGroup.log h)

/-- The finite group homomorphism is computed by the associative exponential on BCH logarithms. -/
@[simp] theorem coe_truncatedBCHToUnits (k : ℕ) (g : BCHGroup (d.truncatedLie ℒ k)) :
    (truncatedBCHToUnits d ℒ k g : U ⧸ (F).ideal (k + 1)) =
      IsNilpotent.exp (truncatedLieToU d ℒ k (BCHGroup.log g)) :=
  coe_nilpotentExpUnit _

/-- Finite logarithms recover the canonical Lie image of the BCH logarithm. -/
@[simp↓] theorem log_truncatedBCHToUnits (k : ℕ) (g : BCHGroup (d.truncatedLie ℒ k)) :
    IsNilpotent.log (truncatedBCHToUnits d ℒ k g : U ⧸ (F).ideal (k + 1)) =
      truncatedLieToU d ℒ k (BCHGroup.log g) := by
  rw [coe_truncatedBCHToUnits]
  exact IsNilpotent.log_exp (isNilpotent_truncatedLieToU d ℒ k (BCHGroup.log g))

/-- Lowering the degree cutoff intertwines `truncatedBCHToUnits` with `BCHGroup.truncationMap`. -/
@[simp] theorem factor_truncatedBCHToUnits {k l : ℕ} (h : k ≤ l)
    (g : BCHGroup (d.truncatedLie ℒ l)) :
    Units.map (Ideal.Quotient.factor ((F).antitone (Nat.add_le_add_right h 1)) :
        (U ⧸ (F).ideal (l + 1)) →* (U ⧸ (F).ideal (k + 1)))
        (truncatedBCHToUnits d ℒ l g) =
      truncatedBCHToUnits d ℒ k (BCHGroup.truncationMap d ℒ h g) := by
  apply Units.ext
  simp only [Units.coe_map, coe_truncatedBCHToUnits, BCHGroup.log_truncationMap]
  exact ((isNilpotent_truncatedLieToU d ℒ l (BCHGroup.log g)).map_exp
    (Ideal.Quotient.factor ((F).antitone (Nat.add_le_add_right h 1)))).trans
      (congrArg IsNilpotent.exp (factor_truncatedLieToU d ℒ h _))

/-- The completed exponential of the canonical image of a completed Lie element, bundled as a
completed group-like unit. -/
private noncomputable def groupLikeExp (x : d.completedLie ℒ) : G :=
  let y : (F).completionIdeal 1 := ⟨completedLieToU d ℒ x,
    completedLieToU_mem_completionIdeal_one d ℒ x⟩
  ⟨⟨(F).completedExp y, (F).completedExp (-y),
      (F).completedExp_mul_completedExp_neg y, (F).completedExp_neg_mul_completedExp y⟩,
    (AlgFiltration.mem_completedGroupLikeSubgroup R (F) hΔ hε).mpr <|
      ((F).isCompletedGroupLike_completedExp_iff R hΔ hε y).mpr
        (isCompletedPrimitive_completedLieToU d ℒ x)⟩

omit [SMul ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] [Algebra ℚ U] in
private theorem groupLike_sub_one_mem (u : G) :
    (u.val : (F).completion) - 1 ∈ (F).completionIdeal 1 :=
  ((AlgFiltration.mem_completedGroupLikeSubgroup R (F) hΔ hε).mp u.property).sub_one_mem
    fun _ => mem_degreeFiltration_one_of_counit_eq_zero ℒ d.degree hpos

private theorem projection_groupLikeExp_symm (k : ℕ) (g : d.completedBCHGroup ℒ) :
    (F).projection k ((groupLikeExp d ℒ ((d.completedBCHExp ℒ).symm g)).val : (F).completion) =
      (truncatedBCHToUnits d ℒ k (CompletedGroup.projection k g) : U ⧸ (F).ideal (k + 1)) := by
  simp only [groupLikeExp, AlgFiltration.projection_completedExp, projection_completedLieToU,
    PositiveDegrees.completionProjection_completedBCHExp_symm]
  exact (coe_truncatedBCHToUnits d ℒ k (CompletedGroup.projection k g)).symm

/-- The canonical group homomorphism from the completed BCH group to the subgroup of completed
group-like units of the degree-completed enveloping algebra. -/
noncomputable def completedBCHToGroupLike : d.completedBCHGroup ℒ →* G where
  toFun g := groupLikeExp d ℒ ((d.completedBCHExp ℒ).symm g)
  map_one' := Subtype.ext <| Units.ext <| (F).completion_ext fun k => by
    simp only [projection_groupLikeExp_symm, map_one, Units.val_one, Subgroup.coe_one]
    exact congrArg Units.val (truncatedBCHToUnits d ℒ k).map_one
  map_mul' g h := Subtype.ext <| Units.ext <| (F).completion_ext fun k => by
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul, projection_groupLikeExp_symm]
    exact congrArg Units.val ((truncatedBCHToUnits d ℒ k).map_mul
      (CompletedGroup.projection k g) (CompletedGroup.projection k h))

/-- `completedBCHToGroupLike` sends a completed BCH element to the completed exponential of its
canonical Lie coordinate. -/
@[simp] theorem coe_completedBCHToGroupLike (g : d.completedBCHGroup ℒ) :
    ((completedBCHToGroupLike d ℒ g).val : (F).completion) =
      (F).completedExp ⟨completedLieToU d ℒ ((d.completedBCHExp ℒ).symm g),
        completedLieToU_mem_completionIdeal_one d ℒ _⟩ := (rfl)

/-- The order-`k` projection of `completedBCHToGroupLike` is `truncatedBCHToUnits` on the order-`k`
projection. -/
theorem projection_completedBCHToGroupLike (k : ℕ) (g : d.completedBCHGroup ℒ) :
    (F).projection k ((completedBCHToGroupLike d ℒ g).val : (F).completion) =
      (truncatedBCHToUnits d ℒ k (CompletedGroup.projection k g) : U ⧸ (F).ideal (k + 1)) :=
  projection_groupLikeExp_symm d ℒ k g

/-- Finite-order projections uniquely characterize `completedBCHToGroupLike`. -/
theorem completedBCHToGroupLike_unique (f : d.completedBCHGroup ℒ →* G)
    (hf : ∀ k g, (F).projection k ((f g).val : (F).completion) =
      (truncatedBCHToUnits d ℒ k (CompletedGroup.projection k g) : U ⧸ (F).ideal (k + 1))) :
    f = completedBCHToGroupLike d ℒ :=
  MonoidHom.ext fun g => Subtype.ext <| Units.ext <| (F).completion_ext fun k =>
    (hf k g).trans (projection_completedBCHToGroupLike d ℒ k g).symm

/-- `completedBCHToGroupLike` is injective without any freeness assumption on `L`. -/
theorem completedBCHToGroupLike_injective : Function.Injective (completedBCHToGroupLike d ℒ) := by
  let _ : Algebra ℚ R := ((Bialgebra.counitAlgHom R U : U →+* R).comp (algebraMap ℚ U)).toAlgebra
  intro g h hgh
  apply (d.completedBCHExp ℒ).symm.injective; apply completedLieToU_injective d ℒ
  have hlog := congrArg (fun u : G => (F).completedLog ⟨u.val, groupLike_sub_one_mem d ℒ u⟩) hgh
  simpa only [coe_completedBCHToGroupLike, AlgFiltration.completedLog_completedExp] using hlog

/-- Every completed group-like unit lies in the image of `completedBCHToGroupLike`. -/
theorem completedBCHToGroupLike_surjective :
    Function.Surjective (completedBCHToGroupLike d ℒ) := by
  let _ : Algebra ℚ R := ((Bialgebra.counitAlgHom R U : U →+* R).comp (algebraMap ℚ U)).toAlgebra
  intro u
  have hsub := groupLike_sub_one_mem d ℒ u
  have hprim := ((F).isCompletedPrimitive_completedLog_iff R hΔ hε ⟨u.val, hsub⟩).mpr
    ((AlgFiltration.mem_completedGroupLikeSubgroup R (F) hΔ hε).mp u.property)
  obtain ⟨x, hx⟩ := (mem_range_completedLieToU_iff_isCompletedPrimitive d ℒ _).mpr hprim
  refine ⟨d.completedBCHExp ℒ x, Subtype.ext <| Units.ext ?_⟩
  rw [coe_completedBCHToGroupLike, Equiv.symm_apply_apply]
  exact (congrArg (F).completedExp (Subtype.ext hx)).trans
    ((F).completedExp_completedLog ⟨u.val, hsub⟩)

/-- Canonical group isomorphism identifying `d.completedBCHGroup ℒ` with the subgroup of completed
group-like units of the degree-completed enveloping algebra. -/
noncomputable def completedBCHGroupLikeEquiv : d.completedBCHGroup ℒ ≃* G :=
  MulEquiv.ofBijective (completedBCHToGroupLike d ℒ)
    ⟨completedBCHToGroupLike_injective d ℒ, completedBCHToGroupLike_surjective d ℒ⟩

/-- The forward map of `completedBCHGroupLikeEquiv` is `completedBCHToGroupLike`. -/
@[simp] theorem completedBCHGroupLikeEquiv_apply (g : d.completedBCHGroup ℒ) :
    completedBCHGroupLikeEquiv d ℒ g = completedBCHToGroupLike d ℒ g := (rfl)

/-- `completedBCHGroupLikeEquiv` intertwines `completedBCHExp` with `completedExp` along
`completedLieToU`. -/
theorem coe_completedBCHGroupLikeEquiv_completedBCHExp (x : d.completedLie ℒ) :
    ((completedBCHGroupLikeEquiv d ℒ (d.completedBCHExp ℒ x)).val : (F).completion) =
      (F).completedExp ⟨completedLieToU d ℒ x, completedLieToU_mem_completionIdeal_one d ℒ x⟩ := by
  simp only [completedBCHGroupLikeEquiv_apply, coe_completedBCHToGroupLike, Equiv.symm_apply_apply]

/-- The inverse of `completedBCHGroupLikeEquiv` corresponds to `completedLog` under
`completedLieToU`. -/
@[simp] theorem completedLieToU_completedBCHGroupLikeEquiv_symm (u : G) :
    completedLieToU d ℒ ((d.completedBCHExp ℒ).symm ((completedBCHGroupLikeEquiv d ℒ).symm u)) =
      (F).completedLog ⟨(u.val : (F).completion),
        ((AlgFiltration.mem_completedGroupLikeSubgroup R (F) hΔ hε).mp u.property).sub_one_mem
          fun _ => mem_degreeFiltration_one_of_counit_eq_zero ℒ d.degree hpos⟩ := by
  have he := (completedBCHGroupLikeEquiv d ℒ).apply_symm_apply u
  have hlog := congrArg (fun v : G => (F).completedLog ⟨v.val, groupLike_sub_one_mem d ℒ v⟩) he
  simpa only [completedBCHGroupLikeEquiv_apply, coe_completedBCHToGroupLike,
    AlgFiltration.completedLog_completedExp] using hlog

end TauCeti.UniversalEnvelopingAlgebra
