/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.Topology.Algebra.Valued.WithVal
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Completion at a place

The completion of a field at a place carries the same normalized valuation and constant field
embedding. Its valuation ring is a complete discrete valuation ring, and a uniformizer of the
original field is still a uniformizer after completion. Completeness can be read through the
order filtration: a sequence whose terms agree to increasing order has a limit to which it agrees
to the same orders. In particular the completed valuation ring is complete for the adic topology
of its maximal ideal, hence a Henselian local ring. The steps of the filtration also describe the
topology: every neighbourhood of a point contains the coset of some step around it.

The inclusion identifies every finite interval of the order filtration with the corresponding
interval in the completion. In particular, completion does not change the residue field. These
identifications allow local calculations with finitely many coefficients to pass between the
field and its completion. No finiteness or perfectness of the residue field is assumed.

The `PlaceCompletionExtension` scope installs the single-place completion algebra structures
`F → F̂_P`, `𝒪_P → F̂_P`, and `𝒪_P → 𝒪̂_P` together with their `algebraMap` characterizations and
scalar towers, kept scoped to avoid global `Algebra` instance diamonds; the underlying generic
`R`-algebra `TauCeti.Place.completionScalarAlgebra` acts for any commutative ring `R` with
`[Algebra R F]`, and restricting constants leaves `completionEmbedding`,
`completionIntegersEmbedding`, and `completionPlace` unchanged
(`isScalarTower_restrictConstants_completion`, `completionPlace_restrictConstants`,
`integers_completionPlace_restrictConstants`, `completionIntegersEmbedding_restrictConstants`).

The underlying complete field and extension of the valuation are Mathlib's
`Valuation.Completion` and `Valued.valuedCompletion`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section I.7.
-/

public section

open UniformSpace Topology
open scoped WithZero

namespace TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- The completion of `F` for the valuation of `P`. -/
abbrev Completion := P.valuation.Completion

/-- The constants act on the completion through their embedding in `F`. -/
noncomputable instance instAlgebraCompletion : Algebra k P.Completion :=
  ((UniformSpace.Completion.coeRingHom.comp
    (WithVal.equiv P.valuation).symm.toRingHom).comp (algebraMap k F)).toAlgebra

/-- The canonical embedding of the field into its completion at `P`. -/
noncomputable def completionEmbedding : F →ₐ[k] P.Completion :=
  { UniformSpace.Completion.coeRingHom.comp (WithVal.equiv P.valuation).symm.toRingHom with
    commutes' _ := rfl }

/-- The canonical embedding is the uniform-space completion map on the valued field. -/
theorem completionEmbedding_apply (x : F) :
    P.completionEmbedding x =
      ((WithVal.toVal P.valuation x : WithVal P.valuation) : P.Completion) := (rfl)

/-- The embedding into the completion preserves the normalized valuation. -/
@[simp]
theorem valuation_completionEmbedding (x : F) :
    Valued.v (P.completionEmbedding x) = P.valuation x :=
  Valued.valuedCompletion_apply (WithVal.toVal P.valuation x)

/-- The original field is dense in its completion at `P`. -/
theorem denseRange_completionEmbedding : DenseRange P.completionEmbedding := by
  have h : (P.completionEmbedding : F → P.Completion) ∘ WithVal.ofVal =
      ((↑) : WithVal P.valuation → P.Completion) := by
    funext x
    exact congrArg ((↑) : WithVal P.valuation → P.Completion)
      (WithVal.toVal_ofVal P.valuation x)
  exact (h.symm ▸ UniformSpace.Completion.denseRange_coe).of_comp

/-- The extension of `P` to the completed field, with its original normalization. -/
noncomputable def completionPlace : Place k P.Completion where
  valuation := Valued.v
  valuation_surjective := fun γ ↦ by
    obtain ⟨x, rfl⟩ := P.valuation_surjective γ
    exact ⟨P.completionEmbedding x, P.valuation_completionEmbedding x⟩
  isTrivialOn := ⟨fun c hc ↦ by
    rw [← P.completionEmbedding.commutes c, valuation_completionEmbedding]
    exact P.isTrivialOn.eq_one c hc⟩

@[simp]
theorem completionPlace_valuation (x : P.Completion) :
    P.completionPlace.valuation x = Valued.v x := (rfl)

/-- The valuation of the completed place is the completed valuation `Valued.v`. -/
theorem completionPlace_valuation_eq : P.completionPlace.valuation = Valued.v :=
  Valuation.ext P.completionPlace_valuation

/-- Completion preserves the order of every function, including the junk value at zero. -/
@[simp]
theorem ord_completionEmbedding (x : F) :
    P.completionPlace.ord (P.completionEmbedding x) = P.ord x := by
  simp [ord_def]

/-- A uniformizer in the original field remains a uniformizer in the completion. -/
theorem isUniformizer_completionEmbedding_iff (x : F) :
    P.completionPlace.valuation.IsUniformizer (P.completionEmbedding x) ↔
      P.valuation.IsUniformizer x := by
  simp only [isUniformizer_iff_ord_eq_one, ord_completionEmbedding]

/-- The embedding preserves every step of the order filtration. -/
theorem completionEmbedding_mem_filtration_iff {a : ℤ} {x : F} :
    P.completionEmbedding x ∈ P.completionPlace.filtration a ↔ x ∈ P.filtration a := by
  simp only [mem_filtration_iff, completionPlace_valuation, valuation_completionEmbedding]

/-- The valuation ring of the completed field is complete for the induced uniform structure. -/
instance completeSpace_completionIntegers : CompleteSpace P.completionPlace.integers := by
  have h : (P.completionPlace.integers : Set P.Completion) =
      ((Valued.v (R := P.Completion)).valuationSubring : Set P.Completion) := by
    ext x
    simp only [SetLike.mem_coe, mem_integers_iff, completionPlace_valuation,
      Valuation.mem_valuationSubring_iff]
  exact (h.symm ▸ Valued.isClosed_valuationSubring P.Completion).completeSpace_coe

/-- Each step of the order filtration of the completed field is closed. -/
theorem isClosed_completionPlace_filtration (a : ℤ) :
    IsClosed (P.completionPlace.filtration a : Set P.Completion) := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq a
  convert Valued.isClosed_closedBall P.Completion
    (Valued.v.restrict (P.completionEmbedding s)) using 1
  ext x
  simp only [SetLike.mem_coe, mem_filtration_iff, completionPlace_valuation, Set.mem_ofPred_eq,
    Valuation.restrict_le_iff, valuation_completionEmbedding, P.valuation_eq_exp_neg_ord hs0, hs]

/-- Completeness of the completed field, read through the order filtration: if the terms of a
sequence agree to increasing order, `g n ≡ g m` to order `m` whenever `m ≤ n`, then some completed
function agrees with each term `g n` to order `n`. -/
theorem exists_forall_sub_mem_completionPlace_filtration {g : ℕ → P.Completion}
    (hg : ∀ ⦃m n : ℕ⦄, m ≤ n → g n - g m ∈ P.completionPlace.filtration m) :
    ∃ x : P.Completion, ∀ n : ℕ, x - g n ∈ P.completionPlace.filtration n := by
  have hcauchy : CauchySeq g := by
    refine (Valued.hasBasis_uniformity P.Completion ℤᵐ⁰).cauchySeq_iff.mpr fun γ _ ↦ ?_
    obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine ⟨n, fun m hm l hl ↦ ?_⟩
    have hdiff : g l - g m ∈ P.completionPlace.filtration n := by
      simpa using (P.completionPlace.filtration n).sub_mem (hg hl) (hg hm)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact (P.completionPlace.mem_filtration_iff.mp hdiff).trans_lt hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun n ↦ ?_⟩
  have hclosed := (P.isClosed_completionPlace_filtration n).preimage
    (continuous_id.sub (continuous_const (y := g n)))
  exact hclosed.mem_of_tendsto hx (Filter.eventually_ge_atTop n |>.mono fun m hm ↦ hg hm)

/-- The completed valuation ring is complete for the adic topology of its maximal ideal. In
particular it is a Henselian local ring (`TauCeti.IsAdicComplete.henselianLocalRing`). -/
instance isAdicComplete_completionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal P.completionPlace.integers)
      P.completionPlace.integers where
  toIsHausdorff := inferInstance
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      mem_maximalIdeal_pow_iff_coe_mem_filtration] at hf ⊢
    obtain ⟨x, hx⟩ := P.exists_forall_sub_mem_completionPlace_filtration
      (g := fun n ↦ (f n : P.Completion)) fun m n hmn ↦ by
        simpa using (P.completionPlace.filtration m).neg_mem (hf hmn)
    have hx0 : x ∈ P.completionPlace.integers := by
      have h := (P.completionPlace.filtration 0).add_mem (hx 0)
        (P.completionPlace.mem_filtration_zero_iff.mpr (f 0).property)
      simpa [P.completionPlace.mem_filtration_zero_iff] using h
    refine ⟨⟨x, hx0⟩, fun n ↦ ?_⟩
    simpa using (P.completionPlace.filtration n).neg_mem (hx n)

/-- A completed function can be approximated by a function in `F` to any prescribed order. -/
theorem exists_sub_completionEmbedding_mem_filtration (x : P.Completion) (b : ℤ) :
    ∃ y : F, x - P.completionEmbedding y ∈ P.completionPlace.filtration b := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq b
  have ht' : Valued.v.restrict (P.completionEmbedding t) ≠ 0 := by
    simp [ht0]
  have hU : {z : P.Completion | Valued.v (z - x) < WithZero.exp (-b)} ∈ 𝓝 x := by
    refine Valued.mem_nhds.mpr ⟨Units.mk0 _ ht', fun z hz ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Units.val_mk0] at hz ⊢
    rw [Valuation.restrict_lt_iff_lt_embedding] at hz
    simpa [P.valuation_eq_exp_neg_ord ht0, ht] using hz
  obtain ⟨y, hy⟩ := P.denseRange_completionEmbedding.mem_nhds hU
  refine ⟨y, ?_⟩
  rw [mem_filtration_iff, completionPlace_valuation, Valuation.map_sub_swap]
  exact hy.le

/-- Every neighbourhood of a point `x` of the completion `F̂_P` contains the coset of some step
of the filtration around `x`. -/
theorem exists_forall_sub_mem_completionPlace_filtration_mem {x : P.Completion}
    {U : Set P.Completion} (hU : U ∈ 𝓝 x) :
    ∃ b : ℤ, ∀ y, y - x ∈ P.completionPlace.filtration b → y ∈ U := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hU
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℤᵐ⁰, c ≠ 0 ∧ ∀ y, Valued.v (y - x) < c → y ∈ U :=
    ⟨MonoidWithZeroHom.ValueGroup₀.embedding γ.val, by simp,
      fun y hy ↦ hγ ((Valuation.restrict_lt_iff_lt_embedding _).2 hy)⟩
  refine ⟨1 - WithZero.log c, fun y hy ↦ hc y ?_⟩
  rw [mem_filtration_iff, completionPlace_valuation] at hy
  refine hy.trans_lt ?_
  conv_rhs => rw [← WithZero.exp_log hc0]
  exact WithZero.exp_lt_exp.2 (by omega)

/-- An element of the completed filtration has an approximation in the original filtration,
with error in any step; for a step below the given one, `0` already approximates. -/
theorem exists_filtration_sub_completionEmbedding_mem {a : ℤ} (b : ℤ)
    (x : P.completionPlace.filtration a) :
    ∃ y : P.filtration a,
      (x : P.Completion) - P.completionEmbedding y ∈ P.completionPlace.filtration b := by
  by_cases hab : a ≤ b
  swap
  · exact ⟨0, by simpa using P.completionPlace.filtration_antitone (not_le.mp hab).le x.property⟩
  obtain ⟨y, hy⟩ := P.exists_sub_completionEmbedding_mem_filtration x b
  have hya : P.completionEmbedding y ∈ P.completionPlace.filtration a := by
    have h := (P.completionPlace.filtration a).sub_mem x.property
      (P.completionPlace.filtration_antitone hab hy)
    simpa using h
  exact ⟨⟨y, P.completionEmbedding_mem_filtration_iff.mp hya⟩, hy⟩

/-- The inclusion of a step of the order filtration into its completed counterpart. -/
noncomputable def completionFiltrationMap (a : ℤ) :
    P.filtration a →ₗ[k] P.completionPlace.filtration a :=
  (P.completionEmbedding.toLinearMap.domRestrict (P.filtration a)).codRestrict
    (P.completionPlace.filtration a) (fun x ↦ P.completionEmbedding_mem_filtration_iff.mpr
        x.property)

@[simp]
theorem completionFiltrationMap_apply (a : ℤ) (x : P.filtration a) :
    (P.completionFiltrationMap a x : P.Completion) = P.completionEmbedding x := (rfl)

/-- Completion preserves every finite interval of the order filtration. The isomorphism is
induced by the canonical embedding, rather than by choices of representatives. -/
noncomputable def completionFiltrationQuotientEquiv (a b : ℤ) :
    (P.filtration a ⧸ (P.filtration b).submoduleOf (P.filtration a)) ≃ₗ[k]
      (P.completionPlace.filtration a ⧸
        (P.completionPlace.filtration b).submoduleOf (P.completionPlace.filtration a)) := by
  let f := P.completionFiltrationMap a
  let q := (P.filtration b).submoduleOf (P.filtration a)
  let q' := (P.completionPlace.filtration b).submoduleOf (P.completionPlace.filtration a)
  have hf : q ≤ q'.comap f := fun x hx ↦
    P.completionEmbedding_mem_filtration_iff.mpr hx
  refine LinearEquiv.ofBijective (q.mapQ q' f hf) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective q x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective q y
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at h
    apply (Submodule.Quotient.eq q).mpr
    -- Read membership in the relative submodule as membership of the underlying function.
    have h' : P.completionEmbedding ((x : F) - (y : F)) ∈
        P.completionPlace.filtration b := by
      simpa only [q', f, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, map_sub, completionFiltrationMap_apply, Submodule.coe_sub] using h
    exact P.completionEmbedding_mem_filtration_iff.mp h'
  · intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective q' x
    obtain ⟨y, hy⟩ := P.exists_filtration_sub_completionEmbedding_mem b x
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
    have h := (P.completionPlace.filtration b).neg_mem hy
    simpa only [q', f, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply, neg_sub,
      completionFiltrationMap_apply, Submodule.coe_sub] using h

/-- The filtration quotient equivalence sends the class of a function to the class of its
canonical image in the completion. -/
@[simp]
theorem completionFiltrationQuotientEquiv_apply_mk (a b : ℤ) (x : P.filtration a) :
    P.completionFiltrationQuotientEquiv a b (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.completionFiltrationMap a x) := (rfl)

/-- The canonical map of valuation rings induced by completion. -/
noncomputable def completionIntegersEmbedding : P.integers →ₐ[k] P.completionPlace.integers where
  toFun x := ⟨P.completionEmbedding x, by
    simpa only [mem_integers_iff, completionPlace_valuation, valuation_completionEmbedding]
      using x.property⟩
  map_zero' := Subtype.ext (map_zero P.completionEmbedding)
  map_one' := Subtype.ext (map_one P.completionEmbedding)
  map_add' x y := Subtype.ext (map_add P.completionEmbedding (x : F) (y : F))
  map_mul' x y := Subtype.ext (map_mul P.completionEmbedding (x : F) (y : F))
  commutes' c := Subtype.ext (by simp)

@[simp]
theorem completionIntegersEmbedding_apply (x : P.integers) :
    (P.completionIntegersEmbedding x : P.Completion) = P.completionEmbedding x := (rfl)

/-- Completion reflects units of the valuation ring. -/
instance isLocalHom_completionIntegersEmbedding : IsLocalHom P.completionIntegersEmbedding where
  map_nonunit x hx := by
    rw [P.isUnit_iff_valuation_eq_one]
    simpa only [P.completionPlace.isUnit_iff_valuation_eq_one, completionPlace_valuation,
      completionIntegersEmbedding_apply, valuation_completionEmbedding] using hx

/-- Completion induces an isomorphism of residue fields over the original constants. -/
noncomputable def residueFieldEquivCompletion : P.ResidueField ≃ₐ[k]
    P.completionPlace.ResidueField := by
  let f := IsLocalRing.ResidueField.mapAlgHom P.completionIntegersEmbedding
  refine AlgEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := P.completionPlace.integers) x
  have hx : (x : P.Completion) ∈ P.completionPlace.filtration 0 :=
    P.completionPlace.mem_filtration_zero_iff.mpr x.property
  obtain ⟨y, hy⟩ := P.exists_filtration_sub_completionEmbedding_mem 1 ⟨x, hx⟩
  let y' : P.integers := ⟨y, P.mem_filtration_zero_iff.mp y.property⟩
  refine ⟨IsLocalRing.residue P.integers y', ?_⟩
  rw [IsLocalRing.ResidueField.mapAlgHom_residue]
  apply (P.completionPlace.residue_eq_iff_sub_mem_filtration_one).mpr
  have h := (P.completionPlace.filtration 1).neg_mem hy
  simpa only [neg_sub, completionIntegersEmbedding_apply] using h

/-- The residue-field isomorphism commutes with reduction of integral functions. -/
@[simp]
theorem residueFieldEquivCompletion_apply_residue (x : P.integers) :
    P.residueFieldEquivCompletion (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue P.completionPlace.integers (P.completionIntegersEmbedding x) :=
  IsLocalRing.ResidueField.mapAlgHom_residue P.completionIntegersEmbedding x

/-- Reading the residue of a function regular at `P` back in `F_P` gives its value at `P`. -/
@[simp]
theorem residueFieldEquivCompletion_symm_residue_completionIntegersEmbedding (x : P.integers) :
    P.residueFieldEquivCompletion.symm
        (IsLocalRing.residue P.completionPlace.integers (P.completionIntegersEmbedding x)) =
      IsLocalRing.residue P.integers x := by
  rw [← residueFieldEquivCompletion_apply_residue, AlgEquiv.symm_apply_apply]

/-- Completing a place preserves its degree over the constants. -/
@[simp]
theorem degree_completionPlace : P.completionPlace.degree = P.degree := by
  simp only [degree_eq_finrank]
  exact P.residueFieldEquivCompletion.toLinearEquiv.finrank_eq.symm

section ScopedInstances

/-- For a scalar ring `R` acting on `F`, the `R`-algebra structure on `P.Completion` whose scalar
multiplication matches `UniformSpace.Completion.instSMul`. Marked `@[expose]` so downstream modules
retain definitional equality between its `SMul` projection and `UniformSpace.Completion.instSMul`
in `IsScalarTower` and tensor-product instances. -/
@[expose, instance_reducible]
noncomputable def completionScalarAlgebra (R : Type*) [CommRing R] [Algebra R F] :
    Algebra R P.Completion :=
  haveI := WithVal.uniformContinuousConstSMul_of_isScalarTower R P.valuation
  UniformSpace.Completion.algebra (WithVal P.valuation) R

/-- The `R`-algebra map into `P.Completion` factors through `P.completionEmbedding`. -/
@[simp]
theorem algebraMap_completionScalarAlgebra (R : Type*) [CommRing R] [Algebra R F] (r : R) :
    letI := P.completionScalarAlgebra R
    algebraMap R P.Completion r = P.completionEmbedding (algebraMap R F r) := by
  let _ := P.completionScalarAlgebra R
  rw [UniformSpace.Completion.algebraMap_def, WithVal.algebraMap_right_apply,
    P.completionEmbedding_apply]

/-- The `F`-algebra structure on `F̂_P` whose scalar multiplication matches
`UniformSpace.Completion.instSMul`. Installed in the `PlaceCompletionExtension` scope. Marked
`@[expose]` so downstream modules retain definitional equality between its `SMul` projection and
`UniformSpace.Completion.instSMul` in `IsScalarTower` and tensor-product instances. -/
@[expose, instance_reducible]
noncomputable def completionAlgebra : Algebra F P.Completion :=
  P.completionScalarAlgebra F

/-- The `𝒪_P`-algebra structure on `F̂_P` whose scalar multiplication matches
`UniformSpace.Completion.instSMul`. Installed in the `PlaceCompletionExtension` scope. Marked
`@[expose]` so downstream modules retain definitional equality between its `SMul` projection and
`UniformSpace.Completion.instSMul` in `IsScalarTower` and tensor-product instances. -/
@[expose, instance_reducible]
noncomputable def completionIntegersFieldAlgebra : Algebra P.integers P.Completion :=
  P.completionScalarAlgebra P.integers

/-- The valuation ring `𝒪_P` acts on its completion `𝒪̂_P` through
`TauCeti.Place.completionIntegersEmbedding`. Installed in the `PlaceCompletionExtension` scope. -/
@[instance_reducible]
noncomputable def completionIntegersAlgebra :
    Algebra P.integers P.completionPlace.integers :=
  P.completionIntegersEmbedding.toRingHom.toAlgebra

scoped[PlaceCompletionExtension] attribute [instance]
  TauCeti.Place.completionAlgebra
  TauCeti.Place.completionIntegersFieldAlgebra
  TauCeti.Place.completionIntegersAlgebra

open scoped PlaceCompletionExtension

/-- The scoped `F`-algebra structure on `F̂_P` acts via `TauCeti.Place.completionEmbedding`. -/
theorem algebraMap_completion (x : F) :
    algebraMap F P.Completion x = P.completionEmbedding x := by
  simpa only [Algebra.algebraMap_self_apply] using P.algebraMap_completionScalarAlgebra F x

/-- The scoped `𝒪_P`-algebra structure on `F̂_P` acts via `TauCeti.Place.completionEmbedding`. -/
theorem algebraMap_completionIntegersFieldAlgebra (r : P.integers) :
    algebraMap P.integers P.Completion r = P.completionEmbedding r := by
  simpa only [ValuationSubring.algebraMap_apply] using
    P.algebraMap_completionScalarAlgebra P.integers r

/-- The scoped `𝒪_P`-algebra structure on `𝒪̂_P` acts via
`TauCeti.Place.completionIntegersEmbedding`. -/
@[simp]
theorem algebraMap_completionIntegersAlgebra (x : P.integers) :
    algebraMap P.integers P.completionPlace.integers x = P.completionIntegersEmbedding x :=
  (rfl)

/-- The scalar tower `𝒪_P → F → F̂_P`. Installed in the `PlaceCompletionExtension` scope. -/
theorem completionIntegersFieldIsScalarTower :
    IsScalarTower P.integers F P.Completion :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [algebraMap_completionIntegersFieldAlgebra, algebraMap_completion,
      ValuationSubring.algebraMap_apply]

/-- The scalar tower `𝒪_P → 𝒪̂_P → F̂_P`. Installed in the `PlaceCompletionExtension` scope. -/
theorem completionIntegersIsScalarTower :
    IsScalarTower P.integers P.completionPlace.integers P.Completion :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [algebraMap_completionIntegersFieldAlgebra, ValuationSubring.algebraMap_apply,
      algebraMap_completionIntegersAlgebra, P.completionIntegersEmbedding_apply]

scoped[PlaceCompletionExtension] attribute [instance]
  TauCeti.Place.completionIntegersFieldIsScalarTower
  TauCeti.Place.completionIntegersIsScalarTower

end ScopedInstances

section RestrictConstants

variable {k k' F' : Type*} [Field k] [Field k'] [Field F']
  [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']

/-- Restricting the constant field of `P'` does not change `completionEmbedding`. -/
@[simp]
theorem completionEmbedding_restrictConstants (P' : Place k' F') (x : F') :
    (P'.restrictConstants k).completionEmbedding x = P'.completionEmbedding x := by
  rw [completionEmbedding_apply, completionEmbedding_apply]

variable (k) in
/-- The canonical constant-field action on `P'.Completion` (from `P'.restrictConstants k`)
factors through `k → k' → P'.Completion`. -/
theorem isScalarTower_restrictConstants_completion (P' : Place k' F') :
    letI := (P'.restrictConstants k).instAlgebraCompletion
    @IsScalarTower k k' P'.Completion Algebra.toSMul P'.instAlgebraCompletion.toSMul
      (P'.restrictConstants k).instAlgebraCompletion.toSMul := by
  let _ := (P'.restrictConstants k).instAlgebraCompletion
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [← (P'.restrictConstants k).completionEmbedding.commutes c,
    ← P'.completionEmbedding.commutes (algebraMap k k' c),
    completionEmbedding_restrictConstants, IsScalarTower.algebraMap_apply k k' F']

/-- Restricting the constant field of `P'` commutes with `completionPlace` under the induced
scalar tower `k → k' → P'.Completion`. -/
@[simp]
theorem completionPlace_restrictConstants (P' : Place k' F') :
    letI := (P'.restrictConstants k).instAlgebraCompletion
    haveI := P'.isScalarTower_restrictConstants_completion k
    (P'.restrictConstants k).completionPlace =
      @Place.restrictConstants k' P'.Completion _ _ P'.instAlgebraCompletion
        k _ _ (P'.restrictConstants k).instAlgebraCompletion this P'.completionPlace := by
  ext x
  simp

/-- Restricting the constant field of `P'` does not change `P'.completionPlace.integers`. -/
theorem integers_completionPlace_restrictConstants (P' : Place k' F') :
    (P'.restrictConstants k).completionPlace.integers = P'.completionPlace.integers := by
  let _ := (P'.restrictConstants k).instAlgebraCompletion
  have := P'.isScalarTower_restrictConstants_completion k
  rw [completionPlace_restrictConstants, integers_restrictConstants]

/-- Restricting the constant field of `P'` commutes with `completionIntegersEmbedding` under the
canonical identifications of valuation rings. -/
theorem completionIntegersEmbedding_restrictConstants (P' : Place k' F') :
    (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        (integers_completionPlace_restrictConstants (k := k) P')) :
        (P'.restrictConstants k).completionPlace.integers →+* P'.completionPlace.integers).comp
        (P'.restrictConstants k).completionIntegersEmbedding.toRingHom =
      P'.completionIntegersEmbedding.toRingHom.comp
        (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
          (integers_restrictConstants (k := k) P')) :
          (P'.restrictConstants k).integers →+* P'.integers) := by
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom,
    AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_coe,
    RingEquiv.coe_subringCongr_apply, completionIntegersEmbedding_apply,
    completionIntegersEmbedding_apply, RingEquiv.coe_subringCongr_apply,
    completionEmbedding_restrictConstants]

/-- Pointwise form of `completionIntegersEmbedding_restrictConstants`. -/
@[simp]
theorem completionIntegersEmbedding_restrictConstants_apply (P' : Place k' F')
    (x : (P'.restrictConstants k).integers) :
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        (integers_completionPlace_restrictConstants (k := k) P'))
        ((P'.restrictConstants k).completionIntegersEmbedding x) =
      P'.completionIntegersEmbedding
        (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
          (integers_restrictConstants (k := k) P')) x) :=
  RingHom.congr_fun (completionIntegersEmbedding_restrictConstants P') x

end RestrictConstants

end TauCeti.Place
