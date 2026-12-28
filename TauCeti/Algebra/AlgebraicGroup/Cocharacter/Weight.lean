/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Order.Int.LeastGreatest
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The weight filtration of a cocharacter

A cocharacter with coordinate map `l : H →ₐc[R] LaurentPolynomial R` grades each right
`H`-comodule `V` by the integers. Identifying Laurent polynomials with the group algebra of
`Multiplicative ℤ`, the spaces `Vₙ` (`BialgHom.cocharacterWeightSpace`) specialize
`TauCeti.DiagonalizableGroup.weightSpace` to the corestriction along `l`.
A vector `v` has weight `n` precisely when its coaction restricts to `v ⊗ Tⁿ`
(`BialgHom.mem_cocharacterWeightSpace`), so a point of the multiplicative group acts on
`v` by its `n`-th power (`BialgHom.endOfPoint_tmul_of_mem_cocharacterWeightSpace`). For the
universal point this characterizes the weight
(`BialgHom.mem_cocharacterWeightSpace_iff_endOfPoint`).
The projection `pₙ` (`BialgHom.cocharacterWeightProj`) extracts the coefficient of `Tⁿ` from
the restricted coaction (`BialgHom.cocharacterWeightProj_apply`). The projections are
orthogonal idempotents, and `V` is the internal direct sum of the `Vₙ`
(`BialgHom.isInternal_cocharacterWeightSpace`).

The decreasing filtration `Fᵃ V` (`BialgHom.weightFiltration`) is the sum of the `Vₙ` for
`n ≥ a`. It consists of the vectors whose lower components vanish
(`BialgHom.mem_weightFiltration_iff`), and it is all of `V` exactly when no weight of `V` is below
`a` (`BialgHom.weightFiltration_eq_top_iff`). A nonzero vector lies in `Fⁿ V` for its lowest weight
`n` (`BialgHom.exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration`). On `Fᵃ V` the kernel
of `pₐ` is `F^(a+1) V`
(`BialgHom.cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration`).

To test stability under a subgroup one needs to decompose coaction tensors as well as
vectors. Both are finite sums of their weight components in the `V` factor
(`BialgHom.eventually_sum_cocharacterWeightProj` and
`BialgHom.eventually_sum_cocharacterWeightProj_rTensor`), even if infinitely many weights
occur in `V`. All results hold for bialgebras over commutative semirings.

A morphism of comodules `f : V → W` commutes with the projections
(`BialgHom.map_cocharacterWeightProj`), so it induces linear maps `Fᵃ V → Fᵃ W`
(`BialgHom.weightFiltrationMap`), functorial in `f`. Their exactness is proved in
`TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact`.

For a homomorphism of groups `K → G` and a cocharacter of `K`, the weight projections, weight
spaces and filtration of a representation of `G` restricted to `K` are those of the composite
cocharacter (`BialgHom.cocharacterWeightProj_corestrict`,
`BialgHom.cocharacterWeightSpace_corestrict` and `BialgHom.weightFiltration_corestrict`).

## References

* SGA 3, Exposé I, Proposition 4.7.3 (revised edition, p. 31), for the correspondence
  between representations of a diagonalizable group and graded modules over a ring.
* J. S. Milne, *Algebraic Groups*, corrected printing (2022), p. 550, for the decreasing
  filtration attached to a cocharacter over a field.
-/

public section

open WithConv TauCeti TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- The space of vectors on which the cocharacter acts by the character `t ↦ tⁿ`. -/
noncomputable def cocharacterWeightSpace (n : ℤ) : Submodule R V :=
  weightSpace V ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
    (Multiplicative.ofAdd n)

/-- The cocharacter weight space as a weight space for the group algebra of integers. -/
theorem cocharacterWeightSpace_def (n : ℤ) :
    l.cocharacterWeightSpace V n = weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n) :=
  (rfl)

-- The diagonalizable-group action and projection lemmas take membership in the group
-- algebra weight space. Keep that conversion here, leaving the Laurent equation as the
-- public membership test.
variable {V} in
private theorem mem_cocharacterWeightSpace_iff_mem_weightSpace {n : ℤ} {v : V} :
    v ∈ l.cocharacterWeightSpace V n ↔ v ∈ weightSpace V
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
      (Multiplicative.ofAdd n) := by
  rw [cocharacterWeightSpace_def]

variable {V} in
/-- A vector has weight `n` exactly when its coaction restricts along `l` to `v ⊗ Tⁿ`. -/
@[simp]
theorem mem_cocharacterWeightSpace {n : ℤ} {v : V} :
    v ∈ l.cocharacterWeightSpace V n ↔
      TensorProduct.map LinearMap.id l.toLinearMap (Comodule.coact v) =
        v ⊗ₜ[R] LaurentPolynomial.T n := by
  -- Cancel the change from Laurent polynomials to the group algebra in the second factor.
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  have he : (e.toBialgHom.comp l).toCoalgHom.toLinearMap =
      e.toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ l.toLinearMap := by
    ext h
    simp
  rw [mem_cocharacterWeightSpace_iff_mem_weightSpace, mem_weightSpace, he,
    ← LinearMap.lTensor_map,
    ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]
  apply (e.toAlgEquiv.toLinearEquiv.lTensor V).injective.eq_iff'
  simp only [LinearEquiv.lTensor_tmul, AlgEquiv.coe_toLinearEquiv, BialgEquiv.coe_toAlgEquiv,
    LaurentPolynomial.T, e, AddMonoidAlgebra.toMultiplicativeBialgEquiv_single]

variable {V} in
/-- A point `f` of the multiplicative group acts through `l` on a vector of weight `n` by
multiplication by `f(Tⁿ)`. -/
theorem endOfPoint_tmul_of_mem_cocharacterWeightSpace {A : Type*} [CommSemiring A] [Algebra R A]
    (f : LaurentPolynomial R →ₐ[R] A) (a : A) {n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) :
    Comodule.endOfPoint V (f.comp l.toAlgHom) (a ⊗ₜ[R] v) =
      (a * f (LaurentPolynomial.T n)) ⊗ₜ[R] v := by
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ
  have hcomp : (f.comp e.symm.toAlgEquiv.toAlgHom).comp
      ((e.toBialgHom.comp l) : H →ₐ[R] MonoidAlgebra R (Multiplicative ℤ)) = f.comp l.toAlgHom := by
    ext x : 1
    simp
  have h := endOfPoint_tmul_of_mem_weightSpace V (e.toBialgHom.comp l)
    (f.comp e.symm.toAlgEquiv.toAlgHom) a (l.mem_cocharacterWeightSpace_iff_mem_weightSpace.mp hv)
  rw [hcomp] at h
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, BialgEquiv.coe_toAlgEquiv, e,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single, toAdd_ofAdd,
    LaurentPolynomial.T] using h

variable {V} in
/-- A vector has weight `n` exactly when the point `l` of `G` acts on it by `Tⁿ`. -/
theorem mem_cocharacterWeightSpace_iff_endOfPoint {n : ℤ} {v : V} :
    v ∈ l.cocharacterWeightSpace V n ↔
      Comodule.endOfPoint V l.toAlgHom (1 ⊗ₜ[R] v) = LaurentPolynomial.T n ⊗ₜ[R] v := by
  have hl : l.toAlgHom.toLinearMap = l.toLinearMap := BialgHom.toAlgHom_toLinearMap l
  rw [mem_cocharacterWeightSpace, Comodule.endOfPoint_tmul, one_smul, LinearMap.lTensor_def,
    hl, ← (TensorProduct.comm R V (LaurentPolynomial R)).injective.eq_iff, TensorProduct.comm_tmul]

/-- The projection onto the weight `n` summand, by extraction of the Laurent coefficient. -/
noncomputable def cocharacterWeightProj (n : ℤ) : Module.End R V :=
  Comodule.convolutionAction
    (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom.convPrecomp
      (toConv (Comodule.monoidCoeff R (Multiplicative ℤ) (Multiplicative.ofAdd n))))

/-- The weight projection is the convolution action of the pulled-back coefficient functional. -/
theorem cocharacterWeightProj_def (n : ℤ) :
    l.cocharacterWeightProj V n = Comodule.convolutionAction
      (((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
        l).toCoalgHom.convPrecomp
        (toConv (Comodule.monoidCoeff R (Multiplicative ℤ) (Multiplicative.ofAdd n)))) :=
  (rfl)

/-- The decreasing filtration of `V` defined by `l`, with `Fᵃ V = ∑_{n ≥ a} Vₙ`. -/
noncomputable def weightFiltration (a : ℤ) : Submodule R V :=
  ⨆ n ≥ a, l.cocharacterWeightSpace V n

/-- The filtration step at `a` is the supremum of the weight spaces of weights at least `a`. -/
theorem weightFiltration_def (a : ℤ) :
    l.weightFiltration V a = ⨆ n ≥ a, l.cocharacterWeightSpace V n :=
  (rfl)

/-- The weight-`b` space lies in every filtration step at or below `b`. -/
theorem cocharacterWeightSpace_le_weightFiltration {a b : ℤ} (h : a ≤ b) :
    l.cocharacterWeightSpace V b ≤ l.weightFiltration V a := by
  rw [weightFiltration_def]
  exact le_iSup₂_of_le b h le_rfl

/-- The filtration decreases as the cutoff increases. -/
theorem weightFiltration_antitone : Antitone (l.weightFiltration V) := by
  intro a b hab
  rw [weightFiltration_def l V b]
  exact iSup₂_le fun _ h ↦ l.cocharacterWeightSpace_le_weightFiltration V (hab.trans h)

/-- A comodule is the internal direct sum of its cocharacter weight spaces. -/
theorem isInternal_cocharacterWeightSpace :
    DirectSum.IsInternal (l.cocharacterWeightSpace V) := by
  refine DirectSum.IsInternal.comp_equiv ?_ Multiplicative.ofAdd
  -- The weight decomposition is stated with classical decidable equality on the characters.
  convert isInternal_weightSpace V
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom

/-- The cocharacter weight spaces span the whole comodule. -/
@[simp]
theorem iSup_cocharacterWeightSpace_eq_top : ⨆ n, l.cocharacterWeightSpace V n = ⊤ :=
  (l.isInternal_cocharacterWeightSpace V).submodule_iSup_eq_top

/-- The image of the weight-`a` projection is the whole weight-`a` space. -/
@[simp]
theorem range_cocharacterWeightProj (a : ℤ) :
    LinearMap.range (l.cocharacterWeightProj V a) = l.cocharacterWeightSpace V a := by
  rw [cocharacterWeightProj_def, cocharacterWeightSpace_def,
    range_convolutionAction_convPrecomp_monoidCoeff]

/-- Tensors with equal weight components in the first factor coincide. -/
theorem eq_of_forall_rTensor_cocharacterWeightProj_eq {N : Type*}
    [AddCommMonoid N] [Module R N] {y y' : V ⊗[R] N}
    (h : ∀ i, (l.cocharacterWeightProj V i).rTensor N y =
      (l.cocharacterWeightProj V i).rTensor N y') : y = y' := by
  refine eq_of_forall_rTensor_convolutionAction_eq
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom fun x ↦ ?_
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [← cocharacterWeightProj_def]
  exact h i

variable {V}

/-- Extract the coefficient of `Tⁿ` in the second factor of the restricted coaction.
This is a rewrite rule for computing a projection from the coaction. -/
theorem cocharacterWeightProj_apply (n : ℤ) (v : V) :
    l.cocharacterWeightProj V n v =
      LinearMap.tensorComponent (LaurentPolynomial.lcoeff R n)
        (TensorProduct.map LinearMap.id l.toLinearMap (Comodule.coact v)) := by
  rw [cocharacterWeightProj_def, Comodule.convolutionAction_apply,
    LinearMap.tensorComponent_map, LinearMap.id_apply]
  -- Compare the two coefficient functionals on H after relabelling the exponents.
  congr 2
  ext h
  simp [AddMonoidAlgebra.coeff_toMultiplicativeBialgEquiv_apply,
    Finsupp.mapDomain_apply_of_injective Multiplicative.ofAdd.injective]

omit [Comodule R H V] in
/-- The counit of the weight-`n` component of a function `h` is the coefficient of `Tⁿ` in the
restriction of `h` to the cocharacter. -/
theorem counit_comp_cocharacterWeightProj_self (n : ℤ) :
    Coalgebra.counit ∘ₗ l.cocharacterWeightProj H n =
      LaurentPolynomial.lcoeff R n ∘ₗ l.toLinearMap := by
  ext h
  rw [LinearMap.comp_apply, cocharacterWeightProj_apply, LinearMap.tensorComponent_map,
    LinearMap.id_apply, ← Comodule.coactComponent_apply, ← LinearMap.apply_matrixCoefficient,
    Comodule.matrixCoefficient_counit_self]

/-- The weight-`a` projection takes values in the weight-`a` space. -/
theorem cocharacterWeightProj_mem (a : ℤ) (v : V) :
    l.cocharacterWeightProj V a v ∈ l.cocharacterWeightSpace V a := by
  apply l.mem_cocharacterWeightSpace_iff_mem_weightSpace.mpr
  rw [cocharacterWeightProj_def]
  exact convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace _ _ _

/-- The projected vector coacts by `Tᵃ` after restriction. This is the simp normal form
of `cocharacterWeightProj_mem`. -/
@[simp]
theorem map_coact_cocharacterWeightProj (a : ℤ) (v : V) :
    TensorProduct.map LinearMap.id (l.toCoalgHom : H →ₗ[R] LaurentPolynomial R)
        (Comodule.coact (l.cocharacterWeightProj V a v)) =
      l.cocharacterWeightProj V a v ⊗ₜ[R] LaurentPolynomial.T a := by
  rw [← CoalgHom.toLinearMap_eq_ofClass]
  exact l.mem_cocharacterWeightSpace.mp (l.cocharacterWeightProj_mem a v)

/-- The weight-`a` projection fixes the weight-`a` space pointwise. -/
theorem cocharacterWeightProj_of_mem {a : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V a) :
    l.cocharacterWeightProj V a v = v := by
  rw [cocharacterWeightProj_def]
  exact convolutionAction_convPrecomp_monoidCoeff_of_mem
    (l.mem_cocharacterWeightSpace_iff_mem_weightSpace.mp hv)

/-- The weight-`a` projection vanishes on each other weight space. -/
theorem cocharacterWeightProj_of_mem_of_ne {a b : ℤ} (h : a ≠ b) {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V b) : l.cocharacterWeightProj V a v = 0 := by
  rw [cocharacterWeightProj_def]
  exact convolutionAction_convPrecomp_monoidCoeff_of_mem_of_ne
    (Multiplicative.ofAdd.injective.ne h) (l.mem_cocharacterWeightSpace_iff_mem_weightSpace.mp hv)

/-- If the cocharacter acts on all of `V` through `t ↦ tᵃ`, then no other weight occurs. -/
theorem cocharacterWeightSpace_eq_bot_of_eq_top {a b : ℤ} (h : l.cocharacterWeightSpace V a = ⊤)
    (hb : b ≠ a) : l.cocharacterWeightSpace V b = ⊥ := by
  rw [cocharacterWeightSpace_def] at h ⊢
  exact weightSpace_eq_bot_of_eq_top h (Multiplicative.ofAdd.injective.ne hb)

/-- If the cocharacter acts on a nontrivial `V` through `t ↦ tᵃ`, then `a` is the only weight
through which it acts on all of `V`. -/
theorem cocharacterWeightSpace_eq_top_iff_of_eq_top [Nontrivial V] {a b : ℤ}
    (h : l.cocharacterWeightSpace V a = ⊤) : l.cocharacterWeightSpace V b = ⊤ ↔ b = a := by
  rw [cocharacterWeightSpace_def] at h ⊢
  rw [weightSpace_eq_top_iff_of_eq_top h, Multiplicative.ofAdd.injective.eq_iff]

/-- Projecting twice to the same weight has the same effect as projecting once. -/
@[simp]
theorem cocharacterWeightProj_cocharacterWeightProj_self (a : ℤ) (v : V) :
    l.cocharacterWeightProj V a (l.cocharacterWeightProj V a v) = l.cocharacterWeightProj V a v :=
  l.cocharacterWeightProj_of_mem (l.cocharacterWeightProj_mem a v)

/-- Successive projections to distinct weights vanish. -/
@[simp]
theorem cocharacterWeightProj_cocharacterWeightProj_of_ne {a b : ℤ} (h : a ≠ b) (v : V) :
    l.cocharacterWeightProj V a (l.cocharacterWeightProj V b v) = 0 :=
  l.cocharacterWeightProj_of_mem_of_ne h (l.cocharacterWeightProj_mem b v)

/-- To prove an additive property on a filtration step, it suffices to check vectors of
each weight in the step. -/
@[elab_as_elim]
theorem weightFiltration_induction_on {a : ℤ} {v : V} {motive : V → Prop}
    (hv : v ∈ l.weightFiltration V a)
    (mem : ∀ i ≥ a, ∀ v ∈ l.cocharacterWeightSpace V i, motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive v := by
  rw [weightFiltration_def, iSup_subtype'] at hv
  exact Submodule.iSup_induction _ (motive := motive) hv (fun i ↦ mem i i.property)
    (mem a le_rfl 0 (Submodule.zero_mem _)) add

open Filter in
/-- A vector is the sum of its weight components on any sufficiently large finite index set. -/
theorem eventually_sum_cocharacterWeightProj (v : V) :
    ∀ᶠ s : Finset ℤ in atTop, ∑ i ∈ s, l.cocharacterWeightProj V i v = v := by
  let π := ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l).toCoalgHom
  let : Comodule R (MonoidAlgebra R (Multiplicative ℤ)) V := Comodule.Corestrict π
  let d := Comodule.weightDecomposition R (Multiplicative ℤ) V v
  -- Relabel the support of the weight decomposition by additive integers.
  filter_upwards [eventually_ge_atTop (d.support.map Multiplicative.ofAdd.symm.toEmbedding)]
    with s hs
  have hsub := Finset.map_symm_subset.mp hs
  have h := Comodule.weightDecomposition_sum (R := R) (G := Multiplicative ℤ) v
  rw [Finsupp.sum_of_support_subset d hsub _ (fun _ _ ↦ rfl), Finset.sum_map] at h
  simpa only [cocharacterWeightProj_def, convolutionAction_convPrecomp_monoidCoeff, d, π,
    Comodule.weightDecomposition_apply, Equiv.coe_toEmbedding] using h

open Filter in
/-- A tensor is a finite sum of its weight components on the left. All sufficiently large
finite index sets give the same sum, even when the representation has infinitely many weights. -/
theorem eventually_sum_cocharacterWeightProj_rTensor {N : Type*}
    [AddCommMonoid N] [Module R N] (y : V ⊗[R] N) :
    ∀ᶠ s : Finset ℤ in atTop, ∑ n ∈ s, (l.cocharacterWeightProj V n).rTensor N y = y := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s hs ht
    simp only [map_add, Finset.sum_add_distrib, hs, ht]
  | tmul v x =>
    filter_upwards [l.eventually_sum_cocharacterWeightProj v] with s hs
    simp only [LinearMap.rTensor_tmul, ← TensorProduct.sum_tmul, hs]

/-- Projecting the first factor to weight `a` gives a tensor in the image of `S ⊗ N → V ⊗ N`
whenever `S` contains the weight-`a` space. This does not require flatness of `N`. -/
theorem rTensor_cocharacterWeightProj_mem_range {N : Type*}
    [AddCommMonoid N] [Module R N] {a : ℤ} {S : Submodule R V}
    (h : l.cocharacterWeightSpace V a ≤ S) (y : V ⊗[R] N) :
    (l.cocharacterWeightProj V a).rTensor N y ∈ LinearMap.range (S.subtype.rTensor N) := by
  refine ⟨((l.cocharacterWeightProj V a).codRestrict S
    (fun v ↦ h (l.cocharacterWeightProj_mem a v))).rTensor N y, ?_⟩
  rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict]

/-- A vector belongs to the step at `a` exactly when its lower components vanish.
Over a ring this follows from the projector description of the grading in SGA 3, Exposé I,
§4.7, just before Proposition 4.7.3, with character group `ℤ`. -/
theorem mem_weightFiltration_iff {a : ℤ} {v : V} :
    v ∈ l.weightFiltration V a ↔ ∀ i < a, l.cocharacterWeightProj V i v = 0 := by
  constructor
  · intro hv i hi
    refine l.weightFiltration_induction_on hv ?_ ?_
    · exact fun j hj _ hjv ↦ l.cocharacterWeightProj_of_mem_of_ne (hi.trans_le hj).ne hjv
    · intro v w hv hw
      rw [map_add, hv, hw, zero_add]
  · intro h
    obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj v).exists
    rw [← hs]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rcases le_or_gt a i with hi | hi
    · exact l.cocharacterWeightSpace_le_weightFiltration V hi (l.cocharacterWeightProj_mem i v)
    · rw [h i hi]
      exact Submodule.zero_mem _

/-- A nonzero vector of weight `n` lies in the step at `a` of the weight filtration only if
`a ≤ n`. -/
theorem le_of_mem_cocharacterWeightSpace_of_mem_weightFiltration_of_ne_zero {a n : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V n) (hva : v ∈ l.weightFiltration V a) (hv₀ : v ≠ 0) :
    a ≤ n := by
  by_contra! hn
  exact hv₀ ((l.cocharacterWeightProj_of_mem hv).symm.trans
    (l.mem_weightFiltration_iff.mp hva n hn))

/-- The step at `a` of the weight filtration is the whole representation exactly when every weight
of the representation is at least `a`. -/
theorem weightFiltration_eq_top_iff {a : ℤ} :
    l.weightFiltration V a = ⊤ ↔ ∀ n, l.cocharacterWeightSpace V n ≠ ⊥ → a ≤ n := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact l.le_of_mem_cocharacterWeightSpace_of_mem_weightFiltration_of_ne_zero hv
      (h ▸ Submodule.mem_top) hv₀
  · rw [eq_top_iff, ← l.iSup_cocharacterWeightSpace_eq_top V]
    refine iSup_le fun n ↦ ?_
    by_cases hn : l.cocharacterWeightSpace V n = ⊥
    · exact hn.trans_le bot_le
    · exact l.cocharacterWeightSpace_le_weightFiltration V (h n hn)

/-- **A nonzero vector has a lowest weight**: a weight `n` at which its component is nonzero, such
that it lies in the filtration step at `n`. -/
theorem exists_cocharacterWeightProj_ne_zero_and_mem_weightFiltration {v : V} (hv : v ≠ 0) :
    ∃ n, l.cocharacterWeightProj V n v ≠ 0 ∧ v ∈ l.weightFiltration V n := by
  obtain ⟨s, hs⟩ := (l.eventually_sum_cocharacterWeightProj v).exists
  have hsupp (m : ℤ) (hm : l.cocharacterWeightProj V m v ≠ 0) : m ∈ s := by
    by_contra hms
    refine hm ?_
    rw [← hs, map_sum]
    exact Finset.sum_eq_zero fun a ha ↦
      l.cocharacterWeightProj_cocharacterWeightProj_of_ne (ne_of_mem_of_not_mem ha hms).symm v
  obtain ⟨m, hm⟩ : ∃ m, l.cocharacterWeightProj V m v ≠ 0 := by
    by_contra! h
    exact hv (by rw [← hs]; exact Finset.sum_eq_zero fun a _ ↦ h a)
  obtain ⟨b, hb⟩ := s.bddBelow
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd
    (P := fun m ↦ l.cocharacterWeightProj V m v ≠ 0) ⟨b, fun m hm ↦ hb (hsupp m hm)⟩ ⟨m, hm⟩
  exact ⟨n, hn, l.mem_weightFiltration_iff.mpr fun m hm ↦ by_contra fun h ↦ (hmin m h).not_gt hm⟩

/-- Every element of a filtration step is the sum of its weight `a` component and a vector
in the next step. -/
theorem exists_eq_cocharacterWeightProj_add {a : ℤ} {v : V} (hv : v ∈ l.weightFiltration V a) :
    ∃ w ∈ l.weightFiltration V (a + 1), v = l.cocharacterWeightProj V a v + w := by
  refine l.weightFiltration_induction_on hv ?_ ?_
  · intro i hi v hv
    rcases hi.eq_or_lt with rfl | h
    · exact ⟨0, Submodule.zero_mem _, by rw [l.cocharacterWeightProj_of_mem hv, add_zero]⟩
    · exact ⟨v, l.cocharacterWeightSpace_le_weightFiltration V (Int.add_one_le_iff.mpr h) hv,
        by rw [l.cocharacterWeightProj_of_mem_of_ne h.ne hv, zero_add]⟩
  · intro x y hx hy
    obtain ⟨w, hw, h⟩ := hx
    obtain ⟨z, hz, h'⟩ := hy
    refine ⟨w + z, Submodule.add_mem _ hw hz, ?_⟩
    rw [map_add, add_add_add_comm, ← h, ← h']

/-- On the filtration step `F^a V`, the kernel of the projection onto weight `a` is precisely
the next step. -/
theorem cocharacterWeightProj_eq_zero_iff_of_mem_weightFiltration {a : ℤ} {v : V}
    (hv : v ∈ l.weightFiltration V a) :
    l.cocharacterWeightProj V a v = 0 ↔ v ∈ l.weightFiltration V (a + 1) := by
  rw [l.mem_weightFiltration_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ h a (Int.lt_add_one_iff.mpr le_rfl)⟩
  rcases (Int.lt_add_one_iff.mp hi).eq_or_lt with rfl | hia
  · exact h
  · exact l.mem_weightFiltration_iff.mp hv i hia

section Map

variable {W X : Type*} [AddCommMonoid W] [Module R W] [Comodule R H W]
  [AddCommMonoid X] [Module R X] [Comodule R H X]

/-- A comodule morphism commutes with the projection onto each weight space. -/
@[simp]
theorem map_cocharacterWeightProj (f : Comodule.Hom R H V W) (a : ℤ) (v : V) :
    f (l.cocharacterWeightProj V a v) = l.cocharacterWeightProj W a (f v) := by
  rw [l.cocharacterWeightProj_def, l.cocharacterWeightProj_def, f.map_convolutionAction]

/-- A comodule morphism sends vectors of weight `a` to vectors of weight `a`. -/
theorem map_mem_cocharacterWeightSpace (f : Comodule.Hom R H V W) {a : ℤ} {v : V}
    (hv : v ∈ l.cocharacterWeightSpace V a) : f v ∈ l.cocharacterWeightSpace W a := by
  rw [cocharacterWeightSpace_def] at hv ⊢
  exact map_mem_weightSpace _ f hv

/-- A comodule morphism sends each step of the filtration into the step at the same cutoff. -/
theorem map_mem_weightFiltration (f : Comodule.Hom R H V W) {a : ℤ} {v : V}
    (hv : v ∈ l.weightFiltration V a) : f v ∈ l.weightFiltration W a := by
  refine l.mem_weightFiltration_iff.mpr fun i hi ↦ ?_
  rw [← l.map_cocharacterWeightProj, l.mem_weightFiltration_iff.mp hv i hi, map_zero]

/-- The linear map `Fᵃ V → Fᵃ W` induced by a comodule morphism `V → W`. -/
noncomputable def weightFiltrationMap (f : Comodule.Hom R H V W) (a : ℤ) :
    l.weightFiltration V a →ₗ[R] l.weightFiltration W a :=
  f.toLinearMap.restrict fun _ ↦ l.map_mem_weightFiltration f

/-- The induced map on a filtration step is the restriction of the underlying linear map. -/
theorem weightFiltrationMap_def (f : Comodule.Hom R H V W) (a : ℤ) :
    l.weightFiltrationMap f a =
      f.toLinearMap.restrict fun _ ↦ l.map_mem_weightFiltration f :=
  (rfl)

/-- The induced map on a filtration step agrees with the original morphism on vectors. -/
@[simp]
theorem coe_weightFiltrationMap_apply (f : Comodule.Hom R H V W) (a : ℤ)
    (v : l.weightFiltration V a) : (l.weightFiltrationMap f a v : W) = f v :=
  (rfl)

variable (V) in
/-- The identity morphism induces the identity on each filtration step. -/
-- This is not a `simp` lemma, for the reason given at `TauCeti.Comodule.Hom.baseChange_id`.
theorem weightFiltrationMap_id (a : ℤ) :
    l.weightFiltrationMap (Comodule.Hom.id R H V) a = LinearMap.id := by
  ext v
  rw [coe_weightFiltrationMap_apply, Comodule.Hom.id_apply, LinearMap.id_apply]

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem weightFiltrationMap_comp (g : Comodule.Hom R H W X) (f : Comodule.Hom R H V W) (a : ℤ) :
    l.weightFiltrationMap (g.comp f) a =
      l.weightFiltrationMap g a ∘ₗ l.weightFiltrationMap f a := by
  simp only [weightFiltrationMap_def, Comodule.Hom.comp_toLinearMap]
  exact LinearMap.restrict_comp _ _

/-- An injective comodule morphism is injective on each filtration step. -/
theorem weightFiltrationMap_injective {f : Comodule.Hom R H V W} (hf : Function.Injective f)
    (a : ℤ) : Function.Injective (l.weightFiltrationMap f a) := by
  rw [weightFiltrationMap_def]
  exact LinearMap.injective_restrict hf _

end Map

section Corestrict

variable {K M : Type*} [Semiring K] [Bialgebra R K] [AddCommMonoid M] [Module R M]
  [Comodule R H M]

/-- The projections onto the weight spaces of a corestricted comodule are those of the composite
cocharacter. -/
@[simp]
theorem cocharacterWeightProj_corestrict (l : K →ₐc[R] LaurentPolynomial R) (φ : H →ₐc[R] K)
    (n : ℤ) :
    (letI : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
     l.cocharacterWeightProj M n) = (l.comp φ).cocharacterWeightProj M n := by
  let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
  ext v
  rw [cocharacterWeightProj_apply, cocharacterWeightProj_apply, Comodule.corestrict_coact_apply,
    TensorProduct.map_map, LinearMap.id_comp]
  have h : (l.comp φ).toLinearMap = l.toLinearMap ∘ₗ φ.toCoalgHom.toLinearMap := by
    ext x
    simp
  rw [h]

/-- The weight spaces of a corestricted comodule are those of the composite cocharacter. -/
@[simp]
theorem cocharacterWeightSpace_corestrict (l : K →ₐc[R] LaurentPolynomial R) (φ : H →ₐc[R] K)
    (n : ℤ) :
    (letI : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
     l.cocharacterWeightSpace M n) = (l.comp φ).cocharacterWeightSpace M n := by
  let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
  rw [← range_cocharacterWeightProj, ← range_cocharacterWeightProj,
    cocharacterWeightProj_corestrict]

/-- The weight filtration of a corestricted comodule is that of the composite cocharacter. -/
@[simp]
theorem weightFiltration_corestrict (l : K →ₐc[R] LaurentPolynomial R) (φ : H →ₐc[R] K) (a : ℤ) :
    (letI : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
     l.weightFiltration M a) = (l.comp φ).weightFiltration M a := by
  let : Comodule R K M := Comodule.Corestrict φ.toCoalgHom
  ext v
  simp only [mem_weightFiltration_iff, cocharacterWeightProj_corestrict]

end Corestrict

end BialgHom
