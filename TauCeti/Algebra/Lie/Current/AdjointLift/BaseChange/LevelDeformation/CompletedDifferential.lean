/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.LevelDeformation.Basic
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.SpecialLinear
public import TauCeti.Algebra.Lie.Current.MaurerCartan.CompletedDifferential
import TauCeti.Algebra.Lie.Current.BaseChange.CompletedDifferential
import TauCeti.Algebra.Central.TensorProduct

/-!
# Conjugating the derivations of continuous differentials by loops with coefficients

Let `G` be an affine group over a commutative ring `R` with finite projective cotangent space and
Lie algebra `𝔤`, let `Û` be the completed enveloping algebra of the residue central extension of
`𝔤((t))` at a central value, and let `A_ℏ` be its deformation in the level. Suppose that `𝔤` and the
modules of currents of order at least `n` are free, for instance that `R` is a field. Let `χ` be a
chart of the center of `Û`: a continuous homomorphism from the coordinate algebra of the `ι`-tuples
of Laurent series. Lifts `x (i,j)` of `χ q_(i,j)` to `A_ℏ` which tend to zero as `j → -∞`, uniformly
in `i`, attach to a continuous differential `ξ = ∑ f_(i,j) dq_(i,j)` the derivation
`D_ξ = ∑ χ (f_(i,j)) * [x (i,j), -] / ℏ mod ℏ` of `Û`
(`TauCeti.CurrentAlgebra.completedLevelDividedDerivation`). If `χ` carries a jointly continuous
Poisson bracket on the coordinate algebra to the bracket of the center defined by the deformation,
then the class of `D_ξ` is the outer derivation `θ ξ`, for the morphism `θ` of
`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`.

Let `S` be a commutative `R`-algebra which is a finite projective `R`-module, such as an algebra of
dual numbers, and let `g ∈ G(S((t)))` be a loop which preserves the form of the extension and fixes
`1 ⊗ χ y` in `S ⊗[R] Û` for all functions `y`. This file shows that the series

`b (g, ξ) = ∑ (1 ⊗ χ (f_(i,j))) * ((g x (i,j) - x (i,j)) / ℏ mod ℏ)`

converges, in the completed enveloping algebra over `S`, and that for such loops

`g ∘ (S ⊗ D_ξ) ∘ g⁻¹ = S ⊗ D_ξ + ad (b (g, ξ))` and `b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`.

No assumption is made on the central value or on the differential. At an exact differential `dz` the
element `b (g, dz)` is the divided difference `(g w - w) / ℏ mod ℏ` of a single lift `w` of `χ z`,
the ordered substitution of the `x (i,j)` in `z`. For loops over `R` the elements `b (g, ξ)` are the
extensions `1 ⊗ b (g, ξ)` of those of
`TauCeti.CurrentAlgebra.MaurerCartanAction.completedCorrection`.

Lifts `x (i,j)` exist for every chart. Hence, if `χ` is compatible with Poisson brackets as above,
every continuous derivation in the outer class `θ ξ` has an inner correction over `S`, for the loops
which fix `1 ⊗ χ y` for all functions `y`. The loops of `SLₙ` in characteristic zero fix
`1 ⊗ χ y` for every chart.

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection`: the map `ξ ↦ b (g, ξ)`, semilinear
  along `y ↦ 1 ⊗ χ y`.

## Main results

* `TauCeti.CurrentAlgebra.hasSum_baseChangeLoopCompletedCorrection`: the series for `b (g, ξ)`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection_eq_of_hasSum`: its sum determines
  `b (g, ξ)`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection_d`: the value at `dz`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection_adjointFormStabilizerMap`: the value at
  a loop over `R`.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection_mul`: the product law for two loops.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedCorrection_eq_add`: the change of the lifts.
* `TauCeti.CurrentAlgebra.isInnerCorrection_baseChange_completedLevelDividedDerivation`: the
  conjugation formula and the product law. The version for all loops of `SLₙ` has the suffix
  `_specialLinear`.
* `exists_isInnerCorrection_baseChange_of_mkQ_eq_completedCotangentToOuterDerivation` and
  `existsUnique_isInnerCorrection_baseChange_of_mkQ_eq_completedCotangentToOuterDerivation`, in the
  namespace `TauCeti.CurrentAlgebra`: inner corrections over `S` for every continuous derivation in
  the class `θ ξ`, and their uniqueness for perfect groups.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.UniversalEnvelopingAlgebra Topology

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section Free

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {S : Type*} [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Projective R S]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  {hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))} {hΦs : Φ.IsSymm} {a : R}
  {g : Derivation.adjointFormStabilizer S⸨X⸩ Φ}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "A" => LevelDeformation Φ hΦ hΦs a
local notation "π" => levelSpecialization Φ hΦ hΦs a
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

variable {ι : Type*}
  {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)}
  (hχ : Continuous χ)
  {x : ι × ℤ → (Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)).comap
    (levelSpecialization Φ hΦ hΦs a)}
  (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
  (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))

include hxχ in
private theorem mem_baseChangeLoopFixedLift_of_map_eq_coord
    (hg : ∀ y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û)) (p : ι × ℤ) : (x p : A) ∈ baseChangeLoopFixedLift S hΦ hΦs a g :=
  mem_baseChangeLoopFixedLift.2 (by rw [hxχ, hg])

-- Over a field the two freeness conditions are found by instance search.
variable [Module.Free R (Module.Dual R (Bialgebra.CotangentSpace R H))]
  [∀ n : ℕ, Module.Free R (orderSubmodule R (Module.Dual R (Bialgebra.CotangentSpace R H)) n)]

include hx in
private theorem tendsto_baseChangeLoopDividedDifference
    (h : ∀ p, (x p : A) ∈ baseChangeLoopFixedLift S hΦ hΦs a g) :
    Tendsto (fun p ↦ E (baseChangeLoopDividedDifference S hΦ hΦs a g ⟨x p, h p⟩))
      (comap Prod.snd atBot) (𝓝 0) :=
  ((continuous_completedEnvelopingBaseChangeHom_baseChangeLoopDividedDifference (S := S) (hΦ := hΦ)
    (hΦs := hΦs) (a := a) (g := g)).tendsto' 0 0
      ((congrArg E (LinearMap.map_zero _)).trans (map_zero E))).comp
      (tendsto_subtype_rng.2 ((continuous_subtypeVal.tendsto'
        (0 : (Subalgebra.center R Û).comap π) 0 (Subalgebra.coe_zero _)).comp hx))

variable (S) in
/-- **The correction `b (g, ξ)` for a loop `g` with coefficients in `S`**. Let `g` fix `1 ⊗ χ y` for
all functions `y` in the chart `χ` of the center, and let `x (i,j)` be lifts of `χ q_(i,j)` to `A_ℏ`
which tend to zero as `j → -∞`, uniformly in `i`. Then `b (g, ·)` sends `∑ f_(i,j) dq_(i,j)` to
`∑ (1 ⊗ χ (f_(i,j))) * ((g x (i,j) - x (i,j)) / ℏ mod ℏ)`. The series converges in the completed
enveloping algebra over `S`, by
`TauCeti.CurrentAlgebra.hasSum_baseChangeLoopCompletedCorrection`. -/
def baseChangeLoopCompletedCorrection
    (hg : ∀ y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û)) :
    CompletedDifferential ι R →ₛₗ[((Algebra.TensorProduct.includeRight : Û →ₐ[R] S ⊗[R] Û).comp
      ((Subalgebra.center R Û).val.comp χ) : LaurentCoordinateAlgebra ι R →+* S ⊗[R] Û)]
        S ⊗[R] Û :=
  baseChangeCenterLift S hχ
    (tendsto_baseChangeLoopDividedDifference hx
      (mem_baseChangeLoopFixedLift_of_map_eq_coord hxχ hg))

-- The local notations refer to section variables, so they cannot be used in `variable`.
variable (hg : ∀ y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g
  (1 ⊗ₜ (χ y : CompletedEnveloping Φ hΦ hΦs a)) = 1 ⊗ₜ (χ y : CompletedEnveloping Φ hΦ hΦs a))

/-- **The series for the correction `b (g, ξ)`** converges in the completed enveloping algebra over
`S`. -/
theorem hasSum_baseChangeLoopCompletedCorrection (ξ : CompletedDifferential ι R) :
    HasSum (fun p ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) *
        baseChangeLoopDividedDifference S hΦ hΦs a g
          ⟨x p, mem_baseChangeLoopFixedLift.2 (by rw [hxχ, hg])⟩))
      (E (baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ)) :=
  hasSum_baseChangeCenterLift S hχ _ ξ

/-- The correction `b (g, ξ)` is the only element `z` of `S ⊗[R] Û` whose image in the completed
enveloping algebra over `S` is the sum of the series. -/
theorem baseChangeLoopCompletedCorrection_eq_of_hasSum {ξ : CompletedDifferential ι R}
    {z : S ⊗[R] Û}
    (hz : HasSum (fun p ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) *
        baseChangeLoopDividedDifference S hΦ hΦs a g
          ⟨x p, mem_baseChangeLoopFixedLift.2 (by rw [hxχ, hg])⟩)) (E z)) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ = z :=
  baseChangeCenterLift_eq_of_hasSum hχ _ hz

/-- The correction depends continuously on the differential, in the completed enveloping algebra
over `S`. -/
theorem continuous_completedEnvelopingBaseChangeHom_baseChangeLoopCompletedCorrection :
    Continuous fun ξ ↦ E (baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ) :=
  continuous_completedEnvelopingBaseChangeHom_baseChangeCenterLift S hχ _

/-- The correction of `dq_(i,j)` is the divided difference of the lift `x (i,j)`. -/
@[simp]
theorem baseChangeLoopCompletedCorrection_d_coord (i : ι) (j : ℤ) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ hg (d ι R (coord i j)) =
      baseChangeLoopDividedDifference S hΦ hΦs a g
        ⟨x (i, j), mem_baseChangeLoopFixedLift.2 (by rw [hxχ, hg])⟩ :=
  baseChangeCenterLift_d_coord S hχ _ i j

/-- **The correction at an exact differential.** For the ordered substitution `w` of the lifts
`x (i,j)` in `z`, which is a lift of `χ z`, the correction `b (g, dz)` is `(g w - w) / ℏ mod ℏ`. -/
theorem baseChangeLoopCompletedCorrection_d [LinearOrder ι] (z : LaurentCoordinateAlgebra ι R) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ hg (d ι R z) =
      baseChangeLoopDividedDifference S hΦ hΦs a g
        ⟨orderedLift (fun p ↦ (x p : A))
            ((continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx) z,
          mem_baseChangeLoopFixedLift.2 <| by
            rw [AlgHom.map_orderedLift_eq_center _
              (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) χ hχ hx hxχ z, hg]⟩ := by
  -- Give `S ⊗[R] Û` the topology of the completed enveloping algebra over `S`.
  let : TopologicalSpace (S ⊗[R] Û) := .induced E inferInstance
  have hE : IsInducing E := .induced E
  have : T2Space (S ⊗[R] Û) :=
    .of_injective_continuous (completedEnvelopingBaseChangeHom_bijective S Φ hΦ hΦs a).1
      hE.continuous
  have hx' : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0) :=
    (continuous_subtypeVal.tendsto' 0 0 (Subalgebra.coe_zero _)).comp hx
  -- The values of the two homomorphisms to `S ⊗[R] Û` which enter the Leibniz rule.
  have hσ (f : LaurentCoordinateAlgebra ι R) :
      ((Algebra.TensorProduct.includeRight : Û →ₐ[R] S ⊗[R] Û).comp
        ((Subalgebra.center R Û).val.comp χ) : LaurentCoordinateAlgebra ι R →+* S ⊗[R] Û) f =
          1 ⊗ₜ (χ f : Û) := by
    simp
  have hτ (v : baseChangeLoopFixedLift S hΦ hΦs a g) :
      (((Algebra.TensorProduct.includeRight : Û →ₐ[R] S ⊗[R] Û).comp π).comp
        (baseChangeLoopFixedLift S hΦ hΦs a g).val :
          baseChangeLoopFixedLift S hΦ hΦs a g →* S ⊗[R] Û) v = 1 ⊗ₜ π v := by
    simp
  refine map_d_eq_map_orderedLift (M := S ⊗[R] Û) (S := baseChangeLoopFixedLift S hΦ hΦs a g)
    (fun r m ↦ ?_) (D := baseChangeLoopCompletedCorrection S hχ hx hxχ hg)
    (hE.continuous_iff.2
      (continuous_completedEnvelopingBaseChangeHom_baseChangeLoopCompletedCorrection ..))
    (hE.continuous_iff.2
      continuous_completedEnvelopingBaseChangeHom_baseChangeLoopDividedDifference)
    baseChangeLoopDividedDifference_apply_one
    (((Algebra.TensorProduct.includeRight : Û →ₐ[R] S ⊗[R] Û).comp π).comp
      (baseChangeLoopFixedLift S hΦ hΦs a g).val :
        baseChangeLoopFixedLift S hΦ hΦs a g →* S ⊗[R] Û)
    (x := fun p ↦ ⟨x p, mem_baseChangeLoopFixedLift.2 (by rw [hxχ, hg])⟩)
    hx' (fun p ↦ by rw [hτ, hσ, hxχ])
    (fun p ↦ baseChangeLoopCompletedCorrection_d_coord hχ hx hxχ hg p.1 p.2)
    (fun p v f hv ↦ ?_)
    (fun z ↦ mem_baseChangeLoopFixedLift.2 <| by
      rw [AlgHom.map_orderedLift_eq_center _
        (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a) χ hχ hx hxχ z, hg]) z
  · rw [RingHom.coe_coe, AlgHom.commutes, smul_eq_mul, ← Algebra.smul_def]
  · rw [hτ, hσ] at hv
    rw [baseChangeLoopDividedDifference_apply_mul, hv, hσ, hσ, smul_eq_mul, smul_eq_mul,
      Subalgebra.mem_center_iff.1
        (Algebra.TensorProduct.tmul_mem_center (one_mem _) (χ f).property)]
    simp only [hxχ]

/-- The correction under the identity loop vanishes. -/
@[simp]
theorem baseChangeLoopCompletedCorrection_one
    (hg : ∀ y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a 1 (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û)) (ξ : CompletedDifferential ι R) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ = 0 :=
  baseChangeLoopCompletedCorrection_eq_of_hasSum hχ hx hxχ hg (by simp)

/-- **The product law**: `b (g g', ξ) = b (g, ξ) + g · b (g', ξ)` for loops `g` and `g'` which fix
`1 ⊗ χ y` for all functions `y`. -/
theorem baseChangeLoopCompletedCorrection_mul {g' : Derivation.adjointFormStabilizer S⸨X⸩ Φ}
    (hg' : ∀ y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g' (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û)) (ξ : CompletedDifferential ι R) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ (g := g * g')
        (fun y ↦ by rw [map_mul, AlgEquiv.mul_apply, hg', hg]) ξ =
      baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ +
        baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g
          (baseChangeLoopCompletedCorrection S hχ hx hxχ hg' ξ) := by
  refine baseChangeLoopCompletedCorrection_eq_of_hasSum hχ hx hxχ _ ?_
  rw [map_add, completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut]
  refine ((hasSum_baseChangeLoopCompletedCorrection hχ hx hxχ hg ξ).add
    ((hasSum_baseChangeLoopCompletedCorrection hχ hx hxχ hg' ξ).map
      ((baseChangeLoopMaurerCartanAction S Φ).completedEnvelopingAut _ _ _ g)
      (MaurerCartanAction.continuous_completedEnvelopingAut _ _ _ _ g))).congr_fun fun p ↦ ?_
  rw [Function.comp_apply, ← completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    map_mul (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g), hg, ← map_add, ← mul_add,
    baseChangeLoopDividedDifference_mul
      (mem_baseChangeLoopFixedLift_of_map_eq_coord hxχ hg p)
      (mem_baseChangeLoopFixedLift_of_map_eq_coord hxχ hg' p)]

/-- **Change of the lifts.** If `y (i,j) = x (i,j) + ℏ e (i,j)`, then the corrections of
`ξ = ∑ f_(i,j) dq_(i,j)` for the two choices of lifts differ by `g · (1 ⊗ β) - 1 ⊗ β`, for the sum
`β = ∑ χ (f_(i,j)) * π (e (i,j))` in `Û`. -/
theorem baseChangeLoopCompletedCorrection_eq_add
    {y : ι × ℤ → (Subalgebra.center R Û).comap π} (hy : Tendsto y (comap Prod.snd atBot) (𝓝 0))
    (hyχ : ∀ p, π (y p) = χ (coord p.1 p.2)) {e : ι × ℤ → A}
    (he : ∀ p, (y p : A) = x p + levelParameter Φ hΦ hΦs a * e p) {ξ : CompletedDifferential ι R}
    {β : Û} (hβ : HasSum (fun p ↦ (χ (CompletedDifferential.coeff p ξ) : Û) * π (e p)) β) :
    baseChangeLoopCompletedCorrection S hχ hy hyχ hg ξ =
      baseChangeLoopCompletedCorrection S hχ hx hxχ hg ξ +
        (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g (1 ⊗ₜ β) - 1 ⊗ₜ β) := by
  have h₁ := hasSum_completedEnvelopingBaseChangeHom_tmul S 1 hβ
  have h₂ := h₁.map ((baseChangeLoopMaurerCartanAction S Φ).completedEnvelopingAut _ _ _ g)
    (MaurerCartanAction.continuous_completedEnvelopingAut _ _ _ _ g)
  refine baseChangeLoopCompletedCorrection_eq_of_hasSum hχ hy hyχ hg ?_
  rw [map_add, map_sub, completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut]
  refine ((hasSum_baseChangeLoopCompletedCorrection hχ hx hxχ hg ξ).add (h₂.sub h₁)).congr_fun
    fun p ↦ ?_
  have hp := baseChangeLoopDividedDifference_eq_add_of_eq_add_mul (S := S) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) (g := g) (e := e p)
    (x := ⟨x p, mem_baseChangeLoopFixedLift_of_map_eq_coord hxχ hg p⟩)
    (y := ⟨y p, mem_baseChangeLoopFixedLift_of_map_eq_coord hyχ hg p⟩) (he p)
  have h (b : Û) : (1 : S) ⊗ₜ[R] ((χ (CompletedDifferential.coeff p ξ) : Û) * b) =
      1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û) * 1 ⊗ₜ b := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Function.comp_apply, ← completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut,
    h, map_mul (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g), hg, ← map_sub, ← map_add,
    ← mul_sub, ← mul_add, hp]

/-- **Inner corrections for continuous differentials.** Let a monoid `M` act through loops with
coefficients in `S` which fix `1 ⊗ χ y` for all functions `y` in the chart `χ` of the center. Then
conjugating the extension of `D_ξ` to `S ⊗[R] Û` by `g` adds the inner derivation of `b (g, ξ)`, and
`b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`, for every continuous differential `ξ`. -/
theorem isInnerCorrection_baseChange_completedLevelDividedDerivation {M : Type*} [Monoid M]
    (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (hfix : ∀ g y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û)) (ξ : CompletedDifferential ι R) :
    derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S
        (completedLevelDividedDerivation hχ hx ξ : derivationLieAlgebra R Û))
      fun g ↦ baseChangeLoopCompletedCorrection S hχ hx hxχ (hfix g) ξ :=
  isInnerCorrection_baseChange_of_hasSum f (fun g _ ↦ hfix g _)
    (AlgHom.hasSum_completedDifferentialToDerivation_apply _ _ _ _ _ _ _ χ hχ hx ξ)
    (fun p ↦ isInnerCorrection_baseChange_levelDividedDerivation f (x p)
      fun g ↦ mem_baseChangeLoopFixedLift_of_map_eq_coord hxχ (hfix g) p)
    fun g ↦ hasSum_baseChangeLoopCompletedCorrection hχ hx hxχ (hfix g) ξ

/-- **The corrections at a loop over `R`** are the extensions `1 ⊗ b (g, ξ)` of the corrections over
`R`. -/
theorem baseChangeLoopCompletedCorrection_adjointFormStabilizerMap
    {g : Derivation.adjointFormStabilizer R⸨X⸩ Φ}
    (hg : ∀ y, (loopMaurerCartanAction R H Φ).completedEnvelopingAut hΦ hΦs a g (χ y) = χ y)
    (ξ : CompletedDifferential ι R) :
    baseChangeLoopCompletedCorrection S hχ hx hxχ
        (g := Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom (Algebra.ofId R S)) g)
        (fun y ↦ by
          rw [baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul, hg]) ξ =
      1 ⊗ₜ (loopMaurerCartanAction R H Φ).completedCorrection hχ hg hx hxχ ξ := by
  refine baseChangeLoopCompletedCorrection_eq_of_hasSum hχ hx hxχ _ <|
    (hasSum_completedEnvelopingBaseChangeHom_tmul S 1
      (AlgHom.hasSum_completedDividedDifference _ _ _ _ _ _ χ hχ _ _ ξ)).congr_fun fun p ↦ ?_
  rw [baseChangeLoopDividedDifference_adjointFormStabilizerMap (by rw [hxχ, hg]),
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable {P : PoissonBracket R (LaurentCoordinateAlgebra ι R)}
  (hP : Continuous fun y : LaurentCoordinateAlgebra ι R × LaurentCoordinateAlgebra ι R ↦
    P y.1 y.2)
  (hχP : PoissonBracket.IsPoissonHom P (completedCenterPoissonBracket Φ hΦ hΦs a) χ)

/-- **The outer derivations of continuous differentials have inner corrections over `S`.** Let a
chart `χ` of the center carry a jointly continuous Poisson bracket `P` on the coordinate algebra to
the bracket defined by the deformation, and let a monoid `M` act through loops with coefficients in
`S` which fix `1 ⊗ χ y` for all functions `y`. Let `D` be a continuous derivation of `Û` in the
class `θ ξ` of a continuous differential `ξ`, for the morphism `θ` of
`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`. Then there are elements `b g` of
`S ⊗[R] Û` with
`g ∘ (S ⊗ D) ∘ g⁻¹ = S ⊗ D + ad (b g)` and `b (g g') = b g + g · b g'`. -/
theorem exists_isInnerCorrection_baseChange_of_mkQ_eq_completedCotangentToOuterDerivation
    {M : Type*} [Monoid M] (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (hfix : ∀ g y, baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) (1 ⊗ₜ (χ y : Û)) =
      1 ⊗ₜ (χ y : Û))
    (ξ : P.CompletedCotangent hP) {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = completedCotangentToOuterDerivation hχ hP hχP ξ) :
    ∃ b : M → S ⊗[R] Û, derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S (D : derivationLieAlgebra R Û)) b := by
  obtain ⟨x, hx, hxχ⟩ := exists_tendsto_lift_coord hχ
  obtain ⟨c, hc⟩ := (isInnerCorrection_baseChange_completedLevelDividedDerivation hχ hx hxχ f hfix
    ((P.ofCompletedDifferential hP).symm ξ)).exists_baseChange_of_mkQ_eq
      ((completedCotangentToOuterDerivation_eq_mkQ hχ hP hχP hx hxχ ξ).symm.trans hD.symm)
  exact ⟨_, hc⟩

/-- **For a perfect group the inner correction over `S` is unique.** Let the chart `χ` of the
center carry a jointly continuous Poisson bracket `P` on the coordinate algebra to the bracket
defined by the deformation, and let a perfect group `M` act through loops with coefficients in `S`
which fix the center of `S ⊗[R] Û` pointwise. Then the extension to `S ⊗[R] Û` of every continuous
derivation of `Û` in the class `θ ξ` of a continuous differential `ξ` has exactly one inner
correction, for the morphism `θ` of
`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`. -/
theorem existsUnique_isInnerCorrection_baseChange_of_mkQ_eq_completedCotangentToOuterDerivation
    {M : Type*} [Group M] [Group.IsPerfect M]
    (f : M →* Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center S (S ⊗[R] Û),
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (f g) z = z)
    (ξ : P.CompletedCotangent hP) {D : continuousDerivationLieAlgebra R Û}
    (hD : LieIdeal.mkQ _ D = completedCotangentToOuterDerivation hχ hP hχP ξ) :
    ∃! b : M → S ⊗[R] Û, derivationLieAlgebra.IsInnerCorrection
      ((baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a).comp f)
      (derivationLieAlgebra.baseChange S (D : derivationLieAlgebra R Û)) b :=
  existsUnique_of_exists_of_unique
    (exists_isInnerCorrection_baseChange_of_mkQ_eq_completedCotangentToOuterDerivation hχ hP hχP f
      (fun g y ↦ hfix g _
        (Algebra.TensorProduct.tmul_mem_center_baseChange 1 (χ y).property)) ξ hD)
    fun _ _ hb hb' ↦ hb.unique hb' (by simpa using hfix)

end Free

/-! ### Loops of the special linear group -/

section SpecialLinear

open TauCeti.SpecialLinear (coordinateHopfAlgebra)

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {S : Type*} [CommRing S] [Algebra K S]
  [Module.Finite K S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K} {ι : Type*}
  {χ : LaurentCoordinateAlgebra ι K →ₐ[K] Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **Inner corrections for all loops of `SLₙ` with coefficients in `S`.** In characteristic zero
let `χ` be a chart of the center of `Û`, at any level. For every loop `g` of `SLₙ` with coefficients
in `S` and every continuous differential `ξ`, conjugating the extension of `D_ξ` to `S ⊗[K] Û` by
`g` adds the inner derivation of `b (g, ξ)`, and `b (g g', ξ) = b (g, ξ) + g · b (g', ξ)`. -/
theorem isInnerCorrection_baseChange_completedLevelDividedDerivation_specialLinear
    (hχ : Continuous χ) {x : ι × ℤ → (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))
    (hxχ : ∀ p, levelSpecialization Φ hΦ hΦs a (x p) = χ (coord p.1 p.2))
    (ξ : CompletedDifferential ι K) :
    derivationLieAlgebra.IsInnerCorrection (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a)
      (derivationLieAlgebra.baseChange S
        (completedLevelDividedDerivation hχ hx ξ : derivationLieAlgebra K Û))
      fun g ↦ baseChangeLoopCompletedCorrection S hχ hx hxχ (g := g)
        (fun y ↦ (baseChangeLoopCompletedEnvelopingRingAut_apply ..).symm.trans
          (baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
            hΦ hΦs a g 1 (χ y).property)) ξ := by
  simpa only [MonoidHom.comp_id, MonoidHom.id_apply] using
    isInnerCorrection_baseChange_completedLevelDividedDerivation hχ hx hxχ (.id _)
      (fun g y ↦ (baseChangeLoopCompletedEnvelopingRingAut_apply ..).symm.trans
        (baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
          hΦ hΦs a g 1 (χ y).property)) ξ

end SpecialLinear

end TauCeti.CurrentAlgebra
