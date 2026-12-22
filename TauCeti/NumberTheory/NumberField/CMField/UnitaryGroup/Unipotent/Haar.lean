/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Splitting
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.IsotropicSplitting
public import TauCeti.Topology.Algebra.Star.SelfAdjoint
public import TauCeti.Topology.Instances.Matrix
import TauCeti.Algebra.Star.SelfAdjoint.HermitianPart
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix

/-!
# Haar measure on the unipotent radical of an isotropic splitting

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames of signs `s` and `s₀`, and
`D` a rational isotropic splitting of `V` over `V₀` along `p`, with adelic unipotent elements
`n(c, b)` (`TauCeti.IsotropicSplitting.adelicUnipotent`). They form the unipotent radical `N`
attached to the frame `k` of `D` over the adeles
(`TauCeti.IsotropicSplitting.mem_adelicUnipotentRadical_adelicK_iff`), a closed subgroup of the
adelic unitary group `G(s)`. The parameter `b` matters only through `b + bᴴ`, so `N` has coordinates
`(c, b)` with `b` hermitian. In these coordinates the Haar measure of `N` is the product `dc db` of
additive Haar measures.

## Main definitions

* `TauCeti.AdelicUnipotentCoord`: the space of coordinates `(c, b)`, with `b` hermitian.
* `TauCeti.IsotropicSplitting.adelicUnipotentHomeomorph`: the homeomorphism `(c, b) ↦ n(c, b)` from
  the coordinates to `N`.

## Main results

* `TauCeti.IsotropicSplitting.isClosedEmbedding_adelicUnipotent`: `(c, b) ↦ n(c, b)` is a closed
  embedding.
* `TauCeti.IsotropicSplitting.isHaarMeasure_map_adelicUnipotentHomeomorph`: `dc db` is a Haar
  measure on `N`.

## Attribution

Adapted from `New.Exchange.RadicalCoord`, `New.Exchange.isClosedEmbedding_radicalPoint`,
`New.Exchange.radicalHomeomorph` and `New.Exchange.isHaarMeasure_radicalHaar` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the splitting is along one line and the adele ring is a
single ring; here `p` is any finite type and the infinite and finite components are separate.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField Topology
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti

section Coordinates

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (n₀ p : Type*)

/-- The coordinates `(c, b)` of the unipotent radical: a pair `c` of an infinite and a finite adelic
`n₀ × p` matrix, and a pair `b` of an infinite and a finite adelic hermitian `p × p` matrix. -/
abbrev AdelicUnipotentCoord : Type _ :=
  (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) ×
    (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) × selfAdjoint (Matrix p p 𝔸ᶠ[E]))

end Coordinates

/-- Replacing a summand `x` of `a + x + b` by its hermitian part does not change the sum with the
adjoint. Componentwise, this is why left translation of the unipotent radical is a skew product. -/
private theorem add_add_add_star_hermitianPart (R : Type*) {A : Type*} [Semiring R]
    [Invertible (2 : R)] [AddCommGroup A] [StarAddMonoid A] [Module R A] (a x b : A) :
    a + x + b + star (a + x + b) =
      a + (hermitianPart R x : A) + b + star (a + (hermitianPart R x : A) + b) := by
  have h : (hermitianPart R x : A) + star (hermitianPart R x : A) = x + star x := by
    rw [selfAdjoint.star_val_eq, hermitianPart_apply_coe, invOf_two_smul_add_invOf_two_smul]
  simp only [star_add]
  linear_combination (norm := abel) -h

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-- Only the hermitian part of the second parameter matters. -/
private theorem adelicUnipotent_hermitianPart
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c
        (hermitianPart (InfiniteAdeleRing E) b.1, hermitianPart 𝔸ᶠ[E] b.2) =
      D.adelicUnipotent hj c b :=
  (D.adelicUnipotent_eq_adelicUnipotent_iff hj).2
    ⟨rfl, by simpa only [zero_add, add_zero, star_eq_conjTranspose] using
        (add_add_add_star_hermitianPart (InfiniteAdeleRing E) 0 b.1 0).symm,
      by simpa only [zero_add, add_zero, star_eq_conjTranspose] using
        (add_add_add_star_hermitianPart 𝔸ᶠ[E] 0 b.2 0).symm⟩

/-- `(c, b) ↦ n(c, b)`, for `b` hermitian, embeds the coordinates of the unipotent radical as a
closed subset of `G(s)`. -/
theorem isClosedEmbedding_adelicUnipotent :
    IsClosedEmbedding fun x : AdelicUnipotentCoord E n₀ p ↦
      D.adelicUnipotent hj x.1 (x.2.1, x.2.2) := by
  rw [← (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).of_comp_iff]
  -- In each component this is the unipotent element of the adelic frames, read as a matrix.
  have h₁ := (unitaryGroupOf.isClosedEmbedding_val D.infiniteSplitting.isUnit).comp
    (D.infiniteSplitting.isClosedEmbedding_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj))
  have h₂ := (unitaryGroupOf.isClosedEmbedding_val D.finiteSplitting.isUnit).comp
    (D.finiteSplitting.isClosedEmbedding_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj))
  convert (h₁.prodMap h₂).comp (Homeomorph.prodProdProdComm _ _ _ _).isClosedEmbedding using 1
  ext1 x
  simp [Homeomorph.prodProdProdComm]

/-- Hermitian second parameters already give every element of the unipotent radical. -/
private theorem range_adelicUnipotent :
    Set.range (fun x : AdelicUnipotentCoord E n₀ p ↦ D.adelicUnipotent hj x.1 (x.2.1, x.2.2)) =
      adelicUnipotentRadical s D.adelicK := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact D.adelicUnipotent_mem_adelicUnipotentRadical hj _ _
  · intro hg
    obtain ⟨c, b, rfl⟩ := (D.mem_adelicUnipotentRadical_adelicK_iff hj).1 hg
    exact ⟨(c, hermitianPart (InfiniteAdeleRing E) b.1, hermitianPart 𝔸ᶠ[E] b.2),
      D.adelicUnipotent_hermitianPart hj c b⟩

/-- The unipotent radical is homeomorphic to its coordinates: `(c, b) ↦ n(c, b)`, for `b`
hermitian. -/
def adelicUnipotentHomeomorph :
    AdelicUnipotentCoord E n₀ p ≃ₜ adelicUnipotentRadical s D.adelicK :=
  (D.isClosedEmbedding_adelicUnipotent hj).isEmbedding.toHomeomorph.trans
    (.setCongr (D.range_adelicUnipotent hj))

/-- The point of the unipotent radical with coordinates `(c, b)` is `n(c, b)`. -/
@[simp]
theorem coe_adelicUnipotentHomeomorph (x : AdelicUnipotentCoord E n₀ p) :
    (D.adelicUnipotentHomeomorph hj x : adelicUnitaryGroup E s) =
      D.adelicUnipotent hj x.1 (x.2.1, x.2.2) :=
  (rfl)

/-! ### Haar measure -/

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- The coordinates are a Borel space. This is assembled from the two factors, as instance search on
the whole product does not succeed reliably. -/
instance instBorelSpaceAdelicUnipotentCoord [Countable n₀] [Countable p] :
    BorelSpace (AdelicUnipotentCoord E n₀ p) := by
  have h₁ : BorelSpace (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) := inferInstance
  have h₂ : BorelSpace (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) ×
      selfAdjoint (Matrix p p 𝔸ᶠ[E])) := inferInstance
  have h₃ : SecondCountableTopology (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) ×
      selfAdjoint (Matrix p p 𝔸ᶠ[E])) := inferInstance
  exact Prod.borelSpace

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- Open sets of coordinates are measurable, stated separately for the same reason. -/
instance instOpensMeasurableSpaceAdelicUnipotentCoord [Countable n₀] [Countable p] :
    OpensMeasurableSpace (AdelicUnipotentCoord E n₀ p) :=
  BorelSpace.opensMeasurable

/-- **The Haar measure of the unipotent radical in coordinates.** For additive Haar measures `η₁` on
the pairs `c` and `η₂` on the pairs `b` of hermitian matrices, the image of `dc db` under
`(c, b) ↦ n(c, b)` is a Haar measure on the unipotent radical. -/
theorem isHaarMeasure_map_adelicUnipotentHomeomorph
    (η₁ : Measure (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])) [η₁.IsAddHaarMeasure]
    (η₂ : Measure (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) × selfAdjoint (Matrix p p 𝔸ᶠ[E])))
    [η₂.IsAddHaarMeasure] :
    ((η₁.prod η₂).map (D.adelicUnipotentHomeomorph hj)).IsHaarMeasure := by
  let e := D.adelicUnipotentHomeomorph hj
  have : IsFiniteMeasureOnCompacts ((η₁.prod η₂).map e) :=
    Measure.IsFiniteMeasureOnCompacts.map _ e
  have : ((η₁.prod η₂).map e).IsOpenPosMeasure :=
    e.continuous.isOpenPosMeasure_map e.surjective
  have : MeasurableMul (adelicUnipotentRadical s D.adelicK) := ContinuousMul.measurableMul
  -- It remains to prove left invariance.
  refine { map_mul_left_eq_self := fun g ↦ ?_ }
  obtain ⟨x₀, rfl⟩ := e.surjective g
  -- Left translation by `n(c₀, b₀)` is `(c, b) ↦ (c₀ + c, (b₀ + φ c) + b)`, a skew product of
  -- translations.
  let φ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
      selfAdjoint (Matrix p p (InfiniteAdeleRing E)) × selfAdjoint (Matrix p p 𝔸ᶠ[E]) :=
    (hermitianPart (InfiniteAdeleRing E) (algebraMap E (InfiniteAdeleRing E) j •
        (x₀.1.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c.1)),
      hermitianPart 𝔸ᶠ[E] (algebraMap E 𝔸ᶠ[E] j • (x₀.1.2ᴴ * c.2)))
  have hφ : Continuous φ :=
    ((continuous_hermitianPart (InfiniteAdeleRing E)).comp (by fun_prop)).prodMk
      ((continuous_hermitianPart 𝔸ᶠ[E]).comp (by fun_prop))
  let T (x : AdelicUnipotentCoord E n₀ p) : AdelicUnipotentCoord E n₀ p :=
    (x₀.1 + x.1, x₀.2 + φ x.1 + x.2)
  have hT : MeasurePreserving T (η₁.prod η₂) (η₁.prod η₂) :=
    (measurePreserving_add_left η₁ x₀.1).skew_product
      (g := fun c b ↦ x₀.2 + φ c + b)
      ((continuous_const.add (hφ.comp continuous_fst)).add continuous_snd).measurable
      (.of_forall fun c ↦ map_add_left_eq_self η₂ (x₀.2 + φ c))
  have hcomp : (e x₀ * ·) ∘ e = e ∘ T := by
    ext1 x
    refine Subtype.ext ?_
    simp only [Function.comp_apply, Subgroup.coe_mul, e, coe_adelicUnipotentHomeomorph,
      adelicUnipotent_mul_adelicUnipotent]
    refine (D.adelicUnipotent_eq_adelicUnipotent_iff hj).2 ⟨rfl, ?_, ?_⟩ <;>
      simp only [T, φ, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, ← star_eq_conjTranspose] <;>
      exact add_add_add_star_hermitianPart _ _ _ _
  rw [Measure.map_map (measurable_const_mul _) e.measurable, hcomp,
    ← Measure.map_map e.measurable hT.measurable, hT.map_eq]

end IsotropicSplitting

end TauCeti

