/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
public import TauCeti.Topology.Algebra.Star.SelfAdjoint
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Radical
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix

/-!
# Haar measure on the unipotent radical of an isotropic splitting

Let `E` be a CM field, `V` and `V₀` hermitian spaces with adelic frames of signs `s` and `s₀`, and
`D` a rational isotropic splitting of `V` over `V₀` along `p`, with adelic unipotent elements
`n(c, b)` (`TauCeti.IsotropicSplitting.adelicUnipotent`). They form the unipotent radical `N`
attached to the adelic frame `k` of `D` (`TauCeti.adelicUnipotentRadical`), a closed subgroup of the
adelic unitary group `G(s)`. The parameter `b` matters only through `b + bᴴ`, so `N` has coordinates
`(c, b)` with `b` hermitian. In these coordinates the Haar measure of `N` is the product `dc db` of
additive Haar measures. The rational points of `V` in `N` are cocompact in `N`.

## Main definitions

* `TauCeti.IsotropicSplitting.adelicFrame`: the adelic frame `k` as one matrix over the adeles.
* `TauCeti.AdelicUnipotentCoord`: the space of coordinates `(c, b)`, with `b` hermitian.
* `TauCeti.IsotropicSplitting.adelicUnipotentHomeomorph`: the homeomorphism `(c, b) ↦ n(c, b)` from
  the coordinates to `N`.

## Main results

* `TauCeti.IsotropicSplitting.mem_adelicUnipotentRadical_adelicFrame_iff`: `N` consists of the
  `n(c, b)`.
* `TauCeti.IsotropicSplitting.exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ`: the rational
  points in `N` are cocompact in `N`.
* `TauCeti.IsotropicSplitting.isHaarMeasure_map_adelicUnipotentHomeomorph`: `dc db` is a Haar
  measure on `N`.

## Attribution

Adapted from `New.Exchange.RadicalCoord`, `New.Exchange.isClosedEmbedding_radicalPoint`,
`New.Exchange.mem_radicalSubgroup_iff`, `New.Exchange.radicalHomeomorph`,
`New.Exchange.isHaarMeasure_radicalHaar` and
`New.Exchange.isCocompact_lineStabilizer_subgroupOf` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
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

namespace IsotropicSplitting

/-- The hermitian part `⅟2 (X + Xᴴ)` of a square matrix. Mathlib's `selfAdjointPart` needs scalars
with trivial star, which are not at hand over a ring `R` with involution. -/
private def hermitianPart {R p : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)]
    (X : Matrix p p R) : selfAdjoint (Matrix p p R) :=
  ⟨(⅟2 : R) • (X + Xᴴ), by
    have h2 : star (⅟2 : R) = ⅟2 := by rw [star_invOf]; simp
    simp [selfAdjoint.mem_iff, star_eq_conjTranspose, h2, add_comm]⟩

private theorem hermitianPart_add_conjTranspose {R p : Type*} [CommRing R] [StarRing R]
    [Invertible (2 : R)] (X : Matrix p p R) :
    (hermitianPart X : Matrix p p R) + (hermitianPart X : Matrix p p R)ᴴ = X + Xᴴ := by
  rw [← star_eq_conjTranspose (hermitianPart X : Matrix p p R), (hermitianPart X).property]
  simp only [hermitianPart]
  rw [← two_smul R, smul_smul, mul_invOf_self, one_smul]

private theorem continuous_hermitianPart {R p : Type*} [CommRing R] [StarRing R]
    [Invertible (2 : R)] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R] :
    Continuous (hermitianPart : Matrix p p R → selfAdjoint (Matrix p p R)) :=
  Continuous.subtype_mk (by fun_prop) _

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ}
  (hj : star (j : E) = -j)

/-! ### The unipotent radical -/

/-- The **adelic frame** `k` of a rational splitting, as one matrix over the adeles: its components
are the frames `k` of the archimedean and of the finite adelic frames. -/
def adelicFrame : Matrix n p 𝔸[E] :=
  of fun i j ↦ (D.infiniteSplitting.k i j, D.finiteSplitting.k i j)

/-- The entries of the adelic frame `k` are the pairs of entries of its two components. -/
theorem adelicFrame_apply (i : n) (j : p) :
    D.adelicFrame i j = (D.infiniteSplitting.k i j, D.finiteSplitting.k i j) :=
  (rfl)

/-- The infinite component of the adelic frame `k`. -/
@[simp]
theorem map_fst_adelicFrame : D.adelicFrame.map Prod.fst = D.infiniteSplitting.k :=
  (rfl)

/-- The finite component of the adelic frame `k`. -/
@[simp]
theorem map_snd_adelicFrame : D.adelicFrame.map Prod.snd = D.finiteSplitting.k :=
  (rfl)

/-- The adelic unipotent radical attached to the adelic frame `k` of a rational splitting consists
of the adelic unipotent elements `n(c, b)` of the splitting. -/
theorem mem_adelicUnipotentRadical_adelicFrame_iff {g : adelicUnitaryGroup E s} :
    g ∈ adelicUnipotentRadical s D.adelicFrame ↔ ∃ c b, D.adelicUnipotent hj c b = g := by
  rw [mem_adelicUnipotentRadical_iff, map_fst_adelicFrame, map_snd_adelicFrame,
    D.infiniteSplitting.mem_unipotentRadical_iff_exists_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj),
    D.finiteSplitting.mem_unipotentRadical_iff_exists_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
  constructor
  · rintro ⟨⟨c₁, b₁, h₁⟩, c₂, b₂, h₂⟩
    exact ⟨(c₁, c₂), (b₁, b₂), Subtype.ext (Prod.ext ((D.adelicUnipotent_fst hj _ _).trans h₁)
      ((D.adelicUnipotent_snd hj _ _).trans h₂))⟩
  · rintro ⟨c, b, rfl⟩
    exact ⟨⟨c.1, b.1, (D.adelicUnipotent_fst hj c b).symm⟩,
      c.2, b.2, (D.adelicUnipotent_snd hj c b).symm⟩

/-- Every adelic unipotent element `n(c, b)` lies in the adelic unipotent radical attached to the
adelic frame `k`. -/
@[simp]
theorem adelicUnipotent_mem_adelicUnipotentRadical
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b ∈ adelicUnipotentRadical s D.adelicFrame :=
  (D.mem_adelicUnipotentRadical_adelicFrame_iff hj).2 ⟨c, b, rfl⟩

/-- Only the hermitian part of the second parameter matters. -/
private theorem adelicUnipotent_hermitianPart
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c (hermitianPart b.1, hermitianPart b.2) = D.adelicUnipotent hj c b :=
  (D.adelicUnipotent_eq_adelicUnipotent_iff hj).2
    ⟨rfl, hermitianPart_add_conjTranspose _, hermitianPart_add_conjTranspose _⟩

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
      adelicUnipotentRadical s D.adelicFrame := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact D.adelicUnipotent_mem_adelicUnipotentRadical hj _ _
  · intro hg
    obtain ⟨c, b, rfl⟩ := (D.mem_adelicUnipotentRadical_adelicFrame_iff hj).1 hg
    exact ⟨(c, hermitianPart b.1, hermitianPart b.2), D.adelicUnipotent_hermitianPart hj c b⟩

/-- The unipotent radical is homeomorphic to its coordinates: `(c, b) ↦ n(c, b)`, for `b`
hermitian. -/
def adelicUnipotentHomeomorph :
    AdelicUnipotentCoord E n₀ p ≃ₜ adelicUnipotentRadical s D.adelicFrame :=
  (D.isClosedEmbedding_adelicUnipotent hj).isEmbedding.toHomeomorph.trans
    (.setCongr (D.range_adelicUnipotent hj))

/-- The point of the unipotent radical with coordinates `(c, b)` is `n(c, b)`. -/
@[simp]
theorem coe_adelicUnipotentHomeomorph (x : AdelicUnipotentCoord E n₀ p) :
    (D.adelicUnipotentHomeomorph hj x : adelicUnitaryGroup E s) =
      D.adelicUnipotent hj x.1 (x.2.1, x.2.2) :=
  (rfl)

/-- **The rational points are cocompact in the unipotent radical**: there is a compact set
`C ⊆ N` with `(Γ_V ∩ N) C = N`. -/
theorem exists_isCompact_rationalPoints_subgroupOf_mul_eq_univ :
    ∃ C : Set (adelicUnipotentRadical s D.adelicFrame), IsCompact C ∧
      (V.rationalPoints.subgroupOf (adelicUnipotentRadical s D.adelicFrame) :
        Set (adelicUnipotentRadical s D.adelicFrame)) * C = Set.univ := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  obtain ⟨K, hK, hcover⟩ := D.exists_isCompact_adelicUnipotent_mul_mem hj
  refine ⟨Subtype.val ⁻¹' K,
    isClosed_adelicUnipotentRadical.isClosedEmbedding_subtypeVal.isCompact_preimage hK,
    Set.eq_univ_of_forall ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨c, b, rfl⟩ := (D.mem_adelicUnipotentRadical_adelicFrame_iff hj).1 hg
  obtain ⟨y, z, hyz, hmem⟩ := hcover c b
  let γ : adelicUnipotentRadical s D.adelicFrame :=
    ⟨D.adelicUnipotent hj y z, D.adelicUnipotent_mem_adelicUnipotentRadical hj y z⟩
  exact Set.mem_mul.2 ⟨γ⁻¹, inv_mem (Subgroup.mem_subgroupOf.2 hyz), _, hmem,
    inv_mul_cancel_left γ _⟩

/-! ### Haar measure -/

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- The coordinates are a Borel space. This is assembled from the two factors, as instance search on
the whole product does not succeed reliably. -/
instance instBorelSpaceAdelicUnipotentCoord [Finite n₀] [Finite p] :
    BorelSpace (AdelicUnipotentCoord E n₀ p) := by
  have h₁ : BorelSpace (Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) := inferInstance
  have h₂ : BorelSpace (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) ×
      selfAdjoint (Matrix p p 𝔸ᶠ[E])) := inferInstance
  have h₃ : SecondCountableTopology (selfAdjoint (Matrix p p (InfiniteAdeleRing E)) ×
      selfAdjoint (Matrix p p 𝔸ᶠ[E])) := inferInstance
  exact Prod.borelSpace

omit [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] in
/-- Open sets of coordinates are measurable, stated separately for the same reason. -/
instance instOpensMeasurableSpaceAdelicUnipotentCoord [Finite n₀] [Finite p] :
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
  have : MeasurableMul (adelicUnipotentRadical s D.adelicFrame) := ContinuousMul.measurableMul
  -- It remains to prove left invariance.
  refine { map_mul_left_eq_self := fun g ↦ ?_ }
  obtain ⟨x₀, rfl⟩ := e.surjective g
  -- Left translation by `n(c₀, b₀)` is `(c, b) ↦ (c₀ + c, (b₀ + φ c) + b)`, a skew product of
  -- translations.
  let φ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
      selfAdjoint (Matrix p p (InfiniteAdeleRing E)) × selfAdjoint (Matrix p p 𝔸ᶠ[E]) :=
    (hermitianPart (algebraMap E (InfiniteAdeleRing E) j •
        (x₀.1.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c.1)),
      hermitianPart (algebraMap E 𝔸ᶠ[E] j • (x₀.1.2ᴴ * c.2)))
  have hφ : Continuous φ :=
    (continuous_hermitianPart.comp (by fun_prop)).prodMk
      (continuous_hermitianPart.comp (by fun_prop))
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
    refine (D.adelicUnipotent_eq_adelicUnipotent_iff hj).2 ⟨rfl, ?_, ?_⟩
    · have h := hermitianPart_add_conjTranspose (algebraMap E (InfiniteAdeleRing E) j •
        (x₀.1.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * x.1.1))
      simp only [T, φ, Prod.fst_add, AddSubgroup.coe_add, conjTranspose_add]
      linear_combination (norm := abel) -h
    · have h := hermitianPart_add_conjTranspose
        (algebraMap E 𝔸ᶠ[E] j • (x₀.1.2ᴴ * x.1.2))
      simp only [T, φ, Prod.snd_add, AddSubgroup.coe_add, conjTranspose_add]
      linear_combination (norm := abel) -h
  rw [Measure.map_map (measurable_const_mul _) e.measurable, hcomp,
    ← Measure.map_map e.measurable hT.measurable, hT.map_eq]

end IsotropicSplitting

end TauCeti

