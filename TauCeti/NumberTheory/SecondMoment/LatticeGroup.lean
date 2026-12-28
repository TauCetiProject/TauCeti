/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LatticeBasis
public import TauCeti.NumberTheory.SecondMoment.ResidueGL
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The lattice-basis finite adelic unitary group and principal level of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` of cardinality `k = #κ`, prime `N = π conj(π)`, level primes
`p₀, p₁` with product `M = p₀ p₁`, and `f` chosen places above each `pᵢ`, together with a
distinguished index `k₀ : κ`.

Over the finite adeles `𝔸_f`, the lattice basis (`TauCeti.besselLatticeBasis κ k₀ ϱ S.π`)
replaces `x_{k₀}` by `x_{k₀} / conj(π) + z / N` and transforms the standard Gram matrix
`splitGram ϱ (middleGram N)` into `splitGram ϱ (latticeMiddleGram κ k₀ N)`, which is invertible
over the integral finite adeles `Ô` (`TauCeti.isUnit_latticeMiddleGram`). Conjugation by this
change of basis gives an isomorphism `toLatticeBasis` from the standard-basis finite adelic
unitary group to the lattice-basis unitary group `latticeUnitaryGroup`.

In the lattice basis, the lattice stabiliser `K = latticeStabilizer` is the open subgroup of
elements lying in `GL_r(Ô)`; because the lattice Gram matrix is unimodular over `Ô`, membership
in `K` is equivalent to entrywise integrality (`mem_latticeStabilizer_iff`). Reduction modulo the
chosen places defines a homomorphism `reduction : K →* ResidueGL` whose kernel is the open
principal level `K(M) = principalLevel`. For any subgroup `A` of the lattice-basis unitary group,
`reducedImage` is the image of `A ∩ K` in `ResidueGL`. Finally, `inclHFin` embeds the definite
finite adelic unitary group `U(X₀)(𝔸_f)` and `ratToFin` embeds the rational unitary group `G(E)`
into the lattice-basis unitary group.

## Main definitions

* `TauCeti.SecondMoment.Filling.latticeUnitaryGroup`: the finite adelic unitary group `GFin` in
  the lattice basis.
* `TauCeti.SecondMoment.Filling.toLatticeBasis`: the change-of-basis isomorphism from the
  standard-basis finite adelic unitary group to `latticeUnitaryGroup`.
* `TauCeti.SecondMoment.Filling.latticeStabilizer`: the integral subgroup `K = GFin ∩ GL_r(Ô)`.
* `TauCeti.SecondMoment.Filling.reduction`: reduction `K →* ResidueGL` at the chosen places.
* `TauCeti.SecondMoment.Filling.principalLevel`: the principal congruence subgroup `K(M)`.
* `TauCeti.SecondMoment.Filling.reducedImage`: the image of `A ∩ K` in `ResidueGL`.
* `TauCeti.SecondMoment.Filling.inclHFin`: the inclusion `U(X₀)(𝔸_f) →* GFin`.
* `TauCeti.SecondMoment.Filling.ratToFin`: the embedding `G(E) →* GFin`.

## Main results

* `TauCeti.SecondMoment.Filling.mem_latticeStabilizer_iff`: membership in `K` is entrywise
  integrality.
* `TauCeti.SecondMoment.Filling.isOpen_latticeStabilizer`, `isOpen_principalLevel`: `K` and
  `K(M)` are open subgroups of `GFin`.
* `TauCeti.SecondMoment.Filling.reduction_apply_eq_one_iff`, `reduction_eq_one_iff`,
  `mem_principalLevel_iff_entries`: valuation criteria for trivial reduction and membership in
  `K(M)`.
* `TauCeti.SecondMoment.Filling.inclHFin_injective`, `ratToFin_injective`: injectivity of the
  embeddings of `U(X₀)(𝔸_f)` and `G(E)`.

## References

* Adapted from `New.Filling.GFin`, `New.Filling.toLatticeBasis`, `New.Filling.latticeStabilizer`,
  `New.Filling.reduction`, `New.Filling.principalLevel`, `New.Filling.reducedImage`,
  `New.Filling.inclHFin`, `New.Filling.ratToFin` and `New.Filling.coe_ratToFin` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The lattice-basis unitary group and change of basis -/

/-- The finite adelic unitary group `GFin` of `V` in the lattice basis for `k₀`, preserving
`splitGram ϱ (latticeMiddleGram κ k₀ N)`. -/
abbrev latticeUnitaryGroup (k₀ : κ) : Subgroup (GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  unitaryGroupOf (splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])))

/-- The change-of-basis isomorphism from the standard-basis finite adelic unitary group to the
lattice-basis unitary group `S.latticeUnitaryGroup k₀`, given by conjugation with
`TauCeti.besselLatticeBasis κ k₀ ϱ S.π`. -/
def toLatticeBasis (k₀ : κ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E]))) ≃*
      S.latticeUnitaryGroup k₀ :=
  unitaryGroupOf.frameEquiv <| by
    rw [star_eq_conjTranspose]
    exact conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π (S.N : 𝔸ᶠ[E])
      (by rw [mul_comm, S.π_mul_star])

/-- The forward map of `toLatticeBasis` conjugates by `besselLatticeBasis κ k₀ ϱ S.π`. -/
@[simp]
theorem coe_toLatticeBasis (k₀ : κ)
    (g : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])))) :
    (S.toLatticeBasis k₀ g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ g

/-- The inverse map of `toLatticeBasis` conjugates by `(besselLatticeBasis κ k₀ ϱ S.π)⁻¹`. -/
@[simp]
theorem coe_toLatticeBasis_symm (k₀ : κ) (g : S.latticeUnitaryGroup k₀) :
    ((S.toLatticeBasis k₀).symm g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      besselLatticeBasis κ k₀ ϱ S.π * (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ :=
  unitaryGroupOf.coe_frameEquiv_symm _ g

/-! ### The lattice stabiliser `K` -/

/-- The lattice stabiliser `K = GFin ∩ GL_r(Ô)`: the subgroup of the lattice-basis finite adelic
unitary group consisting of matrices invertible over the integral finite adeles `Ô`. -/
def latticeStabilizer (k₀ : κ) : Subgroup (S.latticeUnitaryGroup k₀) :=
  (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range.subgroupOf (S.latticeUnitaryGroup k₀)

/-- `latticeStabilizer` is the trace on `latticeUnitaryGroup` of `GL_r(Ô)`. -/
theorem latticeStabilizer_def (k₀ : κ) :
    S.latticeStabilizer k₀ =
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range.subgroupOf
        (S.latticeUnitaryGroup k₀) :=
  (rfl)

/-- Membership in `K` is membership of the underlying matrix in `GL_r(Ô)`. -/
theorem mem_latticeStabilizer_iff_mem_range_integralGL {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.latticeStabilizer k₀ ↔
      (g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) ∈
        (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range :=
  Subgroup.mem_subgroupOf

/-- **Entrywise integrality characterizes `K`.** Because the lattice-basis Gram matrix is
unimodular over `Ô`, an element of `S.latticeUnitaryGroup k₀` lies in `S.latticeStabilizer k₀`
exactly when all of its matrix entries are integral. -/
theorem mem_latticeStabilizer_iff {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.latticeStabilizer k₀ ↔
      ∀ i j, ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
        i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [mem_latticeStabilizer_iff_mem_range_integralGL, FiniteAdeleRing.mem_range_integralGL_iff]
  refine ⟨And.left, fun hg ↦ ⟨hg, fun i j ↦ ?_⟩⟩
  set Ô := FiniteAdeleRing.integralAdeles (𝓞 E) E
  set f : Ô →+* 𝔸ᶠ[E] := Ô.val.toRingHom
  set J₀ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô :=
    splitGram ϱ (latticeMiddleGram κ k₀ (S.N : Ô))
  set uJ₀ := (isUnit_splitGram ϱ (isUnit_latticeMiddleGram κ k₀ (S.N : Ô))).unit
  have hmap : J₀.map f = splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
    rw [map_splitGram, map_latticeMiddleGram]
    simp [f]
  have huJ₀ : (uJ₀ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô) = J₀ := IsUnit.unit_spec _
  have hmul : ((↑uJ₀⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô).map f) * (J₀.map f) = 1 := by
    rw [← Matrix.map_mul, ← huJ₀, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv : (↑(g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])⁻¹ :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      ((↑uJ₀⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô).map f) *
        star ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (J₀.map f) := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    have hprop := mem_unitaryGroupOf_iff.1 g.property
    rw [← hmap] at hprop
    calc (((↑uJ₀⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô).map f) *
          star ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) * (J₀.map f)) *
        ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
      _ = ((↑uJ₀⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô).map f) *
          (star ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) * (J₀.map f) *
          ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hprop, hmul]
  rw [hinv]
  have hmem (A B : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
      (hA : ∀ a b, A a b ∈ Ô) (hB : ∀ a b, B a b ∈ Ô) (a b : BesselIndex ϱ κ) :
      (A * B) a b ∈ Ô := by
    rw [Matrix.mul_apply]
    exact sum_mem fun c _ ↦ mul_mem (hA a c) (hB c b)
  refine hmem _ _ (hmem _ _ (fun a b ↦ ?_) (fun a b ↦ ?_)) (fun a b ↦ ?_) i j
  · exact ((↑uJ₀⁻¹ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) Ô) a b).property
  · rw [star_apply, star_mem_integralAdeles_iff]
    exact hg b a
  · exact (J₀ a b).property

/-- The lattice stabiliser `K` is an open subgroup of `S.latticeUnitaryGroup k₀`. -/
theorem isOpen_latticeStabilizer (k₀ : κ) :
    IsOpen (S.latticeStabilizer k₀ : Set (S.latticeUnitaryGroup k₀)) :=
  (FiniteAdeleRing.isOpenEmbedding_integralGL E (BesselIndex ϱ κ)).isOpen_range.preimage
    continuous_subtypeVal

/-! ### Reduction at the chosen places, principal level `K(M)` and reduced images -/

/-- The underlying integral matrix in `GL_r(Ô)` of an element of `K`. -/
private def latticeStabilizerToIntegralGL (k₀ : κ) :
    S.latticeStabilizer k₀ →* GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E) :=
  (MulEquiv.ofBijective (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).rangeRestrict
    ⟨fun _ _ h ↦ FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ) (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩).symm.toMonoidHom.comp
    ((S.latticeUnitaryGroup k₀).subtype.subgroupComap
      (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).range)

private theorem integralGL_latticeStabilizerToIntegralGL (k₀ : κ) (k : S.latticeStabilizer k₀) :
    FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) (S.latticeStabilizerToIntegralGL k₀ k) =
      ((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
  congrArg Subtype.val <|
    (MulEquiv.ofBijective (FiniteAdeleRing.integralGL E (BesselIndex ϱ κ)).rangeRestrict
      ⟨fun _ _ h ↦
          FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ) (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩).apply_symm_apply
      ⟨((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]),
        S.mem_latticeStabilizer_iff_mem_range_integralGL.1 k.property⟩

/-- Reduction `K →* S.ResidueGL` of elements of the lattice stabiliser modulo each chosen place
above `p₀` and `p₁`. -/
def reduction (k₀ : κ) : S.latticeStabilizer k₀ →* S.ResidueGL :=
  MonoidHom.pi fun i ↦
    (FiniteAdeleRing.integralGLResiduePi E (BesselIndex ϱ κ)
      (fun w : S.chosen i ↦ w.val)).comp (S.latticeStabilizerToIntegralGL k₀)

/-- If `k ∈ K` is the image of `u ∈ GL_r(Ô)`, then its reduction at a chosen place `w` is the
reduction of `u` modulo `w`. -/
theorem reduction_apply_of_integralGL {k₀ : κ} {k : S.latticeStabilizer k₀}
    {u : GL (BesselIndex ϱ κ) (FiniteAdeleRing.integralAdeles (𝓞 E) E)}
    (hu : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) u =
      ((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ k i w =
      GeneralLinearGroup.map
        ((IsLocalRing.residue (w.val.adicCompletionIntegers E)).comp
          (FiniteAdeleRing.integralProj E w.val)) u := by
  have hEq : S.latticeStabilizerToIntegralGL k₀ k = u :=
    FiniteAdeleRing.integralGL_injective E (BesselIndex ϱ κ) <|
      (S.integralGL_latticeStabilizerToIntegralGL k₀ k).trans hu.symm
  rw [reduction, MonoidHom.pi_apply, MonoidHom.comp_apply, hEq,
    FiniteAdeleRing.integralGLResiduePi_apply, GeneralLinearGroup.map_comp, MonoidHom.comp_apply]

/-- An element `k ∈ K` reduces to `1` at a chosen place `w` exactly when every entry of `k - 1`
has valuation `< 1` at `w`. -/
theorem reduction_apply_eq_one_iff {k₀ : κ} {k : S.latticeStabilizer k₀}
    (i : Fin 2) (w : S.chosen i) :
    S.reduction k₀ k i w = 1 ↔
      ∀ a b, Valued.v
        (((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val) < 1 := by
  set u := S.latticeStabilizerToIntegralGL k₀ k
  have hu : FiniteAdeleRing.integralGL E (BesselIndex ϱ κ) u =
      ((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
    S.integralGL_latticeStabilizerToIntegralGL k₀ k
  rw [S.reduction_apply_of_integralGL hu i w, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun a b ↦ ?_
  rw [GeneralLinearGroup.map_apply, RingHom.comp_apply, Units.val_one, ← sub_eq_zero]
  have h1 : (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
      (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))) a b =
      IsLocalRing.residue (w.val.adicCompletionIntegers E)
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
          (w.val.adicCompletionIntegers E)) a b) := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [h1, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← pow_one (IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers E)),
    w.val.mem_maximalIdeal_pow_iff]
  have hent : (((u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
        (FiniteAdeleRing.integralAdeles (𝓞 E) E)) a b : 𝔸ᶠ[E]) w.val) =
      ((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val := by
    rw [← hu, FiniteAdeleRing.integralGL_apply]
  have hsub : ((FiniteAdeleRing.integralProj E w.val
      ((u : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
        (FiniteAdeleRing.integralAdeles (𝓞 E) E)) a b) -
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ)
        (w.val.adicCompletionIntegers E)) a b : w.val.adicCompletionIntegers E) :
      w.val.adicCompletion E) =
      (((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val) := by
    rw [AddSubgroupClass.coe_sub, FiniteAdeleRing.coe_integralProj_apply, hent,
      FiniteAdeleRing.sub_apply]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  rw [hsub, Nat.cast_one, ← TauCeti.lt_one_iff_le_exp_neg_one]

/-- An element `k ∈ K` lies in the kernel of reduction exactly when every entry of `k - 1` has
valuation `< 1` at every chosen place. -/
theorem reduction_eq_one_iff {k₀ : κ} {k : S.latticeStabilizer k₀} :
    S.reduction k₀ k = 1 ↔
      ∀ i, ∀ w ∈ S.chosen i, ∀ a b, Valued.v
        (((((k : S.latticeUnitaryGroup k₀) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w) < 1 := by
  constructor
  · intro hk i w hw a b
    exact (S.reduction_apply_eq_one_iff i ⟨w, hw⟩).1 (congrFun (congrFun hk i) ⟨w, hw⟩) a b
  · intro h
    funext i w
    exact (S.reduction_apply_eq_one_iff i w).2 (h i w.val w.property)

/-- The principal congruence subgroup `K(M)`: the kernel of reduction `K →* S.ResidueGL`,
viewed as a subgroup of `S.latticeUnitaryGroup k₀`. -/
def principalLevel (k₀ : κ) : Subgroup (S.latticeUnitaryGroup k₀) :=
  (S.reduction k₀).ker.map (S.latticeStabilizer k₀).subtype

/-- `principalLevel` is the image of `ker reduction` in `latticeUnitaryGroup`. -/
theorem principalLevel_def (k₀ : κ) :
    S.principalLevel k₀ = (S.reduction k₀).ker.map (S.latticeStabilizer k₀).subtype :=
  (rfl)

/-- The principal level `K(M)` is contained in the lattice stabiliser `K`. -/
theorem principalLevel_le_latticeStabilizer (k₀ : κ) :
    S.principalLevel k₀ ≤ S.latticeStabilizer k₀ := by
  rintro g ⟨k, -, rfl⟩
  exact k.property

/-- An element of `GFin` lies in `K(M)` iff it lies in `K` and reduces to `1`. -/
theorem mem_principalLevel_iff {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.principalLevel k₀ ↔ ∃ hk : g ∈ S.latticeStabilizer k₀, S.reduction k₀ ⟨g, hk⟩ = 1 := by
  rw [principalLevel_def, Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.property, hk⟩
  · rintro ⟨hk, hred⟩
    exact ⟨⟨g, hk⟩, hred, rfl⟩

/-- An element of `K` lies in `K(M)` iff its reduction is `1`. -/
@[simp]
theorem coe_mem_principalLevel_iff {k₀ : κ} {k : S.latticeStabilizer k₀} :
    (k : S.latticeUnitaryGroup k₀) ∈ S.principalLevel k₀ ↔ S.reduction k₀ k = 1 := by
  rw [mem_principalLevel_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨k.property, h⟩⟩

/-- Entrywise characterization of `K(M)`: integral entries, with `g - 1` of valuation `< 1` at
every chosen place. -/
theorem mem_principalLevel_iff_entries {k₀ : κ} {g : S.latticeUnitaryGroup k₀} :
    g ∈ S.principalLevel k₀ ↔
      (∀ a b, ((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      ∀ i, ∀ w ∈ S.chosen i, ∀ a b, Valued.v
        ((((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w) < 1 := by
  rw [mem_principalLevel_iff]
  constructor
  · rintro ⟨hk, hred⟩
    exact ⟨S.mem_latticeStabilizer_iff.1 hk, S.reduction_eq_one_iff.1 hred⟩
  · rintro ⟨hint, hval⟩
    exact ⟨S.mem_latticeStabilizer_iff.2 hint, S.reduction_eq_one_iff.2 hval⟩

/-- The principal congruence subgroup `K(M)` is an open subgroup of `S.latticeUnitaryGroup k₀`. -/
theorem isOpen_principalLevel (k₀ : κ) :
    IsOpen (S.principalLevel k₀ : Set (S.latticeUnitaryGroup k₀)) := by
  have hset : (S.principalLevel k₀ : Set (S.latticeUnitaryGroup k₀)) =
      (S.latticeStabilizer k₀ : Set (S.latticeUnitaryGroup k₀)) ∩
        ⋂ i : Fin 2, ⋂ w : S.chosen i, ⋂ a : BesselIndex ϱ κ, ⋂ b : BesselIndex ϱ κ,
          {g : S.latticeUnitaryGroup k₀ |
            Valued.v ((((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
                Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
              (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val) < 1} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, S.mem_principalLevel_iff_entries, S.mem_latticeStabilizer_iff]
  rw [hset]
  refine (S.isOpen_latticeStabilizer k₀).inter <|
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun w ↦
      isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
  have hball : IsOpen {x : w.val.adicCompletion E |
      Valued.v x < (1 : WithZero (Multiplicative ℤ))} := by
    simpa [Valuation.restrict_lt_iff_lt_embedding] using
      Valued.isOpen_ball (w.val.adicCompletion E) 1
  have hcont : Continuous fun g : S.latticeUnitaryGroup k₀ ↦
      ((((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b -
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) w.val) := by
    have hent : Continuous fun g : S.latticeUnitaryGroup k₀ ↦
        (((g : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b) :=
      (Units.continuous_val.comp continuous_subtypeVal).matrix_elem a b
    simpa only [Function.comp_def, Pi.sub_apply, FiniteAdeleRing.proj_apply] using
      (FiniteAdeleRing.proj E w.val).continuous.comp
        (hent.sub (continuous_const (y :=
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) a b)))
  exact hball.preimage hcont

/-- For a subgroup `A` of `GFin`, its reduced image `Ā` in `ResidueGL`: the image of `A ∩ K`
under `reduction`. -/
def reducedImage (k₀ : κ) (A : Subgroup (S.latticeUnitaryGroup k₀)) :
    Subgroup S.ResidueGL :=
  (A.subgroupOf (S.latticeStabilizer k₀)).map (S.reduction k₀)

/-- `reducedImage` is the image of `A ∩ K` under `reduction`. -/
theorem reducedImage_def (k₀ : κ) (A : Subgroup (S.latticeUnitaryGroup k₀)) :
    S.reducedImage k₀ A = (A.subgroupOf (S.latticeStabilizer k₀)).map (S.reduction k₀) :=
  (rfl)

/-- Membership in `reducedImage k₀ A`: `s` is the reduction of an element of `A ∩ K`. -/
theorem mem_reducedImage_iff {k₀ : κ} {A : Subgroup (S.latticeUnitaryGroup k₀)}
    {s : S.ResidueGL} :
    s ∈ S.reducedImage k₀ A ↔
      ∃ k : S.latticeStabilizer k₀, (k : S.latticeUnitaryGroup k₀) ∈ A ∧ S.reduction k₀ k = s :=
  Iff.rfl

/-- `reducedImage` is monotone in the subgroup `A`. -/
theorem reducedImage_mono (k₀ : κ) : Monotone (S.reducedImage k₀) :=
  fun _ _ h ↦ Subgroup.map_mono (Subgroup.comap_mono h)

/-- The reduced image of the trivial subgroup is trivial. -/
@[simp]
theorem reducedImage_bot (k₀ : κ) : S.reducedImage k₀ ⊥ = ⊥ := by
  ext s
  simp only [mem_reducedImage_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk1 : k = 1 := Subtype.ext hk
    simp [hk1]
  · rintro rfl
    exact ⟨1, rfl, map_one _⟩

/-- The reduced image of the whole group `GFin` is the range of `reduction`. -/
@[simp]
theorem reducedImage_top (k₀ : κ) : S.reducedImage k₀ ⊤ = (S.reduction k₀).range := by
  ext s
  simp [mem_reducedImage_iff]

/-- The reduced image of the principal level `K(M)` is trivial. -/
@[simp]
theorem reducedImage_principalLevel (k₀ : κ) :
    S.reducedImage k₀ (S.principalLevel k₀) = ⊥ := by
  ext s
  simp only [mem_reducedImage_iff, coe_mem_principalLevel_iff, Subgroup.mem_bot]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2.symm.trans h1, fun h ↦ ⟨1, map_one _, (map_one _).trans h.symm⟩⟩

/-! ### Embeddings of `U(X₀)(𝔸_f)` and `G(E)` into `GFin` -/

/-- The inclusion `U(X₀)(𝔸_f) →* GFin` of the finite adelic unitary group of the definite space
`X₀` into the lattice-basis finite adelic unitary group of `V`. -/
def inclHFin (k₀ : κ) :
    finiteAdelicUnitaryGroup E κ →* S.latticeUnitaryGroup k₀ :=
  (S.toLatticeBasis k₀).toMonoidHom.comp <|
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E])).comp
      { toFun h := ⟨((h : GL κ 𝔸ᶠ[E]) : Matrix κ κ 𝔸ᶠ[E]),
          mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 h.property⟩
        map_one' := Subtype.ext rfl
        map_mul' _ _ := Subtype.ext rfl }

/-- The matrix of `inclHFin k₀ h` in `GL_r(𝔸_f)` is the conjugate by `besselLatticeBasis` of
`splitInclusion ϱ N h`. -/
@[simp]
theorem coe_inclHFin (k₀ : κ) (h : finiteAdelicUnitaryGroup E κ) :
    (S.inclHFin k₀ h : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        (splitInclusion ϱ (S.N : 𝔸ᶠ[E])
          ⟨((h : GL κ 𝔸ᶠ[E]) : Matrix κ κ 𝔸ᶠ[E]),
            mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 h.property⟩ :
          GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ _

/-- The inclusion `inclHFin` of `U(X₀)(𝔸_f)` into `GFin` is injective. -/
theorem inclHFin_injective (k₀ : κ) : Function.Injective (S.inclHFin k₀) := by
  intro h₁ h₂ h
  have h' := (splitInclusion_injective (S.N : 𝔸ᶠ[E])) ((S.toLatticeBasis k₀).injective h)
  exact Subtype.ext (Units.ext (congrArg Subtype.val h'))

/-- The embedding `G(E) →* GFin` of the rational unitary group into the lattice-basis finite
adelic unitary group: map entries via `algebraMap E 𝔸ᶠ[E]`, then change to the lattice basis. -/
def ratToFin (k₀ : κ) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) →* S.latticeUnitaryGroup k₀ :=
  (S.toLatticeBasis k₀).toMonoidHom.comp <|
    ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).comp
      (unitaryGroupOf _).subtype).codRestrict _ fun γ ↦ by
        have h := map_mem_unitaryGroupOf (f := algebraMap E 𝔸ᶠ[E])
          (fun x ↦ algebraMap_star_comm x) γ.property
        rwa [map_splitGram, map_middleGram, map_natCast] at h

/-- The matrix of `ratToFin k₀ γ` in `GL_r(𝔸_f)` is the conjugate by `besselLatticeBasis` of the
finite adelic image of `γ`. -/
@[simp]
theorem coe_ratToFin (k₀ : κ)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.ratToFin k₀ γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) *
        besselLatticeBasis κ k₀ ϱ S.π :=
  unitaryGroupOf.coe_frameEquiv _ _

/-- The embedding `ratToFin` of `G(E)` into `GFin` is injective. -/
theorem ratToFin_injective (k₀ : κ) : Function.Injective (S.ratToFin k₀) := by
  intro γ₁ γ₂ h
  have hgl : GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ₁ : GL (BesselIndex ϱ κ) E) =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ₂ : GL (BesselIndex ϱ κ) E) := by
    have h1 := congrArg (fun x : S.latticeUnitaryGroup k₀ ↦ (x : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) h
    simp only [coe_ratToFin, mul_left_inj, mul_right_inj] at h1
    exact h1
  exact Subtype.ext <|
    GeneralLinearGroup.map_injective
      (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)) hgl

end TauCeti.SecondMoment.Filling
