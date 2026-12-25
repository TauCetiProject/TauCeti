/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Bounded
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Projective
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.VaryingRank
public import TauCeti.RingTheory.AffineGrassmannian.Polynomial.Window

/-!
# Charts for lattices with poles bounded by a monic polynomial

Let `R` be a commutative ring and `S` a monic polynomial over `R`. For a commutative `R`-algebra `A`
and an injective ring map `A[X] → K` making `S` invertible, consider the finite projective
`A[X]`-lattices `Λ ⊆ K ^ n` with `S A[X] ^ n ⊆ Λ ⊆ S⁻¹ A[X] ^ n`. By
`TauCeti.ProjectiveLattice.boundedByWindowEquiv` they are the submodules of the finite free window
`(A[X] ⧸ S ^ 2) ^ n` that are stable under `X` and have finite projective quotient over `A`.

The *chart* `TauCeti.AffineGrassmannian.polynomialLatticeChart S n` is the finite coproduct, over
the possible quotient ranks, of the closed subschemes of the quotient Grassmannians of
`(R[X] ⧸ S ^ 2) ^ n` cut out by stability under multiplication by `X`. It is projective over
`Spec R` and represents these lattices, naturally in `A`. The quotient of a lattice point need not
have constant rank, which is why the chart is a coproduct over all ranks. This is the analogue for
an arbitrary monic polynomial of the charts of the loop Grassmannian, where `S` is a power of the
coordinate.

## Main declarations

* `TauCeti.AffineGrassmannian.polynomialLatticeChart`: the chart, with its structure morphism
  `TauCeti.AffineGrassmannian.polynomialLatticeChartToSpec`.
* `TauCeti.AffineGrassmannian.isProjectiveOver_polynomialLatticeChart`: the chart is projective.
* `TauCeti.AffineGrassmannian.polynomialLatticeChartEquiv`: the points of the chart are the
  lattices bounded by `S`.
* `TauCeti.AffineGrassmannian.polynomialLatticeChartEquiv_baseChange`: naturality in `A`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module.Grassmannian
open Polynomial

namespace TauCeti.AffineGrassmannian

variable {R : Type u} [CommRing R] (S : R[X]) (n : ℕ)

/-- The chart of lattices with poles bounded by `S`: the coproduct over the ranks
`0 ≤ r ≤ deg (S ^ 2) n` of the stable quotient Grassmannians of the window `(R[X] ⧸ S ^ 2) ^ n` with
its multiplication by `X`. -/
noncomputable abbrev polynomialLatticeChart : Scheme.{u} :=
  schemeStableLocusCoproduct ((S * S).natDegree * n) (windowShift (S * S) (Fin n))

/-- The structure morphism of the chart of lattices bounded by `S`. -/
noncomputable abbrev polynomialLatticeChartToSpec : polynomialLatticeChart S n ⟶ Spec (.of R) :=
  schemeStableLocusCoproductToSpec _ _

/-- The structure morphism of the chart over `Spec R`, descended from its summands, is
`polynomialLatticeChartToSpec`. -/
theorem over_polynomialLatticeChart :
    polynomialLatticeChart S n ↘ Spec (.of R) = polynomialLatticeChartToSpec S n := by
  rw [over_sigma]
  exact Sigma.hom_ext _ _ fun r ↦ by
    rw [Sigma.ι_comp_desc, ι_schemeStableLocusCoproductToSpec,
      Scheme.IdealSheafData.over_eq_subschemeι_comp, over_scheme]

variable {S n}

/-- For `S` monic, the chart of lattices bounded by `S` is projective over `Spec R`. -/
theorem isProjectiveOver_polynomialLatticeChart (hS : S.Monic) :
    (polynomialLatticeChart S n).IsProjectiveOver R :=
  have := (hS.mul hS).finite_adjoinRoot
  isProjectiveOver_sigma_schemeStableLocus _ _

/-- For `S` monic, the chart of lattices bounded by `S`, as a scheme over `Spec R` through
`polynomialLatticeChartToSpec`, is projective over `R`. -/
theorem isProjectiveOver_overMk_polynomialLatticeChart (hS : S.Monic) :
    (Over.mk (polynomialLatticeChartToSpec S n)).left.IsProjectiveOver R := by
  have := isProjectiveOver_polynomialLatticeChart (n := n) hS
  -- The identity of the chart compares the two descriptions of its structure morphism.
  let i : (Over.mk (polynomialLatticeChartToSpec S n)).left ⟶ polynomialLatticeChart S n := 𝟙 _
  have : i.IsOver (Spec (.of R)) := ⟨(Category.id_comp _).trans (over_polynomialLatticeChart S n)⟩
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (𝟙 _))
  exact .of_isClosedImmersion R i

/-- The window of the chart has rank at most `deg (S ^ 2) n` at every prime. -/
private theorem rankAtStalk_chartWindow_le (hS : S.Monic) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (Fin n → AdjoinRoot (S * S)) p ≤ (S * S).natDegree * n := by
  rw [rankAtStalk_window (hS.mul hS), Fintype.card_fin]

section Points

variable (hS : S.Monic) {A : Type u} [CommRing A] [Algebra R A] {K : Type*} [CommRing K]
  [Algebra A[X] K] [FaithfulSMul A[X] K]
  (hs : IsUnit (algebraMap A[X] K (S.map (algebraMap R A))))

variable (n) in
/-- **The chart represents the lattices bounded by `S`.** Let `A` be a commutative `R`-algebra and
`A[X] → K` an injective ring map making the monic polynomial `S` invertible. The lattices
`Λ ⊆ K ^ n` with `S A[X] ^ n ⊆ Λ ⊆ S⁻¹ A[X] ^ n` correspond to the morphisms from `Spec A` to the
chart over `Spec R`. -/
noncomputable def polynomialLatticeChartEquiv :
    {Λ : ProjectiveLattice A[X] K (Fin n → K) // Λ.IsBoundedBy (S.map (algebraMap R A))} ≃
      {f : Spec (.of A) ⟶ polynomialLatticeChart S n //
        f ≫ polynomialLatticeChartToSpec S n = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  have := (hS.mul hS).free_adjoinRoot
  have := (hS.mul hS).finite_adjoinRoot
  (ProjectiveLattice.boundedByWindowEquiv (Fin n) hS hs).trans
    (stableQuotientEquiv A _ _ (rankAtStalk_chartWindow_le (n := n) hS))

/-- The stable kernel classified by the point of a lattice `Λ` is the image of `S Λ ⊆ A[X] ^ n` in
the window. -/
@[simp]
theorem stableCoproductKernel_polynomialLatticeChartEquiv
    (Λ : {Λ : ProjectiveLattice A[X] K (Fin n → K) // Λ.IsBoundedBy (S.map (algebraMap R A))}) :
    stableCoproductKernel _ _ (polynomialLatticeChartEquiv n hS hs Λ).val
        (polynomialLatticeChartEquiv n hS hs Λ).property =
      ((Λ.val.scaledSubmodule (S.map (algebraMap R A))).restrictScalars A).map
        (windowMap (S * S) (Fin n) A) := by
  have := (hS.mul hS).free_adjoinRoot
  have := (hS.mul hS).finite_adjoinRoot
  rw [← stableQuotientEquiv_symm_apply_coe (hM := rankAtStalk_chartWindow_le (n := n) hS),
    ← ProjectiveLattice.coe_boundedByWindowEquiv_apply (Fin n) hS hs]
  exact congrArg Subtype.val ((stableQuotientEquiv A _ _ _).symm_apply_apply _)

/-- The lattice of a point of the chart consists of the vectors `S⁻¹ x` with `x ∈ A[X] ^ n` of class
in the stable kernel classified by the point. -/
theorem mem_polynomialLatticeChartEquiv_symm_apply_iff
    (f : {f : Spec (.of A) ⟶ polynomialLatticeChart S n //
        f ≫ polynomialLatticeChartToSpec S n = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    {v : Fin n → K} :
    v ∈ ((polynomialLatticeChartEquiv n hS hs).symm f).val ↔
      ∃ x : Fin n → A[X],
        windowMap (S * S) (Fin n) A x ∈ stableCoproductKernel _ _ f.val f.property ∧
          algebraMap A[X] K ∘ x = S.map (algebraMap R A) • v := by
  have := (hS.mul hS).free_adjoinRoot
  have := (hS.mul hS).finite_adjoinRoot
  rw [polynomialLatticeChartEquiv, Equiv.symm_trans_apply,
    ProjectiveLattice.mem_boundedByWindowEquiv_symm_apply, stableQuotientEquiv_symm_apply_coe]

end Points

section BaseChange

variable (hS : S.Monic) {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

attribute [local instance] Polynomial.algebra

variable {K K' : Type*} [CommRing K] [CommRing K'] [Algebra A[X] K] [Algebra B[X] K']
  [FaithfulSMul A[X] K] [FaithfulSMul B[X] K'] [Algebra K K'] [Algebra A[X] K']
  [IsScalarTower A[X] K K'] [IsScalarTower A[X] B[X] K'] (T : Submonoid A[X]) [IsLocalization T K]
  [IsLocalization (Algebra.algebraMapSubmonoid B[X] T) K']
  (hs : IsUnit (algebraMap A[X] K (S.map (algebraMap R A))))
  (hs' : IsUnit (algebraMap B[X] K' (S.map (algebraMap R B))))

/-- **Naturality of the chart points.** The point of the base change of a bounded lattice along
`A → B` is the composite of the point of the lattice with `Spec B ⟶ Spec A`. Here `K` and `K'` are
the localizations of `A[X]` and `B[X]` at a submonoid of `A[X]` and at its image. -/
theorem polynomialLatticeChartEquiv_baseChange
    (Λ : {Λ : ProjectiveLattice A[X] K (Fin n → K) // Λ.IsBoundedBy (S.map (algebraMap R A))})
    (h : (Λ.val.baseChange B[X] T (.finitePow (Fin n) (.linearMap K K'))).IsBoundedBy
      (S.map (algebraMap R B))) :
    (polynomialLatticeChartEquiv n hS hs' ⟨_, h⟩).val =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
        (polynomialLatticeChartEquiv n hS hs Λ).val := by
  have hf : (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      (polynomialLatticeChartEquiv n hS hs Λ).val) ≫ polynomialLatticeChartToSpec S n =
        Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    specMap_comp_stableCoproduct_toSpec _ _ _ (polynomialLatticeChartEquiv n hS hs Λ).property
      (IsScalarTower.toAlgHom R A B)
  have hAB : S.map (algebraMap R B) = algebraMap A[X] B[X] (S.map (algebraMap R A)) := by
    simpa only [algebraMap_def, coe_mapRingHom] using
      IsScalarTower.algebraMap_apply R[X] A[X] B[X] S
  rw [← stableCoproductKernel_inj _ _ _ (polynomialLatticeChartEquiv n hS hs' _).property hf,
    stableCoproductKernel_polynomialLatticeChartEquiv,
    stableCoproductKernel_specMap_comp _ _ _ (polynomialLatticeChartEquiv n hS hs Λ).property,
    stableCoproductKernel_polynomialLatticeChartEquiv, ker_baseChangeMkQ]
  dsimp only
  rw [hAB, ProjectiveLattice.scaledSubmodule_baseChange T Λ.property]
  exact map_windowMap_span _

end BaseChange

end TauCeti.AffineGrassmannian
