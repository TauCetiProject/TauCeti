/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.WindowTransition
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Projective
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.TensorWindow

/-!
# The finite lattice charts of the loop Grassmannian of `GL_n`

Let `R` be a commutative ring. For a commutative `R`-algebra `A`, the `A`-points of the loop
Grassmannian of `GL_n` are the finite projective `A⟦X⟧`-lattices `Λ ⊆ A⸨X⸩ⁿ`. Such a lattice has
*pole order at most `N`* when `X ^ N A⟦X⟧ⁿ ⊆ Λ ⊆ X ^ (-N) A⟦X⟧ⁿ`
(`TauCeti.ProjectiveLattice.IsBounded`).

The *chart of pole order `N`*, `TauCeti.AffineGrassmannian.latticeChart R n N`, is the finite
scheme coproduct, over the quotient ranks `0 ≤ r ≤ 2 N n`, of the closed subschemes of the
quotient Grassmannians of the coefficient window `X ^ (-N) R⟦X⟧ⁿ / X ^ N R⟦X⟧ⁿ` cut out by
stability under truncated multiplication by `X`. It represents the functor of lattices of pole
order at most `N` on commutative `R`-algebras
(`TauCeti.AffineGrassmannian.latticeChartEquiv`, natural in the test algebra by
`TauCeti.AffineGrassmannian.latticeChartEquiv_baseChange`). The test algebras are arbitrary and
may be nonreduced; the quotient of a lattice point need not have constant rank, which is why the
chart is a coproduct over all ranks. The chart is projective over `Spec R`
(`TauCeti.AffineGrassmannian.isProjectiveOver_latticeChart`), with structure morphism
`TauCeti.AffineGrassmannian.latticeChartToSpec`, which is proper
(`TauCeti.AffineGrassmannian.isProper_latticeChartToSpec`).

Raising the pole order from `N` to `N + 1` is a closed immersion
`TauCeti.AffineGrassmannian.latticeChartTransition`, assembled from the closed transitions
`TauCeti.AffineGrassmannian.grassmannianStableWindowTransition` of the rank-`r` summands into the
rank-`(r + n)` summands. On points it views a lattice of pole order at most `N` as one of pole
order at most `N + 1`
(`TauCeti.AffineGrassmannian.latticeChartEquiv_comp_latticeChartTransition`), and
`TauCeti.AffineGrassmannian.stableCoproductKernel_comp_latticeChartTransition` describes its effect
on stable kernels.

The windows are the native Hahn-module lattice quotients; the comparison with Laurent-series
lattices uses Mathlib's localization algebra structure of `A⸨X⸩` over `A⟦X⟧`, as in
`TauCeti.ProjectiveLattice.boundedEquiv`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module.Grassmannian
open TauCeti.HahnModule
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

variable (R : Type u) [CommRing R] (n N : ℕ)

/-- The chart of pole order `N` of the loop Grassmannian of `GL_n`: the coproduct over the ranks
`0 ≤ r ≤ 2 N n` of the stable quotient Grassmannians of the window
`X ^ (-N) R⟦X⟧ⁿ / X ^ N R⟦X⟧ⁿ` with its truncated multiplication by `X`. -/
noncomputable abbrev latticeChart : Scheme.{u} :=
  schemeStableLocusCoproduct (2 * N * n) (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)

/-- The structure morphism of the chart of pole order `N`. -/
noncomputable abbrev latticeChartToSpec : latticeChart R n N ⟶ Spec (.of R) :=
  schemeStableLocusCoproductToSpec _ _

/-- The coefficient window of pole order `N` has rank `2 N n` at every prime. -/
private theorem rankAtStalk_latticeChartWindow (p : PrimeSpectrum R) :
    Module.rankAtStalk (latticeQuotient R (Fin n → R) (-(N : ℤ)) N) p = 2 * N * n := by
  have : Nontrivial R := p.nontrivial
  rw [rankAtStalk_latticeQuotient, Module.finrank_fin_fun,
    show ((N : ℤ) - -(N : ℤ)).toNat = 2 * N by omega]

/-- The chart of pole order `N` is projective over `Spec R`, with structure morphism
`latticeChartToSpec` (`Module.Grassmannian.over_schemeStableLocusCoproduct`). -/
instance isProjectiveOver_latticeChart : (latticeChart R n N).IsProjectiveOver R :=
  isProjectiveOver_sigma_schemeStableLocus _ _

/-- The chart of pole order `N` is proper over `Spec R`. -/
instance isProper_latticeChartToSpec : IsProper (latticeChartToSpec R n N) := by
  rw [latticeChartToSpec, ← over_schemeStableLocusCoproduct]
  exact Scheme.IsProjectiveOver.isProper R

variable {R n N}

section Points

variable (A : Type u) [CommRing A] [Algebra R A]

variable (R n N) in
/-- **The chart of pole order `N` represents the lattices of pole order at most `N`.** For every
commutative `R`-algebra `A`, possibly nonreduced, the lattices `Λ ⊆ A⸨X⸩ⁿ` with
`X ^ N A⟦X⟧ⁿ ⊆ Λ ⊆ X ^ (-N) A⟦X⟧ⁿ` correspond to the morphisms `Spec A ⟶ latticeChart R n N`
over `Spec R`. A lattice goes to the classifying morphism of its image in the window, whose
quotient may have nonconstant rank. -/
noncomputable def latticeChartEquiv :
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N} ≃
      {f : Spec (.of A) ⟶ latticeChart R n N //
        f ≫ latticeChartToSpec R n N = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (ProjectiveLattice.boundedTensorEquiv R A (Fin n) N).trans
    (stableQuotientEquiv A (2 * N * n) _ fun p ↦ (rankAtStalk_latticeChartWindow R n N p).le)

/-- The stable kernel classified by the point of a lattice is the kernel of the lattice in the
scalar-extended window. -/
@[simp]
theorem stableCoproductKernel_latticeChartEquiv
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    stableCoproductKernel _ _ (latticeChartEquiv R n N A Λ).val
        (latticeChartEquiv R n N A Λ).property =
      (ProjectiveLattice.boundedTensorEquiv R A (Fin n) N Λ).val := by
  rw [← stableQuotientEquiv_symm_apply_coe
    (hM := fun p ↦ (rankAtStalk_latticeChartWindow R n N p).le)]
  exact congrArg Subtype.val ((stableQuotientEquiv A _ _ _).symm_apply_apply _)

/-- The stable kernel classified by a point of the chart is the kernel of the lattice of this point
in the scalar-extended window. -/
theorem stableCoproductKernel_eq_latticeChartEquiv_symm (f : Spec (.of A) ⟶ latticeChart R n N)
    (hf : f ≫ latticeChartToSpec R n N = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    stableCoproductKernel _ _ f hf =
      (ProjectiveLattice.boundedTensorEquiv R A (Fin n) N
        ((latticeChartEquiv R n N A).symm ⟨f, hf⟩)).val := by
  simp only [← stableCoproductKernel_latticeChartEquiv, Equiv.apply_symm_apply]

/-- The lattice of a point of the chart consists of the vectors of `X ^ (-N) A⟦X⟧ⁿ` whose class
corresponds to a tensor in the stable kernel classified by the point. -/
theorem mem_latticeChartEquiv_symm_apply_iff
    (f : {f : Spec (.of A) ⟶ latticeChart R n N //
      f ≫ latticeChartToSpec R n N = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    {v : Fin n → A⸨X⸩} :
    v ∈ ((latticeChartEquiv R n N A).symm f).val ↔
      ∃ hv : v ∈ LaurentSeries.piLattice A (Fin n) (-(N : ℤ)),
        (LaurentSeries.piLatticeQuotientTensorEquiv R A (Fin n) (-(N : ℤ)) N).symm
          (Submodule.Quotient.mk ⟨v, hv⟩) ∈ stableCoproductKernel _ _ f.val f.property := by
  rw [latticeChartEquiv, Equiv.symm_trans_apply,
    ProjectiveLattice.mem_boundedTensorEquiv_symm_apply_iff, stableQuotientEquiv_symm_apply_coe]

end Points

section BaseChange

variable {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B]

attribute [local instance] ProjectiveLattice.instAlgebraPowerSeries
  ProjectiveLattice.instAlgebraLaurentSeries
  ProjectiveLattice.instIsScalarTowerPowerSeriesLaurentSeries
  ProjectiveLattice.instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- **Naturality of the chart points.** The point of the base change of a lattice along `A → B`
is the composite of the point of the lattice with `Spec B ⟶ Spec A`. -/
theorem latticeChartEquiv_baseChange
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    (latticeChartEquiv R n N B
      ⟨Λ.val.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
        (.finitePow (Fin n) (.linearMap A⸨X⸩ B⸨X⸩)), Λ.property.baseChange⟩).val =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (latticeChartEquiv R n N A Λ).val := by
  have hf : (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ (latticeChartEquiv R n N A Λ).val) ≫
      latticeChartToSpec R n N = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
    specMap_comp_stableCoproduct_toSpec _ _ _ (latticeChartEquiv R n N A Λ).property
      (IsScalarTower.toAlgHom R A B)
  rw [← stableCoproductKernel_inj _ _ _ (latticeChartEquiv R n N B _).property hf,
    stableCoproductKernel_latticeChartEquiv,
    stableCoproductKernel_specMap_comp _ _ _ (latticeChartEquiv R n N A Λ).property,
    stableCoproductKernel_latticeChartEquiv, ProjectiveLattice.boundedTensorEquiv_baseChange]

end BaseChange

section Transition

variable (n N) in
/-- The summand of the chart of pole order `N + 1` that receives the summand of quotient rank `r`
of the chart of pole order `N`: its quotient rank is `r + n`. -/
-- The body is exposed so that this summand is definitionally the target of the window transition.
@[expose] def latticeChartTransitionRank (r : Fin (2 * N * n + 1)) : Fin (2 * (N + 1) * n + 1) :=
  Fin.castLE (by linarith) (r.addNat n)

/-- The receiving summand has quotient rank `r + n`. -/
@[simp]
theorem coe_latticeChartTransitionRank (r : Fin (2 * N * n + 1)) :
    (latticeChartTransitionRank n N r : ℕ) = r + n :=
  (rfl)

variable (R n N) in
/-- The inclusion of the summand of quotient rank `r + n` into the chart of pole order `N + 1`,
with the window bounds `-(N + 1)` and `N + 1` written as in the window transition. -/
noncomputable def latticeChartSuccι (r : Fin (2 * N * n + 1)) :
    (schemeStableLocus (r + n)
      (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subscheme ⟶
        latticeChart R n (N + 1) :=
  Sigma.ι (fun r : Fin (2 * (N + 1) * n + 1) ↦ (schemeStableLocus (r : ℕ)
    (latticeQuotientShift R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))).subscheme)
    (latticeChartTransitionRank n N r)

/-- The summand inclusion is the coprojection of the summand of quotient rank `r + n`. -/
theorem latticeChartSuccι_def (r : Fin (2 * N * n + 1)) :
    latticeChartSuccι R n N r = Sigma.ι (fun r : Fin (2 * (N + 1) * n + 1) ↦
      (schemeStableLocus (r : ℕ) (latticeQuotientShift R (Fin n → R) (-((N + 1 : ℕ) : ℤ))
        ((N + 1 : ℕ) : ℤ))).subscheme) (latticeChartTransitionRank n N r) :=
  (rfl)

/-- The summand inclusion lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem latticeChartSuccι_toSpec (r : Fin (2 * N * n + 1)) :
    latticeChartSuccι R n N r ≫ latticeChartToSpec R n (N + 1) =
      (schemeStableLocus (r + n)
        (latticeQuotientShift R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))).subschemeι ≫
          toSpec R (latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1)) (r + n) :=
  ι_schemeStableLocusCoproductToSpec _ _ (latticeChartTransitionRank n N r)

/-- The summand inclusion is a closed immersion. -/
instance isClosedImmersion_latticeChartSuccι (r : Fin (2 * N * n + 1)) :
    IsClosedImmersion (latticeChartSuccι R n N r) :=
  TauCeti.AlgebraicGeometry.isClosedImmersion_sigmaι _ _

variable (R n N) in
/-- **The closed transition between lattice charts.** Raising the pole order from `N` to `N + 1`
sends the summand of quotient rank `r` to the summand of quotient rank `r + n` by the stable
window transition. -/
noncomputable def latticeChartTransition : latticeChart R n N ⟶ latticeChart R n (N + 1) :=
  Sigma.desc fun r : Fin (2 * N * n + 1) ↦
    grassmannianStableWindowTransition R n N r ≫ latticeChartSuccι R n N r

/-- On the summand of rank `r` the chart transition is the stable window transition into the
summand of rank `r + n`. -/
@[reassoc (attr := simp)]
theorem ι_latticeChartTransition (r : Fin (2 * N * n + 1)) :
    Sigma.ι (fun r : Fin (2 * N * n + 1) ↦ (schemeStableLocus (r : ℕ)
        (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subscheme) r ≫
          latticeChartTransition R n N =
      grassmannianStableWindowTransition R n N r ≫ latticeChartSuccι R n N r :=
  Sigma.ι_comp_desc _ _

/-- Raising the pole order is a closed immersion. -/
instance isClosedImmersion_latticeChartTransition :
    IsClosedImmersion (latticeChartTransition R n N) := by
  refine isClosedImmersion_sigmaDesc _ (fun r s hrs ↦ ?_) (locallyFinite_of_finite _)
  have hne : latticeChartTransitionRank n N r ≠ latticeChartTransitionRank n N s :=
    fun h ↦ hrs (Fin.ext (by simpa using congrArg Fin.val h))
  have hrange (r : Fin (2 * N * n + 1)) :
      Set.range (grassmannianStableWindowTransition R n N r ≫ latticeChartSuccι R n N r) ⊆
        (Sigma.ι (fun r : Fin (2 * (N + 1) * n + 1) ↦ (schemeStableLocus (r : ℕ)
          (latticeQuotientShift R (Fin n → R) (-((N + 1 : ℕ) : ℤ))
            ((N + 1 : ℕ) : ℤ))).subscheme) (latticeChartTransitionRank n N r)).opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  exact Disjoint.mono (hrange r) (hrange s)
    (TopologicalSpace.Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι _ _ _ hne))

/-- Raising the pole order is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem latticeChartTransition_toSpec :
    latticeChartTransition R n N ≫ latticeChartToSpec R n (N + 1) = latticeChartToSpec R n N := by
  refine Sigma.hom_ext _ _ fun r ↦ ?_
  rw [ι_latticeChartTransition_assoc, latticeChartSuccι_toSpec, ι_schemeStableLocusCoproductToSpec,
    grassmannianStableWindowTransition_comp_subschemeι_assoc, grassmannianWindowTransition_toSpec]

/-- **The chart transition on points.** The transition sends the point of a lattice of pole order
at most `N` to the point of the same lattice, of pole order at most `N + 1`. -/
theorem latticeChartEquiv_comp_latticeChartTransition {A : Type u} [CommRing A] [Algebra R A]
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (Fin n → A⸨X⸩) // Λ.IsBounded N}) :
    (latticeChartEquiv R n N A Λ).val ≫ latticeChartTransition R n N =
      (latticeChartEquiv R n (N + 1) A ⟨Λ.val, Λ.property.mono N.le_succ⟩).val := by
  set f := (latticeChartEquiv R n N A Λ).val
  have hf := (latticeChartEquiv R n N A Λ).property
  set g := (latticeChartEquiv R n (N + 1) A ⟨Λ.val, Λ.property.mono N.le_succ⟩).val
  have hg := (latticeChartEquiv R n (N + 1) A ⟨Λ.val, Λ.property.mono N.le_succ⟩).property
  -- compare the two morphisms on the clopen pieces where the quotient of `Λ` has rank `r`
  rw [← cancel_epi ((stableCoproductRank _ _ f).specCover (Function.Embedding.refl _))]
  refine Sigma.hom_ext _ _ fun r ↦ ?_
  rw [LocallyConstant.ι_specCover_assoc, LocallyConstant.ι_specCover_assoc]
  dsimp only [Function.Embedding.refl, Function.Embedding.coeFn_mk, id_eq]
  -- on that piece `f` is the native point of its local kernel `P`, which the transition enlarges;
  -- `erw` sees through the abbreviation `stableCoproductRing` of the coefficient ring of the piece
  erw [← stableCoproductPiece_comp_ι_assoc]
  set P := stableCoproductLocalPoint _ _ f hf r
  rw [← schemeStableLocusHomEquiv_stableCoproductLocalPoint _ _ f hf, ι_latticeChartTransition,
    schemeStableLocusHomEquiv_apply_comp_grassmannianStableWindowTransition_assoc]
  -- so it suffices that the base change of the kernel of `g` is the enlarged local kernel
  refine (specMap_comp_eq_of_ker_baseChangeMkQ_stableCoproductKernel _ _ g hg
    (latticeChartTransitionRank n N r)
    ⟨_, P.val.windowTransition_mem_invtSubmodule_iff.mpr P.property⟩ ?_).symm
  simp only [P, f, g, toSubmodule_windowTransition]
  rw [← ker_baseChangeMkQ_stableCoproductKernel, stableCoproductKernel_latticeChartEquiv,
    stableCoproductKernel_latticeChartEquiv,
    ProjectiveLattice.ker_baseChangeMkQ_boundedTensorEquiv_succ]
  -- the window bounds `N + 1` of the two sides agree up to the cast `↑(N + 1) = ↑N + 1`
  rfl

/-- **The chart transition on stable kernels.** The stable kernel of the image of a point `f` under
the transition is obtained from the stable kernel of `f` by taking the inverse image under the upper
projection `[-N,N+1) → [-N,N)` of windows and then the image under the lower inclusion
`[-N,N+1) → [-N-1,N+1)`. -/
theorem stableCoproductKernel_comp_latticeChartTransition {A : Type u} [CommRing A] [Algebra R A]
    (f : Spec (.of A) ⟶ latticeChart R n N)
    (hf : f ≫ latticeChartToSpec R n N = Spec.map (CommRingCat.ofHom (algebraMap R A))) :
    stableCoproductKernel _ _ (f ≫ latticeChartTransition R n N)
        (by rw [Category.assoc, latticeChartTransition_toSpec, hf]) =
      ((stableCoproductKernel _ _ f hf).comap
        ((latticeQuotientProjection R (Fin n → R) (-(N : ℤ))
          (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))).baseChange A)).map
        ((latticeQuotientInclusion R (Fin n → R)
          (by omega : -((N + 1 : ℕ) : ℤ) ≤ -N) ((N + 1 : ℕ) : ℤ)).baseChange A) := by
  obtain ⟨Λ, hΛ⟩ := (latticeChartEquiv R n N A).surjective ⟨f, hf⟩
  obtain rfl : (latticeChartEquiv R n N A Λ).val = f := congrArg Subtype.val hΛ
  rw [stableCoproductKernel_latticeChartEquiv, ← ProjectiveLattice.boundedTensorEquiv_succ,
    ← stableCoproductKernel_latticeChartEquiv, stableCoproductKernel_inj]
  exact latticeChartEquiv_comp_latticeChartTransition Λ

end Transition

end TauCeti.AffineGrassmannian
