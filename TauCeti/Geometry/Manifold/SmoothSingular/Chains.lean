/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Integration over smooth singular chains

`TauCeti.chainIntegral c φ` integrates a differential form over a finite linear combination of
smooth simplices, with coefficients in any ring `R` acting on the values of the form. It uses
`SmoothSimplex.integral` and Mathlib's `Finsupp.linearCombination`; coefficients of repeated
simplices are combined before integration.
It is linear in the chain, additive on continuous forms, and commutes with pullback along smooth
maps. No compactness or finite-dimensionality assumption on the manifold is needed.

`TauCeti.integrationCochain φ` is the same functional on the degree term of Mathlib's simplicial
chain complex of `smoothSingularSubcomplex`. The comparison uses the existing
`SSet.chainsLinearEquivFinsupp`, so integration uses the canonical chain complex, including its
induced maps. Its value on a simplex with coefficient `a` is `a • σ.integral φ`. Transporting the
simplex values of the integration cochain over `R` to an integral cochain gives the integral
integration cochain (`TauCeti.cochainValuesEquiv_symm_cochainValuesEquiv_integrationCochain`), and
integrating over an integral chain with its coefficients cast to `R` is integrating over the
integral chain (`TauCeti.integrationCochain_restrictScalarsChainMap_f`).
With real coefficients this is the chain pairing used to construct the de Rham comparison; with
integer coefficients it gives the periods of closed forms on integral smooth singular homology.
Stokes supplies the remaining compatibility with differentials needed for a cochain map. The
categorical statements use small spaces, as does the real singular cohomology comparison.

As with simplex integration, these are total Bochner integrals. Completeness of the coefficient
space makes them meaningful for continuous forms; additivity in the form requires continuity,
whereas linearity in a finite chain holds even for the total integral.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18, integration over smooth
  chains.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold Simplicial ContDiff

universe u

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

section Semiring

variable {R : Type*} [Semiring R] [Module R F]

/-- Integration of a form over a finite linear combination of smooth singular simplices, with
coefficients in a ring `R` acting on the values of the form. The integral on each simplex is the
total Bochner integral `SmoothSimplex.integral`. -/
def chainIntegral (c : SmoothSimplex I M p →₀ R) (φ : RoughForm I M F p) : F :=
  Finsupp.linearCombination R (fun σ ↦ σ.integral φ) c

/-- The chain integral is the finite sum of coefficient times simplex integral. -/
theorem chainIntegral_eq_sum (c : SmoothSimplex I M p →₀ R) (φ : RoughForm I M F p) :
    chainIntegral c φ = c.sum fun σ a ↦ a • σ.integral φ :=
  Finsupp.linearCombination_apply R _

/-- Integration of a chain consisting of one simplex. -/
@[simp]
theorem chainIntegral_single (σ : SmoothSimplex I M p) (a : R) (φ : RoughForm I M F p) :
    chainIntegral (Finsupp.single σ a) φ = a • σ.integral φ :=
  Finsupp.linearCombination_single R _ _

/-- The integral over the zero chain vanishes. -/
@[simp]
theorem chainIntegral_zero (φ : RoughForm I M F p) :
    chainIntegral (0 : SmoothSimplex I M p →₀ R) φ = 0 :=
  map_zero (Finsupp.linearCombination R _)

/-- Integration is additive in the chain, with no regularity assumption on the form. -/
@[simp]
theorem chainIntegral_add (c d : SmoothSimplex I M p →₀ R) (φ : RoughForm I M F p) :
    chainIntegral (c + d) φ = chainIntegral c φ + chainIntegral d φ :=
  map_add (Finsupp.linearCombination R _) c d

/-- Integration is homogeneous in the chain coefficients. -/
@[simp]
theorem chainIntegral_smul (a : R) (c : SmoothSimplex I M p →₀ R)
    (φ : RoughForm I M F p) : chainIntegral (a • c) φ = a • chainIntegral c φ :=
  map_smul (Finsupp.linearCombination R _) a c

/-- The zero form integrates to zero over every smooth chain. -/
@[simp]
theorem chainIntegral_zero_form (c : SmoothSimplex I M p →₀ R) :
    chainIntegral c (0 : RoughForm I M F p) = 0 := by
  simp [chainIntegral_eq_sum]

/-- Scalar multiplication of a form commutes with chain integration, also for complex-valued
forms and complex scalars. -/
@[simp]
theorem chainIntegral_smul_form {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] [SMulCommClass R 𝕜 F]
    (c : SmoothSimplex I M p →₀ R) (a : 𝕜) (φ : RoughForm I M F p) :
    chainIntegral c (a • φ) = a • chainIntegral c φ := by
  simp only [chainIntegral_eq_sum, SmoothSimplex.integral_smul, Finsupp.sum,
    Finset.smul_sum, smul_comm]

/-- Chain integration is additive on continuous forms. -/
theorem chainIntegral_add_form [IsManifold I 1 M] (c : SmoothSimplex I M p →₀ R)
    {φ ψ : RoughForm I M F p} (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ) :
    chainIntegral c (φ + ψ) = chainIntegral c φ + chainIntegral c ψ := by
  simp [chainIntegral_eq_sum, SmoothSimplex.integral_add _ hφ hψ, smul_add,
    Finsupp.sum, Finset.sum_add_distrib]

/-- In degree zero the chain integral is the coefficient-weighted sum of function values.
This includes the normalization that a unit point chain integrates the constant function one
to one. -/
theorem chainIntegral_ofFunction [CompleteSpace F] (c : SmoothSimplex I M 0 →₀ R) (a : M → F) :
    chainIntegral c (RoughForm.ofFunction I a) =
      c.sum fun σ r ↦ r • a (σ.toContinuousMap ⟨0, zero_mem_fullSimplex 0⟩) := by
  simp [chainIntegral_eq_sum]

section Naturality

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

/-- Integrating over the pushforward of a smooth chain is integrating the pulled-back form.
`mapDomain` adds coefficients when different simplices have the same image. -/
theorem chainIntegral_mapDomain {f : M → N} (hf : ContMDiff I J ∞ f)
    (c : SmoothSimplex I M p →₀ R) (ψ : RoughForm J N F p) :
    chainIntegral
        (Finsupp.mapDomain ((smoothSingularSubcomplexMap f hf).app (Opposite.op ⦋p⦌)) c) ψ =
      chainIntegral c (mpullback I J f ψ) := by
  simp only [chainIntegral, Finsupp.linearCombination_mapDomain, Function.comp_def,
    SmoothSimplex.integral_smoothSingularSubcomplexMap_app hf]

end Naturality

end Semiring

section Ring

variable {R : Type*} [Ring R] [Module R F]

/-- Reversing all coefficients negates the integral. -/
@[simp]
theorem chainIntegral_neg (c : SmoothSimplex I M p →₀ R) (φ : RoughForm I M F p) :
    chainIntegral (-c) φ = -chainIntegral c φ :=
  map_neg (Finsupp.linearCombination R _) c

/-- Integration takes the difference of two chains to the difference of their integrals. -/
@[simp]
theorem chainIntegral_sub (c d : SmoothSimplex I M p →₀ R) (φ : RoughForm I M F p) :
    chainIntegral (c - d) φ = chainIntegral c φ - chainIntegral d φ :=
  map_sub (Finsupp.linearCombination R _) c d

end Ring

section Cochain

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type} [Ring R] [Module R F]

/-- The linear functional on Mathlib's smooth singular chains with coefficients in `R` given by
integrating a form. It is a cochain in degree `p`; being a cocycle additionally requires a closed
form and Stokes. -/
def integrationCochain (φ : RoughForm I M F p) :
    ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).X p ⟶
      ModuleCat.of R F :=
  ModuleCat.ofHom ((Finsupp.linearCombination R (fun σ : SmoothSimplex I M p ↦ σ.integral φ)).comp
    (SSet.chainsLinearEquivFinsupp _ R p).toLinearMap)

/-- On canonical simplicial chains, integration is the finite coefficient sum. -/
theorem integrationCochain_apply (φ : RoughForm I M F p)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).X p) :
    (integrationCochain φ).hom c =
      chainIntegral ((smoothSingularSubcomplex I M : SSet).chainsLinearEquivFinsupp R p c) φ :=
  (rfl)

/-- The integration cochain takes a simplex with coefficient `a` to `a` times its integral. -/
@[simp]
theorem integrationCochain_ιChainComplex (φ : RoughForm I M F p) (σ : SmoothSimplex I M p)
    (a : R) :
    (integrationCochain φ).hom (((smoothSingularSubcomplex I M : SSet).ιChainComplex
      (R := ModuleCat.of R R) σ).hom a) = a • σ.integral φ := by
  rw [integrationCochain_apply (I := I),
    _root_.SSet.chainsLinearEquivFinsupp_ιChainComplex
      (smoothSingularSubcomplex I M : SSet) σ a]
  exact chainIntegral_single σ a φ

/-- The integral cochain with the simplex values of the integration cochain of a form over `R` is
its integral integration cochain. -/
theorem cochainValuesEquiv_symm_cochainValuesEquiv_integrationCochain (φ : RoughForm I M F p) :
    (cochainValuesEquiv ℤ (ModuleCat.of ℤ F) (smoothSingularSubcomplex I M : SSet) p).symm
        (cochainValuesEquiv R (ModuleCat.of R F) (smoothSingularSubcomplex I M : SSet) p
          (integrationCochain (R := R) φ)) =
      integrationCochain (R := ℤ) φ := by
  apply (cochainValuesEquiv ℤ (ModuleCat.of ℤ F) (smoothSingularSubcomplex I M : SSet)
    p).injective
  funext σ
  rw [LinearEquiv.apply_symm_apply, cochainValuesEquiv_apply, cochainValuesEquiv_apply,
    integrationCochain_ιChainComplex, integrationCochain_ιChainComplex, one_smul, one_smul]

/-- Integrating a form over a smooth integral chain with its coefficients cast to `R` is
integrating it over the integral chain. -/
theorem integrationCochain_restrictScalarsChainMap_f (φ : RoughForm I M F p)
    (x : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℤ ℤ)).X p) :
    (integrationCochain (R := R) φ).hom
        (((smoothSingularSubcomplex I M : SSet).restrictScalarsChainMap (Int.castRingHom R)
          (ModuleCat.unitToRestrictScalars (Int.castRingHom R))).f p x) =
      (integrationCochain (R := ℤ) φ).hom x := by
  obtain ⟨f, rfl⟩ :=
    ((smoothSingularSubcomplex I M : SSet).chainsLinearEquivFinsupp ℤ p).symm.surjective x
  induction f using Finsupp.induction_linear with
  -- In the first two cases, `exact` reads the zero and the sum of the restriction of scalars of the
  -- chains over `R` as those of the chains over `R`, which are the same by definition; `rw` does
  -- not see this, as the two modules have different types.
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero (integrationCochain (R := R) φ).hom
  | add f g hf hg =>
    rw [map_add, map_add, map_add, ← hf, ← hg]
    exact map_add (integrationCochain (R := R) φ).hom _ _
  | single σ v =>
    rw [SSet.chainsLinearEquivFinsupp_symm_single, ← ConcreteCategory.comp_apply,
      SSet.ιChainComplex_restrictScalarsChainMap_f, ConcreteCategory.comp_apply,
      ModuleCat.unitToRestrictScalars_apply]
    -- Restriction of scalars does not change the underlying function of `ιChainComplex σ`, so
    -- the left side is the integral of the chain of `σ` over `R` with coefficient `v`.
    refine (integrationCochain_ιChainComplex (R := R) φ σ _).trans ?_
    rw [integrationCochain_ιChainComplex, eq_intCast, Int.cast_smul_eq_zsmul]

/-- Integrating the zero form gives the zero cochain. -/
@[simp]
theorem integrationCochain_zero :
    integrationCochain (R := R) (0 : RoughForm I M F p) = 0 := by
  apply ModuleCat.hom_ext
  ext c
  simp [integrationCochain_apply (I := I)]

/-- The integration cochain of the negative of a form is the negative cochain. -/
@[simp]
theorem integrationCochain_neg (φ : RoughForm I M F p) :
    integrationCochain (R := R) (-φ) = -integrationCochain φ := by
  apply ModuleCat.hom_ext
  ext c
  simp [integrationCochain_apply (I := I), chainIntegral_eq_sum]

/-- The integration cochain is homogeneous in the form. -/
@[simp]
theorem integrationCochain_smul [SMulCommClass R ℝ F] (a : ℝ) (φ : RoughForm I M F p) :
    integrationCochain (R := R) (a • φ) = a • integrationCochain φ := by
  apply ModuleCat.hom_ext
  ext c
  simp [integrationCochain_apply (I := I)]

/-- Integration takes addition of continuous forms to addition of cochains. -/
theorem integrationCochain_add [IsManifold I 1 M] {φ ψ : RoughForm I M F p}
    (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ) :
    integrationCochain (R := R) (φ + ψ) = integrationCochain φ + integrationCochain ψ := by
  apply ModuleCat.hom_ext
  ext c
  simp [integrationCochain_apply (I := I), chainIntegral_add_form _ hφ hψ]

/-- Integration takes subtraction of continuous forms to subtraction of cochains. -/
theorem integrationCochain_sub [IsManifold I 1 M] {φ ψ : RoughForm I M F p}
    (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ) :
    integrationCochain (R := R) (φ - ψ) = integrationCochain φ - integrationCochain ψ := by
  rw [sub_eq_add_neg, integrationCochain_add hφ hψ.neg, integrationCochain_neg, ← sub_eq_add_neg]

/-- Integration takes the sum of two smooth forms to the sum of their cochains. -/
theorem SmoothForm.integrationCochain_add [IsManifold I 1 M] (φ ψ : SmoothForm I M F p) :
    integrationCochain (R := R) (φ + ψ).val = integrationCochain φ.val + integrationCochain ψ.val :=
  TauCeti.integrationCochain_add (φ.isSmoothForm.of_le (by simp)) (ψ.isSmoothForm.of_le (by simp))

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]

/-- The integration cochain is natural for the actual chain map induced by a smooth map. -/
@[reassoc]
theorem integrationCochain_naturality {f : M → N} (hf : ContMDiff I J ∞ f)
    (ψ : RoughForm J N F p) :
    (SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) (ModuleCat.of R R)).f p ≫
      integrationCochain ψ = integrationCochain (mpullback I J f ψ) := by
  apply ModuleCat.hom_ext
  ext c
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, integrationCochain_apply (I := I),
    integrationCochain_apply (I := J), SSet.chainsLinearEquivFinsupp_chainComplexMap_f,
    chainIntegral_mapDomain hf]

/-- Element form of `TauCeti.integrationCochain_naturality`: integrating over the pushforward of a
chain is integrating the pulled-back form. -/
theorem integrationCochain_chainComplexMap_apply {f : M → N} (hf : ContMDiff I J ∞ f)
    (ψ : RoughForm J N F p)
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).X p) :
    (integrationCochain ψ).hom
        (((SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) (ModuleCat.of R R)).f p).hom
          c) =
      (integrationCochain (mpullback I J f ψ)).hom c := by
  rw [← integrationCochain_naturality hf, ModuleCat.hom_comp, LinearMap.comp_apply]

end Cochain

end TauCeti
