/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Grauert
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Comparison
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Ordered
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange

import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Kernel
import TauCeti.RingTheory.LocalProperties.Fiber.KernelBaseChange

/-!
# Grauert's theorem

Let `R` be a reduced Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal (for
instance a separated one), and `M` a quasi-coherent sheaf on `X` with stalks flat over `R` whose
cohomology modules `Hⁿ(X, M)` are finitely generated, as for a coherent sheaf flat over `R` on a
proper scheme. For a prime `p` of `R`, write `X_p = X ×_R κ(p)` for the fibre and `M_p` for the
pullback of `M` to it. Fix a degree `n` and suppose that `p ↦ dim_{κ(p)} Hⁿ(X_p, M_p)` is locally
constant on `Spec R`. Then:

* `Hⁿ(X, M)` is a finite projective `R`-module, that is a locally free sheaf on `Spec R`
  (`TauCeti.AlgebraicGeometry.projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber`),
  whose rank at `p` is `dim_{κ(p)} Hⁿ(X_p, M_p)`
  (`TauCeti.AlgebraicGeometry.rankAtStalk_cohomology_eq_finrank_cohomology_fiber`);
* its formation commutes with every base change: for every `R`-algebra `R'`, with
  `Y = X ×_R R'` and projection `g : Y ⟶ X`, the canonical map
  `R' ⊗_R Hⁿ(X, M) ⟶ Hⁿ(Y, g^* M)` is bijective
  (`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_of_isLocallyConstant`);
* the canonical base change map is also bijective in the previous degree
  (`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_of_isLocallyConstant_succ`).

In particular, if `Hⁿ` vanishes on every fibre then `Hⁿ⁻¹` commutes with every base change.
For `n = 1` the module of global sections is moreover
finite projective, with rank `dim_{κ(p)} H⁰(X_p, M_p)` at `p`
(`projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber`,
`rankAtStalk_cohomology_zero_eq_finrank_cohomology_fiber`): for a family
of curves, vanishing of `H¹` on the fibres makes `H⁰` locally free, with formation commuting with
every base change.

The proof applies the algebraic Grauert theorem for complexes
(`HomologicalComplex.projective_homology_of_isLocallyConstant` and its companions) to the bounded
complex `P` of finite projective `R`-modules computing the cohomology of every base change of `M`
(`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback_of_compactSpace`).

The fibres in the statements over all of `Spec R` are the concrete pullbacks
`pullback (X ↘ Spec R) (Spec κ(p) ⟶ Spec R)`; the base change statements accept any pullback
square. The canonical map is identified with the homology base change comparison through a
finite affine Čech cover. This comparison agrees with geometric pullback on tensors with scalar `1`.

The kernel of the first Čech differential gives a separate cohomology and base change criterion
in degree zero over any Noetherian ring, reduced or not. If the base change map
`κ(m) ⊗_R H⁰(X, M) ⟶ H⁰(X_m, M_m)` is surjective for
every maximal ideal `m` of `R`, then `R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)` is bijective for every
scalar extension `R → R'`
(`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_forall_surjective`), and
`H⁰(X, M)` is a projective `R`-module
(`TauCeti.AlgebraicGeometry.projective_cohomology_zero_of_forall_surjective`). Here surjectivity on
global sections is surjectivity of the kernel comparison of the Čech complex, hence of that of
the finite projective complex `P`, which is the base change map on the kernel of its first
differential (`ModuleCat.epi_kernelComparison_extendScalars_iff`); surjectivity at every closed
point makes the cokernel of that differential projective
(`LinearMap.projective_quotient_range_of_forall_surjective_tensorKer_residueField`), so that
extension of scalars preserves its kernel.

## References

* Axel Delaval, Jie Xu and Shitan Xu, Jacobian formalization: the finite projective models
  and their use in cohomology base change motivated this adaptation.
* D. Mumford, *Abelian Varieties*, §5, Corollary 2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorems III.12.9 and III.12.11.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Module TensorProduct ComplexShape Opposite
open TopologicalSpace
open TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

section Grauert

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent]

omit [M.IsQuasicoherent] in
/-- The fibre cohomology dimension, read on the complex `P`, is locally constant. -/
private lemma isLocallyConstant_finrank_homology_extendScalars
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hPY : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
      (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) → ∀ n : ℕ,
      Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        _).obj P).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n))
    {n : ℕ} (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n)) :
    IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        _).obj P).homology (n : ℤ)) := by
  convert h using 2 with p
  obtain ⟨e⟩ := hPY p.asIdeal.ResidueField (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) _
    (IsPullback.of_hasPullback _ _) n
  exact e.finrank_eq

variable [IsNoetherianRing R] [IsReduced R] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n)) {n : ℕ}
  (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
    (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n))

include hM hfin h

/-- **Grauert's theorem: cohomology is locally free.** Let `R` be a reduced Noetherian ring, `X`
a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X` with
stalks flat over `R` and finitely generated cohomology. If `p ↦ dim_{κ(p)} Hⁿ(X_p, M_p)` is
locally constant on `Spec R`, then `Hⁿ(X, M)` is a projective `R`-module; it is finite by
hypothesis. -/
theorem projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber :
    Module.Projective R (Cohomology M n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP (n - 1)).1
  have := (hP n).1
  have := (hP n).2
  have := (hP (n + 1)).1
  have := (hP (n + 1)).2
  have := Module.finitePresentation_of_projective R (P.X n)
  have := P.projective_homology_of_isLocallyConstant (CochainComplex.prev ℤ n)
    (CochainComplex.next ℤ n) (isLocallyConstant_finrank_homology_extendScalars M P hPY h)
  obtain ⟨e⟩ := hPX n
  exact Module.Projective.of_equiv e

/-- **Grauert's theorem: the rank of cohomology.** Under the hypotheses of
`projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber`, the rank of the locally
free module `Hⁿ(X, M)` at `p` is `dim_{κ(p)} Hⁿ(X_p, M_p)`. -/
theorem rankAtStalk_cohomology_eq_finrank_cohomology_fiber (p : PrimeSpectrum R) :
    rankAtStalk (Cohomology M n) p = finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP n).1
  have := (hP (n + 1)).1
  have := (hP (n + 1)).2
  obtain ⟨e⟩ := hPX n
  obtain ⟨e'⟩ := hPY p.asIdeal.ResidueField (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) _
    (IsPullback.of_hasPullback _ _) n
  rw [← rankAtStalk_eq_of_equiv e, ← e'.finrank_eq]
  exact P.rankAtStalk_homology_eq_finrank_fiber_homology_of_isLocallyConstant
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (isLocallyConstant_finrank_homology_extendScalars M P hPY h) p

omit h in
/-- **Grauert's theorem in degree zero: global sections are locally free.** Let `R` be a reduced
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a
quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated cohomology. If
`p ↦ dim_{κ(p)} H¹(X_p, M_p)` is locally constant on `Spec R`, for instance if `H¹` vanishes on
every fibre, then `H⁰(X, M)` is a projective `R`-module; its formation commutes with every base
change by `bijective_cohomologyBaseChange_of_isLocallyConstant_succ`. -/
theorem projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) :
    Module.Projective R (Cohomology M 0) := by
  obtain ⟨P, hP₀, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP 0).2
  have := (hP 1).1
  have := (hP 1).2
  have := (hP (((1 : ℕ) : ℤ) + 1)).1
  have := (hP (((1 : ℕ) : ℤ) + 1)).2
  -- The complex `P` vanishes in degree `-1`, so its homology in degree `0` is a kernel.
  have hd : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have := P.flat_homology_prev_of_isLocallyConstant (i := 0) (j := ((1 : ℕ) : ℤ)) (by simp)
    (CochainComplex.next ℤ _) (isLocallyConstant_finrank_homology_extendScalars M P hPY h)
    (CochainComplex.prev ℤ 0) (by simp) hd
  obtain ⟨e⟩ := hPX 0
  have := Module.Flat.of_linearEquiv e.symm
  have := hfin 0
  have := Module.finitePresentation_of_finite R (Cohomology M 0)
  exact Module.Flat.projective_of_finitePresentation

end Grauert

section CechBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent]

variable {ι : Type u} (U : ι → X.Opens)
  {S : Type u} [CommRing S] [Algebra R S]

variable [Finite ι] [IsNoetherianRing R]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))

include hU hcover hM hfin

/-- An algebraic base change criterion on the finite projective model gives the corresponding
criterion for Čech cohomology. The local constancy hypothesis transfers in degree `m`. -/
private lemma homologyBaseChange_cech_bijective_of_finiteProjective (n m : ℕ)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of R))
      m p)
    (criterion : ∀ (P : CochainComplex (ModuleCat.{u} R) ℤ)
      [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)],
      (IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          _).obj P).homology (m : ℤ))) →
      Function.Bijective (P.homologyBaseChange (CochainComplex.prev ℤ (n : ℤ))
        (CochainComplex.next ℤ (n : ℤ)) S)) :
    Function.Bijective (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).homologyBaseChange
        (rfl : (ComplexShape.up ℕ).prev n = _)
        (CochainComplex.next ℕ n) S) := by
  classical
  have hAffine (i : ι) : IsAffineOpen (U i) := by
    simpa only [Finset.inf_singleton] using hU {i} (Finset.singleton_nonempty i)
  have : CompactSpace X := by
    constructor
    have hcompact := isCompact_iUnion (fun i ↦ (hAffine i).isCompact)
    rwa [← TopologicalSpace.Opens.coe_iSup, hcover, TopologicalSpace.Opens.coe_top] at hcompact
  have : QuasiSeparatedSpace X :=
    Scheme.quasiSeparatedSpace_of_isOpenCover U (.mk hcover) hAffine fun i j ↦ by
      simpa only [Finset.inf_insert, Finset.inf_singleton, TopologicalSpace.Opens.coe_inf] using
        (hU {i, j} (Finset.insert_nonempty _ _)).isCompact
  simp_rw [fiberCohomologyFinrank_eq_finrank_cohomology_pullback] at h
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨P, ψ, -, -, hP, hψ, hψ', hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  have := hψ' S (algebraMap R S)
  let : ∀ i, Module.Finite R (P.X i) := fun i ↦ (hP i).1
  let : ∀ i, Module.Projective R (P.X i) := fun i ↦ (hP i).2
  exact (homologyBaseChange_bijective_iff_cech_of_quasiIsoAt M U P ψ n).1
    (criterion P (isLocallyConstant_finrank_homology_extendScalars M P hPY h))

variable [IsReduced R]

/-- Over a reduced Noetherian affine base, suppose the quasi-coherent module has flat stalks and
finite cohomology and the finite cover has affine nonempty finite intersections. Local constancy
of the fibre cohomology dimension makes the Čech base change map bijective in that degree. -/
theorem homologyBaseChange_cech_bijective_of_isLocallyConstant (n : ℕ)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of R))
      n p) :
    Function.Bijective (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).homologyBaseChange
        (rfl : (ComplexShape.up ℕ).prev n = _)
        (CochainComplex.next ℕ n) S) := by
  refine homologyBaseChange_cech_bijective_of_finiteProjective M U hU hcover hM hfin n n h ?_
  intro P _ _ hP
  exact P.homologyBaseChange_bijective_of_isLocallyConstant
    (CochainComplex.prev ℤ (n : ℤ)) (CochainComplex.next ℤ (n : ℤ)) hP S

/-- Under the same hypotheses on the base, module, and cover as
`homologyBaseChange_cech_bijective_of_isLocallyConstant`, local constancy of the fibre cohomology
dimension in degree `n + 1` makes the Čech base change map bijective in degree `n`. -/
theorem homologyBaseChange_cech_bijective_of_isLocallyConstant_succ (n : ℕ)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of R))
      (n + 1) p) :
    Function.Bijective (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).homologyBaseChange
        (rfl : (ComplexShape.up ℕ).prev n = _)
        (CochainComplex.next ℕ n) S) := by
  refine homologyBaseChange_cech_bijective_of_finiteProjective M U hU hcover hM hfin n (n + 1) h ?_
  intro P _ _ hP
  exact P.homologyBaseChange_bijective_prev_of_isLocallyConstant (i := (n : ℤ)) (by simp)
    (CochainComplex.next ℤ _) hP (CochainComplex.prev ℤ (n : ℤ)) (by simp) S


end CechBaseChange

section CanonicalBaseChange

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}

include hM hfin

/-- **Grauert's theorem: canonical base change.** Suppose `X` is quasi-compact with affine
diagonal over a reduced Noetherian affine base and the quasi-coherent module has flat stalks and
finite cohomology. If the fibre cohomology dimension is locally constant in degree `n`, the
canonical base change map in degree `n` is bijective. -/
theorem bijective_cohomologyBaseChange_of_isLocallyConstant {n : ℕ}
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of R))
      n p)
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M n) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  exact (bijective_cohomologyBaseChange_iff_bijective_homologyBaseChange H U M hU hcover n).2
    (homologyBaseChange_cech_bijective_of_isLocallyConstant M U hU hcover hM hfin n h)

/-- **Grauert's theorem: canonical base change in the previous degree.** Under the same
hypotheses on the base, scheme, and module as `bijective_cohomologyBaseChange_of_isLocallyConstant`,
local constancy of the fibre cohomology dimension in degree `n + 1` makes the canonical base
change map bijective in degree `n`. -/
theorem bijective_cohomologyBaseChange_of_isLocallyConstant_succ {n : ℕ}
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of R))
      (n + 1) p)
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M n) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  exact (bijective_cohomologyBaseChange_iff_bijective_homologyBaseChange H U M hU hcover n).2
    (homologyBaseChange_cech_bijective_of_isLocallyConstant_succ M U hU hcover hM hfin n h)

end CanonicalBaseChange

section GrauertGlobalSections

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))

include hM hfin

/-- **Grauert's theorem in degree zero: the rank of global sections.** Under the hypotheses of
`projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber`, the rank of the
locally free module `H⁰(X, M)` at `p` is `dim_{κ(p)} H⁰(X_p, M_p)`. In particular the function
`p ↦ dim_{κ(p)} H⁰(X_p, M_p)` is locally constant. -/
theorem rankAtStalk_cohomology_zero_eq_finrank_cohomology_fiber
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1))
    (p : PrimeSpectrum R) :
    rankAtStalk (Cohomology M 0) p = finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) := by
  have := projective_cohomology_zero_of_isLocallyConstant_finrank_cohomology_one_fiber M hM hfin h
  have := hfin 0
  have : QuasiSeparatedSpace X :=
    (quasiSeparatedSpace_iff_quasiSeparated X).2 ⟨inferInstance⟩
  have h' : IsLocallyConstant fun p : PrimeSpectrum R ↦ fiberCohomologyFinrank M (X ↘ Spec (.of
    R)) 1 p := by
    simpa only [fiberCohomologyFinrank_eq_finrank_cohomology_pullback] using h
  let e := LinearEquiv.ofBijective _
    (bijective_cohomologyBaseChange_of_isLocallyConstant_succ M hM hfin (n := 0) h'
      (Y := pullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (IsPullback.of_hasPullback _ _))
  rw [rankAtStalk_eq]
  exact e.finrank_eq

end GrauertGlobalSections

section CohomologyAndBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] [IsNoetherianRing R] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))
  (h : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective (cohomologyBaseChange (R := R)
    (R' := I.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) M 0))

include hM hfin h

/-- The comparison complex of cohomology and base change in degree zero. Under its hypotheses
there are a finite ordered open cover `U` of `X` with affine finite intersections and a finite
projective complex `K` with a quasi-isomorphism `ψ` to the ordered Čech complex of `M` for `U`,
preserved by every extension of scalars, such that the base change maps
`κ(m) ⊗[R] ker d → ker (κ(m) ⊗ d)` on the kernel of the differential `d` of `K` from degree zero
to degree one are surjective at every maximal ideal `m`. Indeed, surjectivity of the base change
map on `H⁰` to the fibre is that of the kernel comparison of the Čech complex, hence of that of
`K`, which is this base change map on kernels. -/
private lemma exists_finite_projective_complex_forall_surjective_tensorKer :
    ∃ (ι : Type u) (_ : Finite ι) (_ : LinearOrder ι) (U : ι → X.Opens)
      (_ : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (_ : ⨆ i, U i = ⊤)
      (K : CochainComplex (ModuleCat.{u} R) ℤ) (_ : K.IsStrictlyGE 0)
      (ψ : K ⟶ orderedCechComplex R U M) (_ : QuasiIso ψ),
      (∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i)) ∧
      (∀ (R' : Type u) [CommRing R'] (f : R →+* R'),
        QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ)) ∧
      ∀ (I : Ideal R) [I.IsMaximal],
        Function.Surjective ((K.d 0 1).hom.tensorKer I.ResidueField I.ResidueField) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨K, ψ, hK₀, -, hK, hψ, hψ', -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  refine ⟨ι, inferInstance, inferInstance, U, hU, hcover, K, hK₀, ψ, hψ, hK, hψ', fun I _ ↦ ?_⟩
  have := hψ' I.ResidueField (algebraMap R I.ResidueField)
  have := epi_sectionsPullbackExtend_app_top_of_surjective_cohomologyBaseChange_zero _ M (h I)
  have := epi_kernelComparison_of_epi_sectionsPullbackExtend_app_top (R := R)
    (R' := I.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) U M hU hcover
  exact (ModuleCat.epi_kernelComparison_extendScalars_iff _).1
    ((epi_kernelComparison_cech_iff_epi_kernelComparison_ordered (R' := I.ResidueField)
      U M K ψ).1 ‹_›)

/-- **Cohomology and base change in degree zero.** Let `R` be a Noetherian ring, `X` a
quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X` with
stalks flat over `R` and finitely generated cohomology. If for every maximal ideal `m` of `R` the
base change map `κ(m) ⊗_R H⁰(X, M) ⟶ H⁰(X_m, M_m)` to the fibre is surjective, then the base
change map `R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)` is bijective for every scalar extension `R → R'`,
where `Y = X ×_R R'`. -/
theorem bijective_cohomologyBaseChange_zero_of_forall_surjective
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  obtain ⟨ι, _, _, U, hU, hcover, K, _, ψ, _, hK, hψ, hs⟩ :=
    exists_finite_projective_complex_forall_surjective_tensorKer M hM hfin h
  have := (hK 0).1
  have := (hK 1).2
  -- Surjectivity at the closed points makes the cokernel of the first differential of `K`
  -- projective, so that every extension of scalars preserves its kernel.
  have := LinearMap.projective_quotient_range_of_forall_surjective_tensorKer_residueField _ hs
  have := hψ R' (algebraMap R R')
  have := ModuleCat.isIso_kernelComparison_extendScalars_of_projective_quotient (S := R') (K.d 0 1)
  have := isIso_kernelComparison_cech_of_isIso_kernelComparison_ordered (R' := R') U M K ψ
  have := isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison H U M hU hcover
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend H M

/-- **Cohomology and base change in degree zero: global sections are locally free.** Under the
hypotheses of `bijective_cohomologyBaseChange_zero_of_forall_surjective`, `H⁰(X, M)` is a
projective `R`-module. -/
theorem projective_cohomology_zero_of_forall_surjective :
    Module.Projective R (Cohomology M 0) := by
  obtain ⟨ι, _, _, U, hU, hcover, K, _, ψ, _, hK, -, hs⟩ :=
    exists_finite_projective_complex_forall_surjective_tensorKer M hM hfin h
  have := (hK 0).1
  have := (hK 0).2
  have := (hK 1).2
  have := (LinearMap.projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField
    _ hs).1 inferInstance
  -- `K` vanishes in negative degrees, so its homology in degree `0` is the kernel of its first
  -- differential.
  let eK : K.homology 0 ≅ ModuleCat.of R (LinearMap.ker (K.d 0 1).hom) :=
    K.homologyIsoKernel 0 ≪≫ ModuleCat.kernelIsoKer _
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU hcover 0
  exact Module.Projective.of_equiv
    (eK.symm.toLinearEquiv ≪≫ₗ (asIso (HomologicalComplex.homologyMap ψ 0)).toLinearEquiv ≪≫ₗ e)

end CohomologyAndBaseChange

end TauCeti.AlgebraicGeometry
