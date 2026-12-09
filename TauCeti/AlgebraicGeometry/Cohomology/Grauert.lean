/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Grauert
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Kernel
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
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
  `Y = X ×_R R'` and projection `g : Y ⟶ X`, `Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)`
  (`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback`);
* so does `Hⁿ⁻¹`: `Hⁿ⁻¹(Y, g^* M) ≅ R' ⊗_R Hⁿ⁻¹(X, M)`
  (`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback_of_succ`).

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

The base change isomorphisms above are stated as the existence of `R'`-linear equivalences, as in
`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`. The fibres in the
statements over all of `Spec R` are the concrete pullbacks
`pullback (X ↘ Spec R) (Spec κ(p) ⟶ Spec R)`; the base change statements accept any pullback
square. In degree zero, if `p ↦ dim_{κ(p)} H⁰(X_p, M_p)` is locally constant, the canonical map
`TauCeti.AlgebraicGeometry.cohomologyBaseChange H M 0 : R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)` is
bijective for every scalar extension `R → R'`
(`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_isLocallyConstant`). Its proof
shows that extension of scalars preserves the kernel of the Čech differential from degree zero
to degree one, and applies
`TauCeti.AlgebraicGeometry.isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison` and
`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend`.

The same comparison gives cohomology and base change in degree zero over any Noetherian ring,
reduced or not. If the base change map `κ(m) ⊗_R H⁰(X, M) ⟶ H⁰(X_m, M_m)` is surjective for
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

/-- **Grauert's theorem: cohomology commutes with base change.** Under the hypotheses of
`projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber`, for every `R`-algebra `R'`
and every base change `Y = X ×_R R'` with projection `g : Y ⟶ X`,
`Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback (R' : Type u) [CommRing R'] [Algebra R R']
    {Y : Scheme.{u}} [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Nonempty (R' ⊗[R] Cohomology M n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP n).1
  have := (hP (n + 1)).1
  have := (hP (n + 1)).2
  obtain ⟨e⟩ := hPX n
  obtain ⟨e'⟩ := hPY R' Y g H n
  let e'' := LinearEquiv.ofBijective _ (P.homologyBaseChange_bijective_of_isLocallyConstant
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (isLocallyConstant_finrank_homology_extendScalars M P hPY h) R')
  exact ⟨(LinearEquiv.baseChange R R' _ _ e).symm ≪≫ₗ e'' ≪≫ₗ e'⟩

omit h in
/-- **Grauert's theorem: the previous cohomology commutes with base change.** Let `R` be a reduced
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent
sheaf on `X` with stalks flat over `R` and finitely generated cohomology. If
`p ↦ dim_{κ(p)} Hⁿ⁺¹(X_p, M_p)` is locally constant on `Spec R`, then for every `R`-algebra `R'`
and every base change `Y = X ×_R R'` with projection `g : Y ⟶ X`,
`Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback_of_succ
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) (n + 1)))
    (R' : Type u) [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Nonempty (R' ⊗[R] Cohomology M n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP ((n + 1 : ℕ) : ℤ)).1
  have := (hP ((n + 1 : ℕ) : ℤ)).2
  have := (hP ((n + 1 : ℕ) + 1 : ℤ)).1
  have := (hP ((n + 1 : ℕ) + 1 : ℤ)).2
  obtain ⟨e⟩ := hPX n
  obtain ⟨e'⟩ := hPY R' Y g H n
  let e'' := LinearEquiv.ofBijective _
    (P.homologyBaseChange_bijective_prev_of_isLocallyConstant (i := (n : ℤ)) (by simp)
      (CochainComplex.next ℤ _) (isLocallyConstant_finrank_homology_extendScalars M P hPY h)
      (CochainComplex.prev ℤ n) (by simp) R')
  exact ⟨(LinearEquiv.baseChange R R' _ _ e).symm ≪≫ₗ e'' ≪≫ₗ e'⟩

omit h in
/-- **Grauert's theorem in degree zero: global sections are locally free.** Let `R` be a reduced
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a
quasi-coherent sheaf on `X` with stalks flat over `R` and finitely generated cohomology. If
`p ↦ dim_{κ(p)} H¹(X_p, M_p)` is locally constant on `Spec R`, for instance if `H¹` vanishes on
every fibre, then `H⁰(X, M)` is a projective `R`-module; its formation commutes with every base
change by `nonempty_linearEquiv_tensor_cohomology_pullback_of_succ`. -/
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

omit h in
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
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_succ M hM hfin (n := 0) h
    p.asIdeal.ResidueField (Y := pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
    (IsPullback.of_hasPullback _ _)
  rw [rankAtStalk_eq]
  exact e.finrank_eq

end Grauert

/-- A complex `K` with a map `ψ` to the ordered Čech complex of `M` for `U`, which is a
quasi-isomorphism before and after extension of scalars along `R → R'`, has the same comparison
map of extension of scalars on the kernel of the differential from degree zero to degree one as
the Čech complex of `M` for `U`, up to isomorphism of arrows. -/
private noncomputable def kernelComparisonCechArrowIso {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) {ι : Type u}
    [LinearOrder ι] (U : ι → X.Opens) (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsStrictlyGE 0]
    (ψ : K ⟶ orderedCechComplex R U M) [QuasiIso ψ]
    [QuasiIso (((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex (.up ℤ)).map ψ)] :
    Arrow.mk (kernelComparison (K.d 0 1) (ModuleCat.extendScalars (algebraMap R R'))) ≅
      Arrow.mk (kernelComparison (((cechComplexFunctor U).obj
        ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
        (ModuleCat.extendScalars (algebraMap R R'))) := by
  let F := ModuleCat.extendScalars (algebraMap R R')
  let P := (sectionsBasePresheafFunctor R).obj M
  let C := (cechComplexFunctor U).obj P
  let C' := C.extend embeddingUpNat
  let E := strictMonoCechComplexHomotopyEquiv U P
  let θ : orderedCechComplex R U M ⟶ C' := HomologicalComplex.extendMap E.inv embeddingUpNat
  have hθ : HomologicalComplex.homotopyEquivalences (ModuleCat R) (.up ℤ) θ :=
    (HomologicalComplex.homotopyEquivalences_extendMap_iff E.inv embeddingUpNat).2
      ⟨E.symm, rfl⟩
  have : QuasiIso θ := homotopyEquivalences_le_quasiIso _ _ _ hθ
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map θ) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (F.homotopyEquivalences_mapHomologicalComplex_map θ hθ)
  let e₀ := C.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := C.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have he : C'.d 0 1 ≫ e₁.hom = e₀.hom ≫ C.d 0 1 := by
    have hd : C'.d 0 1 = e₀.hom ≫ C.d 0 1 ≫ e₁.inv :=
      HomologicalComplex.extend_d_eq C _ (embeddingUpNat_f 0) (embeddingUpNat_f 1)
    rw [hd, Category.assoc, Category.assoc, e₁.inv_hom_id, Category.comp_id]
  have he' : F.map (C'.d 0 1) ≫ (F.mapIso e₁).hom = (F.mapIso e₀).hom ≫ F.map (C.d 0 1) := by
    simpa only [Functor.mapIso_hom, ← F.map_comp] using F.congr_map he
  have : IsIso (kernel.map _ _ _ _ he) := (kernel.mapIso _ _ e₀ e₁ he).isIso_hom
  have : IsIso (kernel.map _ _ _ _ he') :=
    (kernel.mapIso _ _ (F.mapIso e₀) (F.mapIso e₁) he').isIso_hom
  -- Pass from `K` to the ordered Čech complex, then to the extended Čech complex, and return from
  -- the extended complex to its original degree-zero differential.
  exact CochainComplex.kernelComparisonArrowIsoOfQuasiIsoAtZero F ψ ≪≫
    CochainComplex.kernelComparisonArrowIsoOfQuasiIsoAtZero F θ ≪≫
      kernelComparisonArrowIso F (C'.d 0 1) (C.d 0 1) e₀.hom e₁.hom he

private lemma isIso_kernelComparison_cech_of_isLocallyConstant
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] [IsNoetherianRing R]
    [IsReduced R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n))
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)) :
    IsIso (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R'))) := by
  obtain ⟨K, ψ, hK, -, hP, hψ, hψ', hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  have hP₀ := isLocallyConstant_finrank_homology_extendScalars M K hPY h
  have := (hP 0).1
  have := (hP 1).1
  have := (hP 1).2
  have := HomologicalComplex.isIso_kernelComparison_d_zero_one_of_isLocallyConstant (S := R') K hP₀
  have := hψ' R' (algebraMap R R')
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (kernelComparisonCechArrowIso M U K ψ)).1 ‹_›

/-- **Grauert's theorem in degree zero, with the canonical map.** Let `X` be quasi-compact
with affine diagonal over a reduced Noetherian ring `R`. For a quasi-coherent sheaf with
`R`-flat stalks and finite cohomology, locally constant dimension of fibrewise global
sections implies that the canonical map `R' ⊗_R H⁰(X, M) ⟶ H⁰(Y, g^* M)` is bijective for every
scalar extension `R → R'`, where `Y = X ×_R R'`. -/
theorem bijective_cohomologyBaseChange_zero_of_isLocallyConstant
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsReduced R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (M : X.Modules) [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n))
    (h : IsLocallyConstant fun p : PrimeSpectrum R ↦ finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0))
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have := isIso_kernelComparison_cech_of_isLocallyConstant (R' := R') M hM hfin U hU
    𝒰.iSup_opensRange h
  have := isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison H U M hU
    𝒰.iSup_opensRange
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend H M

section CohomologyAndBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent]

/-- If the base change maps on `H⁰` to the fibres over the closed points of `Spec R` are
surjective, then the cokernel of the differential from degree zero to degree one of a finite
projective complex computing the cohomology of every base change of `M`, through a
quasi-isomorphism `ψ` to the ordered Čech complex, is projective. -/
private lemma projective_quotient_range_d_zero_one_of_forall_surjective {ι : Type u} [Finite ι]
    [LinearOrder ι] (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsStrictlyGE 0]
    (hK : ∀ i, Module.Finite R (K.X i) ∧ Module.Projective R (K.X i))
    (ψ : K ⟶ orderedCechComplex R U M) [QuasiIso ψ]
    (hψ : ∀ (R' : Type u) [CommRing R'] (f : R →+* R'),
      QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map ψ))
    (h : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective (cohomologyBaseChange (R := R)
      (R' := I.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) M 0)) :
    Module.Projective R (K.X 1 ⧸ LinearMap.range (K.d 0 1).hom) := by
  have := (hK 0).1
  have := (hK 1).2
  refine LinearMap.projective_quotient_range_of_forall_surjective_tensorKer_residueField _
    fun I _ ↦ ?_
  have := hψ I.ResidueField (algebraMap R I.ResidueField)
  have := epi_sectionsPullbackExtend_app_top_of_surjective_cohomologyBaseChange_zero _ M (h I)
  have := epi_kernelComparison_of_epi_sectionsPullbackExtend_app_top (R := R)
    (R' := I.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) U M hU hcover
  -- Surjectivity on global sections is that of the kernel comparison of the Čech complex, hence
  -- of that of `K`, which is the base change map on the kernel of its first differential.
  exact (ModuleCat.epi_kernelComparison_extendScalars_iff _).1
    (((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (kernelComparisonCechArrowIso M U K ψ)).2 ‹_›)

variable [IsNoetherianRing R] [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))
  (h : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective (cohomologyBaseChange (R := R)
    (R' := I.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) M 0))

include hM hfin h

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
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  obtain ⟨K, ψ, hK₀, -, hK, hψ, hψ', -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU 𝒰.iSup_opensRange hM hfin
  have := projective_quotient_range_d_zero_one_of_forall_surjective M U hU 𝒰.iSup_opensRange K hK
    ψ hψ' h
  have := (hK 1).2
  have := hψ' R' (algebraMap R R')
  have := ModuleCat.isIso_kernelComparison_extendScalars_of_projective_quotient (S := R') (K.d 0 1)
  have := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (kernelComparisonCechArrowIso M U K ψ)).1 ‹_›
  have := isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison H U M hU
    𝒰.iSup_opensRange
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend H M

/-- **Cohomology and base change in degree zero: global sections are locally free.** Under the
hypotheses of `bijective_cohomologyBaseChange_zero_of_forall_surjective`, `H⁰(X, M)` is a
projective `R`-module. -/
theorem projective_cohomology_zero_of_forall_surjective :
    Module.Projective R (Cohomology M 0) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  obtain ⟨K, ψ, hK₀, -, hK, hψ, hψ', -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU 𝒰.iSup_opensRange hM hfin
  have := projective_quotient_range_d_zero_one_of_forall_surjective M U hU 𝒰.iSup_opensRange K hK
    ψ hψ' h
  have := (hK 0).2
  have := (hK 1).2
  -- `K` vanishes in degree `-1`, so its homology in degree `0` is the kernel of its first
  -- differential, which is flat as the cokernel of that differential is.
  have hd : K.d (-1) 0 = 0 := (K.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have := K.flat_homology_prev_of_flat_quotient (i' := -1) (i := 0) (j := 1) (by simp) (by simp)
    hd
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU
    𝒰.iSup_opensRange 0
  have := Module.Flat.of_linearEquiv
    ((asIso (HomologicalComplex.homologyMap ψ 0)).toLinearEquiv ≪≫ₗ e).symm
  have := hfin 0
  have := Module.finitePresentation_of_finite R (Cohomology M 0)
  exact Module.Flat.projective_of_finitePresentation

end CohomologyAndBaseChange

end TauCeti.AlgebraicGeometry
