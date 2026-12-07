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
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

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

The base change isomorphisms are stated as the existence of `R'`-linear equivalences, as in
`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`. The fibres in the
statements over all of `Spec R` are the concrete pullbacks
`pullback (X ↘ Spec R) (Spec κ(p) ⟶ Spec R)`; the base change statements accept any pullback
square. In degree zero,
`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_isLocallyConstant` identifies
the canonical comparison with the comparison of kernels of the first Čech differential, so
it is an isomorphism for arbitrary base change under the degree-zero Grauert hypotheses.

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 2.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.9.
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
  let F := ModuleCat.extendScalars (algebraMap R R')
  have hP₀ := isLocallyConstant_finrank_homology_extendScalars M K hPY h
  have := (hP 0).1
  have := (hP 1).1
  have := (hP 1).2
  have := HomologicalComplex.isIso_kernelComparison_d_zero_one_of_isLocallyConstant (S := R') K hP₀
  have := hψ' R' (algebraMap R R')
  have := CochainComplex.isIso_kernelComparison_d_zero_one_of_quasiIsoAt_zero F ψ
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
  have := CochainComplex.isIso_kernelComparison_d_zero_one_of_quasiIsoAt_zero F θ
  let e₀ := C.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := C.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have he : C'.d 0 1 ≫ e₁.hom = e₀.hom ≫ C.d 0 1 := by
    have hd : C'.d 0 1 = e₀.hom ≫ C.d 0 1 ≫ e₁.inv :=
      HomologicalComplex.extend_d_eq C _ (embeddingUpNat_f 0) (embeddingUpNat_f 1)
    rw [hd, Category.assoc, Category.assoc, e₁.inv_hom_id, Category.comp_id]
  let k := kernel.mapIso (C'.d 0 1) (C.d 0 1) e₀ e₁ he
  have he' : F.map (C'.d 0 1) ≫ (F.mapIso e₁).hom =
      (F.mapIso e₀).hom ≫ F.map (C.d 0 1) := by
    simpa only [Functor.mapIso_hom, ← F.map_comp] using F.congr_map he
  let k' := kernel.mapIso (F.map (C'.d 0 1)) (F.map (C.d 0 1)) (F.mapIso e₀) (F.mapIso e₁) he'
  have hk : kernelComparison (C'.d 0 1) F ≫ k'.hom =
      F.map k.hom ≫ kernelComparison (C.d 0 1) F :=
    kernelComparison_comp_kernel_map _ _ _ _ _ he
  have hh : kernelComparison (C.d 0 1) F =
      (F.mapIso k).inv ≫ kernelComparison (C'.d 0 1) F ≫ k'.hom := by
    rw [hk, Functor.mapIso_inv, ← F.map_comp_assoc, k.inv_hom_id, F.map_id, Category.id_comp]
  -- Return from the extended complex to its original degree-zero differential.
  change IsIso (kernelComparison (C.d 0 1) F)
  rw [hh]
  infer_instance

section Cech

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
  (M : X.Modules) [M.IsQuasicoherent] {ι : Type u} (U : ι → X.Opens)

private lemma isIso_cechAugmentation_kernelLift {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hcover : ⨆ i, U i = ⊤) :
    let P := (sectionsBasePresheafFunctor R).obj M
    let aug := cechAugmentation U isTerminalTop P
    IsIso (kernel.lift (((cechComplexFunctor U).obj P).d 0 1) (aug.f 0)
      (by rw [aug.comm, HomologicalComplex.single_obj_d, zero_comp])) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let aug := cechAugmentation U isTerminalTop P
  let T := ((cechComplexFunctor U).obj P).sc' 0 0 1
  let f := (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (.up ℕ) 0 0 1).map aug
  have hsheaf : (Opens.grothendieckTopology X).CoversTop U := (Opens.coversTop_iff X U).2 hcover
  have haug : QuasiIsoAt aug 0 :=
    quasiIsoAt_cechAugmentation_zero_of_coversTop U isTerminalTop hsheaf
      ⟨P, isSheaf_sectionsBasePresheafFunctor_obj R M⟩
  have hf : ShortComplex.QuasiIso f := (quasiIsoAt_iff' aug 0 0 1 (by simp) (by simp)).1 haug
  have hn := (ShortComplex.quasiIso_iff_isIso_liftCycles f rfl rfl rfl).1 hf
  have h (w) : kernel.lift T.g f.τ₂ w =
      T.liftCycles f.τ₂ w ≫ T.cyclesIsoKernel.hom := by
    apply (cancel_mono (kernel.ι T.g)).1
    simp [ShortComplex.cyclesIsoKernel_hom]
  intro P' aug'
  -- The middle component of the map of short complexes is the augmentation.
  change IsIso (kernel.lift T.g f.τ₂ _)
  rw [h]
  infer_instance

private lemma map_cechAugmentation_f_zero_comp_baseChange [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) :
    let P := (sectionsBasePresheafFunctor R).obj M
    let Q := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
    let F := ModuleCat.extendScalars (algebraMap R R')
    F.map ((cechAugmentation U isTerminalTop P).f 0) ≫
        (cechComplexBaseChangeIso H U M hU).hom.f 0 =
      (sectionsPullbackExtend H.toCommSq M).app (op ⊤) ≫
        (cechAugmentation (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop Q).f 0 := by
  intro P Q F
  let A := sectionsPullbackExtend H.toCommSq M
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  refine Pi.hom_ext _ _ fun (a : Fin 1 → ι) ↦ ?_
  -- Expose the factors of degree-zero Čech cochains to compare the restriction maps.
  change (F.map ((cechAugmentation U isTerminalTop P).f 0) ≫
      (cechComplexBaseChangeIso H U M hU).hom.f 0) ≫
        (Pi.π (fun a : Fin (0 + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ V (a j)))) a) =
    (A.app (op ⊤) ≫ (cechAugmentation V isTerminalTop Q).f 0) ≫ Pi.π _ a
  let W := ∏ᶜ fun j ↦ U (a j)
  have hn := A.naturality (isTerminalTop.from W).op
  simp only [Functor.comp_map] at hn
  have hUπ := cechAugmentation_f_zero_comp_π U isTerminalTop P a
  have hVπ := cechAugmentation_f_zero_comp_π V isTerminalTop Q a
  have hb := cechComplexBaseChangeIso_hom_f_π H U M hU 0 a
  erw [Category.assoc, hb, ← F.map_comp_assoc, hUπ]
  erw [Category.assoc (A.app (op ⊤)), hVπ]
  -- The remaining restriction to a product is along the unique arrow to the top open.
  erw [reassoc_of% hn, ← Q.map_comp]
  exact congrArg (A.app (op ⊤) ≫ ·) (Q.congr_map (Subsingleton.elim _ _))


private lemma isIso_sectionsPullbackExtend_top_of_preservesCechKernel [Finite ι]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hK : IsIso (kernelComparison (((cechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).d 0 1)
      (ModuleCat.extendScalars (algebraMap R R')))) :
    IsIso ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
  let F := ModuleCat.extendScalars (algebraMap R R')
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj P
  let D := (cechComplexFunctor V).obj Q
  let a : P.obj (op ⊤) ⟶ C.X 0 := (cechAugmentation U isTerminalTop P).f 0
  let b : Q.obj (op ⊤) ⟶ D.X 0 := (cechAugmentation V isTerminalTop Q).f 0
  let e := cechComplexBaseChangeIso H U M hU
  let x : F.obj (P.obj (op ⊤)) ⟶ Q.obj (op ⊤) :=
    (sectionsPullbackExtend H.toCommSq M).app (op ⊤)
  have hV : ⨆ i, V i = ⊤ := by
    simp only [V, ← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  -- The two augmentations exhibit global sections as the kernels.
  let i := kernel.lift (C.d 0 1) a (by
    change (cechAugmentation U isTerminalTop P).f 0 ≫ C.d 0 1 = 0
    rw [HomologicalComplex.Hom.comm, HomologicalComplex.single_obj_d, zero_comp])
  let j := kernel.lift (D.d 0 1) b (by
    change (cechAugmentation V isTerminalTop Q).f 0 ≫ D.d 0 1 = 0
    rw [HomologicalComplex.Hom.comm, HomologicalComplex.single_obj_d, zero_comp])
  let k := kernel.mapIso (F.map (C.d 0 1)) (D.d 0 1) (asIso (e.hom.f 0))
    (asIso (e.hom.f 1)) ((e.hom.comm 0 1).symm)
  have hi : IsIso i := isIso_cechAugmentation_kernelLift M U hcover
  have hj : IsIso j := isIso_cechAugmentation_kernelLift _ V hV
  have hcomm : x ≫ j = F.map i ≫ kernelComparison (C.d 0 1) F ≫ k.hom := by
    apply (cancel_mono (kernel.ι (D.d 0 1))).1
    have hι : j ≫ kernel.ι (D.d 0 1) = b := kernel.lift_ι _ _ _
    rw [Category.assoc, hι]
    simp only [Category.assoc, k, kernel.mapIso_hom, kernel.map, kernel.lift_ι,
      kernelComparison_comp_ι_assoc, ← F.map_comp_assoc, i, a]
    exact (map_cechAugmentation_f_zero_comp_baseChange H M U hU).symm
  have hcomp : IsIso (F.map i ≫ kernelComparison (C.d 0 1) F ≫ k.hom) := by
    have : IsIso (kernelComparison (C.d 0 1) F) := hK
    infer_instance
  exact (isIso_comp_right_iff x j).1 (hcomm.symm ▸ hcomp)


/-- The base-ring action on the degree-zero Čech augmentation is the action through the
structure presheaf, so identify it with the usual action on cohomology. -/
private def cohomologyZeroSectionsBaseLinearEquiv {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) :
    Cohomology M 0 ≃ₗ[R] ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤) where
  __ := cohomologyZeroEquiv M
  map_smul' r x := by
    -- The two actions come from the same base-ring homomorphism at the top open.
    change cohomologyZeroEquiv M (r • x) =
      (X.baseRingToStructurePresheaf R).app (op ⊤) r • cohomologyZeroEquiv M x
    rw [Scheme.baseRingToStructurePresheaf_app_top, base_smul_cohomology]
    simpa only [cohomologyZeroLinearEquiv_apply, CommRingCat.hom_ofHom, RingHom.coe_coe] using
      (cohomologyZeroLinearEquiv M).map_smul (baseRingToGlobalSections R X r) x

omit [M.IsQuasicoherent] in
private lemma bijective_cohomologyBaseChange_zero_of_sectionsPullbackExtend
    (hiso : IsIso ((sectionsPullbackExtend H.toCommSq M).app (op ⊤))) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  let N := (Scheme.Modules.pullback g).obj M
  let P := ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤)
  let Q := ((sectionsBasePresheafFunctor R').obj N).obj (op ⊤)
  let F := ModuleCat.extendScalars (algebraMap R R')
  let φ : F.obj P ⟶ Q := (sectionsPullbackExtend H.toCommSq M).app (op ⊤)
  let eX := cohomologyZeroSectionsBaseLinearEquiv M (R := R)
  let eY := cohomologyZeroSectionsBaseLinearEquiv N (R := R')
  let e₀ := eX.baseChange R R' _ _
  let tensorIso := ModuleCat.extendScalarsAlgebraMapIso (S := R') P
  have : IsIso φ := hiso
  let e₁ := (tensorIso.symm ≪≫ asIso φ).toLinearEquiv
  let e := (e₀.trans e₁).trans eY.symm
  have h : e.toLinearMap = cohomologyBaseChange H M 0 := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r x =>
      rw [show r ⊗ₜ[R] x = r • ((1 : R') ⊗ₜ[R] x) by
        rw [smul_tmul', smul_eq_mul, mul_one], _root_.map_smul, _root_.map_smul]
      congr 1
      apply eY.injective
      rw [LinearEquiv.coe_toLinearMap, cohomologyBaseChange_tmul, one_smul]
      have hφ := extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
        H.toCommSq M (op ⊤) (eX x)
      rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at hφ
      have h₀ : e₀ ((1 : R') ⊗ₜ[R] x) = (1 : R') ⊗ₜ[R] eX x :=
        LinearEquiv.baseChange_tmul R R' _ _ (e := eX) 1 x
      -- Compute the comparison on the generating tensors using extension-of-scalars notation.
      have h₁ : eY (e ((1 : R') ⊗ₜ[R] x)) = e₁ (e₀ ((1 : R') ⊗ₜ[R] x)) :=
        eY.apply_symm_apply _
      have h₂ : e₁ ((1 : R') ⊗ₜ[R] eX x) = g.pullbackSections M ⊤ (eX x) := by
        -- Both scalar extension models identify the pure tensor with the same generator.
        change φ (tensorIso.inv ((1 : R') ⊗ₜ[R] eX x)) = _
        exact (congrArg (fun t : F.obj P ↦ φ t)
          (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul P (1 : R') (eX x))).trans hφ
      exact h₁.trans <| (congrArg (fun t ↦ e₁ t) h₀).trans <|
        h₂.trans (g.cohomologyZeroEquiv_cohomologyPullback M x).symm
  rw [← h]
  exact e.bijective

end Cech

/-- **Grauert's theorem in degree zero, with the canonical map.** Let `X` be quasi-compact
with affine diagonal over a reduced Noetherian ring `R`. For a quasi-coherent sheaf with
`R`-flat stalks and finite cohomology, locally constant dimension of fibrewise global
sections implies that the canonical map on global sections commutes with every base change. -/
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
  exact bijective_cohomologyBaseChange_zero_of_sectionsPullbackExtend H M <|
    isIso_sectionsPullbackExtend_top_of_preservesCechKernel H M U hU 𝒰.iSup_opensRange <|
      isIso_kernelComparison_cech_of_isLocallyConstant M hM hfin U hU 𝒰.iSup_opensRange h

end TauCeti.AlgebraicGeometry
