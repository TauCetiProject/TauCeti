/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Kernel
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Cohomology vanishing on every fibre

Let `R` be a Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal (for
instance a separated one), and `M` a quasi-coherent sheaf on `X` with stalks flat over `R` whose
cohomology modules `Hⁿ(X, M)` are finitely generated, as for a coherent sheaf flat over `R` on a
proper scheme. For a maximal ideal `m` of `R`, write `X_m = X ×_R κ(m)` for the fibre over the
closed point `m` and `M_m` for the pullback of `M` to it. Fix a degree `n` and suppose that
`Hⁿ(X_m, M_m) = 0` for every `m`. Then, with no reducedness hypothesis on `R`:

* `Hⁿ` vanishes after every base change: for every `R`-algebra `R'`, with `Y = X ×_R R'` and
  projection `g : Y ⟶ X`, `Hⁿ(Y, g^* M) = 0`
  (`subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology_fiber`), and in
  particular `Hⁿ(X, M) = 0` (`subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber`);
* the formation of `Hⁿ⁻¹` commutes with every base change: `Hⁿ⁻¹(Y, g^* M) ≅ R' ⊗_R Hⁿ⁻¹(X, M)`
  (`nonempty_linearEquiv_tensor_cohomology_pullback_of_forall_subsingleton_cohomology_succ_fiber`);
* for `n = 1`, the module of global sections `H⁰(X, M)` is finite projective, that is a locally
  free sheaf on `Spec R`
  (`projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber`), and the canonical
  comparison on global sections is bijective after arbitrary scalar extension
  (`bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber`).
  A global section on which a functional takes the value one has nonzero pullback over any
  nontrivial target ring (`pullbackSections_ne_zero_of_forall_subsingleton_cohomology_one_fiber`).

For an affine open of the base of a scheme morphism,
`AlgebraicGeometry.Scheme.Hom.SubsingletonCohomologyAtChartClosedPoints`
expresses the vanishing test on the scheme-theoretic fibres over closed points in the chosen
chart. The lemma `subsingletonCohomologyAtChartClosedPoints_iff` gives the
closed-point formulation. The comparison with affine pullbacks along residue fields is
`subsingleton_cohomology_fiber_iff_subsingleton_cohomology_pullback_residueField`.

For a family of curves, vanishing of `H¹` on every closed fibre therefore makes `H⁰` locally free
with formation commuting with every base change, over any Noetherian base. Grauert's theorem
(`TauCeti.AlgebraicGeometry.nonempty_linearEquiv_tensor_cohomology_pullback_of_succ`) gives the
same conclusions for any locally constant fibre dimension, but needs `R` reduced.

The proof applies the algebraic fibre-vanishing theorem for complexes
(`HomologicalComplex.subsingleton_homology_extendScalars_of_forall_subsingleton` and its
companions) to the bounded complex `P` of finite projective `R`-modules computing the cohomology
of every base change of `M`
(`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback_of_compactSpace`).
The fibres in the hypotheses are the concrete pullbacks
`pullback (X ↘ Spec R) (Spec κ(m) ⟶ Spec R)`; the base change statements accept any pullback
square.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Module TensorProduct
open TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent]

omit [M.IsQuasicoherent] in
/-- The vanishing of the fibre cohomology, read on the complex `P`. -/
private lemma subsingleton_homology_extendScalars_residueField
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hPY : ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u}) [Y.Over (Spec (.of R'))]
      (g : Y ⟶ X), IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) → ∀ n : ℕ,
      Nonempty ((((ModuleCat.extendScalars.{u, u, u} (algebraMap R R')).mapHomologicalComplex
        _).obj P).homology n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n))
    {n : ℕ} (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) n))
    (I : Ideal R) [I.IsMaximal] :
    Subsingleton (((Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (algebraMap R I.ResidueField)) _).obj P).homology
        (n : ℤ)) := by
  obtain ⟨e⟩ := hPY I.ResidueField (pullback (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField)))) _
    (IsPullback.of_hasPullback _ _) n
  have := h I
  exact e.toEquiv.subsingleton

variable [IsNoetherianRing R] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
  (hfin : ∀ n, Module.Finite R (Cohomology M n))

include hM hfin

/-- **Fibre vanishing: cohomology vanishes after every base change.** Let `R` be a Noetherian ring,
`X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X` with
stalks flat over `R` and finitely generated cohomology. If `Hⁿ(X_m, M_m) = 0` for every maximal
ideal `m` of `R`, then `Hⁿ(Y, g^* M) = 0` for every `R`-algebra `R'` and every base change
`Y = X ×_R R'` with projection `g : Y ⟶ X`. -/
theorem subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology_fiber {n : ℕ}
    (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) n))
    (R' : Type u) [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  obtain ⟨P, -, hP, -, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP n).1
  have := (hP (n + 1)).2
  obtain ⟨e⟩ := hPY R' Y g H n
  have := P.subsingleton_homology_extendScalars_of_forall_subsingleton
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (subsingleton_homology_extendScalars_residueField M P hPY h) R'
  exact e.symm.toEquiv.subsingleton

/-- **Fibre vanishing: cohomology vanishes.** Let `R` be a Noetherian ring, `X` a quasi-compact
scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on `X` with stalks flat over
`R` and finitely generated cohomology. If `Hⁿ(X_m, M_m) = 0` for every maximal ideal `m` of `R`,
then `Hⁿ(X, M) = 0`. -/
theorem subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber {n : ℕ}
    (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) n)) :
    Subsingleton (Cohomology M n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP n).1
  have := (hP (n + 1)).2
  obtain ⟨e⟩ := hPX n
  have := P.subsingleton_homology_of_forall_subsingleton
    (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (subsingleton_homology_extendScalars_residueField M P hPY h)
  exact e.symm.toEquiv.subsingleton

/-- **Fibre vanishing: the previous cohomology commutes with base change.** Let `R` be a
Noetherian ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent
sheaf on `X` with stalks flat over `R` and finitely generated cohomology. If
`Hⁿ⁺¹(X_m, M_m) = 0` for every maximal ideal `m` of `R`, then for every `R`-algebra `R'` and every
base change `Y = X ×_R R'` with projection `g : Y ⟶ X`, `Hⁿ(Y, g^* M) ≅ R' ⊗_R Hⁿ(X, M)`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback_of_forall_subsingleton_cohomology_succ_fiber
    {n : ℕ} (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) (n + 1)))
    (R' : Type u) [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Nonempty (R' ⊗[R] Cohomology M n ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  obtain ⟨P, -, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP ((n + 1 : ℕ) : ℤ)).1
  have := (hP ((n + 1 : ℕ) : ℤ)).2
  have := (hP ((n + 1 : ℕ) + 1 : ℤ)).2
  obtain ⟨e⟩ := hPX n
  obtain ⟨e'⟩ := hPY R' Y g H n
  have hbc := P.homologyBaseChange_bijective_prev_of_forall_subsingleton
    (i := (n : ℤ)) (by simp) (CochainComplex.next ℤ _)
    (subsingleton_homology_extendScalars_residueField M P hPY h)
    (CochainComplex.prev ℤ n) (by simp) R'
  exact ⟨(LinearEquiv.baseChange R R' _ _ e).symm ≪≫ₗ LinearEquiv.ofBijective _ hbc ≪≫ₗ e'⟩

/-- **Fibre vanishing in degree one: global sections are locally free.** Let `R` be a Noetherian
ring, `X` a quasi-compact scheme over `R` with affine diagonal and `M` a quasi-coherent sheaf on
`X` with stalks flat over `R` and finitely generated cohomology. If `H¹(X_m, M_m) = 0` for every
maximal ideal `m` of `R`, then `H⁰(X, M)` is a projective `R`-module; its formation commutes with
every base change by
`nonempty_linearEquiv_tensor_cohomology_pullback_of_forall_subsingleton_cohomology_succ_fiber`. -/
theorem projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
    (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) 1)) :
    Module.Projective R (Cohomology M 0) := by
  obtain ⟨P, hP₀, hP, hPX, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback_of_compactSpace M hM hfin
  have := (hP 0).2
  have := (hP 1).1
  have := (hP 1).2
  have := (hP (((1 : ℕ) : ℤ) + 1)).2
  -- The complex `P` vanishes in degree `-1`, so its homology in degree `0` is a kernel.
  have hd : P.d (-1) 0 = 0 := (P.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src _ _
  have := P.flat_homology_prev_of_forall_subsingleton (i := 0) (j := ((1 : ℕ) : ℤ)) (by simp)
    (CochainComplex.next ℤ _) (subsingleton_homology_extendScalars_residueField M P hPY h)
    (CochainComplex.prev ℤ 0) (by simp) hd
  obtain ⟨e⟩ := hPX 0
  have := Module.Flat.of_linearEquiv e.symm
  have := hfin 0
  have := Module.finitePresentation_of_finite R (Cohomology M 0)
  exact Module.Flat.projective_of_finitePresentation

/-- If the first cohomology vanishes on every closed fibre, the canonical map on global sections
is bijective after any scalar extension, including over a nonreduced Noetherian base. -/
theorem bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) 1))
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, ψ, hP₀, -, hP, hψ, hψ', hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  have := (hP 1).1
  have := (hP 1).2
  have := (hP 2).2
  have := P.projective_quotient_range_of_forall_subsingleton (i := 0) (j := 1) (k := 2)
    (by simp) (by simp) (subsingleton_homology_extendScalars_residueField M P hPY h)
  have := ModuleCat.isIso_kernelComparison_extendScalars_of_projective_quotient (S := R')
    (P.d 0 1)
  have := hψ' R' (algebraMap R R')
  have := isIso_kernelComparison_cech_of_isIso_kernelComparison_ordered (R' := R') U M P ψ
  have := isIso_sectionsPullbackExtend_app_top_of_isIso_kernelComparison H U M hU hcover
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend H M

variable {S : Type u} [CommRing S] [Algebra R S] [Nontrivial S]
  {Y : Scheme.{u}} [Y.Over (Spec (.of S))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (hvan : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
    (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R I.ResidueField))))).obj M) 1))

include H hvan

/-- Under closed-fibre first-cohomology vanishing, a section on which a linear functional
takes the value one has nonzero pullback under base change to a nontrivial ring. -/
theorem pullbackSections_ne_zero_of_forall_subsingleton_cohomology_one_fiber
    (s : Γ(M, ⊤)) (φ : Γ(M, ⊤) →ₗ[R] R) (hs : φ s = 1) :
    g.pullbackSections M ⊤ s ≠ 0 :=
  pullbackSections_ne_zero_of_functional H M
    (bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
      M hM hfin hvan H).injective s φ hs

/-- Under closed-fibre first-cohomology vanishing, each basis section pulls back nontrivially
under base change to a nontrivial ring. -/
theorem pullbackSections_basis_ne_zero_of_forall_subsingleton_cohomology_one_fiber {ι : Type*}
    (b : Module.Basis ι R Γ(M, ⊤)) (i : ι) : g.pullbackSections M ⊤ (b i) ≠ 0 :=
  pullbackSections_ne_zero_of_forall_subsingleton_cohomology_one_fiber
    M hM hfin H hvan (b i) (b.coord i) (by simp)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) {U : S.Opens}

/-- Degree-`n` cohomology vanishes on the scheme-theoretic fibres over the closed
points of the affine open. -/
abbrev SubsingletonCohomologyAtChartClosedPoints (hU : IsAffineOpen U)
    (n : ℕ) : Prop :=
  ∀ (I : Ideal Γ(S, U)) [I.IsMaximal],
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (f.fiberι (hU.fromSpec ⟨I, inferInstance⟩))).obj M) n)

/-- The affine vanishing test is equivalent to vanishing over all points closed in the open. -/
theorem subsingletonCohomologyAtChartClosedPoints_iff (hU : IsAffineOpen U)
    (n : ℕ) :
    f.SubsingletonCohomologyAtChartClosedPoints M hU n ↔
      ∀ x : U, IsClosed ({x} : Set U) →
        Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι x.val)).obj M) n) := by
  constructor
  · intro h x hx
    let p := hU.primeIdealOf x
    have : p.asIdeal.IsMaximal := (hU.isClosed_singleton_iff_primeIdealOf_isMaximal x).mp hx
    have he : hU.fromSpec ⟨p.asIdeal, inferInstance⟩ = x.val := hU.fromSpec_primeIdealOf x
    have hv := h p.asIdeal
    rw [he] at hv
    exact hv
  · intro h I hI
    let p : PrimeSpectrum Γ(S, U) := ⟨I, inferInstance⟩
    let x : U := ⟨hU.fromSpec p, hU.fromSpec_mem p⟩
    refine h x ((hU.isClosed_singleton_iff_primeIdealOf_isMaximal x).mpr ?_)
    simpa only [x, hU.primeIdealOf_fromSpec] using hI

end AlgebraicGeometry.Scheme.Hom
