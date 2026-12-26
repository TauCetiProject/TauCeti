/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FiniteProjectiveModel
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import Mathlib.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.RankLocus
import TauCeti.AlgebraicGeometry.Cover.Open

/-!
# Fibre cohomology finrank loci

For a module on a scheme over a base, the single-degree fibre cohomology finrank locus
consists of points where cohomology has prescribed finrank in one degree and vanishes
in every other degree. The locus commutes with Cartesian base change
when the fibres are quasi-compact and quasi-separated and the coefficients are quasi-coherent.
For a finitely presented quasi-coherent module flat over a locally Noetherian base and a
proper morphism, it is open. Over an affine chart a bounded complex of finite projective
modules computes the cohomology of all fibres, giving the openness result.
The affine criterion also applies when `X` is quasi-compact with affine diagonal and the
quasi-coherent module has finitely generated cohomology and coordinate-ring-flat stalks.

The nonspecial fibre finrank locus requires first cohomology to vanish and prescribes
degree-zero finrank. It is open under the same hypotheses.

## References

* D. Mumford, *Abelian Varieties*, §5.
* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.8 and its proof.
* [The Stacks Project, Lemma 0BDN](https://stacks.math.columbia.edu/tag/0BDN), semicontinuity.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- The rank of the fibre homology of a cohomology-computing complex in a finite degree
is the finrank of the corresponding scheme fibre cohomology, viewed as a cardinal. -/
theorem fiberHomologyRank_eq_fiberCohomologyFinrank (f : X ⟶ Spec (.of R))
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hmodel : P.ComputesHigherDirectImages f M)
    (s : Spec (.of R)) (n : ℕ) [Module.Finite R (P.X n)] :
    P.fiberHomologyRank n s = (fiberCohomologyFinrank M f n s : Cardinal) := by
  let p : PrimeSpectrum R := s
  let := f.fiberOverSpecResidueField s
  have hr := fiberHomologyRank_eq_rank_cohomology_fiber f M P hmodel s n
  rw [fiberCohomologyFinrank_def, Module.finrank, ← hr,
    P.fiberHomologyRank_eq_finrank (n : ℤ) p, Cardinal.toNat_natCast]

variable [X.Over (Spec (.of R))]

/-- Over a Noetherian affine base, the locus with prescribed fibre cohomology finrank in
one degree and vanishing in every other degree is open for a quasi-coherent module with
finitely generated cohomology and stalks flat over `R`, on a quasi-compact scheme with
affine diagonal over the base. -/
theorem isOpen_singleDegreeFiberCohomologyFinrankLocus_spec (M : X.Modules)
    [IsNoetherianRing R] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (X ↘ Spec (.of R)))]
    [M.IsQuasicoherent] (hM : ∀ x, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) (j r : ℕ) :
    IsOpen (M.singleDegreeFiberCohomologyFinrankLocus (X ↘ Spec (.of R)) j r) := by
  let f := X ↘ Spec (.of R)
  have : QuasiSeparated f := ⟨inferInstance⟩
  obtain ⟨W, hW, _, P, _, _, _, hP, hmodel, _⟩ :=
    exists_open_range_subset_iff_higherDirectImage_fixedRank M hM hfin j r
  refine (congrArg IsOpen (Set.ext ?_)).mpr W.isOpen
  intro s
  let := f.fiberOverSpecResidueField s
  rw [mem_singleDegreeFiberCohomologyFinrankLocus_iff]
  refine Iff.trans ?_ (hW s).symm
  have : Module.Finite R (P.X j) := (hP j).1
  have hfinrank := (fiberHomologyRank_eq_fiberCohomologyFinrank f M P hmodel s j).symm.trans
    (fiberHomologyRank_eq_rank_cohomology_fiber f M P hmodel s j)
  constructor
  · rintro ⟨hz, hr⟩ n
    by_cases hn : n = j
    · subst n
      rw [ite_eq_left rfl, ← hfinrank, hr]
    · rw [ite_eq_right hn, rank_zero_iff]
      exact hz n hn
  · intro h
    refine ⟨fun n hn ↦ rank_zero_iff.mp ((h n).trans (ite_eq_right hn)), ?_⟩
    exact Nat.cast_inj.mp (hfinrank.trans ((h j).trans (ite_eq_left rfl)))

/-- For a quasi-coherent module with finite cohomology and stalks flat over a Noetherian ring `R`,
on a quasi-compact scheme with affine diagonal over `Spec R`, first fibre cohomology vanishing
and prescribed degree-zero finrank define an open locus. No higher vanishing is required. -/
theorem isOpen_nonspecialFiberFinrankLocus_spec (M : X.Modules)
    [IsNoetherianRing R] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (X ↘ Spec (.of R)))]
    [M.IsQuasicoherent] (hM : ∀ x, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) (r : ℕ) :
    IsOpen (M.nonspecialFiberFinrankLocus (X ↘ Spec (.of R)) r) := by
  let f := X ↘ Spec (.of R)
  have : QuasiSeparated f := ⟨inferInstance⟩
  obtain ⟨P, _, hP₀, _, hP, hmodel⟩ := exists_finite_projective_complex_higherDirectImage M hM hfin
  have := (hP 0).1
  have := (hP 1).1
  have := (hP 0).2
  have := (hP 1).2
  have := (hP 2).2
  refine (congrArg IsOpen (Set.ext ?_)).mpr
    (P.isOpen_setOf_fiberHomologyRank_one_eq_zero_and_fiberHomologyRank_zero_eq r)
  intro s
  let p : PrimeSpectrum R := s
  let := f.fiberOverSpecResidueField s
  have h₁ := fiberHomologyRank_eq_rank_cohomology_fiber f M P hmodel s 1
  have h₀ := fiberHomologyRank_eq_fiberCohomologyFinrank f M P hmodel s 0
  simp only [Nat.cast_one] at h₁
  simp only [Nat.cast_zero] at h₀
  -- `Spec R` has underlying type `PrimeSpectrum R`; state membership on that carrier
  -- so rewriting can use `Set.mem_ofPred_eq` without coercing the set to a scheme carrier.
  change s ∈ M.nonspecialFiberFinrankLocus f r ↔
    p ∈ {q | P.fiberHomologyRank 1 q = 0 ∧ P.fiberHomologyRank 0 q = r}
  rw [mem_nonspecialFiberFinrankLocus_iff, Set.mem_ofPred_eq, h₁, rank_zero_iff, h₀, Nat.cast_inj]

end Affine

private theorem isOpen_rankLoci {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [M.IsFinitePresentation]
    (hM : ∀ x, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (j r : ℕ) :
    IsOpen (M.singleDegreeFiberCohomologyFinrankLocus f j r) ∧
      IsOpen (M.nonspecialFiberFinrankLocus f r) := by
  let C := S.directedAffineCover
  have hopen (i : C.I₀) : IsOpen (C.f i ⁻¹' M.singleDegreeFiberCohomologyFinrankLocus f j r) ∧
      IsOpen (C.f i ⁻¹' M.nonspecialFiberFinrankLocus f r) := by
    obtain ⟨U, hU⟩ := i
    have hU : IsAffineOpen U := hU
    let := f.preimageOverAffineOpen hU
    let N := (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M
    obtain ⟨_, _, _, hN, hfin⟩ :=
      f.isNoetherianRing_compactSpace_isSeparated_flat_finite_cohomology_preimageOverAffineOpen
        M hU hM
    have h₀ := N.isOpen_singleDegreeFiberCohomologyFinrankLocus_spec hN hfin j r
    have h₁ := N.isOpen_nonspecialFiberFinrankLocus_spec hN hfin r
    rw [f.preimageOverAffineOpen_over hU,
      singleDegreeFiberCohomologyFinrankLocus_baseChange M f
        (hU.isPullback_morphismRestrict_isoSpec f)] at h₀
    rw [f.preimageOverAffineOpen_over hU,
      nonspecialFiberFinrankLocus_baseChange M f
        (hU.isPullback_morphismRestrict_isoSpec f)] at h₁
    have hc : hU.fromSpec ∘ hU.isoSpec.hom = U.ι := by
      funext s
      rw [Function.comp_apply, ← Scheme.Hom.comp_apply, hU.isoSpec_hom_fromSpec]
    have hopen_on_open {A : Set S} (hA : IsOpen (hU.fromSpec ⁻¹' A)) :
        IsOpen (U.ι ⁻¹' A) := by
      rw [← hc, Set.preimage_comp]
      exact hA.preimage hU.isoSpec.hom.continuous
    exact ⟨hopen_on_open h₀, hopen_on_open h₁⟩
  exact ⟨C.isOpen_iff_preimage.mpr (fun i ↦ (hopen i).1),
    C.isOpen_iff_preimage.mpr (fun i ↦ (hopen i).2)⟩

/-- For a proper morphism to a locally Noetherian base, the locus where fibre cohomology
of a finitely presented quasi-coherent module flat over the base has finrank `r` in degree
`j` and vanishes in the other degrees is open. -/
theorem isOpen_singleDegreeFiberCohomologyFinrankLocus {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [M.IsFinitePresentation]
    (hM : ∀ x, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (j r : ℕ) :
    IsOpen (M.singleDegreeFiberCohomologyFinrankLocus f j r) :=
  (isOpen_rankLoci M f hM j r).1

/-- For a proper morphism to a locally Noetherian base, the nonspecial fibre finrank
locus of a finitely presented quasi-coherent module flat over the base is open. -/
theorem isOpen_nonspecialFiberFinrankLocus {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [M.IsFinitePresentation]
    (hM : ∀ x, letI := Module.compHom (M.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.nonspecialFiberFinrankLocus f r) :=
  (isOpen_rankLoci M f hM 0 r).2

end AlgebraicGeometry.Scheme.Modules
