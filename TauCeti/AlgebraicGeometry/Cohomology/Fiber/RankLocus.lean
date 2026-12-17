/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.Algebra.Homology.ModuleCat.RankLocus
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# The degree-zero fibre cohomology finrank locus

For a module on a scheme over a base, the degree-zero fibre cohomology finrank locus
consists of points where all positive-degree cohomology vanishes and the degree-zero
cohomology has prescribed finrank. The locus commutes with Cartesian base change
when the fibres are quasi-compact and quasi-separated and the coefficients are quasi-coherent.
For a finitely presented quasi-coherent module flat over a locally Noetherian base and a
proper morphism, it is open. Over an affine chart a bounded complex of finite projective
modules computes the cohomology of all fibres, giving the openness result.

The nonspecial fibre finrank locus only requires first cohomology to vanish.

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

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- The locus where positive-degree cohomology vanishes and degree-zero cohomology
has finrank `r`. For finite-dimensional fibre cohomology, the finrank is the dimension
of the space of sections. -/
def zeroHigherFiberCohomologyFinrankLocus (r : ℕ) : Set S :=
  {s | (∀ n : ℕ, 0 < n → Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) n)) ∧
    fiberCohomologyFinrank M f 0 s = r}

/-- Membership is equivalent to vanishing in positive degrees and finrank `r` in degree zero. -/
@[simp]
theorem mem_zeroHigherFiberCohomologyFinrankLocus_iff (r : ℕ) (s : S) :
    s ∈ M.zeroHigherFiberCohomologyFinrankLocus f r ↔
      (∀ n : ℕ, 0 < n → Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) n)) ∧
        fiberCohomologyFinrank M f 0 s = r := Iff.rfl

/-- The degree-zero finrank locus pulls back under Cartesian base change when the original
fibres in the image are quasi-compact and quasi-separated with quasi-coherent coefficients. -/
theorem zeroHigherFiberCohomologyFinrankLocus_baseChange
    {Y T : Scheme.{u}} {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    [∀ t : T, CompactSpace (f.fiber (q t))]
    [∀ t : T, QuasiSeparatedSpace (f.fiber (q t))]
    [∀ t : T, ((pullback (f.fiberι (q t))).obj M).IsQuasicoherent]
    (H : IsPullback p g f q) (r : ℕ) :
    ((pullback p).obj M).zeroHigherFiberCohomologyFinrankLocus g r =
      q ⁻¹' M.zeroHigherFiberCohomologyFinrankLocus f r := by
  ext t
  simp only [Set.mem_preimage, mem_zeroHigherFiberCohomologyFinrankLocus_iff,
    subsingleton_cohomology_fiber_baseChange_iff H M, fiberCohomologyFinrank_baseChange H M]

/-- The locus where first fibre cohomology vanishes and degree-zero cohomology
has finrank `r`. -/
def nonspecialFiberFinrankLocus (r : ℕ) : Set S :=
  {s | Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) 1) ∧
    fiberCohomologyFinrank M f 0 s = r}

/-- Membership means the residue fibre has vanishing first cohomology and degree-zero
cohomology of finrank `r`. -/
@[simp]
theorem mem_nonspecialFiberFinrankLocus_iff (r : ℕ) (s : S) :
    s ∈ M.nonspecialFiberFinrankLocus f r ↔
      Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) 1) ∧
        fiberCohomologyFinrank M f 0 s = r :=
  Iff.rfl

/-- The nonspecial finrank locus pulls back under Cartesian base change when the original
fibres in the image are quasi-compact and quasi-separated with quasi-coherent coefficients. -/
theorem nonspecialFiberFinrankLocus_baseChange
    {Y T : Scheme.{u}} {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    [∀ t : T, CompactSpace (f.fiber (q t))]
    [∀ t : T, QuasiSeparatedSpace (f.fiber (q t))]
    [∀ t : T, ((pullback (f.fiberι (q t))).obj M).IsQuasicoherent]
    (H : IsPullback p g f q) (r : ℕ) :
    ((pullback p).obj M).nonspecialFiberFinrankLocus g r =
      q ⁻¹' M.nonspecialFiberFinrankLocus f r := by
  ext t
  simp only [Set.mem_preimage, mem_nonspecialFiberFinrankLocus_iff,
    subsingleton_cohomology_fiber_baseChange_iff H M, fiberCohomologyFinrank_baseChange H M]


end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private theorem mem_zeroHigherFiberCohomologyFinrankLocus_iff_homologyRank
    (M : X.Modules) (s : Spec (.of R)) (r : ℕ)
    (Q : CochainComplex (ModuleCat.{u} ((Spec (.of R)).residueField s)) ℤ) [Q.IsGE 0]
    [Module.Finite ((Spec (.of R)).residueField s) (Q.homology 0)]
    (hcoh : ∀ n : ℕ, letI := (X ↘ Spec (.of R)).fiberOverSpecResidueField s
      Nonempty (Q.homology n ≃ₗ[(Spec (.of R)).residueField s]
        Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι s)).obj M) n)) :
    s ∈ M.zeroHigherFiberCohomologyFinrankLocus (X ↘ Spec (.of R)) r ↔
      ∀ i, Module.rank ((Spec (.of R)).residueField s) (Q.homology i) =
        if i = 0 then (r : Cardinal) else 0 := by
  let f := X ↘ Spec (.of R)
  let κ := (Spec (.of R)).residueField s
  let := f.fiberOverSpecResidueField s
  have hvan (n : ℕ) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) ↔
        Module.rank κ (Q.homology n) = 0 := by
    obtain ⟨e⟩ := hcoh n
    exact ⟨fun h ↦ rank_zero_iff.mpr (e.injective.subsingleton),
      fun h ↦ letI := rank_zero_iff.mp h; e.symm.injective.subsingleton⟩
  have hrank : fiberCohomologyFinrank M f 0 s = r ↔ Module.rank κ (Q.homology 0) = r := by
    obtain ⟨e⟩ := hcoh 0
    rw [fiberCohomologyFinrank_def, ← e.finrank_eq, ← Module.finrank_eq_rank]
    exact Nat.cast_inj.symm
  rw [mem_zeroHigherFiberCohomologyFinrankLocus_iff]
  constructor
  · rintro ⟨hz, hr⟩ i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [ite_eq_right hi.ne, rank_zero_iff]
      exact ModuleCat.subsingleton_of_isZero (Q.isZero_of_isGE 0 i hi)
    · exact (hrank.mp hr).trans (ite_eq_left rfl).symm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
      rw [ite_eq_right hi.ne']
      exact (hvan n).mp (hz n (by exact_mod_cast hi))
  · intro h
    refine ⟨fun n hn ↦ (hvan n).mpr ?_, hrank.mpr ((h 0).trans (ite_eq_left rfl))⟩
    exact (h n).trans (ite_eq_right (by exact_mod_cast hn.ne'))

private theorem isOpen_zeroHigherFiberCohomologyFinrankLocus_spec (M : X.Modules)
    [IsProper (X ↘ Spec (.of R))] [IsNoetherianRing R] [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.zeroHigherFiberCohomologyFinrankLocus (X ↘ Spec (.of R)) r) := by
  let f := X ↘ Spec (.of R)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  obtain ⟨P, -, hP₀, hP₁, hP, -, -, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback
      U M hU hcover hM
      (Scheme.Modules.finite_cohomology_of_isProper R M)
  refine (congrArg IsOpen (Set.ext ?_)).mpr
    (P.isOpen_singleDegreeHomologyRankLocus 0 (Nat.card ι - 1)
      (fun i ↦ (hP i).1) (fun i ↦ (hP i).2) 0 r)
  intro s
  let p : PrimeSpectrum R := s
  let κ := (Spec (.of R)).residueField s
  let : Field κ := inferInstanceAs (Field ((Spec (.of R)).residueField s))
  let e := Scheme.Spec.residueFieldIso (.of R) s
  let φ : R →+* κ := e.inv.hom.comp (algebraMap R p.asIdeal.ResidueField)
  let : Algebra R κ := φ.toAlgebra
  let := f.fiberOverSpecResidueField s
  have hker : p.asIdeal = RingHom.ker (algebraMap R κ) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.ker_comp_of_injective _
      (ConcreteCategory.bijective_of_isIso e.inv).injective,
      Ideal.ker_algebraMap_residueField]
  have hSpec : Spec.map (CommRingCat.ofHom (algebraMap R κ)) =
      (Spec (.of R)).fromSpecResidueField s := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_comp, Spec.map_comp]
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) s
  let Q := ((ModuleCat.extendScalars (algebraMap R κ)).mapHomologicalComplex (.up ℤ)).obj P
  let : Module.Finite R (P.X 0) := (hP 0).1
  let : Module.Finite κ (Q.homology 0) := P.finite_homology_extendScalars (algebraMap R κ) 0
  have H : IsPullback (f.fiberι s) (f.fiber s ↘ Spec ((Spec (.of R)).residueField s))
      f (Spec.map (CommRingCat.ofHom (algebraMap R κ))) := by
    exact hSpec.symm ▸ IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField s)
  exact (mem_zeroHigherFiberCohomologyFinrankLocus_iff_homologyRank M s r Q
    (hPY κ (f.fiber s) (f.fiberι s) H)).trans
    (P.mem_singleDegreeHomologyRankLocus_iff_rank_extendScalars (algebraMap R κ) hker 0 r).symm

end Affine

/-- For a proper morphism to a locally Noetherian base, the degree-zero fibre cohomology
finrank locus of a finitely presented quasi-coherent module flat over the base is open. -/
theorem isOpen_zeroHigherFiberCohomologyFinrankLocus {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [M.IsFinitePresentation]
    (hM : ∀ x, letI := M.stalkModuleOver f x
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.zeroHigherFiberCohomologyFinrankLocus f r) := by
  let U := S.affineOpenCover
  have hopen (i : U.I₀) : IsOpen (U.f i ⁻¹' M.zeroHigherFiberCohomologyFinrankLocus f r) := by
    let q := U.f i
    have hq : IsOpenImmersion q := U.map_prop i
    have : IsLocallyNoetherian (Spec (U.X i)) := LocallyOfFiniteType.isLocallyNoetherian q
    have : IsNoetherianRing (U.X i) := isLocallyNoetherian_Spec.mp inferInstance
    let : (Limits.pullback f q).Over (Spec (.of (U.X i))) := ⟨Limits.pullback.snd f q⟩
    have : IsProper (Limits.pullback f q ↘ Spec (.of (U.X i))) :=
      inferInstanceAs (IsProper (Limits.pullback.snd f q))
    let p := Limits.pullback.fst f q
    let M' := (Scheme.Modules.pullback p).obj M
    have hflat (x : ↥(Limits.pullback f q : Scheme.{u})) :
        Module.Flat (U.X i) (M'.presheaf.stalk x) :=
      M.flat_stalk_pullback_affine_open (R := U.X i) (q := q) (hq := hq)
        (IsPullback.of_hasPullback f q) x (hM (p x))
    have h' : IsOpen (M'.zeroHigherFiberCohomologyFinrankLocus (Limits.pullback.snd f q) r) :=
      isOpen_zeroHigherFiberCohomologyFinrankLocus_spec M' hflat r
    dsimp only [M', p] at h'
    rw [zeroHigherFiberCohomologyFinrankLocus_baseChange M f (IsPullback.of_hasPullback f q)] at h'
    exact h'
  exact U.openCover.isOpen_iff_preimage.mpr hopen

end AlgebraicGeometry.Scheme.Modules
