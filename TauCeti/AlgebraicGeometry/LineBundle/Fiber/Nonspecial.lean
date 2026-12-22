/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.Nonvanishing
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# The rank-one nonspecial locus of a line bundle on a family

Let `f : X ⟶ S` be a morphism of schemes and `L` a line bundle on `X`. The rank-one nonspecial
locus of `L` (`InvertibleSheaf.rankOneNonspecialLocus`) is the set of points `s` of `S` at which
the restriction of `L` to the residue fibre `X_s` has exactly one global section up to scalars and
vanishing first cohomology. On a smooth proper curve of genus `g` these are the nonspecial line
bundles of degree `g`: the ones on which the Abel map is invertible.

The locus commutes with every base change (`InvertibleSheaf.rankOneNonspecialLocus_pullback`) and
only depends on the class of `L` modulo line bundles from the base
(`InvertibleSheaf.rankOneNonspecialLocus_congr`). Suppose now that `S = Spec R` with `R`
Noetherian and that `f` is proper and flat.

* Near a point of the locus, the fibre `H⁰` has dimension at most one and the fibre `H¹` vanishes
  (`InvertibleSheaf.exists_opens_fiberCohomologyFinrank_lt_two_and_subsingleton`).
* If the fibre `H¹` vanishes everywhere, then a fibre with a nonzero section has one which extends
  to `X` (`InvertibleSheaf.exists_pullbackSections_fiberι_ne_zero`).
* If the locus is all of `S`, then a global section `s` of `L` which is nonzero on every fibre
  spans the global sections of `L` after every base change `Spec A ⟶ Spec R`
  (`InvertibleSheaf.exists_eq_base_smul_pullbackSections`). Consequently all sections of the base
  change of `L` that are nonzero on every fibre have the same zero ideal
  (`InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_pullbackSections`).

There is no hypothesis on `A` in the last two statements.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.Modules TopologicalSpace TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

variable {X S : Scheme.{u}}

/-- The rank-one nonspecial locus of a line bundle `L` on the total space of `f : X ⟶ S`: the
points of `S` at whose residue fibre `L` has a one-dimensional space of global sections and
vanishing first cohomology. -/
def rankOneNonspecialLocus (L : InvertibleSheaf X) (f : X ⟶ S) : Set S :=
  {s | fiberCohomologyFinrank L.obj f 0 s = 1 ∧
    Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1)}

@[simp]
theorem mem_rankOneNonspecialLocus_iff (L : InvertibleSheaf X) (f : X ⟶ S) (s : S) :
    s ∈ L.rankOneNonspecialLocus f ↔ fiberCohomologyFinrank L.obj f 0 s = 1 ∧
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj L.obj) 1) := Iff.rfl

/-- The rank-one nonspecial locus of the base change of a line bundle is the inverse image of its
rank-one nonspecial locus. The base change is arbitrary. -/
theorem rankOneNonspecialLocus_pullback {X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {g : S' ⟶ S} {g' : X' ⟶ X} [QuasiCompact f] [QuasiSeparated f]
    (H : IsPullback g' f' f g) (L : InvertibleSheaf X) :
    ((pullback g').obj L).rankOneNonspecialLocus f' = g ⁻¹' L.rankOneNonspecialLocus f := by
  ext s'
  rw [Set.mem_preimage, mem_rankOneNonspecialLocus_iff, mem_rankOneNonspecialLocus_iff,
    pullback_obj_obj, H.fiberCohomologyFinrank_baseChange L.obj 0 s',
    H.subsingleton_cohomology_fiber_baseChange_iff L.obj 1 s']

/-- Twisting by a line bundle from the base does not change the rank-one nonspecial locus. -/
theorem rankOneNonspecialLocus_congr {f : X ⟶ S} {L M : InvertibleSheaf X} (N : InvertibleSheaf S)
    (h : LineBundleClass.mk L = LineBundleClass.mk M *
      LineBundleClass.pullback f (LineBundleClass.mk N)) :
    L.rankOneNonspecialLocus f = M.rankOneNonspecialLocus f := by
  ext s
  have : Subsingleton (LineBundleClass (Spec (S.residueField s))) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing _
  have hs : LineBundleClass.mk ((pullback (f.fiberι s)).obj L) =
      LineBundleClass.mk ((pullback (f.fiberι s)).obj M) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, h,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, f.fiber_fac s,
      ← LineBundleClass.pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback (S.fromSpecResidueField s) _) 1,
      LineBundleClass.pullback_one, mul_one]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hs
  let _ := f.fiberOverSpecResidueField s
  let e' : (Scheme.Modules.pullback (f.fiberι s)).obj L.obj ≅
      (Scheme.Modules.pullback (f.fiberι s)).obj M.obj := e
  have h₀ : fiberCohomologyFinrank L.obj f 0 s = fiberCohomologyFinrank M.obj f 0 s := by
    rw [fiberCohomologyFinrank_def, fiberCohomologyFinrank_def]
    exact finrank_cohomology_congr _ e' 0
  rw [mem_rankOneNonspecialLocus_iff, mem_rankOneNonspecialLocus_iff, h₀,
    subsingleton_cohomology_congr e' 1]

/-- A line bundle on a proper family with a section which is nonzero on a residue fibre has nonzero
zeroth cohomology on that fibre. -/
theorem fiberCohomologyFinrank_zero_pos_of_ne_zero {f : X ⟶ S}
    [IsProper f] (L : InvertibleSheaf X) {s : Γ(L.obj, ⊤)} {y : S}
    (hs : (f.fiberι y).pullbackSections L.obj ⊤ s ≠ 0) :
    0 < fiberCohomologyFinrank L.obj f 0 y := by
  let _ := f.fiberOverSpecResidueField y
  have : IsProper (f.fiber y ↘ Spec (.of (S.residueField y))) :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  rw [fiberCohomologyFinrank_def]
  exact (Scheme.Modules.finrank_cohomology_zero_pos_iff_of_isProper _ _).mpr ⟨_, hs⟩

end InvertibleSheaf

section Ring

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
/-- In a Cartesian square over affine bases, pullback of global sections carries the action of the
base ring `R` to the action of the base ring `A`. The scalar action uses the carrier over `⊤`,
definitionally the inverse image of `⊤`. -/
theorem pullbackSections_base_smul_of_isPullback {A : Type u} [CommRing A] [Algebra R A]
    {Y : Scheme.{u}} [Y.Over (Spec (.of A))] {j : Y ⟶ X}
    (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (M : X.Modules) (r : R) (s : Γ(M, ⊤)) :
    j.pullbackSections M ⊤ (r • s) =
      HSMul.hSMul (β := Γ((Scheme.Modules.pullback j).obj M, ⊤))
        (algebraMap R A r) (j.pullbackSections M ⊤ s) := by
  exact ((j.pullbackSections M ⊤).map_smulₛₗ _ s).trans
    (congrArg (fun c : Γ(Y, ⊤) ↦ HSMul.hSMul (β := Γ((Scheme.Modules.pullback j).obj M, ⊤))
      c (j.pullbackSections M ⊤ s)) (appTop_baseRingToGlobalSections_of_isPullback H r))

end

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))] (L : InvertibleSheaf X)

/-- If the first cohomology of a line bundle vanishes on every residue fibre of a proper flat family
over a Noetherian ring, its global sections commute with every base change. -/
theorem InvertibleSheaf.bijective_cohomologyBaseChange_zero_of_subsingleton_fiberι
    (hL : ∀ p : Spec (.of R), Subsingleton
      (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj L.obj) 1))
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)) :
    Function.Bijective (cohomologyBaseChange H L.obj 0) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  refine bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    L.obj (fun x ↦ L.obj.flat_stalk_over_base R x)
    (fun n ↦ finite_cohomology_of_isProper R L.obj n) (fun I _ ↦ ?_) H
  let p : PrimeSpectrum R := ⟨I, inferInstance⟩
  exact (subsingleton_cohomology_fiber_iff_cohomology_pullback L.obj p 1).mp
    (hL p)

variable {L} in
/-- Over a Noetherian ring, a section of a line bundle which is rank-one nonspecial on every fibre
spans the global sections as soon as it is nonzero on every fibre. -/
private theorem InvertibleSheaf.surjective_toSpanSingleton_of_forall_ne_zero
    (hL : L.rankOneNonspecialLocus (X ↘ Spec (.of R)) = Set.univ) {s : Γ(L.obj, ⊤)}
    (hs : ∀ p : Spec (.of R),
      ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0) :
    Function.Surjective (LinearMap.toSpanSingleton R Γ(L.obj, ⊤) s) := by
  have hL1 (p : Spec (.of R)) :=
    ((L.mem_rankOneNonspecialLocus_iff _ _).mp (hL ▸ Set.mem_univ p)).2
  have := finite_cohomology_of_isProper R L.obj 0
  have : Module.Finite R Γ(L.obj, ⊤) := .equiv (cohomologyZeroBaseLinearEquiv R X L.obj)
  let F : R →ₗ[R] Γ(L.obj, ⊤) := LinearMap.toSpanSingleton R _ s
  refine F.surjective_iff_forall_surjective_lTensor_residueField.mpr fun p ↦ ?_
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  have Hp : IsPullback (pullback.fst f (Spec.algebraMap R K))
    (Limits.pullback f (Spec.algebraMap R K) ↘ Spec (.of K)) f (Spec.algebraMap R K) :=
    IsPullback.of_hasPullback _ _
  let E := globalSectionsBaseChangeLinearEquiv Hp L.obj
    (L.bijective_cohomologyBaseChange_zero_of_subsingleton_fiberι hL1 Hp)
  have h1 : finrank K (K ⊗[R] Γ(L.obj, ⊤)) = 1 := by
    rw [E.finrank_eq, ← (cohomologyZeroBaseLinearEquiv K _ _).finrank_eq]
    exact (fiberCohomologyFinrank_eq_finrank_cohomology_pullback L.obj p 0).symm.trans
      ((L.mem_rankOneNonspecialLocus_iff _ _).mp (hL ▸ Set.mem_univ (α := Spec (.of R)) p)).1
  have hne : F.baseChange K ≠ 0 := by
    intro h0
    have h2 : E ((1 : K) ⊗ₜ[R] s) = 0 := by
      have := LinearMap.congr_fun h0 ((1 : K) ⊗ₜ[R] (1 : R))
      rw [LinearMap.baseChange_tmul, LinearMap.zero_apply] at this
      rw [← map_zero E, ← this]
      simp [F]
    rw [globalSectionsBaseChangeLinearEquiv_one_tmul] at h2
    let q := IsLocalRing.closedPoint K
    refine (L.pullbackSections_fiberι_ne_zero_iff_of_isPullback f Hp s q).mpr (hs _) ?_
    exact (congrArg _ h2).trans (map_zero _)
  rw [← LinearMap.baseChange_eq_lTensor]
  exact surjective_of_ne_zero_of_finrank_eq_one h1 hne

variable {L} in
/-- Let `L` be a line bundle on a proper flat family over a Noetherian ring `R` which is rank-one
nonspecial on every fibre. A global section `s` of `L` which is nonzero on every fibre spans the
global sections of the base change of `L` to every `R`-algebra `A`. -/
theorem InvertibleSheaf.exists_eq_base_smul_pullbackSections
    (hL : L.rankOneNonspecialLocus (X ↘ Spec (.of R)) = Set.univ) {s : Γ(L.obj, ⊤)}
    (hs : ∀ p : Spec (.of R),
      ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0)
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (t : Γ((Scheme.Modules.pullback j).obj L.obj, ⊤)) :
    ∃ a : A, t = HSMul.hSMul (β := Γ((Scheme.Modules.pullback j).obj L.obj, ⊤))
      a (j.pullbackSections L.obj ⊤ s) := by
  have hL1 (p : Spec (.of R)) :=
    ((L.mem_rankOneNonspecialLocus_iff _ _).mp (hL ▸ Set.mem_univ p)).2
  let E := globalSectionsBaseChangeLinearEquiv H L.obj
    (L.bijective_cohomologyBaseChange_zero_of_subsingleton_fiberι hL1 H)
  obtain ⟨z, rfl⟩ := E.surjective t
  suffices ∃ a : A, z = a ⊗ₜ[R] s by
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, globalSectionsBaseChangeLinearEquiv_tmul H L.obj _ a s⟩
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨r, rfl⟩ := InvertibleSheaf.surjective_toSpanSingleton_of_forall_ne_zero hL hs x
    exact ⟨r • a, by rw [TensorProduct.smul_tmul]; rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩

variable {L} in
/-- Let `L` be a line bundle on a proper flat family over a Noetherian ring `R` which is rank-one
nonspecial on every fibre, and `s` a global section of `L` which is nonzero on every fibre. Over
every `R`-algebra `A`, the zero ideal of `s` is the only zero ideal of a section of the base
change of `L` which is nonzero on every fibre. -/
theorem InvertibleSheaf.zeroIdealSheaf_eq_zeroIdealSheaf_pullbackSections
    (hL : L.rankOneNonspecialLocus (X ↘ Spec (.of R)) = Set.univ) {s : Γ(L.obj, ⊤)}
    (hs : ∀ p : Spec (.of R),
      ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0)
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (t : Γ(((InvertibleSheaf.pullback j).obj L).obj, ⊤))
    (ht : ∀ q : Spec (.of A), ((Y ↘ Spec (.of A)).fiberι q).pullbackSections
      ((InvertibleSheaf.pullback j).obj L).obj ⊤ t ≠ 0) :
    ((InvertibleSheaf.pullback j).obj L).zeroIdealSheaf t =
      ((InvertibleSheaf.pullback j).obj L).zeroIdealSheaf (j.pullbackSections L.obj ⊤ s) := by
  let L' := (InvertibleSheaf.pullback j).obj L
  let s' : Γ(L'.obj, ⊤) := j.pullbackSections L.obj ⊤ s
  obtain ⟨a, ha⟩ : ∃ a : A, t = a • s' :=
    InvertibleSheaf.exists_eq_base_smul_pullbackSections hL hs H t
  have hu : IsUnit a := by
    by_contra hu
    obtain ⟨m, hm, ham⟩ := exists_max_ideal_of_mem_nonunits hu
    let q : PrimeSpectrum A := ⟨m, hm.isPrime⟩
    let K := q.asIdeal.ResidueField
    let f := Y ↘ Spec (.of A)
    have Hq : IsPullback (pullback.fst f (Spec.algebraMap A K))
      (Limits.pullback f (Spec.algebraMap A K) ↘ Spec (.of K)) f (Spec.algebraMap A K) :=
      IsPullback.of_hasPullback _ _
    have h0 : (pullback.fst f (Spec.algebraMap A K)).pullbackSections L'.obj ⊤ t = 0 := by
      have h1 : algebraMap A K a = 0 := (Ideal.algebraMap_residueField_eq_zero).mpr ham
      rw [ha, pullbackSections_base_smul_of_isPullback Hq, h1]
      exact zero_smul K (show Γ((Scheme.Modules.pullback _).obj L'.obj, ⊤) from _)
    refine (L'.pullbackSections_fiberι_ne_zero_iff_of_isPullback f Hq t
      (IsLocalRing.closedPoint K)).mpr (ht _) ?_
    exact (congrArg _ h0).trans (map_zero _)
  let v := Units.map (baseRingToGlobalSections A Y).toMonoidHom hu.unit
  exact (congrArg L'.zeroIdealSheaf ha).trans (L'.zeroIdealSheaf_units_smul v s')

variable {L} in
/-- If the first cohomology of a line bundle vanishes on every residue fibre of a proper flat family
over a Noetherian ring, then a fibre on which the line bundle has a nonzero section has a nonzero
section which extends to the whole family. -/
theorem InvertibleSheaf.exists_pullbackSections_fiberι_ne_zero
    (hL : ∀ p : Spec (.of R), Subsingleton
      (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι p)).obj L.obj) 1))
    {p : Spec (.of R)} (hp : 0 < fiberCohomologyFinrank L.obj (X ↘ Spec (.of R)) 0 p) :
    ∃ s : Γ(L.obj, ⊤), ((X ↘ Spec (.of R)).fiberι p).pullbackSections L.obj ⊤ s ≠ 0 := by
  let π := X ↘ Spec (.of R)
  let K := (Spec (.of R)).residueField p
  let _ := π.fiberOverSpecResidueField p
  let _ : Algebra R K := (Spec.preimage ((Spec (.of R)).fromSpecResidueField p)).hom.toAlgebra
  have hmap : Spec.algebraMap R K = (Spec (.of R)).fromSpecResidueField p :=
    Spec.map_preimage _
  have H : IsPullback (π.fiberι p) (π.fiber p ↘ Spec (.of K)) π (Spec.algebraMap R K) := by
    rw [hmap]
    exact IsPullback.of_hasPullback _ _
  have : Nontrivial (Cohomology ((Scheme.Modules.pullback (π.fiberι p)).obj L.obj) 0) :=
    Module.nontrivial_of_finrank_pos ((fiberCohomologyFinrank_def L.obj π 0 p) ▸ hp)
  exact exists_pullbackSections_ne_zero_of_surjective_cohomologyBaseChange_zero H L.obj
    (L.bijective_cohomologyBaseChange_zero_of_subsingleton_fiberι hL H).surjective

/-- Near a point of the rank-one nonspecial locus, the zeroth cohomology of the fibres has
dimension at most one and their first cohomology vanishes. -/
theorem InvertibleSheaf.exists_opens_fiberCohomologyFinrank_lt_two_and_subsingleton
    {p : Spec (.of R)} (hp : p ∈ L.rankOneNonspecialLocus (X ↘ Spec (.of R))) :
    ∃ U : (Spec (.of R)).Opens, p ∈ U ∧ ∀ q ∈ U,
      fiberCohomologyFinrank L.obj (X ↘ Spec (.of R)) 0 q < 2 ∧ Subsingleton
        (Cohomology ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι q)).obj L.obj) 1) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have husc (n : ℕ) : UpperSemicontinuous fun q : Spec (.of R) ↦
      fiberCohomologyFinrank L.obj (X ↘ Spec (.of R)) n q := by
    have := upperSemicontinuous_finrank_cohomology_fiber L.obj
      (fun x ↦ L.obj.flat_stalk_over_base R x) (fun n ↦ finite_cohomology_of_isProper R L.obj n) n
    exact (funext fun q : PrimeSpectrum R ↦
      (fiberCohomologyFinrank_eq_finrank_cohomology_pullback L.obj q n).symm) ▸ this
  have hsub (q : Spec (.of R)) : fiberCohomologyFinrank L.obj (X ↘ Spec (.of R)) 1 q < 1 ↔
      Subsingleton (Cohomology
        ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι q)).obj L.obj) 1) := by
    let _ := (X ↘ Spec (.of R)).fiberOverSpecResidueField q
    have : IsProper ((X ↘ Spec (.of R)).fiber q ↘
        Spec (.of ((Spec (.of R)).residueField q))) :=
      inferInstanceAs (IsProper (pullback.snd _ _))
    have := finite_cohomology_of_isProper ((Spec (.of R)).residueField q)
      ((Scheme.Modules.pullback ((X ↘ Spec (.of R)).fiberι q)).obj L.obj) 1
    rw [Nat.lt_one_iff, fiberCohomologyFinrank_def]
    exact Module.finrank_zero_iff
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp
    ((husc 0 p 2 (by simpa using hp.1.trans_lt one_lt_two)).and (husc 1 p 1 ((hsub p).mpr hp.2)))
  exact ⟨⟨U, hUo⟩, hpU, fun q hq ↦ ⟨(hU q hq).1, (hsub q).mp (hU q hq).2⟩⟩

end Ring
end TauCeti.AlgebraicGeometry
