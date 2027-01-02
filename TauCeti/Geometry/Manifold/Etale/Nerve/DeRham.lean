/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import TauCeti.Geometry.Manifold.DeRham.Subcomplex
public import TauCeti.Geometry.Manifold.Etale.Nerve.Contraction
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Diffeomorph
import TauCeti.Geometry.Manifold.Groupoid.Cutoff

/-!
# Invariant forms and the de Rham bicomplex of the nerve of a proper étale groupoid

Let `C` be an étale Lie groupoid, with nerve the simplicial manifold `N` of strings of composable
arrows (`TauCeti.etaleNerve`). Its de Rham bicomplex has the terms `Ω^q(N_p)`, the alternating sum
of the face pullbacks as horizontal differential and the exterior derivative as vertical one
(`TauCeti.simplicialDeRhamComplex`). On the total complex the differential is `d_h + (-1)^p d_v` on
`Ω^q(N_p)`.

The invariant forms on the objects, `s^* η = t^* η`, form a subcomplex `Ω(C)^{inv}` of the de Rham
complex of the objects (`TauCeti.Quiver.invariantSubcomplex`). Since `N_0` is the manifold of
objects, they map to the column `p = 0`, where they are killed by the horizontal differential. This
gives a cochain map from the invariant forms to the total complex.

**Theorem.** If `C` is proper, with σ-compact finite-dimensional objects and Hausdorff arrows, this
map is a quasi-isomorphism: the cohomology of the invariant forms, which is the de Rham cohomology
of the orbifold presented by `C`, is the cohomology of the total complex of the de Rham bicomplex
of the nerve.

Indeed each row `0 → Ω^q(C)^{inv} → Ω^q(N_0) → Ω^q(N_1) → ⋯` is exact. In degree zero this is the
definition of invariance (`TauCeti.etaleNerve.faceSum_zero_eq_zero_iff`), and in positive degrees a
cutoff function gives explicit primitives
(`TauCeti.etaleNerve.faceSum_cutoffPrepend_of_faceSum_eq_zero`). The theorem follows by acyclic
assembly (`HomologicalComplex₂.quasiIso_totalCoaugmentation`).

The groupoid is small, with objects and arrows in one universe, so that the forms on its objects and
on its nerve lie in one category of modules.

## Main definitions and results

* `TauCeti.etaleNerve.invariantCoaugmentation`: the map from the invariant forms to the column of
  the bicomplex in simplicial degree zero.
* `TauCeti.etaleNerve.exactAt_row_succ`: the rows are exact in positive simplicial degree.
* `TauCeti.etaleNerve.quasiIso_rowCoaugmentation`: the coaugmented rows are exact.
* `TauCeti.etaleNerve.quasiIso_totalCoaugmentation`: the map from the invariant forms to the total
  complex is a quasi-isomorphism, for a groupoid with a smooth cutoff function.
* `TauCeti.etaleNerve.quasiIso_totalCoaugmentation_of_isProperMap`: the same for a proper étale
  groupoid with σ-compact finite-dimensional objects and Hausdorff arrows.
* `TauCeti.etaleNerve.invariantCohomologyEquiv`: the resulting isomorphism in cohomology.

## References

* R. Bott, H. Shulman, J. Stasheff, *On the de Rham theory of certain classifying spaces*,
  Adv. Math. **20** (1976), 43–56, for the bicomplex.
* K. Behrend, *Cohomology of stacks*, ICTP Lect. Notes **19** (2004), for the de Rham cohomology of
  a groupoid through its nerve.
* M. Crainic, *Differentiable and algebroid cohomology, van Est isomorphisms, and characteristic
  classes*, Comment. Math. Helv. **78** (2003), Section 2, for the contraction by a cutoff function.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

universe w uE uH

namespace TauCeti.etaleNerve

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {C : Type w} [Category.{w} C] [IsGroupoid C] [TopologicalSpace C] [ChartedSpace H C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsTopologicalGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : IsLocalDiffeomorph J I ∞ (Quiver.Total.right : Quiver.Total C → C))

/-- The cochain map from the invariant forms on the objects of an étale groupoid to the column of
the de Rham bicomplex of its nerve in simplicial degree zero: an invariant form is pulled back along
the identification `TauCeti.etaleNerve.zeroDiffeomorph` of the strings of no arrows with the
objects. -/
def invariantCoaugmentation :
    (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).complex ⟶
      (simplicialDeRhamComplex (etaleNerve I C hs ht)).X 0 :=
  (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).ι ≫
    deRhamComplex.map (zeroDiffeomorph hs ht) (zeroDiffeomorph hs ht).contMDiff ≫
      (simplicialDeRhamComplex.XIso (etaleNerve I C hs ht) 0).inv

/-- The coaugmentation sends an invariant form to its pullback to the strings of no arrows. -/
theorem invariantCoaugmentation_f_inv_apply (q : ℕ)
    (η : (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).forms q) :
    (invariantCoaugmentation hs ht).f q
        (((Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).complexXIso q).inv η) =
      (simplicialDeRhamComplexXIso (etaleNerve I C hs ht) 0 q).inv
        (SmoothForm.mpullback (zeroDiffeomorph hs ht) (zeroDiffeomorph hs ht).contMDiff η.val) := by
  rw [invariantCoaugmentation, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply, DeRhamSubcomplex.ι_f_inv_apply,
    deRhamComplex.map_f_inv_apply, simplicialDeRhamComplexXIso_inv, ModuleCat.comp_apply]

/-- Invariant forms are killed by the horizontal differential of the de Rham bicomplex of the
nerve. -/
theorem invariantCoaugmentation_comp_d :
    invariantCoaugmentation hs ht ≫ (simplicialDeRhamComplex (etaleNerve I C hs ht)).d 0 1 = 0 := by
  let e := (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).complexXIso
  ext q x
  obtain ⟨η, rfl⟩ : ∃ η, (e q).inv η = x := ⟨(e q).hom x, Iso.hom_inv_id_apply _ _⟩
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, invariantCoaugmentation_f_inv_apply,
    (simplicialDeRhamComplex_d_f_inv_apply_eq_zero_iff _ 0 q _).2
      ((faceSum_zero_eq_zero_iff hs ht).2
        ⟨η.val, Quiver.invariantSubcomplex_forms.le η.property, rfl⟩),
    HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]

variable [FiniteDimensional ℝ E] [T2Space (Quiver.Total C)] {c : C^∞⟮I, C; ℝ⟯}

omit [IsManifold J ∞ (Quiver.Total C)] in
/-- The rows of the de Rham bicomplex of the nerve are exact in positive simplicial degree, for an
étale groupoid with a smooth cutoff function. -/
theorem exactAt_row_succ (hc : Quiver.IsCutoff c) (q p : ℕ) :
    (((HomologicalComplex.eval _ _ q).mapHomologicalComplex _).obj
      (simplicialDeRhamComplex (etaleNerve I C hs ht))).ExactAt (p + 1) := by
  let X := etaleNerve I C hs ht
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨φ, rfl⟩ : ∃ φ, (simplicialDeRhamComplexXIso X (p + 1) q).inv φ = x :=
    ⟨_, Iso.hom_inv_id_apply _ _⟩
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g,
    HomologicalComplex.shortComplexFunctor'_obj_f, Functor.mapHomologicalComplex_obj_d,
    HomologicalComplex.eval_map] at hx ⊢
  have hφ := (simplicialDeRhamComplex_d_f_inv_apply_eq_zero_iff X (p + 1) q φ).1 hx
  refine ⟨(simplicialDeRhamComplexXIso X p q).inv (cutoffPrepend hs ht hc p φ), ?_⟩
  rw [simplicialDeRhamComplex_d_f_inv_apply, faceSum_cutoffPrepend_of_faceSum_eq_zero hs ht hc hφ]

/-- **The coaugmented rows are exact.** For an étale groupoid with a smooth cutoff function, the
sequence `0 → Ω^q(C)^{inv} → Ω^q(N_0) → Ω^q(N_1) → ⋯` is exact for every `q`. -/
theorem quasiIso_rowCoaugmentation (hc : Quiver.IsCutoff c) (q : ℕ) :
    QuasiIso ((simplicialDeRhamComplex (etaleNerve I C hs ht)).rowCoaugmentation
      (invariantCoaugmentation hs ht) (invariantCoaugmentation_comp_d hs ht) q) := by
  let X := etaleNerve I C hs ht
  let S := Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff
  refine (quasiIso_iff _).2 fun p ↦ ?_
  rcases p with _ | p
  · rw [CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero,
      ShortComplex.moduleCat_exact_iff, ModuleCat.mono_iff_injective]
    simp only [HomologicalComplex₂.rowCoaugmentation_f_zero]
    constructor
    · intro x hx
      obtain ⟨φ, rfl⟩ : ∃ φ, (simplicialDeRhamComplexXIso X 0 q).inv φ = x :=
        ⟨_, Iso.hom_inv_id_apply _ _⟩
      simp only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map] at hx ⊢
      obtain ⟨η, hη, rfl⟩ := (faceSum_zero_eq_zero_iff hs ht).1
        ((simplicialDeRhamComplex_d_f_inv_apply_eq_zero_iff X 0 q φ).1 hx)
      exact ⟨(S.complexXIso q).inv ⟨η, Quiver.invariantSubcomplex_forms.ge hη⟩,
        invariantCoaugmentation_f_inv_apply hs ht q _⟩
    · intro x y hxy
      obtain ⟨η, rfl⟩ : ∃ η, (S.complexXIso q).inv η = x := ⟨_, Iso.hom_inv_id_apply _ _⟩
      obtain ⟨ζ, rfl⟩ : ∃ ζ, (S.complexXIso q).inv ζ = y := ⟨_, Iso.hom_inv_id_apply _ _⟩
      have h := (invariantCoaugmentation_f_inv_apply hs ht q η).symm.trans
        (hxy.trans (invariantCoaugmentation_f_inv_apply hs ht q ζ))
      have h' := congrArg (simplicialDeRhamComplexXIso X 0 q).hom h
      rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at h'
      exact congrArg _ (Subtype.ext (Function.LeftInverse.injective
        (SmoothForm.mpullback_symm_mpullback (zeroDiffeomorph hs ht)) h'))
  · exact (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ _)).2
      (exactAt_row_succ hs ht hc q p)

/-- For an étale groupoid with a smooth cutoff function, the map from the complex of invariant forms
to the total complex of the de Rham bicomplex of the nerve is a quasi-isomorphism. -/
theorem quasiIso_totalCoaugmentation (hc : Quiver.IsCutoff c) :
    QuasiIso ((simplicialDeRhamComplex (etaleNerve I C hs ht)).totalCoaugmentation
      (invariantCoaugmentation hs ht) (invariantCoaugmentation_comp_d hs ht)) :=
  HomologicalComplex₂.quasiIso_totalCoaugmentation _ _ _ (quasiIso_rowCoaugmentation hs ht hc)

/-- **The de Rham bicomplex of the nerve computes the cohomology of invariant forms.** Let `C` be an
étale groupoid whose objects form a σ-compact finite-dimensional manifold, whose arrows form a
Hausdorff one, and whose source-target map is proper. Then the map from the complex of invariant
forms to the total complex of the de Rham bicomplex of the nerve is a quasi-isomorphism. -/
theorem quasiIso_totalCoaugmentation_of_isProperMap [SigmaCompactSpace C]
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right)) :
    QuasiIso ((simplicialDeRhamComplex (etaleNerve I C hs ht)).totalCoaugmentation
      (invariantCoaugmentation hs ht) (invariantCoaugmentation_comp_d hs ht)) := by
  have : T2Space C := (IsTopologicalGroupoid.isEmbedding_unit C).t2Space
  let := Groupoid.ofIsGroupoid (C := C)
  obtain ⟨c, hc, hcs⟩ := Quiver.exists_isCutoff_contMDiff (I := I) (J := J) (n := ⊤) hp hs ht
  exact quasiIso_totalCoaugmentation hs ht (c := ⟨c, hcs⟩) hc

/-- **Cohomology of invariant forms and of the nerve.** For a proper étale groupoid with σ-compact
finite-dimensional objects and Hausdorff arrows, the cohomology of the invariant forms on the
objects is isomorphic to the cohomology of the total complex of the de Rham bicomplex of the nerve.
-/
def invariantCohomologyEquiv [SigmaCompactSpace C]
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right)) (k : ℕ) :
    (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).cohomology k ≃ₗ[ℝ]
      ((simplicialDeRhamComplex (etaleNerve I C hs ht)).total (ComplexShape.up ℕ)).homology k :=
  haveI := quasiIso_totalCoaugmentation_of_isProperMap hs ht hp
  (isoOfQuasiIsoAt ((simplicialDeRhamComplex (etaleNerve I C hs ht)).totalCoaugmentation
    (invariantCoaugmentation hs ht) (invariantCoaugmentation_comp_d hs ht)) k).toLinearEquiv

/-- The isomorphism `TauCeti.etaleNerve.invariantCohomologyEquiv` is induced by the map from the
invariant forms to the total complex. -/
theorem invariantCohomologyEquiv_apply [SigmaCompactSpace C]
    (hp : IsProperMap fun a : Quiver.Total C ↦ (a.left, a.right)) (k : ℕ)
    (x : (Quiver.invariantSubcomplex I J hs.contMDiff ht.contMDiff).cohomology k) :
    invariantCohomologyEquiv hs ht hp k x =
      HomologicalComplex.homologyMap
        ((simplicialDeRhamComplex (etaleNerve I C hs ht)).totalCoaugmentation
          (invariantCoaugmentation hs ht) (invariantCoaugmentation_comp_d hs ht)) k x :=
  (rfl)

end TauCeti.etaleNerve
