/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Theta.Relative
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Theta.Cartier
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Poincare
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Translation
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian

/-!
# The theta ideal on a Picard component

Restrict the Poincaré line bundle to the degree `d` component of the Picard
scheme of a pointed proper family. The zeroth Fitting ideal of its first higher
direct image defines the theta ideal on that component. The universal bundle
on the component represents the underlying line-bundle class of each parameter.
For a pointed smooth proper geometrically connected curve over a field of genus `g > 0`,
the support of the degree `g - 1` theta ideal is the Abel image of effective divisors,
and the ideal is effective Cartier.

## References

* J. S. Milne, *Jacobian Varieties*, §6.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

variable
  (hRigid : HasTrivialRigidifiedAutomorphisms f x₀ hx₀) (d : ℤ)
  [HasPicardScheme f] [HasPicardComponent f d]

/-- The theta ideal obtained from first cohomology of the restricted Poincaré bundle. -/
def picardComponentThetaIdeal [IsProper f] [IsLocallyNoetherian (picardComponent f d).left] :
    (picardComponent f d).left.IdealSheafData :=
  (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d).lineBundle.relativeThetaIdeal
    (pullback.fst (picardComponent f d).hom f)

/-- The theta ideal of the Picard component is the relative theta ideal of its Poincaré bundle. -/
theorem picardComponentThetaIdeal_def [IsProper f]
    [IsLocallyNoetherian (picardComponent f d).left] :
    picardComponentThetaIdeal f x₀ hx₀ hRigid d =
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d).lineBundle.relativeThetaIdeal
        (pullback.fst (picardComponent f d).hom f) := by
  unfold picardComponentThetaIdeal
  exact Eq.refl _

/-- Restriction of the theta ideal to a flat parameter scheme can be computed
from the pulled-back Poincaré bundle. In particular this applies to affine charts. -/
theorem picardComponentThetaIdeal_comap_of_flat [IsProper f]
    [IsLocallyNoetherian (picardComponent f d).left] {T : Over S}
    (φ : T ⟶ picardComponent f d) [Flat φ.left] [IsLocallyNoetherian T.left] :
    (picardComponentThetaIdeal f x₀ hx₀ hRigid d).comap φ.left =
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.relativeThetaIdeal
          (pullback.fst T.hom f) := by
  exact InvertibleSheaf.relativeThetaIdeal_comap_of_flat
    (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d).lineBundle
    (Over.isPullback_pullback_map_left f φ)

/-- On a flat affine chart the Picard theta ideal is the Fitting ideal of the first
cohomology of the pulled-back Poincaré bundle. -/
theorem picardComponentThetaIdeal_comap_eq_thetaLocus_of_flat [IsProper f]
    [IsLocallyNoetherian (picardComponent f d).left] {R : Type u} [CommRing R] [IsNoetherianRing R]
    {a : Spec (.of R) ⟶ S} (φ : Over.mk a ⟶ picardComponent f d) [Flat φ.left] :
    letI : (pullback (Over.mk a).hom f).Over (Spec (.of R)) := ⟨pullback.fst _ _⟩
    letI : IsProper (pullback (Over.mk a).hom f ↘ Spec (.of R)) :=
      inferInstanceAs (IsProper (pullback.fst (Over.mk a).hom f))
    (picardComponentThetaIdeal f x₀ hx₀ hRigid d).comap φ.left =
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.thetaLocus (R := R) := by
  let : (pullback (Over.mk a).hom f).Over (Spec (.of R)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback (Over.mk a).hom f ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (pullback.fst (Over.mk a).hom f))
  have : IsLocallyNoetherian (Over.mk a).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of R)))
  rw [picardComponentThetaIdeal_comap_of_flat]
  exact InvertibleSheaf.relativeThetaIdeal_eq_thetaLocus (R := R) (X := pullback (Over.mk a).hom f)
    (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle

end

section Curve

open _root_.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]

local notation "f" => (C ↘ Spec (CommRingCat.of k))

private noncomputable abbrev specMorphismAlgebra {R : Type u} [CommRing R]
    (a : Spec (.of R) ⟶ Spec (.of k)) : Algebra k R :=
  (Spec.preimage a).hom.toAlgebra

private theorem isPullback_specMorphism {R : Type u} [CommRing R]
    (a : Spec (.of R) ⟶ Spec (.of k)) :
    letI := specMorphismAlgebra a
    IsPullback (pullback.snd a f) (pullback.fst a f) f (Spec.algebraMap k R) := by
  let : Algebra k R := specMorphismAlgebra a
  rw [show Spec.algebraMap k R = a from Spec.map_preimage a]
  exact (IsPullback.of_hasPullback a f).flip

private theorem isProper_and_smoothOfRelativeDimension_and_geometricallyConnected_of_isPullback
    {K : Type u} [Field K] [Algebra k K] {F : Scheme.{u}}
    {p : F ⟶ C} {q : F ⟶ Spec (.of K)} [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f]
    (H : IsPullback p q f (Spec.algebraMap k K)) :
    IsProper q ∧ SmoothOfRelativeDimension 1 q ∧ GeometricallyConnected q :=
  ⟨MorphismProperty.of_isPullback H inferInstance, MorphismProperty.of_isPullback H inferInstance,
    MorphismProperty.of_isPullback H inferInstance⟩

variable [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [ConnectedSpace C]
  (x₀ : Spec (.of k) ⟶ C) (hx₀ : x₀ ≫ (C ↘ Spec (.of k)) = 𝟙 _)
  (hRigid : HasTrivialRigidifiedAutomorphisms (C ↘ Spec (.of k)) x₀ hx₀) (d : ℤ)
  [HasPicardScheme (C ↘ Spec (.of k))] [HasPicardComponent (C ↘ Spec (.of k)) d]

section LocallyNoetherian

variable [IsLocallyNoetherian (picardComponent (C ↘ Spec (.of k)) d).left]

/-- The theta ideal of a Picard component of a smooth proper connected curve commutes with
base change to every locally Noetherian parameter scheme. -/
theorem picardComponentThetaIdeal_comap {T : Over (Spec (.of k))} [IsLocallyNoetherian T.left]
    (ξ : T ⟶ picardComponent f d) :
    (picardComponentThetaIdeal f x₀ hx₀ hRigid d).comap ξ.left =
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ξ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.relativeThetaIdeal
          (pullback.fst T.hom f) :=
  InvertibleSheaf.relativeThetaIdeal_comap
    (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d).lineBundle
    (IsPullback.of_hasPullback (picardComponent f d).hom f).flip
    (Over.isPullback_pullback_map_left f ξ)

/-- The pullback of the global theta ideal to a Noetherian affine scheme is the theta
ideal of the corresponding line bundle. The map `ξ` need not be flat. -/
theorem picardComponentThetaIdeal_comap_eq_thetaLocus {K : Type u} [CommRing K] [IsNoetherianRing K]
    {b : Spec (.of K) ⟶ Spec (.of k)} (ξ : Over.mk b ⟶ picardComponent f d) :
    letI : (pullback (Over.mk b).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
    letI : IsProper (pullback (Over.mk b).hom f ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper (pullback.fst (Over.mk b).hom f))
    (picardComponentThetaIdeal f x₀ hx₀ hRigid d).comap ξ.left =
      (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ξ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.thetaLocus (R := K) := by
  let : (pullback (Over.mk b).hom f).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  have : IsProper (pullback (Over.mk b).hom f ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.fst (Over.mk b).hom f))
  have : IsLocallyNoetherian (Over.mk b).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  rw [picardComponentThetaIdeal_comap]
  exact InvertibleSheaf.relativeThetaIdeal_eq_thetaLocus (R := K)
    (X := pullback (Over.mk b).hom f) _

end LocallyNoetherian

omit [SmoothOfRelativeDimension 1 f] [ConnectedSpace C] in
private theorem picardComponentPoincareLineBundle_eulerDegree_eq_genus_sub_one
    (hd : d = (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 1)
    {K : Type u} [Field K] {b : Spec (.of K) ⟶ Spec (.of k)}
    (ξ : Over.mk b ⟶ picardComponent f d) :
    let F := pullback (Over.mk b).hom f
    letI : F.Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
    (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ξ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.eulerDegree K =
      (Module.finrank K (Cohomology (InvertibleSheaf.trivial F).obj 1) : ℤ) - 1 := by
  let F := pullback (Over.mk b).hom f
  let : F.Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  let : Algebra k K := specMorphismAlgebra b
  have H := isPullback_specMorphism (C := C) b
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated f
  have hg := finrank_cohomology_trivial_eq_of_isPullback (k := k) (K := K) (Y := F) H 1
  dsimp only
  rw [eulerDegree_lineBundle_pullback_picardComponentPoincareLineBundle f x₀ hx₀ hRigid d ξ, hg, hd]

omit [ConnectedSpace C] in
/-- A field-valued point lies on the degree `g - 1` theta locus exactly when its
Poincaré line bundle has a nonzero global section. -/
theorem picardComponentThetaIdeal_le_ker_iff_exists_ne_zero [GeometricallyConnected f]
    (hd : d = (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 1)
    {K : Type u} [Field K] {b : Spec (.of K) ⟶ Spec (.of k)}
    (ξ : Over.mk b ⟶ picardComponent f d) :
    picardComponentThetaIdeal f x₀ hx₀ hRigid d ≤ ξ.left.ker ↔
      ∃ s : Γ((RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ξ)
        (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle.obj, ⊤), s ≠ 0 := by
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton («f» := f)
  let F := pullback (Over.mk b).hom f
  let : F.Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  let : Algebra k K := specMorphismAlgebra b
  obtain ⟨hproper, hsmooth, hconnected⟩ :=
    isProper_and_smoothOfRelativeDimension_and_geometricallyConnected_of_isPullback
      (q := F ↘ Spec (.of K)) (isPullback_specMorphism (C := C) b)
  let P := RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ ξ)
    (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)
  have hdeg : P.lineBundle.eulerDegree K =
      (Module.finrank K (Cohomology (InvertibleSheaf.trivial F).obj 1) : ℤ) - 1 :=
    picardComponentPoincareLineBundle_eulerDegree_eq_genus_sub_one x₀ hx₀ hRigid d hd ξ
  rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot,
    picardComponentThetaIdeal_comap_eq_thetaLocus x₀ hx₀ hRigid d ξ]
  exact InvertibleSheaf.thetaLocus_eq_bot_iff_exists_ne_zero (K := K) (Y := F) P.lineBundle hdeg

omit [ConnectedSpace C] in
private theorem picardComponentPoincareLineBundle_residueFiber_subsingleton_iff
    [GeometricallyConnected f]
    (hd : d = (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 1)
    {R : Type u} [CommRing R] {a : Spec (.of R) ⟶ Spec (.of k)}
    (φ : Over.mk a ⟶ picardComponent f d) (q : PrimeSpectrum R) :
    letI : (pullback (Over.mk a).hom f).Over (Spec (.of R)) := ⟨pullback.fst _ _⟩
    let L := (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
      (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle
    Subsingleton (Cohomology (L.residueFiber q).obj 0) ↔
      Subsingleton (Cohomology (L.residueFiber q).obj 1) := by
  let K := q.asIdeal.ResidueField
  let i := Spec.algebraMap R K
  let Y := pullback (Over.mk a).hom f
  let : Y.Over (Spec (.of R)) := ⟨pullback.fst _ _⟩
  let F := pullback (Y ↘ Spec (.of R)) i
  let : F.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let : Algebra k R := specMorphismAlgebra a
  have H := isPullback_specMorphism (C := C) a
  have HF := H.isPullback_residueFiber q
  obtain ⟨hproper, hsmooth, hconnected⟩ :=
    isProper_and_smoothOfRelativeDimension_and_geometricallyConnected_of_isPullback
      (q := F ↘ Spec (.of K)) HF
  have : CompactSpace F := QuasiCompact.compactSpace_of_compactSpace (F ↘ Spec (.of K))
  have : QuasiSeparatedSpace F := quasiSeparatedSpace_of_quasiSeparated (F ↘ Spec (.of K))
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated f
  let L := (RigidifiedLineBundle.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
    (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d)).lineBundle
  have : Module.Finite K (Cohomology (InvertibleSheaf.trivial F).obj 1) :=
    finite_cohomology_of_isProper K (InvertibleSheaf.trivial F).obj 1
  have hdeg : (L.residueFiber q).eulerDegree K = (F.genus K : ℤ) - 1 := by
    rw [Scheme.genus_def, finrank_cohomology_trivial_eq_of_isPullback HF, ← hd]
    rw [eulerDegree_residueFiber_eq_relativePicardFppfSheafDegree f a L q]
    let σ := (picardComponentRepresentableBy f d).homEquiv φ
    have hσ := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f σ.val).mp σ.property q
    have hclass :=
      relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle
        f x₀ hx₀ hRigid d φ
    exact (congrArg (fun s ↦ relativePicardFppfSheafDegree f s q) hclass).trans hσ
  exact (L.residueFiber q).subsingleton_cohomology_zero_iff_one_of_eulerDegree_eq_genus_sub_one
    (k := K) hdeg

omit [ConnectedSpace C] in
/-- The theta ideal on an integral Picard component of degree `g - 1` is effective
Cartier if there is a point outside its support. -/
private theorem isEffectiveCartier_picardComponentThetaIdeal_of_isIntegral
    [GeometricallyConnected f]
    [IsIntegral (picardComponent f d).left]
    (hd : d = (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 1)
    (hθ : ((picardComponentThetaIdeal f x₀ hx₀ hRigid d).support :
      Set (picardComponent f d).left)ᶜ.Nonempty) :
    (picardComponentThetaIdeal f x₀ hx₀ hRigid d).IsEffectiveCartier := by
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton («f» := f)
  let P := picardComponent f d
  let I := picardComponentThetaIdeal f x₀ hx₀ hRigid d
  apply I.isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let R := Γ(P.left, U)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : IsDomain R := IsIntegral.component_integral U
  let j := hU.fromSpec
  have hj : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let a := j ≫ P.hom
  let φ : Over.mk a ⟶ P := Over.homMk j
  have : Flat φ.left := inferInstanceAs (Flat j)
  have hx' : x ∈ Set.range j := hU.range_fromSpec.symm ▸ hx
  obtain ⟨z, hzU, hzI⟩ := nonempty_preirreducible_inter U.isOpen I.support.isClosed.isOpen_compl
    ⟨x, hx⟩ hθ
  obtain ⟨q, rfl⟩ : z ∈ Set.range j := hU.range_fromSpec.symm ▸ hzU
  refine ⟨Spec (.of R), j, hj, hx', ?_⟩
  let Y := pullback (Over.mk a).hom f
  let : Y.Over (Spec (.of R)) := ⟨pullback.fst _ _⟩
  have : IsProper (Y ↘ Spec (.of R)) := inferInstanceAs (IsProper (pullback.fst (Over.mk a).hom f))
  let : Algebra k R := specMorphismAlgebra a
  have H := isPullback_specMorphism (C := C) a
  let L := (picardComponentPoincareLineBundle f x₀ hx₀ hRigid d).pullback
    (baseChangeSection_comp_pullback_map f x₀ hx₀ φ)
  have hI : I.comap j = L.lineBundle.thetaLocus (R := R) :=
    picardComponentThetaIdeal_comap_eq_thetaLocus_of_flat f x₀ hx₀ hRigid d φ
  have h₁ : Subsingleton (Cohomology (L.lineBundle.residueFiber q).obj 1) := by
    have hn : q ∉ (I.comap j).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hzI
    rw [hI] at hn
    exact not_not.mp (fun h ↦ hn ((L.lineBundle.mem_support_thetaLocus_iff_of_isPullback H
      (show PrimeSpectrum R from q)).mpr h))
  have h₀ := (picardComponentPoincareLineBundle_residueFiber_subsingleton_iff
    x₀ hx₀ hRigid d hd φ q).mpr h₁
  rw [hI]
  exact L.lineBundle.isEffectiveCartier_thetaLocus_of_acyclic_residueFiber_of_isPullback H q h₀ h₁

end Curve

section PointedCurve

open _root_.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

variable (x₀ : Spec (.of k) ⟶ C) (hx₀ : x₀ ≫ (C ↘ Spec (.of k)) = 𝟙 _)
  [HasPicardScheme (C ↘ Spec (.of k))]

local notation "π" => (C ↘ Spec (CommRingCat.of k))

local notation "curveRigidity" =>
  hasTrivialRigidifiedAutomorphisms_of_geometricallyIntegral π x₀ hx₀

/-- The degree `g - 1` theta ideal of a pointed smooth proper geometrically connected curve
is effective Cartier if there is a point outside its support. -/
theorem isEffectiveCartier_picardComponentThetaIdeal_of_support_compl_nonempty (d : ℤ)
    (hd : d = (Module.finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 1)
    (hθ : ((picardComponentThetaIdeal π x₀ hx₀ curveRigidity d).support :
      Set (picardComponent π d).left)ᶜ.Nonempty) :
    (picardComponentThetaIdeal π x₀ hx₀ curveRigidity d).IsEffectiveCartier := by
  let j : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk π := Over.homMk x₀ hx₀
  obtain ⟨t, ht⟩ := relativePicardDegreeFppfSubfunctor_obj_op_mk_nonempty π d
  let c := (relativePicardDegreeFppfSubfunctor π d).toFunctor.map j.op ⟨t, ht⟩
  let e := picardComponentTranslateIso π 0 d (zero_add _) c
  have : GeometricallyIntegral (picardComponent π 0).hom :=
    geometricallyIntegral_picardComponent_zero_of_field π
  have : IsIntegral (picardComponent π 0).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (picardComponent π 0).hom
  have : IsIso e.hom.left := (Over.forget (Spec (.of k))).map_isIso e.hom
  have : IsIntegral (picardComponent π d).left := IsIntegral.of_isIso e.hom.left
  exact isEffectiveCartier_picardComponentThetaIdeal_of_isIntegral x₀ hx₀ curveRigidity d hd hθ

variable (d : ℕ)

/-- For a pointed smooth proper geometrically connected curve of positive genus, a field-valued
point on the degree `g - 1` Picard component lies on theta exactly when it factors through the
effective Picard locus. -/
theorem picardComponentThetaIdeal_le_ker_iff_factors
    (hRigid : HasTrivialRigidifiedAutomorphisms π x₀ hx₀)
    (hd : (d : ℤ) = (C.genus k : ℤ) - 1) {K : Type u} [Field K]
    {b : Spec (.of K) ⟶ Spec (.of k)} (ξ : Over.mk b ⟶ picardComponent π d) :
    picardComponentThetaIdeal π x₀ hx₀ hRigid d ≤ ξ.left.ker ↔
      ∃ p : Over.mk b ⟶ effectivePicardLocus π d, p ≫ effectivePicardLocusι π d = ξ := by
  have hdeg := hd
  rw [Scheme.genus_def] at hdeg
  have hclass :=
    relativePicardToFppfSheaf_app_mk_lineBundle_pullback_picardComponentPoincareLineBundle
      π x₀ hx₀ hRigid d ξ
  rw [picardComponentThetaIdeal_le_ker_iff_exists_ne_zero x₀ hx₀ hRigid d hdeg,
    exists_comp_effectivePicardLocusι_eq_iff hclass,
    nontrivial_iff_exists_ne 0]

/-- For a pointed smooth proper geometrically connected curve over a field of positive genus,
the support of the degree `g - 1` theta ideal is the image of the effective Picard locus. -/
theorem support_picardComponentThetaIdeal (hd : (d : ℤ) = (C.genus k : ℤ) - 1) :
    ((picardComponentThetaIdeal π x₀ hx₀ curveRigidity d).support :
      Set (picardComponent π d).left) = Set.range (effectivePicardLocusι π d).left := by
  let P := picardComponent π d
  let I := picardComponentThetaIdeal π x₀ hx₀ curveRigidity d
  let i := effectivePicardLocusι π d
  ext x
  let q := P.left.fromSpecResidueField x
  let ξ : Over.mk (q ≫ P.hom) ⟶ P := Over.homMk q
  -- The local ideals and maps are the same ones used by the residue-field criteria.
  change x ∈ (I.support : Set P.left) ↔ x ∈ Set.range i.left
  refine (I.mem_support_iff_le_ker_fromSpecResidueField x).trans
    ((picardComponentThetaIdeal_le_ker_iff_factors x₀ hx₀ d curveRigidity hd ξ).trans ?_)
  rw [i.left.mem_range_iff_exists_comp_fromSpecResidueField x]
  constructor
  · exact fun ⟨p, hp⟩ ↦ ⟨p.left, congrArg Over.Hom.left hp⟩
  · rintro ⟨p, hp⟩
    have hw : p ≫ (effectivePicardLocus π d).hom = q ≫ P.hom := by
      rw [← Over.w i, ← Category.assoc, hp]
    exact ⟨Over.homMk p hw, Over.OverMorphism.ext hp⟩

/-- For a pointed smooth proper geometrically connected curve over a field of positive genus,
the degree `g - 1` theta ideal is effective Cartier. -/
theorem isEffectiveCartier_picardComponentThetaIdeal
    (hd : (d : ℤ) = (C.genus k : ℤ) - 1) :
    (picardComponentThetaIdeal π x₀ hx₀ curveRigidity d).IsEffectiveCartier := by
  have hdeg := hd
  rw [Scheme.genus_def] at hdeg
  apply isEffectiveCartier_picardComponentThetaIdeal_of_support_compl_nonempty x₀ hx₀ d hdeg
  rw [support_picardComponentThetaIdeal x₀ hx₀ d hd, Set.nonempty_compl]
  exact range_effectivePicardLocusι_ne_univ k C d (by omega)

end PointedCurve

end TauCeti.AlgebraicGeometry
