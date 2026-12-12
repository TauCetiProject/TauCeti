/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Curves.AffineCover
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# High-degree line bundles in families on a fixed curve

Let `C` be a smooth proper geometrically connected curve over a field `k`, and let
`L` be a line bundle on `C ×ₖ Spec R`. If `R` is Noetherian and the degree of `L`
on every closed fibre is greater than `2g - 2`, then positive cohomology vanishes.
Zeroth cohomology is finite projective and its formation commutes with arbitrary
affine base change. If the closed-fibre degrees all equal `d`, this projective module
has constant rank `d + 1 - g`.

The fibre calculation uses `finrank_cohomology_one_trivial_residueFiber_eq_of_curve_baseChange`,
`subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree`, and
`finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth`.
The two-affine cover in `Scheme.exists_two_affine_opens_of_curve_baseChange`
gives vanishing above degree one by
`Scheme.Modules.subsingleton_cohomology_of_two_le_of_curve_baseChange`.

For degree one and global sections, the family results use
`subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber`,
`projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber`, and
`bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open Module (finrank rankAtStalk)
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

section LocalRank

variable [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]

private theorem finrank_cohomology_zero_local_of_subsingleton_cohomology_one
    {k : Type u} [Field k] [Algebra R k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of k)) (X ↘ Spec (.of R)) (Spec.algebraMap R k))
    [IsLocalRing R] (L : InvertibleSheaf X) [Subsingleton (Cohomology L.obj 1)]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) :
    finrank R (Cohomology L.obj 0) =
      finrank k (Cohomology ((Scheme.Modules.pullback j).obj L.obj) 0) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hInter := hU.inf hV
  have hFlat (T : X.Opens) (hT : IsAffineOpen T) :
      Module.Flat R (((sectionsBasePresheafFunctor R).obj L.obj).obj (op T)) :=
    flat_sections_of_flat_stalk R L.obj hT fun x ↦ L.obj.flat_stalk_over_base R x
  have := hFlat U hU
  have := hFlat V hV
  have := hFlat (U ⊓ V) hInter
  have := flat_cohomology_zero_of_subsingleton_cohomology_one (R := R) L.obj U V hUV
  have := finite_cohomology_of_isProper R L.obj 0
  have : Module.Free R (Cohomology L.obj 0) := Module.free_of_flat_of_isLocalRing
  have hbij := bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
    hY L.obj hU hV hInter hUV
  let e := LinearEquiv.ofBijective _ hbij
  rw [← e.finrank_eq, Module.finrank_baseChange]

/-- The rank at a prime with vanishing first cohomology equals the dimension of fibre sections. -/
private theorem rankAtStalk_cohomology_zero_eq_finrank_residueFiber
    (L : InvertibleSheaf X) (p : PrimeSpectrum R)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (h₁ : Subsingleton (Cohomology (L.residueFiber p).obj 1)) :
    rankAtStalk (Cohomology L.obj 0) p =
      finrank p.asIdeal.ResidueField (Cohomology (L.residueFiber p).obj 0) := by
  let A := Localization.AtPrime p.asIdeal
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let a := Spec.algebraMap R A
  let b := Spec.algebraMap R K
  let W := pullback f a
  let Y := pullback f b
  let : W.Over (Spec (.of A)) := ⟨pullback.snd f a⟩
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd f b⟩
  let d : W ⟶ X := pullback.fst f a
  let hW : IsPullback d (W ↘ Spec (.of A)) f a := IsPullback.of_hasPullback f a
  let hY := IsPullback.of_hasPullback f b
  let c := Spec.algebraMap A K
  have hc : c ≫ a = b := Spec.algebraMap_comp_algebraMap R A K
  have houter : IsPullback (pullback.fst f b) (Y ↘ Spec (.of K)) f (c ≫ a) := by
    rw [hc]
    exact hY
  let hj := houter.of_right' hW
  let j := hW.lift (pullback.fst f b) ((Y ↘ Spec (.of K)) ≫ c)
    (by rw [Category.assoc, hc]; exact hY.w)
  have hjd : j ≫ d = pullback.fst f b := hW.lift_fst _ _ _
  let Lw := (InvertibleSheaf.pullback d).obj L
  have hp : IsProper (W ↘ Spec (.of A)) := MorphismProperty.of_isPullback hW inferInstance
  have hf : Flat (W ↘ Spec (.of A)) := MorphismProperty.of_isPullback hW inferInstance
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : Module.Flat R A := IsLocalization.flat A p.asIdeal.primeCompl
  have : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  have hsub : Subsingleton (LocalizedModule p.asIdeal.primeCompl (Cohomology L.obj 1)) := by
    apply Module.notMem_support_iff.mp
    exact (subsingleton_cohomology_one_pullback_iff_notMem_support L.obj hU hV (hU.inf hV)
      hUV p hY).mp (by simpa only [InvertibleSheaf.residueFiber_obj] using h₁)
  let e (n : ℕ) : A ⊗[R] Cohomology L.obj n ≃ₗ[A] Cohomology Lw.obj n := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact cohomologyBaseChangeLinearEquiv hW L.obj n
  let e₁ : LocalizedModule p.asIdeal.primeCompl (Cohomology L.obj 1) ≃ₗ[A]
      A ⊗[R] Cohomology L.obj 1 := LocalizedModule.equivTensorProduct _ _
  have : Subsingleton (Cohomology Lw.obj 1) := (e₁ ≪≫ₗ e 1).toEquiv.subsingleton_congr.mp hsub
  have hAffine : IsAffineHom a := isAffineHom_of_isAffine a
  have : IsAffineHom d := isAffineHom_isStableUnderBaseChange.of_isPullback hW.flip hAffine
  have hr := finrank_cohomology_zero_local_of_subsingleton_cohomology_one hj Lw
    (hU.preimage d) (hV.preimage d) (d.preimage_sup_eq_top hUV)
  let eY : ((Scheme.Modules.pullback j).obj Lw.obj) ≅ (L.residueFiber p).obj := by
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.residueFiber_obj]
    exact (Scheme.Modules.pullbackComp j d).app L.obj ≪≫ eqToIso (by rw [hjd])
  rw [Module.rankAtStalk_eq_finrank_tensorProduct, (e 0).finrank_eq, hr]
  exact finrank_cohomology_congr K eY 0

end LocalRank

section FixedCurve

variable {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))]
    {g : X ⟶ C}
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))

include hX in
/-- Above degree `2g - 2`, the first cohomology on the residue fibre vanishes and
the zeroth cohomology has dimension `deg(L) + 1 - g`. Here `g` is the genus of
the fixed curve over the ground field. -/
theorem InvertibleSheaf.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber
    (L : InvertibleSheaf X)
    (p : PrimeSpectrum R)
    (hL : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology (L.residueFiber p).obj 1) ∧
      (finrank p.asIdeal.ResidueField (Cohomology (L.residueFiber p).obj 0) : ℤ) =
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
          finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let y := Y ↘ Spec (.of K)
  let := Algebra.compHom K (algebraMap k R)
  have hf := hX.residueFiber_of_isPullback p
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have : IsProper y := MorphismProperty.of_isPullback hf inferInstance
  have : SmoothOfRelativeDimension 1 y := MorphismProperty.of_isPullback hf inferInstance
  have : GeometricallyConnected y := MorphismProperty.of_isPullback hf inferInstance
  have hgenus := finrank_cohomology_one_trivial_residueFiber_eq_of_curve_baseChange hX p
  have hbound : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree K := by rwa [hgenus]
  refine ⟨subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
    (L.residueFiber p) hbound, ?_⟩
  rw [finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth
    (L.residueFiber p) hbound, hgenus]

include hX in
private theorem subsingleton_cohomology_one_closedFiber
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField)
    (I : Ideal R) [I.IsMaximal] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))).obj L.obj) 1) := by
  let p : PrimeSpectrum R := ⟨I, Ideal.IsMaximal.isPrime inferInstance⟩
  simpa only [InvertibleSheaf.residueFiber_obj] using
    (L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber
      hX p (hL p inferInstance)).1

variable [IsNoetherianRing R]

include hX in
private theorem cohomology_of_highDegree_closedFibers (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        {j : Y ⟶ X}
        (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)),
        Function.Bijective (cohomologyBaseChange hY L.obj 0) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hFlat (x : X) := L.obj.flat_stalk_over_base R x
  have hFin (n : ℕ) := finite_cohomology_of_isProper R L.obj n
  have hFiber (I : Ideal R) [I.IsMaximal] := subsingleton_cohomology_one_closedFiber hX L hL I
  exact ⟨subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber L.obj hFlat hFin hFiber,
    hFin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj hFlat hFin hFiber, fun A _ _ Y _ j hY ↦
      bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
        L.obj hFlat hFin hFiber hY⟩

include hX in
/-- If a line bundle on the base change of a fixed curve to a Noetherian affine base has
degree greater than `2g - 2` on each closed fibre, first cohomology vanishes and zeroth
cohomology is finite projective. -/
theorem InvertibleSheaf.cohomology_one_subsingleton_and_zero_projective_of_curve_baseChange
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) := by
  obtain ⟨hv, hf, hp, -⟩ := cohomology_of_highDegree_closedFibers hX L hL
  exact ⟨hv, hf, hp⟩

include hX in
/-- Zeroth cohomology of a high-degree line bundle on a fixed curve commutes with every
affine base change from a Noetherian affine base. The degree bound is imposed on the closed
fibres, and the comparison is the canonical cohomology base-change map. -/
theorem InvertibleSheaf.bijective_cohomologyBaseChange_zero_of_curve_baseChange
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Function.Bijective (cohomologyBaseChange hY L.obj 0) :=
  (cohomology_of_highDegree_closedFibers hX L hL).2.2.2 A Y hY

include hX in
/-- At a high-degree residue fibre the rank of zeroth cohomology is its degree plus one
minus the genus. The degree condition is imposed at the chosen prime. -/
theorem InvertibleSheaf.rankAtStalk_cohomology_zero_eq_degree_add_one_sub_genus_of_curve_baseChange
    (L : InvertibleSheaf X)
    (p : PrimeSpectrum R)
    (hp : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
        finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : ConnectedSpace C :=
    GeometricallyConnected.connectedSpace_of_subsingleton (C ↘ Spec (.of k))
  obtain ⟨U, V, hU, hV, hUV⟩ := Scheme.exists_two_affine_opens_of_curve_baseChange hX
  obtain ⟨h₁, hr⟩ := L.subsingleton_cohomology_one_and_finrank_cohomology_zero_residueFiber hX p hp
  rw [rankAtStalk_cohomology_zero_eq_finrank_residueFiber L p hU hV hUV h₁]
  exact hr

include hX in
/-- Constant degree `d > 2g - 2` on the closed fibres gives constant rank `d + 1 - g`. -/
theorem InvertibleSheaf.rankAtStalk_cohomology_zero_of_forall_closedFiber_degree_eq
    (L : InvertibleSheaf X)
    {d : ℤ} (hd : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 < d)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d)
    (p : PrimeSpectrum R) :
    (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
      d + 1 - finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have hHigh (q : PrimeSpectrum R) (hq : q.asIdeal.IsMaximal) :
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber q).eulerDegree q.asIdeal.ResidueField := by
    rw [hL q hq]
    exact hd
  obtain ⟨-, hfin, hproj⟩ :=
    L.cohomology_one_subsingleton_and_zero_projective_of_curve_baseChange hX hHigh
  have := Module.finitePresentation_of_finite R (Cohomology L.obj 0)
  obtain ⟨I, hI, hpI⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  let q : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  have hspec : p ⤳ q := (PrimeSpectrum.le_iff_specializes p q).mp hpI
  have hloc := Module.isLocallyConstant_rankAtStalk (R := R) (M := Cohomology L.obj 0)
  have hclosed := hloc.isClosed_fiber (rankAtStalk (Cohomology L.obj 0) p)
  have heq : rankAtStalk (Cohomology L.obj 0) q = rankAtStalk (Cohomology L.obj 0) p :=
    hspec.mem_closed hclosed rfl
  rw [← heq,
    L.rankAtStalk_cohomology_zero_eq_degree_add_one_sub_genus_of_curve_baseChange hX q
      (hHigh q hI), hL q hI]

end FixedCurve

end

end TauCeti.AlgebraicGeometry
