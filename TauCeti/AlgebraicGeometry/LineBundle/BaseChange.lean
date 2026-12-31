/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.ResidueField

/-!
# Base change of line-bundle Euler characteristics and fibre degrees

The truncated Euler characteristics and the Euler-characteristic degree of a line bundle are
unchanged by extension of the ground field when the source is quasi-compact and quasi-separated,
for instance separated of finite type over the field, and in particular proper. The line bundle
after base change is its actual pullback. No smoothness, rational point or geometric connectedness
is needed, so the result applies to nodal and to reducible proper curves.

The truncated Euler characteristic uses `Module.finrank`, so infinite-dimensional cohomology
contributes zero. The `Module.finrank` values of coefficient and structure-sheaf cohomology in
every degree are preserved by field extension, by flat base change of cohomology
(`TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback`). In particular,
pullback preserves and reflects having Euler-characteristic degree zero under extension of the base
field. Pullback along an isomorphism of schemes over the field preserves the truncated Euler
characteristics and the degree on every scheme, with no quasi-compactness or quasi-separation
hypothesis (`TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_pullback_of_isIso` and
`TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso`).

Across a cartesian square of quasi-compact quasi-separated families, the degree on a fibre
equals the degree on the corresponding fibre of the pulled-back line bundle.

## Main results

* `CategoryTheory.IsPullback.eulerDegree_pullback_eq`: two cartesian presentations of the same
  fibre over a field give the same degree.
* `CategoryTheory.IsPullback.eulerDegree_fiber_pullback`: fibre degree is preserved under
  arbitrary base change of a quasi-compact quasi-separated family.
* `CategoryTheory.IsPullback.eulerDegree_pullback_eq_eulerDegree_pullback_fiberι`: a line-bundle
  class on `X` has the same degree on the fibre of `X ⟶ S` at a field-valued point of `S` and on
  the scheme-theoretic fibre over the image of that point.
* `CategoryTheory.IsPullback.eulerDegree_pullback_eq_residueFiber`: the same over `Spec R`, with the
  residue fibre at the image prime.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3 (flat base change).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))] {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.map (CommRingCat.ofHom (algebraMap k K))))

namespace LineBundleClass

include H in
/-- Extension of the ground field preserves every truncated Euler characteristic of a
line-bundle class on a quasi-compact quasi-separated scheme. The truncated Euler characteristic
uses `Module.finrank`, so infinite-dimensional cohomology contributes zero. -/
theorem eulerCharBelow_pullback [CompactSpace X] [QuasiSeparatedSpace X]
    (a : LineBundleClass X) (n : ℕ) :
    eulerCharBelow K (pullback g a) n = eulerCharBelow k a n := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj, eulerCharBelow_pullback_eq_of_isPullback H]

include H in
/-- Pullback under a field extension preserves the Euler-characteristic degree of a
line-bundle class on a quasi-compact quasi-separated scheme, for instance a proper scheme
over `k`. -/
theorem eulerDegree_pullback [CompactSpace X] [QuasiSeparatedSpace X]
    (a : LineBundleClass X) :
    eulerDegree K (pullback g a) = eulerDegree k a := by
  rw [eulerDegree_eq_eulerCharBelow_sub, eulerDegree_eq_eulerCharBelow_sub,
    ← pullback_one g, eulerCharBelow_pullback H, eulerCharBelow_pullback H]

omit [Y.Over (Spec (.of K))] in
/-- Pullback along an isomorphism of schemes over `k` preserves every truncated Euler
characteristic of a line-bundle class. Unlike `eulerCharBelow_pullback`, this needs no
quasi-compactness or quasi-separation: along an isomorphism, cohomology is compared directly
(`AlgebraicGeometry.Scheme.Hom.eulerCharBelow_pullback_of_isIso`). -/
@[simp]
theorem eulerCharBelow_pullback_of_isIso [Y.Over (Spec (.of k))] (e : Y ⟶ X) [IsIso e]
    [e.IsOver (Spec (.of k))] (a : LineBundleClass X) (n : ℕ) :
    eulerCharBelow k (pullback e a) n = eulerCharBelow k a n := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk, InvertibleSheaf.pullback_obj_obj,
    Scheme.Hom.eulerCharBelow_pullback_of_isIso]

omit [Y.Over (Spec (.of K))] in
/-- Pullback along an isomorphism of schemes over `k` preserves the Euler-characteristic degree
of a line-bundle class. Unlike `eulerDegree_pullback`, this needs no quasi-compactness or
quasi-separation (`eulerCharBelow_pullback_of_isIso`). -/
theorem eulerDegree_pullback_of_isIso [Y.Over (Spec (.of k))] (e : Y ⟶ X) [IsIso e]
    (he : e ≫ (X ↘ Spec (.of k)) = Y ↘ Spec (.of k)) (a : LineBundleClass X) :
    eulerDegree k (pullback e a) = eulerDegree k a := by
  have : e.IsOver (Spec (.of k)) := ⟨he⟩
  rw [eulerDegree_eq_eulerCharBelow_sub, eulerDegree_eq_eulerCharBelow_sub, ← pullback_one e,
    eulerCharBelow_pullback_of_isIso, eulerCharBelow_pullback_of_isIso]

end LineBundleClass

namespace InvertibleSheaf

include H in
/-- **The degree of a line bundle is unchanged by any extension of the ground field**, on a
quasi-compact quasi-separated scheme, for instance a proper scheme over `k`. The scheme need
not be smooth, irreducible or geometrically connected, nor have a rational point. -/
theorem eulerDegree_pullback [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) :
    ((pullback g).obj L).eulerDegree K = L.eulerDegree k := by
  simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk] using
    LineBundleClass.eulerDegree_pullback H (LineBundleClass.mk L)

/-- The Euler-characteristic degree of a line bundle is unchanged on the residue fibre of a
quasi-compact quasi-separated scheme over a field. -/
theorem eulerDegree_fiber_eq_of_field {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [QuasiCompact (Y ↘ Spec (.of K))] [QuasiSeparated (Y ↘ Spec (.of K))]
    (L : InvertibleSheaf Y) (s : Spec (.of K)) :
    letI := (Y ↘ Spec (.of K)).fiberOverSpecResidueField s
    ((pullback ((Y ↘ Spec (.of K)).fiberι s)).obj L).eulerDegree
      ((Spec (.of K)).residueField s) = L.eulerDegree K := by
  let f := Y ↘ Spec (.of K)
  let := f.fiberOverSpecResidueField s
  obtain ⟨_, -, he⟩ := Spec.exists_algebra_residueField s
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
  exact eulerDegree_pullback (Scheme.Hom.isPullback_fiberι_over_spec s he) L

open _root_.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules in
open MonoidalCategory _root_.Module in
/-- The two residue-field models of a fibre give the same Euler-characteristic degree. -/
theorem eulerDegree_fiber_eq_eulerDegree_residueFiber {R : Type u} [CommRing R]
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [QuasiCompact (Y ↘ Spec (.of R))]
    [QuasiSeparated (Y ↘ Spec (.of R))] (L : InvertibleSheaf Y) (p : PrimeSpectrum R) :
    let y : Spec (.of R) := p
    letI := (Y ↘ Spec (.of R)).fiberOverSpecResidueField y
    ((InvertibleSheaf.pullback ((Y ↘ Spec (.of R)).fiberι y)).obj L).eulerDegree
      ((Spec (.of R)).residueField y) =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField := by
  let y : Spec (.of R) := p
  let π := Y ↘ Spec (.of R)
  let K := p.asIdeal.ResidueField
  let i := π.fiberι y
  let i' := pullback.fst π (Spec.algebraMap R K)
  let := π.fiberOverSpecResidueField y
  have h (M : Y.Modules) [M.IsQuasicoherent] (n : ℕ) :
      finrank ((Spec (.of R)).residueField y)
        (Cohomology ((Scheme.Modules.pullback i).obj M) n) =
      finrank K (Cohomology ((Scheme.Modules.pullback i').obj M) n) :=
    (fiberCohomologyFinrank_def M π n y).symm.trans
      (fiberCohomologyFinrank_eq_finrank_cohomology_pullback M p n)
  have hu (n : ℕ) :
      finrank ((Spec (.of R)).residueField y) (Cohomology (trivial (π.fiber y)).obj n) =
      finrank K (Cohomology (trivial (Limits.pullback π (Spec.algebraMap R K))).obj n) :=
    (finrank_cohomology_congr ((Spec (.of R)).residueField y)
      (pullbackTrivialObjIso i) n).symm.trans
      ((h (trivial Y).obj n).trans (finrank_cohomology_congr K (pullbackTrivialObjIso i') n))
  have hL (n : ℕ) :
      finrank ((Spec (.of R)).residueField y) (Cohomology ((pullback i).obj L).obj n) =
      finrank K (Cohomology (L.residueFiber p).obj n) := by
    rw [pullback_obj_obj i L, residueFiber_obj L p]
    exact h L.obj n
  -- Keep the scheme point `y` and the ideal residue field `K` in the displayed degree formula.
  change ((pullback i).obj L).eulerDegree ((Spec (.of R)).residueField y) =
    (L.residueFiber p).eulerDegree K
  rw [eulerDegree_eq_finrank_sub, eulerDegree_eq_finrank_sub, hL 0, hL 1, hu 0, hu 1]

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.IsPullback

open TauCeti.AlgebraicGeometry

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The degree of a line-bundle class on the fibre of a morphism `p` over a point `s` with values in
a field does not depend on the choice of the fibre: any two schemes `F` and `F'` that complete `p`
and `s` to a cartesian square give the same degree. -/
theorem eulerDegree_pullback_eq {K : Type u} [Field K] {Z S F F' : Scheme.{u}}
    [F.Over (Spec (.of K))]
    [F'.Over (Spec (.of K))] {p : Z ⟶ S} {s : Spec (.of K) ⟶ S} {t : F ⟶ Z} {t' : F' ⟶ Z}
    (H : IsPullback t (F ↘ Spec (.of K)) p s) (H' : IsPullback t' (F' ↘ Spec (.of K)) p s)
    (a : LineBundleClass Z) :
    (a.pullback t).eulerDegree K = (a.pullback t').eulerDegree K := by
  rw [← H.isoIsPullback_hom_fst _ _ H', ← LineBundleClass.pullback_comp,
    LineBundleClass.eulerDegree_pullback_of_isIso (k := K) _ (H.isoIsPullback_hom_snd _ _ H')]

/-- The Euler-characteristic degree of the fibre line bundle is preserved by arbitrary base
change of a quasi-compact quasi-separated family. -/
theorem eulerDegree_fiber_pullback [QuasiCompact f] [QuasiSeparated f]
    (H : IsPullback g' f' f g) (L : InvertibleSheaf X) (s' : S') :
    letI := f.fiberOverSpecResidueField (g s')
    letI := f'.fiberOverSpecResidueField s'
    InvertibleSheaf.eulerDegree (S'.residueField s')
      ((InvertibleSheaf.pullback (f'.fiberι s')).obj ((InvertibleSheaf.pullback g').obj L)) =
    ((InvertibleSheaf.pullback (f.fiberι (g s'))).obj L).eulerDegree (S.residueField (g s')) := by
  let := f.fiberOverSpecResidueField (g s')
  let := f'.fiberOverSpecResidueField s'
  let : Algebra (S.residueField (g s')) (S'.residueField s') :=
    (g.residueFieldMap s').hom.toAlgebra
  exact (InvertibleSheaf.eulerDegree_congr (S'.residueField s')
    (H.toCommSq.fiberBaseChangeCoefficientIso L.obj s').symm).trans
    (InvertibleSheaf.eulerDegree_pullback (H.isPullback_fiberBaseChangeMap s') _)

/-- **Degree at a field-valued point.** Let `Y` be the base change of `f : X ⟶ S` along a point
`x : Spec K ⟶ S` with values in a field and with image `s`, and suppose that the fibre of `f` over
`s` is quasi-compact and quasi-separated. For a line-bundle class on `X`, its pullbacks to `Y` and
to the fibre of `f` over `s` have the same degree. -/
theorem eulerDegree_pullback_eq_eulerDegree_pullback_fiberι {K : Type u} [Field K]
    {X Y S : Scheme.{u}} [Y.Over (Spec (.of K))] {f : X ⟶ S} {g : Y ⟶ X} {x : Spec (.of K) ⟶ S}
    {s : S} [CompactSpace (f.fiber s)] [QuasiSeparatedSpace (f.fiber s)]
    (H : IsPullback g (Y ↘ Spec (.of K)) f x) (hs : x (IsLocalRing.closedPoint K) = s)
    (a : LineBundleClass X) :
    letI := f.fiberOverSpecResidueField s
    (a.pullback g).eulerDegree K = (a.pullback (f.fiberι s)).eulerDegree (S.residueField s) := by
  subst hs
  let := f.fiberOverSpecResidueField (x (IsLocalRing.closedPoint K))
  obtain ⟨l, rfl, hl⟩ := H.exists_isPullback_fiberToSpecResidueField
  let : Algebra (S.residueField (x (IsLocalRing.closedPoint K))) K :=
    (S.descResidueField (Scheme.stalkClosedPointTo x)).hom.toAlgebra
  rw [← LineBundleClass.pullback_comp]
  exact LineBundleClass.eulerDegree_pullback
    (k := S.residueField (x (IsLocalRing.closedPoint K))) hl _

/-- **Degree at a field-valued point of an affine base.** Let `X` be a scheme over `Spec R` and `Y`
its base change along a point `x : Spec K ⟶ Spec R` with values in a field, with image the prime
`p`, and suppose that the fibre of `X` over `p` is quasi-compact and quasi-separated. For a
line-bundle class on `X`, its pullbacks to `Y` and to the residue fibre `X ×_R κ(p)` have the same
degree. -/
theorem eulerDegree_pullback_eq_residueFiber {R K : Type u} [CommRing R] [Field K]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of K))]
    {g : Y ⟶ X} {x : Spec (.of K) ⟶ Spec (.of R)}
    [CompactSpace ((X ↘ Spec (.of R)).fiber (x (IsLocalRing.closedPoint K)))]
    [QuasiSeparatedSpace ((X ↘ Spec (.of R)).fiber (x (IsLocalRing.closedPoint K)))]
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) x) (a : LineBundleClass X) :
    let p : PrimeSpectrum R := x (IsLocalRing.closedPoint K)
    (a.pullback g).eulerDegree K = (a.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).eulerDegree
        p.asIdeal.ResidueField := by
  intro p
  have hp : PrimeSpectrum.comap (algebraMap R p.asIdeal.ResidueField)
      (IsLocalRing.closedPoint p.asIdeal.ResidueField) = p :=
    PrimeSpectrum.ext <| (congrArg (Ideal.comap _) IsLocalRing.maximalIdeal_eq_bot).trans
      p.asIdeal.ker_algebraMap_residueField
  exact (H.eulerDegree_pullback_eq_eulerDegree_pullback_fiberι rfl a).trans
    ((IsPullback.of_hasPullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
      ).eulerDegree_pullback_eq_eulerDegree_pullback_fiberι hp a).symm

end CategoryTheory.IsPullback
