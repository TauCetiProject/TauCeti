/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.Degree.LocallyConstant
import TauCeti.AlgebraicGeometry.Pullback.FirstProjection

/-!
# Local constancy of the fibre degree over a locally Noetherian scheme

Let `f : X ⟶ S` be a proper flat morphism of relative dimension at most one, for instance a family
of curves, and `T` a scheme over `S`. A section `c` of the relative Picard presheaf
`T ↦ Pic(X_T) / Pic(T)` has a degree on the fibre over every field-valued point `ξ : Spec Ω ⟶ T`
(`TauCeti.AlgebraicGeometry.relativePicardFiberDegree`). It only depends on the image of `ξ`
(`TauCeti.AlgebraicGeometry.relativePicardFiberDegree_eq_fromSpecResidueField`), so it is a
function on the points of `T`. This file shows that this function is locally constant when `T` is
locally Noetherian (`TauCeti.AlgebraicGeometry.isLocallyConstant_relativePicardFiberDegree`).
Equivalently, there is a locally constant `d : T → ℤ` such that the degree of `c` at every
field-valued point is the value of `d` at its image
(`exists_locallyConstant_relativePicardFiberDegree_of_isLocallyNoetherian`).
The base `S` is arbitrary, the fibres may be singular and need not be connected, and no section of
`f` is assumed.
On a preconnected locally Noetherian test scheme, all field-valued fibre degrees agree
(`relativePicardFiberDegree_eq_of_preconnected`). A morphism of commutative-group-valued
presheaves from a preconnected locally Noetherian representing scheme therefore lands in
degree zero (`mem_relativePicardDegreeZeroSubfunctor_of_representableBy`); this is used to
construct the degree-zero Picard pullback.

Near a point of `T`, choose an affine open `Spec R` of `T`, with `R` Noetherian, on which `c` is
the class of a line bundle `L` on `X_R = Spec R ×_S X`. The fibre of `X_T` over a point `p` of
`Spec R` is the fibre `X_R ×_R κ(p)` of the family of curves `X_R ⟶ Spec R`, and the degree of `L`
on these fibres is locally constant in `p`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isLocallyConstant_eulerDegree_fiber`).

The degree is what separates the relative Picard functor of a family of curves into its pieces of
fixed degree, and local constancy makes these pieces open and closed in every locally Noetherian
test scheme.

## References

* S. Kleiman, *The Picard scheme*, arXiv:math/0504020, proof of Theorem 4.8.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

variable [IsProper f] [Flat f] [RelativeDimensionLE 1 f]

open scoped PullbackFirstProjection in
/-- Over the spectrum of a Noetherian ring, the fibre degree of the class of a line bundle is
locally constant. -/
private lemma isLocallyConstant_relativePicardFiberDegree_spec {R : Type u} [CommRing R]
    [IsNoetherianRing R] (g : Spec (.of R) ⟶ S) (a : LineBundleClass (pullback g f)) :
    IsLocallyConstant fun q : Spec (.of R) ↦ relativePicardFiberDegree f (T := op (Over.mk g))
      ((Spec (.of R)).fromSpecResidueField q) (QuotientGroup.mk a) := by
  have : IsProper (pullback g f ↘ Spec (.of R)) := inferInstanceAs (IsProper (pullback.fst g f))
  have : Flat (pullback g f ↘ Spec (.of R)) := inferInstanceAs (Flat (pullback.fst g f))
  have : RelativeDimensionLE 1 (pullback g f ↘ Spec (.of R)) :=
    inferInstanceAs (RelativeDimensionLE 1 (pullback.fst g f))
  -- The points of `Spec (.of R)` are by definition the primes of `R`, with the same topology, so
  -- the local constancy over `PrimeSpectrum R` is one for a function on `Spec (.of R)`.
  have h : IsLocallyConstant fun q : Spec (.of R) ↦ _ :=
    LineBundleClass.isLocallyConstant_eulerDegree_fiber (R := R) a
  convert h using 1
  funext q
  -- The residue field of `Spec R` at `q` is `κ(q)`.
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  simp only [PullbackFirstProjection.over_hom]
  let p : PrimeSpectrum R := q
  let ξ := Spec.algebraMap R p.asIdeal.ResidueField
  exact (relativePicardFiberDegree_comp_of_quasiCompact_of_quasiSeparated f (T := op (Over.mk g))
      (Ω := (Spec (.of R)).residueField q) _ ξ (QuotientGroup.mk a)).trans
    (relativePicardFiberDegree_mk_eq_eulerDegree_pullback f (T := Over.mk g) _ a)

/-- **The fibre degree is locally constant over a locally Noetherian scheme.** For a proper flat
morphism `f : X ⟶ S` of relative dimension at most one and a locally Noetherian scheme `T` over `S`,
the degree of a section of `T ↦ Pic(X_T) / Pic(T)` on the fibre over the residue field of a point
`t` of `T` is a locally constant function of `t`. -/
theorem isLocallyConstant_relativePicardFiberDegree (T : Over S) [IsLocallyNoetherian T.left]
    (c : (relativePicardPresheaf f).obj (op T)) :
    IsLocallyConstant fun t : T.left ↦
      relativePicardFiberDegree f (T := op T) (T.left.fromSpecResidueField t) c := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  -- Restrict `c` to an affine open neighbourhood `Spec Γ(T, U)` of `t`, where it is the class of
  -- a line bundle `a`.
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top t)
  have : IsNoetherianRing Γ(T.left, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let φ : Over.mk (hU.fromSpec ≫ T.hom) ⟶ T := Over.homMk hU.fromSpec
  obtain ⟨a, ha⟩ : ∃ a : LineBundleClass (pullback (hU.fromSpec ≫ T.hom) f),
      QuotientGroup.mk a = (relativePicardPresheaf f).map φ.op c :=
    QuotientGroup.mk_surjective _
  have hq (q : Spec Γ(T.left, U)) :
      relativePicardFiberDegree f (T := op T) (T.left.fromSpecResidueField (hU.fromSpec q)) c =
        relativePicardFiberDegree f (T := op (Over.mk (hU.fromSpec ≫ T.hom)))
          ((Spec Γ(T.left, U)).fromSpecResidueField q) (QuotientGroup.mk a) := by
    rw [ha]
    exact (relativePicardFiberDegree_fromSpecResidueField_map_of_quasiCompact_of_quasiSeparated
      f φ.op q c).symm
  -- The fibre degree of `a` is constant near the point `q₀` over `t`, and `Spec Γ(T, U)` is open
  -- in `T`.
  obtain ⟨q₀, rfl⟩ : t ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  obtain ⟨V, hV, hq₀V, hconst⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (isLocallyConstant_relativePicardFiberDegree_spec f (R := Γ(T.left, U)) _ a) q₀
  refine ⟨hU.fromSpec '' V, hU.fromSpec.isOpenEmbedding.isOpenMap V hV, ⟨q₀, hq₀V, rfl⟩, ?_⟩
  rintro _ ⟨q, hq', rfl⟩
  rw [hq, hq]
  exact hconst q hq'

/-- **The fibre degree is a locally constant function** on a locally Noetherian scheme `T` over
`S`, for a proper flat morphism `f : X ⟶ S` of relative dimension at most one: there is a locally
constant `d : T → ℤ` such that the degree of a section of `T ↦ Pic(X_T) / Pic(T)` on the fibre over
every field-valued point `ξ : Spec Ω ⟶ T` is the value of `d` at the image of `ξ`. -/
theorem exists_locallyConstant_relativePicardFiberDegree_of_isLocallyNoetherian (T : Over S)
    [IsLocallyNoetherian T.left] (c : (relativePicardPresheaf f).obj (op T)) :
    ∃ d : LocallyConstant T.left ℤ, ∀ (Ω : Type u) [Field Ω] (ξ : Spec (.of Ω) ⟶ T.left)
      (p : Spec (.of Ω)), relativePicardFiberDegree f (T := op T) ξ c = d (ξ p) :=
  ⟨⟨_, isLocallyConstant_relativePicardFiberDegree f T c⟩,
    fun _ _ ξ p ↦ relativePicardFiberDegree_eq_fromSpecResidueField f ξ p _ rfl c⟩

/-- On a preconnected locally Noetherian test scheme, the relative Picard degree at one
field-valued point determines the degree at every other field-valued point. -/
theorem relativePicardFiberDegree_eq_of_preconnected {T : Over S}
    [IsLocallyNoetherian T.left] [PreconnectedSpace T.left]
    (c : (relativePicardPresheaf f).obj (op T)) {K L : Type u} [Field K] [Field L]
    (x : Spec (.of K) ⟶ T.left) (y : Spec (.of L) ⟶ T.left) :
    relativePicardFiberDegree f x c = relativePicardFiberDegree f y c := by
  obtain ⟨d, hd⟩ := exists_locallyConstant_relativePicardFiberDegree_of_isLocallyNoetherian f T c
  rw [hd K x (IsLocalRing.closedPoint K), hd L y (IsLocalRing.closedPoint L)]
  exact d.apply_eq_of_preconnectedSpace _ _

/-- A commutative-group-valued presheaf represented by a preconnected locally Noetherian
test scheme maps into degree zero under any morphism to the relative Picard presheaf of a
proper flat family of relative dimension at most one. -/
theorem mem_relativePicardDegreeZeroSubfunctor_of_representableBy
    {F : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1}} {P : Over S}
    [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
    (hP : (F ⋙ forget CommGrpCat).RepresentableBy P)
    (α : F ⟶ relativePicardPresheaf f) (T : (Over S)ᵒᵖ) (a : F.obj T) :
    α.app T a ∈ (relativePicardDegreeZeroSubfunctor f).obj T := by
  let U : Over S := Over.mk (𝟙 S)
  let e : U ⟶ P := hP.homEquiv.symm (1 : F.obj (op U))
  let c : F.obj (op P) := hP.homEquiv (𝟙 P)
  have hmap (V : Over S) (g : V ⟶ P) :
      F.map g.op c = hP.homEquiv g :=
    (hP.homEquiv_eq g).symm
  have htrivial : (relativePicardPresheaf f).map e.op (α.app (op P) c) = 1 := by
    rw [← NatTrans.naturality_apply α e.op, hmap]
    exact (congrArg (α.app (op U)) (hP.homEquiv.apply_symm_apply _)).trans (map_one _)
  rw [mem_relativePicardDegreeZeroSubfunctor_obj_iff]
  intro L _ _ y
  let s : Spec (.of L) ⟶ U.left := y ≫ T.unop.hom
  have hzero : relativePicardFiberDegree f (s ≫ e.left) (α.app (op P) c) = 0 := by
    have h := relativePicardFiberDegree_map f (T := op P) (T' := op U)
      e.op s (α.app (op P) c)
    simpa only [Quiver.Hom.unop_op, htrivial, relativePicardFiberDegree_one] using h.symm
  let g : T.unop ⟶ P := hP.homEquiv.symm a
  have ha : F.map g.op c = a := (hmap T.unop g).trans (hP.homEquiv.apply_symm_apply a)
  rw [← ha, NatTrans.naturality_apply α g.op, relativePicardFiberDegree_map, Quiver.Hom.unop_op]
  exact (relativePicardFiberDegree_eq_of_preconnected f (α.app (op P) c)
    (y ≫ g.left) (s ≫ e.left)).trans hzero

end

end TauCeti.AlgebraicGeometry
