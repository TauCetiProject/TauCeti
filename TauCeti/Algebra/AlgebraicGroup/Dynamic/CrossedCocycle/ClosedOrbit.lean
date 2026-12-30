/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.PointLimit
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.HilbertMumford
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation

/-!
# Semisimple crossed cocycles have closed gauge orbits

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`. Let a
finite group `Q` act on `G`, and let `Γ` be a finitely generated group with a homomorphism to `Q`.
The group `G` acts by gauge transformations on the affine scheme of the crossed cocycles of `Γ` with
values in `G`. The main example is the scheme of `L`-parameters. There `G` is the dual group of a
reductive group over a local field, and `Γ` is a finitely generated group that replaces the Weil
group.

This file proves that a semisimple crossed cocycle has a closed orbit, if a torus of `G` has a
Cartan decomposition over valuation rings (`BialgHom.HasCartanDecomposition`). The general linear
group has this property (`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`).

## Outline of the proof

The limit of a crossed cocycle `c` along a cocharacter `λ` is the limit of the gauge transforms
`λ(t) • c` as `t → 0`. It is the same as the limit of the corresponding point of the scheme of
crossed cocycles. By the Hilbert–Mumford criterion, the orbit of `c` is closed if and only if each
such limit is in the orbit. By the criterion of semisimplicity by limits, each limit of a semisimple
`c` is the gauge transform of `c` by a point of the dynamic unipotent subgroup `U(λ)`.

The converse needs more than the existence of an element that moves `c` to its limit: this element
must be in `U(λ)`.

## Main results

* `TauCeti.CrossedCocycle.isCocharacterLimit_homEquiv_symm_iff`: limits of crossed cocycles are
  limits of points of the representing scheme.
* `TauCeti.CrossedCocycle.hasClosedGaugeOrbit_iff_forall_isCocharacterLimit`: a gauge orbit is
  closed if and only if it contains each limit along a cocharacter.
* `TauCeti.CrossedCocycle.IsCocharacterLimit.exists_smul_eq_of_hasClosedGaugeOrbit`: a closed gauge
  orbit contains its limits, without a Cartan decomposition.
* `TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`: semisimple crossed cocycles have closed
  gauge orbits.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.2.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), 177–218.
* G. R. Kempf, *Instability in invariant theory*, Annals of Mathematics 108 (1978), 299–316.
-/

public section

open CategoryTheory WithConv TauCeti.Cocharacter TauCeti.CommHopfAlgCat
open TauCeti.crossedCocycleFunctor

universe u v w x

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec K`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " K "]" => HopfAlgebra.pointsFunctor (R := k) (H := K)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type v} [Monoid Q]
  {ρ : Q →* Aut H} {Γ : Type w} [Monoid Γ] {η : Γ →* Q} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp η)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x).CorepresentableBy A)
  {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The point of `d` is the image of the point of `c` under a change of the algebra of values if and
only if the values of `d` are the images of the values of `c`. -/
private theorem comp_homEquiv_symm_hom_eq_iff (f : S →ₐ[k] T)
    {c : CrossedCocycle ((pointsAction ρ S).comp η)}
    {d : CrossedCocycle ((pointsAction ρ T).comp η)} :
    f.comp ((e.homEquiv (Y := .of k S)).symm c).hom = ((e.homEquiv (Y := .of k T)).symm d).hom ↔
      ∀ γ, AlgHom.mapValue f (c γ) = d γ :=
  CommAlgCat.hom_ext_iff.symm.trans <|
    (homEquiv_symm_comp_eq_iff _ _ _ e (CommAlgCat.ofHom f)).trans <| forall_congr' fun γ ↦
      Eq.congr_left (HopfAlgebra.pointsFunctor_map_eq_mapValue (CommAlgCat.ofHom f) (c γ))

/-- The group acts on the points of `Spec A` by the inverse of the gauge action. -/
private theorem pointAct_homEquiv_symm_hom (c : CrossedCocycle ((pointsAction ρ S).comp η))
    (g : WithConv (H →ₐ[k] S)) :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    ((e.homEquiv (Y := .of k S)).symm c).hom.pointAct g =
      ((e.homEquiv (Y := .of k S)).symm (g⁻¹ • c)).hom :=
  -- The component of the identity `𝟙 _` at `S` sends `g` to `g`, by definition.
  pointAct_homEquiv_symm (S := .of k S) 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e c g

/-- The point of `d` is a translate of the point of `c` if and only if `d` is a gauge transform of
`c`. -/
private theorem exists_pointAct_homEquiv_symm_hom_eq_iff
    {c d : CrossedCocycle ((pointsAction ρ S).comp η)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    (∃ g : WithConv (H →ₐ[k] S), ((e.homEquiv (Y := .of k S)).symm c).hom.pointAct g =
      ((e.homEquiv (Y := .of k S)).symm d).hom) ↔ ∃ g : WithConv (H →ₐ[k] S), g • c = d := by
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  refine (Equiv.inv _).exists_congr fun g ↦ ?_
  rw [pointAct_homEquiv_symm_hom, Equiv.inv_apply]
  exact CommAlgCat.hom_ext_iff.symm.trans (e.homEquiv (Y := .of k S)).symm.injective.eq_iff

/-- **Limits of crossed cocycles and limits of points.** Let `Spec A` represent the crossed cocycles
of `Γ` with values in `Spec H`. The crossed cocycle `d` is the limit of `c` along the cocharacter
`λ` if and only if the point of `d` in `Spec A` is the limit of the point of `c` along the opposite
cocharacter: the group acts on `Spec A` from the right, by the inverse of the gauge action. -/
theorem isCocharacterLimit_homEquiv_symm_iff {l : H →ₐc[k] LaurentPolynomial k}
    {c d : CrossedCocycle ((pointsAction ρ S).comp η)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    ComoduleAlgebra.IsCocharacterLimit l.oppositeCocharacter
        ((e.homEquiv (Y := .of k S)).symm c).hom ((e.homEquiv (Y := .of k S)).symm d).hom ↔
      IsCocharacterLimit l c d := by
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  let i : S →ₐ[k] LaurentPolynomial S := IsScalarTower.toAlgHom k S (LaurentPolynomial S)
  let ci : CrossedCocycle ((pointsAction ρ (LaurentPolynomial S)).comp η) :=
    c.map (AlgHom.mapValue i) fun γ x ↦ mapValue_pointsAction ρ i (η γ) x
  have hci : i.comp ((e.homEquiv (Y := .of k S)).symm c).hom =
      ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm ci).hom :=
    (comp_homEquiv_symm_hom_eq_iff e i).mpr fun γ ↦ (map_apply _ _ c γ).symm
  have hpoint : (i.comp ((e.homEquiv (Y := .of k S)).symm c).hom).pointAct
      (genericPoint S l.oppositeCocharacter) =
        ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm (genericPoint S l • ci)).hom := by
    rw [hci, genericPoint_oppositeCocharacter, pointAct_homEquiv_symm_hom, inv_inv]
  have hval (γ : Γ) : (genericPoint S l • ci) γ = genericPoint S l * constPoint S (c γ) *
      (pointsAction ρ (LaurentPolynomial S) (η γ) (genericPoint S l))⁻¹ := by
    rw [smul_apply, map_apply, MonoidHom.comp_apply, constPoint_apply, AlgHom.mapValue_apply]
  rw [ComoduleAlgebra.isCocharacterLimit_iff, isCocharacterLimit_iff_exists_crossedCocycle, hpoint]
  -- The families over the affine line are the points of `Spec A` with values in `S[X]`.
  have key (E : CrossedCocycle ((pointsAction ρ (Polynomial S)).comp η)) :
      ((Polynomial.toLaurentAlg.restrictScalars k).comp
          ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom =
            ((e.homEquiv (Y := .of k (LaurentPolynomial S))).symm (genericPoint S l • ci)).hom ∧
        ((Polynomial.aeval (0 : S)).restrictScalars k).comp
          ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom =
            ((e.homEquiv (Y := .of k S)).symm d).hom) ↔
      ∀ γ, ofPolyPoint S (E γ) = genericPoint S l * constPoint S (c γ) *
          (pointsAction ρ (LaurentPolynomial S) (η γ) (genericPoint S l))⁻¹ ∧
        evalZeroPoint S (E γ) = d γ := by
    refine (and_congr (comp_homEquiv_symm_hom_eq_iff e _)
      (comp_homEquiv_symm_hom_eq_iff e _)).trans ?_
    simp only [← forall_and, hval, ofPolyPoint_def, evalZeroPoint_def]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun ⟨E, hE⟩ ↦ ⟨_, (key E).mpr hE⟩⟩
  obtain ⟨E, hE⟩ := (e.homEquiv (Y := .of k (Polynomial S))).symm.surjective (CommAlgCat.ofHom F)
  obtain rfl : F = ((e.homEquiv (Y := .of k (Polynomial S))).symm E).hom :=
    congrArg CommAlgCat.Hom.hom hE.symm
  exact ⟨E, (key E).mp hF⟩

end CommRing

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H]

/-- **A closed gauge orbit contains its limits.** Let `G = Spec H` be of finite type over an
algebraically closed field. If a crossed cocycle with values in `G` has a closed gauge orbit, then
each limit of it along a cocharacter of `G` is a gauge transform of it. -/
theorem IsCocharacterLimit.exists_smul_eq_of_hasClosedGaugeOrbit {Γ : Type w} [Monoid Γ]
    {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q} {l : H →ₐc[k] LaurentPolynomial k}
    {c d : CrossedCocycle ((pointsAction ρ k).comp η)} (hd : IsCocharacterLimit l c d)
    (hc : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c) :
    ∃ g : WithConv (H →ₐ[k] k), g • c = d := by
  obtain ⟨A, e, x, hx, h⟩ := (hasClosedGaugeOrbit_def _ _ _ _).mp hc
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  exact (exists_pointAct_homEquiv_symm_hom_eq_iff e).mp
    (((isCocharacterLimit_homEquiv_symm_iff e).mpr hd).exists_pointAct_eq_of_isClosed_orbit hx h)

variable {X : Type x} [CommGroup X] [Group.FG X]
  {π : H →ₐc[k] MonoidAlgebra k X} {Γ : Type w} [Group Γ] [Group.FG Γ]

/-- **Closed gauge orbits and limits.** Let `G = Spec H` be of finite type over an algebraically
closed field, let `D(X) → G` have a Cartan decomposition, for example the diagonal torus of
`GLₙ`, and let `Γ` be a finitely generated group. The gauge orbit of a crossed cocycle of `Γ` with
values in `G` is closed if and only if it contains each limit of the crossed cocycle along a
cocharacter of `G`. -/
theorem hasClosedGaugeOrbit_iff_forall_isCocharacterLimit (hπ : π.HasCartanDecomposition)
    {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (d : CrossedCocycle ((pointsAction ρ k).comp η)),
        IsCocharacterLimit l c d → ∃ g : WithConv (H →ₐ[k] k), g • c = d := by
  refine ⟨fun h l d hd ↦ hd.exists_smul_eq_of_hasClosedGaugeOrbit h, fun h ↦ ?_⟩
  obtain ⟨A, hA, ⟨e⟩⟩ := exists_finiteType_corepresentableBy (P := 𝐏[k, H])
    (fun R ↦ (pointsAction ρ R).comp η)
    (fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x)
    (HopfAlgebra.pointsCorepresentableBy H)
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  obtain ⟨x, hx, -⟩ :=
    existsUnique_toUnit_comp_eq_algSpec_map k ((e.homEquiv (Y := .of k k)).symm c)
  refine (hasClosedGaugeOrbit_iff _ _ _ _ e hx).mpr
    ((ComoduleAlgebra.isClosed_orbit_iff_forall_isCocharacterLimit hπ hx).mpr fun l r hr ↦ ?_)
  obtain ⟨d, hd⟩ := (e.homEquiv (Y := .of k k)).symm.surjective (CommAlgCat.ofHom r)
  obtain rfl : r = ((e.homEquiv (Y := .of k k)).symm d).hom := congrArg CommAlgCat.Hom.hom hd.symm
  rw [← BialgHom.oppositeCocharacter_oppositeCocharacter l] at hr
  exact (exists_pointAct_homEquiv_symm_hom_eq_iff e).mpr
    (h _ d ((isCocharacterLimit_homEquiv_symm_iff e).mp hr))

/-- **Semisimple crossed cocycles have closed gauge orbits.** Here `G = Spec H` is of finite type
over an algebraically closed field and `D(X) → G` has a Cartan decomposition, for example the
diagonal torus of `GLₙ`. The group `Γ` is finitely generated, and it acts on `G` through a finite
group. -/
theorem IsSemisimple.hasClosedGaugeOrbit (hπ : π.HasCartanDecomposition)
    {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} (hc : c.IsSemisimple) :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c :=
  (hasClosedGaugeOrbit_iff_forall_isCocharacterLimit hπ).mpr fun l d hd ↦
    let ⟨u, _, hu⟩ := isSemisimple_iff_exists_smul_eq.mp hc l d hd
    ⟨u, hu⟩

end Field

end TauCeti.CrossedCocycle
