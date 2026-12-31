/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Semisimple
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.PointLimit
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
Cartan decomposition over valuation rings (`BialgHom.HasCartanDecomposition`). More generally, the
torus can be a diagonalizable group with a finitely generated character group. The general linear
group has this property (`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`).

## Outline of the proof

The limit of a crossed cocycle `c` along a cocharacter `λ` is the limit of the gauge transforms
`λ(t) • c` as `t → 0`. The group acts on the scheme of crossed cocycles from the right, by the
inverse of the gauge action. So the limit of `c` along `λ` corresponds to the limit of the point of
`c` along the opposite cocharacter `λ⁻¹`
(`CategoryTheory.Functor.CorepresentableBy.isCocharacterLimit_oppositeCocharacter_iff`). By the
Hilbert–Mumford criterion, the orbit of `c` is closed if and only if each such limit is in the
orbit. By the criterion of semisimplicity by limits, each limit of a semisimple `c` is the gauge
transform of `c` by a point of the dynamic unipotent subgroup `U(λ)`.

The converse needs more than the existence of an element that moves `c` to its limit: this element
must be in `U(λ)`.

## Main results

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

/-- A rational point of the scheme of crossed cocycles is a translate of the point of `c` if and
only if its crossed cocycle is a gauge transform of `c`. -/
private theorem exists_pointAct_homEquiv_symm_eq_iff {k : Type u} [CommRing k]
    {H : _root_.CommHopfAlgCat.{u} k} {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {Γ : Type w}
    [Monoid Γ] {η : Γ →* Q} {A : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp η)
      fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x).CorepresentableBy A)
    {c d : CrossedCocycle ((pointsAction ρ k).comp η)} :
    letI := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
    (∃ g : WithConv (H →ₐ[k] k), ((e.homEquiv (Y := .of k k)).symm c).hom.pointAct g =
      ((e.homEquiv (Y := .of k k)).symm d).hom) ↔ ∃ g : WithConv (H →ₐ[k] k), g • c = d :=
  -- The component of the identity `𝟙 _` at `k` sends `g` to `g`, by definition.
  e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k) (φ := fun R ↦ pointsAction ρ R) (ν := 𝟙 _)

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
  exact (exists_pointAct_homEquiv_symm_eq_iff e).mp <|
    (e.isCocharacterLimit_oppositeCocharacter_iff.mpr hd).exists_pointAct_eq_of_isClosed_orbit hx h

variable {X : Type x} [CommGroup X] [Group.FG X]
  {π : H →ₐc[k] MonoidAlgebra k X} {Γ : Type w} [Group Γ] [Group.FG Γ]

/-- **Closed gauge orbits and limits.** Let `G = Spec H` be of finite type over an algebraically
closed field, let `D(X) → G` have a Cartan decomposition, where the character group `X` is finitely
generated, for example the diagonal torus of `GLₙ`, and let `Γ` be a finitely generated group. The
gauge orbit of a crossed cocycle of `Γ` with values in `G` is closed if and only if it contains each
limit of the crossed cocycle along a cocharacter of `G`. -/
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
  exact (exists_pointAct_homEquiv_symm_eq_iff e).mpr
    (h _ d (e.isCocharacterLimit_oppositeCocharacter_iff.mp hr))

/-- **Semisimple crossed cocycles have closed gauge orbits.** Here `G = Spec H` is of finite type
over an algebraically closed field and `D(X) → G` has a Cartan decomposition, where the character
group `X` is finitely generated, for example the diagonal torus of `GLₙ`. The group `Γ` is finitely
generated, and it acts on `G` through a finite group. -/
theorem IsSemisimple.hasClosedGaugeOrbit (hπ : π.HasCartanDecomposition)
    {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} (hc : c.IsSemisimple) :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c :=
  (hasClosedGaugeOrbit_iff_forall_isCocharacterLimit hπ).mpr fun l d hd ↦
    let ⟨u, _, hu⟩ := isSemisimple_iff_exists_smul_eq.mp hc l d hd
    ⟨u, hu⟩

end TauCeti.CrossedCocycle
