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
torus can be a diagonalizable group. The general linear group has this property
(`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`).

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

If `Γ` is not finitely generated, for example if it is the Weil group, then the theorem applies to
the restrictions of `c` to finitely generated groups. A finite subset of `Γ` determines if `c` is
semisimple (`TauCeti.CrossedCocycle.exists_finset_forall_isSemisimple_comap_iff`), so the
restriction to a sufficiently large finitely generated subgroup is also semisimple. Hence each tuple
in `Γ` is a part of a tuple `δ` such that the tuple of the values of `c` at `δ` has a closed orbit.

## Main results

* `TauCeti.CrossedCocycle.hasClosedGaugeOrbit_iff_forall_isCocharacterLimit`: a gauge orbit is
  closed if and only if it contains each limit along a cocharacter.
* `TauCeti.CrossedCocycle.IsCocharacterLimit.exists_smul_eq_of_hasClosedGaugeOrbit`: a closed gauge
  orbit contains its limits, without a Cartan decomposition.
* `TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`: semisimple crossed cocycles have closed
  gauge orbits.
* `TauCeti.CrossedCocycle.IsSemisimple.exists_hasClosedGaugeOrbit_and_determinesStabilizer`: for a
  semisimple crossed cocycle of an arbitrary group, a tuple of its values has a closed orbit and
  determines its stabilizer.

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
  have hl := e.isCocharacterLimit_oppositeCocharacter_iff.mpr hd
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition.
  obtain ⟨g, hg⟩ := (e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k)
    (φ := fun R ↦ pointsAction ρ R) (ν := 𝟙 _)).mp
      (hl.exists_pointAct_eq_of_isClosed_orbit hx h)
  exact ⟨g, hg⟩

variable {X : Type x} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {Γ : Type w} [Group Γ] [Group.FG Γ]

/-- **Closed gauge orbits and limits.** Let `G = Spec H` be of finite type over an algebraically
closed field, let `D(X) → G` have a Cartan decomposition, for example the diagonal torus of `GLₙ`,
and let `Γ` be a finitely generated group. The gauge orbit of a crossed cocycle of `Γ` with values
in `G` is closed if and only if it contains each limit of the crossed cocycle along a cocharacter of
`G`. -/
theorem hasClosedGaugeOrbit_iff_forall_isCocharacterLimit (hπ : π.HasCartanDecomposition)
    {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (d : CrossedCocycle ((pointsAction ρ k).comp η)),
        IsCocharacterLimit l c d → ∃ g : WithConv (H →ₐ[k] k), g • c = d := by
  refine ⟨fun h l d hd ↦ hd.exists_smul_eq_of_hasClosedGaugeOrbit h, fun h ↦ ?_⟩
  obtain ⟨Y, π, hY, -, hπ⟩ := hπ.exists_subgroup_fg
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
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition.
  refine (e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k) (φ := fun R ↦ pointsAction ρ R)
    (ν := 𝟙 _)).mpr ?_
  obtain ⟨g, hg⟩ := h _ d (e.isCocharacterLimit_oppositeCocharacter_iff.mp hr)
  exact ⟨g, hg⟩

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

/-- **The closed orbit of a tuple of values.** Let `c` be a semisimple crossed cocycle of an
arbitrary group `Γ` with values in `G = Spec H`, where `G` and `D(X) → G` are as in
`TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`. Then there is a tuple `δ` in `Γ` that
determines the stabilizer of `c`, and such that the tuple of the values of `c` at `δ` has a closed
orbit. The tuple contains a finite subset that determines the stabilizer and a finite subset that
determines the semisimplicity of `c`. -/
theorem IsSemisimple.exists_hasClosedGaugeOrbit_and_determinesStabilizer
    (hπ : π.HasCartanDecomposition) {Γ : Type w} [Group Γ] {Q : Type u} [Group Q] [Finite Q]
    {ρ : Q →* Aut H} {η : Γ →* Q} {c : CrossedCocycle ((pointsAction ρ k).comp η)}
    (hc : c.IsSemisimple) :
    ∃ (n : ℕ) (δ : Fin n → Γ),
      HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _)
        (θ := η.comp (FreeGroup.lift δ)) (c.comap (FreeGroup.lift δ)) ∧
      DeterminesStabilizer 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp η)
        (fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x) c
        (Set.range δ) := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨S, hS⟩ := c.exists_finset_forall_isSemisimple_comap_iff
  -- Each tuple `δ` becomes a tuple with a closed orbit when the elements of `S` are appended.
  refine crossedCocycleFunctor.exists_hasClosedGaugeOrbit_and_determinesStabilizer
    (φ := fun R ↦ pointsAction ρ R) (hφ := natural[ρ]) c fun n δ ↦
      ⟨n + S.card, Fin.append δ fun i ↦ S.equivFin.symm i, Fin.castAdd _,
        funext fun i ↦ Fin.append_left _ _ i, ?_⟩
  refine IsSemisimple.hasClosedGaugeOrbit hπ ((hS _ fun γ hγ ↦ ?_).mpr hc)
  exact ⟨.of (Fin.natAdd n (S.equivFin ⟨γ, hγ⟩)), by simp⟩

end TauCeti.CrossedCocycle
