/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Semisimple
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.CrossedCocycle
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.PointLimit
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.HilbertMumford
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.UnipotentLimit
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.GroupTheory.CrossedCocycle.Corepresentable
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation

/-!
# Semisimple crossed cocycles and closed gauge orbits

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`. Let a
group `Q` act on `G`, and let `Γ` be a group with a homomorphism to `Q`. The group `G` acts by gauge
transformations on the affine scheme of the crossed cocycles of `Γ` with values in `G`. The main
example is the scheme of `L`-parameters. There `G` is the dual group of a reductive group over a
local field, and `Γ` is a finitely generated group that replaces the Weil group.

Semisimplicity is defined for a finite group `Q`. This file proves that a crossed cocycle with a
closed orbit is then semisimple, for every `Γ`. The converse is proved if `Γ` is finitely generated
and a homomorphism `D(X) → G` from a diagonalizable group has a Cartan decomposition over valuation
rings (`BialgHom.HasCartanDecomposition`). An example is the diagonal torus of the general linear
group (`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`).

## Outline of the proof

The limit of a crossed cocycle `c` along a cocharacter `λ` is the limit of the gauge transforms
`λ(t) • c` as `t → 0`. The group acts on the scheme of crossed cocycles from the right, by the
inverse of the gauge action. So the limit of `c` along `λ` corresponds to the limit of the point of
`c` along the opposite cocharacter `λ⁻¹`
(`CategoryTheory.Functor.CorepresentableBy.isCocharacterLimit_oppositeCocharacter_iff`). By the
Hilbert–Mumford criterion, the orbit of `c` is closed if and only if each such limit is in the
orbit. By the criterion of semisimplicity by limits, each limit of a semisimple `c` is the gauge
transform of `c` by a point of the dynamic unipotent subgroup `U(λ)`.

Conversely, a closed orbit contains each limit `d` of `c` along `λ`, so `d = g • c` for some point
`g` of `G`. This point `g` does not need to be in `U(λ)`, but semisimplicity asks for a point of
`U(λ)`. By `BialgHom.IsCocharacterLimit.exists_mem_unipotent_pointAct_eq`, there is a point `u` of
`U(λ)` with `d = u • c`. This step does not use that the orbit is closed.

If `Γ` is not finitely generated, for example if it is the Weil group, then the theorem on
semisimple crossed cocycles applies to the restrictions of `c` to finitely generated groups. A
finite subset of `Γ` determines if `c` is semisimple
(`TauCeti.CrossedCocycle.exists_finset_forall_isSemisimple_comap_iff`), so the restriction to a
sufficiently large finitely generated subgroup is also semisimple. Hence each tuple in `Γ` is a part
of a tuple `δ` such that the tuple of the values of `c` at `δ` has a closed orbit.

## Main results

* `TauCeti.CrossedCocycle.IsCocharacterLimit.exists_mem_unipotent_smul_eq`: if a limit of `c` along
  `λ` is in the gauge orbit of `c`, then it is the gauge transform of `c` by a point of `U(λ)`.
* `TauCeti.CrossedCocycle.hasClosedGaugeOrbit_iff_forall_isCocharacterLimit`: a gauge orbit is
  closed if and only if it contains each limit along a cocharacter.
* `TauCeti.CrossedCocycle.isSemisimple_iff_exists_smul_eq_of_isAlgClosed`: a crossed cocycle is
  semisimple if and only if its gauge orbit contains each limit along a cocharacter.
* `TauCeti.CrossedCocycle.isSemisimple_of_hasClosedGaugeOrbit`: crossed cocycles with closed gauge
  orbits are semisimple, without a Cartan decomposition.
* `TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`: semisimple crossed cocycles have closed
  gauge orbits.
* `TauCeti.CrossedCocycle.isSemisimple_iff_hasClosedGaugeOrbit`: the semisimple crossed cocycles are
  those with closed gauge orbits.
* `TauCeti.CrossedCocycle.hasClosedGaugeOrbit_iff_isGCompletelyReducible_range`: for the trivial
  action, the orbit of a homomorphism is closed if and only if its image is completely reducible.
* `TauCeti.CrossedCocycle.IsSemisimple.exists_hasClosedGaugeOrbit_and_determinesStabilizer`: for a
  semisimple crossed cocycle of an arbitrary group, a tuple of its values has a closed orbit and
  determines its stabilizer.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.2.
* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), 177–218.
* M. Bate, B. Martin, G. Röhrle, R. Tange, *Closed orbits and uniform S-instability in geometric
  invariant theory*, Trans. Amer. Math. Soc. 365 (2013), 3643–3673, Theorem 3.3.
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

section Unipotent

variable {Γ : Type w} [Monoid Γ] {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q}
  {l : H →ₐc[k] LaurentPolynomial k} {c d : CrossedCocycle ((pointsAction ρ k).comp η)}

/-- The theorem on limits and unipotent elements, for a given affine scheme `Spec A` that represents
the crossed cocycles. -/
private theorem IsCocharacterLimit.exists_mem_unipotent_smul_eq_of_corepresentableBy
    (hd : IsCocharacterLimit l c d) (hcd : ∃ g : WithConv (H →ₐ[k] k), g • c = d)
    {A : CommAlgCat.{u} k} (e : (crossedCocycleFunctor 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp η)
      fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x).CorepresentableBy A) :
    ∃ u ∈ unipotent k l, u • c = d := by
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition. So the
  -- lemmas on `ν = 𝟙 _` are about the gauge transforms by the points themselves.
  obtain ⟨u, hu, hcu⟩ := (e.isCocharacterLimit_oppositeCocharacter_iff.mpr
    hd).exists_mem_unipotent_pointAct_eq
      ((e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k) (ν := 𝟙 _)).mpr hcd)
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hu
  exact ⟨u⁻¹, inv_mem hu,
    (e.pointAct_homEquiv_symm_eq_iff_inv_smul_eq (S := .of k k) (ν := 𝟙 _)).mp hcu⟩

/-- **Unipotent elements reach the limits in a gauge orbit.** Let `G = Spec H` be of finite type
over an algebraically closed field. If the limit `d` of a crossed cocycle `c` along a cocharacter
`λ` of `G` is a gauge transform of `c`, then it is the gauge transform of `c` by a point of the
dynamic unipotent subgroup `U(λ)`. The gauge orbit of `c` does not need to be closed. -/
theorem IsCocharacterLimit.exists_mem_unipotent_smul_eq (hd : IsCocharacterLimit l c d)
    (hcd : ∃ g : WithConv (H →ₐ[k] k), g • c = d) :
    ∃ u ∈ unipotent k l, u • c = d := by
  obtain ⟨g, hg⟩ := hcd
  -- The equation `u • c = d` at `γ` depends only on the values of `c`, `d` and the action at `γ`.
  -- So `Γ` can be replaced by a free monoid, which has the universe level of `H`.
  let v (γ : Γ) := (c γ, d γ, ρ (η γ))
  let f : FreeMonoid (Set.range v) →* Γ := FreeMonoid.lift fun x ↦ x.property.choose
  have hf (γ : Γ) : ∃ δ, c (f δ) = c γ ∧ d (f δ) = d γ ∧ ρ (η (f δ)) = ρ (η γ) := by
    refine ⟨.of ⟨v γ, γ, rfl⟩, ?_⟩
    simpa only [f, v, FreeMonoid.lift_eval_of, Prod.mk.injEq] using
      (Set.mem_range_self (f := v) γ).choose_spec
  have hdf : IsCocharacterLimit (η := η.comp f) l (c.comap f) (d.comap f) :=
    isCocharacterLimit_iff.mpr fun δ ↦ by
      simpa only [comap_apply, MonoidHom.comp_apply] using isCocharacterLimit_iff.mp hd (f δ)
  obtain ⟨u, hu, h⟩ := hdf.exists_mem_unipotent_smul_eq_of_corepresentableBy
    ⟨g, (c.comap_smul f g).symm.trans (congrArg (·.comap f) hg)⟩
    (corepresentableByCoequalizer 𝐏[k, H] (fun R ↦ (pointsAction ρ R).comp (η.comp f))
      (fun _ _ φ γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom φ) (η (f γ)) x)
      (HopfAlgebra.pointsCorepresentableBy H))
  refine ⟨u, hu, CrossedCocycle.ext fun γ ↦ ?_⟩
  obtain ⟨δ, hc, hd, hρ⟩ := hf γ
  simpa only [smul_apply, comap_apply, MonoidHom.comp_apply, pointsAction_apply, hc, hd, hρ] using
    DFunLike.congr_fun h δ

/-- **A closed gauge orbit contains its limits, by unipotent elements.** Let `G = Spec H` be of
finite type over an algebraically closed field. If a crossed cocycle `c` with values in `G` has a
closed gauge orbit, then each limit of `c` along a cocharacter `λ` of `G` is the gauge transform of
`c` by a point of the dynamic unipotent subgroup `U(λ)`. -/
theorem IsCocharacterLimit.exists_mem_unipotent_smul_eq_of_hasClosedGaugeOrbit
    (hd : IsCocharacterLimit l c d)
    (hc : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c) :
    ∃ u ∈ unipotent k l, u • c = d := by
  obtain ⟨A, e, x, hx, h⟩ := (hasClosedGaugeOrbit_def _ _ _ _).mp hc
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition.
  exact hd.exists_mem_unipotent_smul_eq <|
    (e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k) (ν := 𝟙 _)).mp <|
      (e.isCocharacterLimit_oppositeCocharacter_iff.mpr
        hd).exists_pointAct_eq_of_isClosed_orbit hx h

/-- A limit of a crossed cocycle is a gauge transform of it by a point of `U(λ)` exactly when it is
a gauge transform of it. -/
private theorem IsCocharacterLimit.exists_mem_unipotent_smul_eq_iff
    (hd : IsCocharacterLimit l c d) :
    (∃ u ∈ unipotent k l, u • c = d) ↔ ∃ g : WithConv (H →ₐ[k] k), g • c = d :=
  ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩, hd.exists_mem_unipotent_smul_eq⟩

end Unipotent

section Semisimple

variable {Γ : Type w} [Group Γ] {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : Γ →* Q}
  {c : CrossedCocycle ((pointsAction ρ k).comp η)}

/-- **Semisimplicity and limits in the gauge orbit.** Let `G = Spec H` be of finite type over an
algebraically closed field. A crossed cocycle `c` is semisimple if and only if each limit of `c`
along a cocharacter `λ` of `G` is the gauge transform of `c` by some point of `G`. In
`TauCeti.CrossedCocycle.isSemisimple_iff_exists_smul_eq`, which holds over every commutative ring,
the criterion asks for a point of `U(λ)`. Here such a point can then be chosen. -/
theorem isSemisimple_iff_exists_smul_eq_of_isAlgClosed :
    c.IsSemisimple ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k)
      (d : CrossedCocycle ((pointsAction ρ k).comp η)), IsCocharacterLimit l c d →
        ∃ g : WithConv (H →ₐ[k] k), g • c = d :=
  isSemisimple_iff_exists_smul_eq.trans <| forall₃_congr fun _ _ hd ↦
    hd.exists_mem_unipotent_smul_eq_iff

/-- **Crossed cocycles with closed gauge orbits are semisimple.** Here `G = Spec H` is any affine
group of finite type over an algebraically closed field, and the group `Γ` acts on `G` through a
finite group. -/
theorem isSemisimple_of_hasClosedGaugeOrbit
    (hc : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c) :
    c.IsSemisimple :=
  isSemisimple_iff_exists_smul_eq.mpr fun _ _ hd ↦
    hd.exists_mem_unipotent_smul_eq_of_hasClosedGaugeOrbit hc

end Semisimple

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
  refine ⟨fun h l d hd ↦ hd.exists_mem_unipotent_smul_eq_iff.mp <|
    hd.exists_mem_unipotent_smul_eq_of_hasClosedGaugeOrbit h, fun h ↦ ?_⟩
  obtain ⟨A, hA, ⟨e⟩⟩ := exists_finiteType_corepresentableBy (P := 𝐏[k, H])
    (fun R ↦ (pointsAction ρ R).comp η)
    (fun _ _ f γ x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) (η γ) x)
    (HopfAlgebra.pointsCorepresentableBy H)
  let := (gaugeAction 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) η e).toComoduleAlgebra
  -- The section formula uses `CommAlgCat.ofHom f.hom`, which is the classifying map `f` of `c` by
  -- definition (`CommAlgCat.ofHom_hom`).
  have hx := ((e.homEquiv (Y := .of k k)).symm c).hom.toUnit_comp_toSection
  refine (hasClosedGaugeOrbit_iff _ _ _ _ e hx).mpr
    ((ComoduleAlgebra.isClosed_orbit_iff_forall_isCocharacterLimit hπ hx).mpr fun l r hr ↦ ?_)
  obtain ⟨d, hd⟩ := (e.homEquiv (Y := .of k k)).symm.surjective (CommAlgCat.ofHom r)
  obtain rfl : r = ((e.homEquiv (Y := .of k k)).symm d).hom := congrArg CommAlgCat.Hom.hom hd.symm
  rw [← BialgHom.oppositeCocharacter_oppositeCocharacter l] at hr
  -- The component of the identity `𝟙 _` at `k` sends each point to itself, by definition.
  exact (e.exists_pointAct_homEquiv_symm_eq_iff (S := .of k k) (ν := 𝟙 _)).mpr <|
    h _ d (e.isCocharacterLimit_oppositeCocharacter_iff.mp hr)

/-- **Closed conjugacy orbits and complete reducibility.** Let `Γ` act trivially on `G`, so that a
crossed cocycle is a homomorphism `φ : Γ → G(k)` and its gauge orbit is the orbit of `φ` under
conjugation. The orbit is closed if and only if the image of `φ` is a completely reducible subgroup.
The assumptions on `G` and `Γ` are those of
`TauCeti.CrossedCocycle.hasClosedGaugeOrbit_iff_forall_isCocharacterLimit`. -/
theorem hasClosedGaugeOrbit_iff_isGCompletelyReducible_range (hπ : π.HasCartanDecomposition)
    {Q : Type v} [Monoid Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} (hρ : ρ.comp η = 1)
    {φ : Γ →* WithConv (H →ₐ[k] k)} (hφ : ∀ γ, c γ = φ γ) :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c ↔
      φ.range.IsGCompletelyReducible := by
  rw [hasClosedGaugeOrbit_iff_forall_isCocharacterLimit hπ,
    ← forall_exists_mem_unipotent_smul_eq_iff_isGCompletelyReducible_range hρ hφ]
  exact forall₃_congr fun _ _ hd ↦ hd.exists_mem_unipotent_smul_eq_iff.symm

section FiniteAction

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : Γ →* Q}
  {c : CrossedCocycle ((pointsAction ρ k).comp η)}

/-- **Semisimple crossed cocycles have closed gauge orbits.** Here `G = Spec H` is of finite type
over an algebraically closed field and `D(X) → G` has a Cartan decomposition, for example the
diagonal torus of `GLₙ`. The group `Γ` is finitely generated, and it acts on `G` through a finite
group. -/
theorem IsSemisimple.hasClosedGaugeOrbit (hπ : π.HasCartanDecomposition) (hc : c.IsSemisimple) :
    HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c :=
  (hasClosedGaugeOrbit_iff_forall_isCocharacterLimit hπ).mpr fun l d hd ↦
    hd.exists_mem_unipotent_smul_eq_iff.mp (isSemisimple_iff_exists_smul_eq.mp hc l d hd)

/-- **Semisimple crossed cocycles are those with closed gauge orbits**, under the assumptions of
`TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`. The Cartan decomposition is only needed
to show that the orbit of a semisimple crossed cocycle is closed: see
`TauCeti.CrossedCocycle.isSemisimple_of_hasClosedGaugeOrbit` for the converse. -/
theorem isSemisimple_iff_hasClosedGaugeOrbit (hπ : π.HasCartanDecomposition) :
    c.IsSemisimple ↔
      HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c :=
  ⟨fun hc ↦ hc.hasClosedGaugeOrbit hπ, isSemisimple_of_hasClosedGaugeOrbit⟩

end FiniteAction

/-- **The closed orbit of a tuple of values.** Let `c` be a semisimple crossed cocycle of an
arbitrary group `Γ` with values in `G = Spec H`, where `G` and `D(X) → G` are as in
`TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit`. Then there is a tuple `δ` in `Γ` that
determines the stabilizer of `c`, and such that the tuple of the values of `c` at `δ` has a closed
orbit. -/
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
