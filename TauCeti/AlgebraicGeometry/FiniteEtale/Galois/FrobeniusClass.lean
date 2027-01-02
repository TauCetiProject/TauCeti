/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FiniteField
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Component
import TauCeti.CategoryTheory.Aut.Torsor

/-!
# Geometric Frobenius elements and Frobenius classes in étale fundamental groups

For a finite field `k` and a separably closed algebraic extension `Ω`, the étale fundamental group
of `Spec k` at `Spec Ω ⟶ Spec k` has a **geometric Frobenius**
`TauCeti.FiniteEtaleScheme.geometricFrobenius k Ω`, the inverse of the arithmetic Frobenius
`x ↦ x ^ #k`, which is fixed by every étale path.

Let now `X` be a scheme, `z` a point of `X` with finite residue field `κ(z)` and `x` a geometric
point of `X`. An element `g` of `π₁(X, x)` is a **geometric Frobenius at `z`**
(`TauCeti.FiniteEtaleScheme.IsGeometricFrobenius z g`) if it is the image of the geometric
Frobenius of `κ(z)` under the homomorphism induced by `Spec κ(z) ⟶ X`, transported to `x` along
some étale path. The separable closure of `κ(z)` used does not matter
(`TauCeti.FiniteEtaleScheme.isGeometricFrobenius_iff`), and changing the path conjugates, so the
geometric Frobenii at `z` form the **Frobenius class**
`TauCeti.FiniteEtaleScheme.frobeniusClass z x`, which is either empty or a single conjugacy class
of `π₁(X, x)`. It is nonempty when the image of `x` lies in the connected component of `z`, so in
particular when `X` is connected. For `X = Spec k` the Frobenius class is the single geometric
Frobenius (`TauCeti.FiniteEtaleScheme.frobeniusClass_spec`). A morphism `f : X ⟶ Y` maps geometric
Frobenii at `z` to `[κ(z) : κ(f z)]`-th powers of geometric Frobenii at `f z`
(`TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.exists_mapAutFiber_eq_pow`).

The definition uses the geometric Frobenius, the inverse of the arithmetic one, as does the stalk
Frobenius `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius` (Stacks, Definition 64.3.10).

## Main definitions

* `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius z g`: `g` is a geometric Frobenius at `z`.
* `TauCeti.FiniteEtaleScheme.frobeniusClass z x`: the set of geometric Frobenii at `z` in
  `π₁(X, x)`.

## Main results

* `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.isConj`,
  `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.frobeniusClass_eq`: the Frobenius class is the
  conjugacy class of any geometric Frobenius.
* `TauCeti.FiniteEtaleScheme.frobeniusClass_nonempty_of_mem_connectedComponent`,
  `TauCeti.FiniteEtaleScheme.frobeniusClass_nonempty`: the Frobenius class is nonempty when the
  geometric point lies in the connected component of `z`, for instance on a connected scheme.
* `TauCeti.FiniteEtaleScheme.exists_isGeometricFrobenius_pow_eq`: the geometric Frobenius of a
  finite field `k` mapped along a `k`-point `Spec k ⟶ X` over `z` is the `[k : κ(z)]`-th power of
  a geometric Frobenius at `z`.
* `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.mapAutFiber_eq_geometricFrobenius_pow`: for `X`
  over a finite field `k`, a geometric Frobenius at `z` maps to the `[κ(z) : k]`-th power of the
  geometric Frobenius of `k`.

## References

* The Stacks Project, Section 58.6 (tag 0BND) for fundamental groups, and Definitions 64.3.10
  (tag 03SW) for the geometric Frobenius acting on stalks.
* P. Deligne, *Cohomologie étale (SGA 4½)*, Rapport, §1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry PreGaloisCategory

universe u

namespace TauCeti.FiniteEtaleScheme

section Scheme

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- **Geometric Frobenius elements at a point.** For a point `z` of `X` with finite residue field
`κ(z)` and a geometric point `x` of `X`, an element `g` of `π₁(X, x)` is a geometric Frobenius at
`z` if, for some étale path `γ` from the geometric point `Spec κ(z)^sep ⟶ Spec κ(z) ⟶ X` to `x`,
it is the conjugate by `γ` of the image of the geometric Frobenius of `κ(z)` under the homomorphism
induced by `Spec κ(z) ⟶ X`. Any separably closed algebraic extension of `κ(z)` may replace
`κ(z)^sep` (`isGeometricFrobenius_iff`). -/
def IsGeometricFrobenius (z : X) [Finite (X.residueField z)] {x : Spec (.of Ω) ⟶ X}
    (g : EtaleFundamentalGroup x) : Prop :=
  ∃ γ : EtalePath (Spec.algebraMap (X.residueField z) (SeparableClosure (X.residueField z)) ≫
      X.fromSpecResidueField z) x,
    γ.conjAut (mapAutFiber (X.fromSpecResidueField z) rfl
      (geometricFrobenius (X.residueField z) (SeparableClosure (X.residueField z)))) = g

variable {z : X} [Finite (X.residueField z)] {x : Spec (.of Ω) ⟶ X}
  {g g' : EtaleFundamentalGroup x}

/-- Geometric Frobenii at `z` are carried to geometric Frobenii at `z` by étale paths. -/
theorem IsGeometricFrobenius.conjAut {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    {y : Spec (.of Ω') ⟶ X} (hg : IsGeometricFrobenius z g) (δ : EtalePath x y) :
    IsGeometricFrobenius z (δ.conjAut g) := by
  obtain ⟨γ, rfl⟩ := hg
  exact ⟨γ ≪≫ δ, Iso.trans_conjAut _ _ _⟩

/-- A conjugate of a geometric Frobenius at `z` is a geometric Frobenius at `z`. -/
theorem IsGeometricFrobenius.conj (hg : IsGeometricFrobenius z g) (σ : EtaleFundamentalGroup x) :
    IsGeometricFrobenius z (σ * g * σ⁻¹) := by
  obtain ⟨γ, rfl⟩ := hg
  exact ⟨σ • γ, Iso.conjAut_smul_iso _ _ _⟩

/-- Two geometric Frobenii at `z` are conjugate. -/
theorem IsGeometricFrobenius.isConj (hg : IsGeometricFrobenius z g)
    (hg' : IsGeometricFrobenius z g') : IsConj g g' := by
  obtain ⟨γ, rfl⟩ := hg
  obtain ⟨γ', rfl⟩ := hg'
  obtain ⟨σ, rfl, -⟩ := Iso.existsUnique_smul_eq γ γ'
  rw [Iso.conjAut_smul_iso]
  exact isConj_iff.2 ⟨σ, rfl⟩

/-- Geometric Frobenii at `z` may be computed with any separably closed algebraic extension `Ω₀`
of `κ(z)` in place of the separable closure. -/
theorem isGeometricFrobenius_iff (Ω₀ : Type u) [Field Ω₀] [Algebra (X.residueField z) Ω₀]
    [Algebra.IsAlgebraic (X.residueField z) Ω₀] [IsSepClosed Ω₀] :
    IsGeometricFrobenius z g ↔
      ∃ γ : EtalePath (Spec.algebraMap (X.residueField z) Ω₀ ≫ X.fromSpecResidueField z) x,
        γ.conjAut (mapAutFiber (X.fromSpecResidueField z) rfl
          (geometricFrobenius (X.residueField z) Ω₀)) = g := by
  let κ : Type u := X.residueField z
  obtain ⟨δ⟩ := nonempty_fiber_iso (Spec.algebraMap κ (SeparableClosure κ)) (Spec.algebraMap κ Ω₀)
  have h := mapAutFiber_conjAut (X.fromSpecResidueField z) rfl rfl δ (geometricFrobenius κ _)
  rw [conjAut_geometricFrobenius] at h
  let e := mapFiberIso (X.fromSpecResidueField z) rfl rfl δ
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨e.symm ≪≫ γ, ?_⟩
    rw [h, ← Iso.trans_conjAut, Iso.self_symm_id_assoc]
  · rintro ⟨γ, rfl⟩
    exact ⟨e ≪≫ γ, by rw [h, Iso.trans_conjAut]⟩

/-- **The geometric Frobenius of a finite-field point.** Let `a : Spec k ⟶ X` be a point with
values in a finite field `k`, factoring as `Spec k ⟶ Spec κ(z) ⟶ X`. The image of the geometric
Frobenius of `k` under the homomorphism induced by `a`, transported to `x` along any étale path, is
the `[k : κ(z)]`-th power of a geometric Frobenius at `z`. -/
theorem exists_isGeometricFrobenius_pow_eq (z : X)
    {k Ω₀ : Type u} [Field k] [Finite k] [Field Ω₀] [Algebra k Ω₀] [Algebra.IsAlgebraic k Ω₀]
    [IsSepClosed Ω₀] [Algebra (X.residueField z) k] {a : Spec (.of k) ⟶ X}
    (ha : Spec.algebraMap (X.residueField z) k ≫ X.fromSpecResidueField z = a)
    {x : Spec (.of Ω) ⟶ X} {x₀ : Spec (.of Ω₀) ⟶ X} (hx₀ : Spec.algebraMap k Ω₀ ≫ a = x₀)
    (γ : EtalePath x₀ x) :
    haveI : Finite (X.residueField z) :=
      .of_injective _ (algebraMap (X.residueField z) k).injective
    ∃ g : EtaleFundamentalGroup x, IsGeometricFrobenius z g ∧
      γ.conjAut (mapAutFiber a hx₀ (geometricFrobenius k Ω₀)) =
        g ^ Module.finrank (X.residueField z) k := by
  subst ha
  let κ : Type u := X.residueField z
  have : Finite κ := .of_injective _ (algebraMap κ k).injective
  let _ : Algebra κ Ω₀ := .compHom Ω₀ (algebraMap κ k)
  have : IsScalarTower κ k Ω₀ := .of_compHom κ k Ω₀
  have : Algebra.IsAlgebraic κ Ω₀ := .trans κ k Ω₀
  have h := Spec.algebraMap_comp_algebraMap κ k Ω₀
  have h₀ : Spec.algebraMap κ Ω₀ ≫ X.fromSpecResidueField z = x₀ := by
    rw [← hx₀, ← h, Category.assoc]
  subst h₀
  refine ⟨_, (isGeometricFrobenius_iff Ω₀).2 ⟨γ, rfl⟩, ?_⟩
  rw [← map_pow]
  refine congrArg γ.conjAut ?_
  calc mapAutFiber (Spec.algebraMap κ k ≫ X.fromSpecResidueField z) hx₀ (geometricFrobenius k Ω₀)
      = mapAutFiber (X.fromSpecResidueField z) rfl
          (mapAutFiber (Spec.algebraMap κ k) h (geometricFrobenius k Ω₀)) :=
        DFunLike.congr_fun (mapAutFiber_comp _ (X.fromSpecResidueField z) h rfl hx₀) _
    _ = mapAutFiber (X.fromSpecResidueField z) rfl
          (geometricFrobenius κ Ω₀ ^ Module.finrank κ k) := by
        rw [mapAutFiber_geometricFrobenius]
    _ = _ := map_pow _ _ _

/-- **Functoriality of geometric Frobenii.** A morphism `f : X ⟶ Y` sends a geometric Frobenius at
`z` to the `[κ(z) : κ(f z)]`-th power of a geometric Frobenius at `f z`. -/
theorem IsGeometricFrobenius.exists_mapAutFiber_eq_pow {Y : Scheme.{u}} (f : X ⟶ Y)
    {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y) (hg : IsGeometricFrobenius z g) :
    haveI : Finite (Y.residueField (f z)) := .of_injective _ (f.residueFieldMap z).hom.injective
    ∃ g' : EtaleFundamentalGroup y, IsGeometricFrobenius (f z) g' ∧
      mapAutFiber f h g = g' ^ f.residueDegree z := by
  obtain ⟨γ, rfl⟩ := hg
  let _ := (f.residueFieldMap z).hom.toAlgebra
  have ha : Spec.algebraMap (Y.residueField (f z)) (X.residueField z) ≫
      Y.fromSpecResidueField (f z) = X.fromSpecResidueField z ≫ f :=
    f.SpecMap_residueFieldMap_fromSpecResidueField z
  obtain ⟨g', hg', h'⟩ := exists_isGeometricFrobenius_pow_eq (f z) ha
    (Category.assoc _ _ _).symm (mapFiberIso f rfl h γ)
  refine ⟨g', hg', ?_⟩
  rw [mapAutFiber_conjAut f rfl h, Scheme.Hom.residueDegree, ← h',
    mapAutFiber_comp (X.fromSpecResidueField z) f rfl rfl, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

/-- On the spectrum of a finite field `k`, the geometric Frobenii at the point of `Spec k` are
exactly the geometric Frobenius of `k`. -/
@[simp]
theorem isGeometricFrobenius_spec_iff {k : Type u} [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (z : Spec (.of k))
    {g : EtaleFundamentalGroup (Spec.algebraMap k Ω)} :
    IsGeometricFrobenius z g ↔ g = geometricFrobenius k Ω := by
  -- The canonical morphism `Spec κ(z) ⟶ Spec k` is an isomorphism, so `κ(z) = k`.
  let s := inv ((Spec (.of k)).fromSpecResidueField z)
  let _ : Algebra ((Spec (.of k)).residueField z) k := (Spec.preimage s).hom.toAlgebra
  have hs' : Spec.algebraMap ((Spec (.of k)).residueField z) k = s := Spec.map_preimage s
  have hbij : Function.Bijective (Spec.preimage s).hom :=
    isIso_SpecMap_iff.1 (by rw [Spec.map_preimage]; infer_instance)
  have hrank : Module.finrank ((Spec (.of k)).residueField z) k = 1 :=
    Module.finrank_of_bijective_algebraMap hbij
  obtain ⟨g₀, hg₀, h⟩ := exists_isGeometricFrobenius_pow_eq z (Ω₀ := Ω) (hs' ▸ IsIso.inv_hom_id _)
    (Category.comp_id _) (Iso.refl (fiber (Spec.algebraMap k Ω)))
  have h₀ : geometricFrobenius k Ω = g₀ := by simpa [hrank] using h
  subst h₀
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ hg₀⟩
  obtain ⟨σ, rfl⟩ := isConj_iff.1 (hg₀.isConj hg)
  -- Conjugation by a loop of `Spec k` fixes the geometric Frobenius.
  conv_rhs => rw [← conjAut_geometricFrobenius σ.asIso]
  ext1
  simp [Iso.conjAut_apply, -conjAut_geometricFrobenius]

/-- **Degrees of geometric Frobenii over a finite field.** Let `f : X ⟶ Spec k` be a scheme over a
finite field `k`. The induced homomorphism of fundamental groups sends a geometric Frobenius at `z`
to the `[κ(z) : k]`-th power of the geometric Frobenius of `k`. -/
theorem IsGeometricFrobenius.mapAutFiber_eq_geometricFrobenius_pow {k : Type u} [Field k] [Finite k]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] (f : X ⟶ Spec (.of k)) (h : x ≫ f = Spec.algebraMap k Ω)
    (hg : IsGeometricFrobenius z g) :
    mapAutFiber f h g = geometricFrobenius k Ω ^ f.residueDegree z := by
  have : Finite ((Spec (.of k)).residueField (f z)) :=
    .of_injective _ (f.residueFieldMap z).hom.injective
  obtain ⟨g', hg', h'⟩ := hg.exists_mapAutFiber_eq_pow f h
  rw [h', (isGeometricFrobenius_spec_iff _).1 hg']

/-- **The Frobenius class at a point with finite residue field.** The set of geometric Frobenii at
`z` in `π₁(X, x)`. It is the conjugacy class of any of its elements
(`IsGeometricFrobenius.frobeniusClass_eq`), and it is nonempty when the image of `x` lies in the
connected component of `z` (`frobeniusClass_nonempty_of_mem_connectedComponent`). -/
def frobeniusClass (z : X) [Finite (X.residueField z)] (x : Spec (.of Ω) ⟶ X) :
    Set (EtaleFundamentalGroup x) :=
  {g | IsGeometricFrobenius z g}

/-- Membership in the Frobenius class. -/
@[simp]
theorem mem_frobeniusClass : g ∈ frobeniusClass z x ↔ IsGeometricFrobenius z g := Iff.rfl

/-- The Frobenius class is the conjugacy class of any geometric Frobenius. -/
theorem IsGeometricFrobenius.frobeniusClass_eq (hg : IsGeometricFrobenius z g) :
    frobeniusClass z x = conjugatesOf g := by
  ext g'
  rw [mem_frobeniusClass, conjugatesOf, Set.mem_ofPred_eq]
  refine ⟨hg.isConj, fun h ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := isConj_iff.1 h
  exact hg.conj σ

/-- On the spectrum of a finite field `k`, the Frobenius class is the geometric Frobenius of
`k`. -/
@[simp]
theorem frobeniusClass_spec {k : Type u} [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (z : Spec (.of k)) :
    frobeniusClass z (Spec.algebraMap k Ω) = {geometricFrobenius k Ω} := by
  ext g
  simp

/-- The Frobenius class at `z` in `π₁(X, x)` is nonempty if the image of the geometric point `x`
lies in the connected component of `z`. -/
theorem frobeniusClass_nonempty_of_mem_connectedComponent (z : X) [Finite (X.residueField z)]
    {x : Spec (.of Ω) ⟶ X} (hx : x default ∈ connectedComponent z) :
    (frobeniusClass z x).Nonempty :=
  have ⟨γ⟩ := nonempty_fiber_iso_of_mem_connectedComponent
    (x := Spec.algebraMap (X.residueField z) (SeparableClosure (X.residueField z)) ≫
      X.fromSpecResidueField z)
    (y := x) (by rwa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply])
  ⟨_, γ, rfl⟩

/-- On a connected scheme the Frobenius class at every point with finite residue field is
nonempty. -/
theorem frobeniusClass_nonempty [PreconnectedSpace X] (z : X) [Finite (X.residueField z)]
    (x : Spec (.of Ω) ⟶ X) : (frobeniusClass z x).Nonempty :=
  frobeniusClass_nonempty_of_mem_connectedComponent z
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])

end Scheme

end TauCeti.FiniteEtaleScheme
