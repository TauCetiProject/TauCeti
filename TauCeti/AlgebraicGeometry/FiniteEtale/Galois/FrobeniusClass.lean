/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FiniteField
import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
import TauCeti.CategoryTheory.Aut.Torsor

/-!
# Geometric Frobenius elements and Frobenius classes in étale fundamental groups

Let `k` be a finite field and `Ω` a separably closed algebraic extension of `k`. The étale
fundamental group of `Spec k` at `Spec Ω ⟶ Spec k` is `Gal(Ω/k)`
(`TauCeti.FiniteEtaleScheme.instIsFundamentalGroupFiber`), and its **geometric Frobenius**
`TauCeti.FiniteEtaleScheme.geometricFrobenius k Ω` is the inverse of the arithmetic Frobenius
`x ↦ x ^ #k`. It does not depend on `Ω` or on an étale path: the inverse of the geometric Frobenius
acts on every geometric fibre of a finite étale `k`-scheme `Y` through the `#k`-power Frobenius
endomorphism of `Y` over `k`, which is natural in `Y`, so conjugation by any étale path fixes it
(`TauCeti.FiniteEtaleScheme.conjAut_geometricFrobenius`). For a finite extension `k'/k`, the
geometric Frobenius of `k'` maps to the `[k' : k]`-th power of that of `k`
(`TauCeti.FiniteEtaleScheme.mapAutFiber_geometricFrobenius`).

Let now `X` be a scheme, `z` a point of `X` with finite residue field `κ(z)` and `x` a geometric
point of `X`. An element `g` of `π₁(X, x)` is a **geometric Frobenius at `z`**
(`TauCeti.FiniteEtaleScheme.IsGeometricFrobenius z g`) if it is the image of the geometric
Frobenius of `κ(z)` under the homomorphism induced by `Spec κ(z) ⟶ X`, transported to `x` along
some étale path. The separable closure of `κ(z)` used does not matter
(`TauCeti.FiniteEtaleScheme.isGeometricFrobenius_iff`), and changing the path conjugates, so the
geometric Frobenii at `z` form one conjugacy class of `π₁(X, x)`, the **Frobenius class**
`TauCeti.FiniteEtaleScheme.frobeniusClass z x`, which is nonempty when `X` is connected. For
`X = Spec k` the Frobenius class is the single geometric Frobenius
(`TauCeti.FiniteEtaleScheme.frobeniusClass_spec`). A morphism `f : X ⟶ Y` maps geometric Frobenii
at `z` to `[κ(z) : κ(f z)]`-th powers of geometric Frobenii at `f z`
(`TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.exists_mapAutFiber_eq_pow`).

The definition uses the geometric Frobenius, the inverse of the arithmetic one, as does the stalk
Frobenius `TauCeti.AlgebraicGeometry.Scheme.stalkFrobenius` (Stacks, Definition 64.3.10).

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricFrobenius k Ω`: the geometric Frobenius in `π₁(Spec k)`.
* `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius z g`: `g` is a geometric Frobenius at `z`.
* `TauCeti.FiniteEtaleScheme.frobeniusClass z x`: the set of geometric Frobenii at `z` in
  `π₁(X, x)`.

## Main results

* `TauCeti.FiniteEtaleScheme.conjAut_geometricFrobenius`: étale paths between geometric points of
  `Spec k` carry geometric Frobenius to geometric Frobenius.
* `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.isConj`,
  `TauCeti.FiniteEtaleScheme.IsGeometricFrobenius.frobeniusClass_eq`: the Frobenius class is the
  conjugacy class of any geometric Frobenius.
* `TauCeti.FiniteEtaleScheme.frobeniusClass_nonempty`: on a connected scheme the Frobenius class
  is nonempty.
* `TauCeti.FiniteEtaleScheme.exists_isGeometricFrobenius_pow_eq`: the geometric Frobenius of a
  finite field `k` mapped along a `k`-point `Spec k ⟶ X` over `z` is the `[k : κ(z)]`-th power of
  a geometric Frobenius at `z`.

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

section FiniteField

variable (k Ω : Type u) [Field k] [Finite k] [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsSepClosed Ω]

/-- **The geometric Frobenius of a finite field.** For a finite field `k` and a separably closed
algebraic extension `Ω`, the element of `π₁(Spec k, Spec Ω ⟶ Spec k)` given by the inverse of the
arithmetic Frobenius `x ↦ x ^ #k` of `Ω` over `k`, through
`CategoryTheory.PreGaloisCategory.toAut`. -/
def geometricFrobenius : EtaleFundamentalGroup (Spec.algebraMap k Ω) :=
  letI := Fintype.ofFinite k
  toAut _ Gal(Ω/k) (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹

/-- The geometric Frobenius is the image of the inverse of the arithmetic Frobenius, for any
`Fintype` structure on `k`. -/
theorem geometricFrobenius_eq_toAut [Fintype k] :
    geometricFrobenius k Ω =
      toAut _ Gal(Ω/k) (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹ := by
  rw [geometricFrobenius, Subsingleton.elim (Fintype.ofFinite k) ‹Fintype k›]

/-- The inverse of the geometric Frobenius, the arithmetic Frobenius, acts on the lifts of the
geometric point `Spec Ω ⟶ Spec k` to a finite étale `k`-scheme by precomposition with the spectrum
of the `#k`-power map of `Ω`. -/
theorem fiberCompInclIso_hom_app_geometricFrobenius_inv_left [Fintype k]
    (Y : FiniteEtaleScheme (Spec (.of k))) (y : (fiber (Spec.algebraMap k Ω)).obj Y) :
    ((fiberCompInclIso _).hom.app Y ((geometricFrobenius k Ω)⁻¹.asIso.hom.app Y y)).left =
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k Ω : Ω →+* Ω)) ≫
        ((fiberCompInclIso _).hom.app Y y).left := by
  rw [geometricFrobenius_eq_toAut, map_inv, inv_inv, toAut_hom_app_apply]
  exact fiberCompInclIso_hom_app_smul_left k Ω Y _ y

/-- On each finite étale `k`-scheme `Y`, the inverse of the geometric Frobenius acts on every
geometric fibre by one endomorphism of `Y`: the `#k`-power Frobenius of `Y` over `k`. -/
private theorem exists_fiber_map_eq_geometricFrobenius_inv
    (Y : FiniteEtaleScheme (Spec (.of k))) :
    ∃ F : Y ⟶ Y, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [IsSepClosed K],
      (geometricFrobenius k K)⁻¹.asIso.hom.app Y = (fiber (Spec.algebraMap k K)).map F := by
  let _ := Fintype.ofFinite k
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' k
  have := Fact.mk hp
  rw [← Nat.card_eq_fintype_card] at hcard
  refine ⟨⟨Scheme.qPowerFrobeniusOver k n hcard Y.obj⟩, fun K _ _ _ _ ↦ ?_⟩
  ext y
  refine (ConcreteCategory.bijective_of_isIso ((fiberCompInclIso _).hom.app Y)).1
    (Over.OverMorphism.ext ?_)
  rw [fiberCompInclIso_hom_app_geometricFrobenius_inv_left, fiberCompInclIso_hom_app_map]
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have key (t : Over.mk (Spec.algebraMap k K) ⟶ Y.obj) :
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k K : K →+* K)) ≫ t.left =
        t.left ≫ (Scheme.qPowerFrobeniusOver k n hcard Y.obj).left := by
    rw [← Over.comp_left, Scheme.comp_qPowerFrobeniusOver, Over.comp_left,
      Scheme.qPowerFrobeniusOver_left, Scheme.qPowerFrobenius_eq_iterated]
    refine congrArg (· ≫ _) (Eq.trans ?_ (Scheme.Spec_map_iterateFrobenius (p := p) K n))
    congr 2
    ext a
    simp [iterateFrobenius_def, ← hcard]
  exact key _

variable {k Ω} in
/-- **The geometric Frobenius does not depend on the geometric point.** Conjugation by any étale
path between two geometric points of `Spec k` given by separably closed algebraic extensions sends
the geometric Frobenius to the geometric Frobenius. -/
@[simp]
theorem conjAut_geometricFrobenius {Ω' : Type u} [Field Ω'] [Algebra k Ω']
    [Algebra.IsAlgebraic k Ω'] [IsSepClosed Ω']
    (γ : EtalePath (Spec.algebraMap k Ω) (Spec.algebraMap k Ω')) :
    γ.conjAut (geometricFrobenius k Ω) = geometricFrobenius k Ω' := by
  rw [← inv_inj, ← map_inv]
  ext1
  ext Y : 3
  obtain ⟨F, hF⟩ := exists_fiber_map_eq_geometricFrobenius_inv k Y
  have h := hF Ω
  have h' := hF Ω'
  simp only [Iso.conjAut_apply, Iso.trans_hom, NatTrans.comp_app] at h h' ⊢
  rw [h', h, Iso.symm_hom, γ.hom.naturality, Iso.inv_hom_id_app_assoc]

/-- **Restriction of the geometric Frobenius to a subfield.** For a finite extension `k'/k` of
finite fields inside `Ω`, the homomorphism `π₁(Spec k') → π₁(Spec k)` sends the geometric
Frobenius of `k'` to the `[k' : k]`-th power of the geometric Frobenius of `k`. -/
theorem mapAutFiber_geometricFrobenius (k' : Type u) [Field k'] [Finite k'] [Algebra k k']
    [Algebra k' Ω] [Algebra.IsAlgebraic k' Ω] [IsScalarTower k k' Ω]
    (h : Spec.algebraMap k' Ω ≫ Spec.algebraMap k k' = Spec.algebraMap k Ω) :
    mapAutFiber (Spec.algebraMap k k') h (geometricFrobenius k' Ω) =
      geometricFrobenius k Ω ^ Module.finrank k k' := by
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite k'
  rw [geometricFrobenius_eq_toAut, geometricFrobenius_eq_toAut, ← toAutContinuousMulEquiv_apply,
    ← toAutContinuousMulEquiv_apply]
  refine (mapAutFiber_toAutContinuousMulEquiv k Ω k' h _).trans ?_
  rw [← map_pow, inv_pow]
  refine congrArg _ (inv_injective ?_)
  rw [inv_inv]
  ext a
  -- Restriction of scalars does not change the underlying map `a ↦ a ^ #k'`.
  change a ^ Fintype.card k' = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Module.card_eq_pow_finrank (K := k)]

end FiniteField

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

/-- **The geometric Frobenius of a finite-field point.** Let `a : Spec k ⟶ X` be a point with
values in a finite field `k`, factoring as `Spec k ⟶ Spec κ(z) ⟶ X`. The image of the geometric
Frobenius of `k` under the homomorphism induced by `a`, transported to `x` along any étale path, is
the `[k : κ(z)]`-th power of a geometric Frobenius at `z`. -/
theorem exists_isGeometricFrobenius_pow_eq (z : X) [Finite (X.residueField z)]
    {k Ω₀ : Type u} [Field k] [Finite k] [Field Ω₀] [Algebra k Ω₀] [Algebra.IsAlgebraic k Ω₀]
    [IsSepClosed Ω₀] [Algebra (X.residueField z) k] {a : Spec (.of k) ⟶ X}
    (ha : Spec.algebraMap (X.residueField z) k ≫ X.fromSpecResidueField z = a)
    {x : Spec (.of Ω) ⟶ X} {x₀ : Spec (.of Ω₀) ⟶ X} (hx₀ : Spec.algebraMap k Ω₀ ≫ a = x₀)
    (γ : EtalePath x₀ x) :
    ∃ g : EtaleFundamentalGroup x, IsGeometricFrobenius z g ∧
      γ.conjAut (mapAutFiber a hx₀ (geometricFrobenius k Ω₀)) =
        g ^ Module.finrank (X.residueField z) k := by
  subst ha
  let κ : Type u := X.residueField z
  let _ : Algebra κ Ω₀ := ((algebraMap k Ω₀).comp (algebraMap κ k)).toAlgebra
  have : IsScalarTower κ k Ω₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic κ Ω₀ := .trans κ k Ω₀
  have h : Spec.algebraMap k Ω₀ ≫ Spec.algebraMap κ k = Spec.algebraMap κ Ω₀ := by
    rw [← Spec.map_comp]; rfl
  have h₀ : Spec.algebraMap κ Ω₀ ≫ X.fromSpecResidueField z = x₀ := by
    rw [← hx₀, ← h, Category.assoc]
  obtain ⟨δ⟩ := nonempty_fiber_iso (Spec.algebraMap κ (SeparableClosure κ)) (Spec.algebraMap κ Ω₀)
  refine ⟨_, ⟨mapFiberIso (X.fromSpecResidueField z) rfl h₀ δ ≪≫ γ, rfl⟩, ?_⟩
  rw [mapAutFiber_comp _ (X.fromSpecResidueField z) h h₀, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, mapAutFiber_geometricFrobenius, map_pow, map_pow, Iso.trans_conjAut,
    ← mapAutFiber_conjAut, conjAut_geometricFrobenius]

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

/-- **Functoriality of geometric Frobenii.** A morphism `f : X ⟶ Y` sends a geometric Frobenius at
`z` to the `[κ(z) : κ(f z)]`-th power of a geometric Frobenius at `f z`. -/
theorem IsGeometricFrobenius.exists_mapAutFiber_eq_pow {Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (Y.residueField (f z))] {y : Spec (.of Ω) ⟶ Y} (h : x ≫ f = y)
    (hg : IsGeometricFrobenius z g) :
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
    mapAutFiber_comp (X.fromSpecResidueField z) f rfl rfl]
  rfl

/-- On the spectrum of a finite field `k`, the geometric Frobenii at the point of `Spec k` are
exactly the geometric Frobenius of `k`. -/
theorem isGeometricFrobenius_spec_iff {k : Type u} [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (z : Spec (.of k)) [Finite ((Spec (.of k)).residueField z)]
    {g : EtaleFundamentalGroup (Spec.algebraMap k Ω)} :
    IsGeometricFrobenius z g ↔ g = geometricFrobenius k Ω := by
  -- The canonical morphism `Spec κ(z) ⟶ Spec k` is an isomorphism, so `κ(z) = k`.
  let s := inv ((Spec (.of k)).fromSpecResidueField z)
  let _ : Algebra ((Spec (.of k)).residueField z) k := (Spec.preimage s).hom.toAlgebra
  have hs' : Spec.algebraMap ((Spec (.of k)).residueField z) k = s := Spec.map_preimage s
  have hbij : Function.Bijective (Spec.preimage s).hom :=
    isIso_SpecMap_iff.1 (by rw [Spec.map_preimage]; infer_instance)
  have hrank : Module.finrank ((Spec (.of k)).residueField z) k = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId _ k) hbij).toLinearEquiv.finrank_eq.symm.trans
      (Module.finrank_self _)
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

/-- **The Frobenius class at a point with finite residue field.** The set of geometric Frobenii at
`z` in `π₁(X, x)`. It is the conjugacy class of any of its elements
(`IsGeometricFrobenius.frobeniusClass_eq`), and it is nonempty when `X` is connected
(`frobeniusClass_nonempty`). -/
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
theorem frobeniusClass_spec {k : Type u} [Field k] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] (z : Spec (.of k)) [Finite ((Spec (.of k)).residueField z)] :
    frobeniusClass z (Spec.algebraMap k Ω) = {geometricFrobenius k Ω} := by
  ext g
  rw [mem_frobeniusClass, isGeometricFrobenius_spec_iff, Set.mem_singleton_iff]

/-- On a connected scheme the Frobenius class at every point with finite residue field is
nonempty. -/
theorem frobeniusClass_nonempty [PreconnectedSpace X] (z : X) [Finite (X.residueField z)]
    (x : Spec (.of Ω) ⟶ X) : (frobeniusClass z x).Nonempty :=
  have ⟨γ⟩ := nonempty_fiber_iso _ x
  ⟨_, γ, rfl⟩

end Scheme

end TauCeti.FiniteEtaleScheme
