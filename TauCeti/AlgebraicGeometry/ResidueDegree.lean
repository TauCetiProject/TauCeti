/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic

/-!
# Residue degrees of scheme morphisms

This file develops the elementary functorial API for Mathlib's
`AlgebraicGeometry.Scheme.Hom.residueDegree`. For a scheme morphism `f : X ⟶ Y` and a point
`x : X`, this is the degree `[κ(x) : κ(f(x))]`, with value zero when the field extension is
infinite.

The main result is the tower law `residueDegree_comp`, built on the scalar tower
`isScalarTower_residueField` of residue fields along a composite. It identifies the residue degree
of a composite with the product of the two successive residue degrees. We also characterize when a
residue degree is positive and when it is one, and show that a morphism surjective on stalks, such
as a closed immersion, has residue degree one everywhere, so that the two other sides of a
commutative square of such maps have equal residue degrees (`residueDegree_eq_of_comp_eq`), and
that a morphism has residue degree one over any open of its target over which it is an
isomorphism. The residue degree of the morphism `Spec L ⟶ Spec K` of a field extension is
`[L : K]` (`residueDegree_SpecMap_algebraMap`). The comparison
`finrank_residueField_stalk` computes this degree from the residue field of the local ring with
any compatible base-field algebra structure, and `residueDegree_eq_finrank_residueField` computes
it through any local ring isomorphic to the source stalk compatibly with the stalk map. For affine
opens `U` of the target and `V ≤ g⁻¹ U` of the source, `residueDegree_eq_finrank_of_isLocalization`
computes it in any localization of the coordinate ring of `V` at the prime of the point. These facts
supply the residue-field weights used in degree and pushforward constructions. The comparison
`toNat_length_residueField_eq_residueDegree` expresses the same degree as the natural-number
truncation of the length of `κ(x)` over the local ring of its image; it also applies to a point
over a specified equal image `y`, using `stalkAlgebraOfApplyEq` from
`TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic`, whose algebra map is local by
`isLocalHom_algebraMap_stalkAlgebraOfApplyEq`.

The construction follows the residue-degree convention for pushforward of cycles in the
[Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4). The proofs reuse
Mathlib's residue-field maps and the field-extension tower law `Module.finrank_mul_finrank`.
The length comparison is adapted from the
[lookahead formalization](https://github.com/roed-math/TauCeti-w2-fresh/tree/678c1bad7a8c53d6cffb49946b9fefc73d4c0435).
-/

public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- The residue-field maps of a composite form a scalar tower `κ(g(f(x))) → κ(f(x)) → κ(x)`, for
the algebra structures given by the residue-field maps of `g`, `f` and `f ≫ g`. -/
theorem isScalarTower_residueField (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    letI := (g.residueFieldMap (f x)).hom.toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
      ((f ≫ g).residueFieldMap x).hom.toAlgebra
    IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x)) (X.residueField x) := by
  let : Algebra (Z.residueField (g (f x))) (Y.residueField (f x)) :=
    (g.residueFieldMap (f x)).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  exact .of_algebraMap_eq' <|
    (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)).trans
      (CommRingCat.hom_comp _ _)

/-- The residue degree of a composite is the product of the successive residue degrees:
`[κ(x) : κ(g(f(x)))] = [κ(f(x)) : κ(g(f(x)))] [κ(x) : κ(f(x))]`. -/
@[simp]
theorem residueDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  let : Algebra (Z.residueField (g (f x))) (Y.residueField (f x)) :=
    (g.residueFieldMap (f x)).hom.toAlgebra
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have := isScalarTower_residueField f g x
  rw [residueDegree]
  exact (Module.finrank_mul_finrank (Z.residueField (g (f x)))
    (Y.residueField (f x)) (X.residueField x)).symm

/-- A residue degree is positive exactly when the associated residue-field extension is finite. -/
theorem residueDegree_pos_iff (f : X ⟶ Y) (x : X) :
    0 < f.residueDegree x ↔ (f.residueFieldMap x).hom.Finite := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  rw [residueDegree, RingHom.Finite]
  exact ⟨fun h ↦ Module.finite_of_finrank_pos h, fun _ ↦ Module.finrank_pos⟩

/-- A residue degree is nonzero exactly when the associated residue-field extension is finite. -/
theorem residueDegree_ne_zero_iff (f : X ⟶ Y) (x : X) :
    f.residueDegree x ≠ 0 ↔ (f.residueFieldMap x).hom.Finite := by
  rw [← residueDegree_pos_iff, Nat.pos_iff_ne_zero]

/-- A residue-field map is bijective exactly when its residue degree is one. -/
theorem residueDegree_eq_one_iff (f : X ⟶ Y) (x : X) :
    f.residueDegree x = 1 ↔ Function.Bijective (f.residueFieldMap x) := by
  let : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  rw [residueDegree, Algebra.finrank_eq_one_iff_bijective_algebraMap,
    RingHom.algebraMap_toAlgebra]

/-- A reduced one-point scheme is the spectrum of its residue field. -/
theorem _root_.AlgebraicGeometry.Scheme.isIso_fromSpecResidueField_of_subsingleton
    (X : Scheme.{u}) [Subsingleton X] [IsReduced X] (x : X) :
    IsIso (X.fromSpecResidueField x) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The spectrum of a field `k` is identified with the spectrum of its residue field at its unique
point: `Spec κ(s) ⟶ Spec k` is an isomorphism, as `κ(s) = k`. -/
instance _root_.AlgebraicGeometry.Spec.isIso_fromSpecResidueField {k : Type u} [Field k]
    (s : Spec (.of k)) :
    IsIso ((Spec (.of k)).fromSpecResidueField s) := by
  exact Scheme.isIso_fromSpecResidueField_of_subsingleton _ s

/-- For a morphism `f : X ⟶ Spec K` to the spectrum of a field, the composite
`Spec κ(x) ⟶ X ⟶ Spec K` is an isomorphism if and only if `f` has residue degree one at `x`. -/
theorem isIso_fromSpecResidueField_comp_iff_residueDegree_eq_one {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (x : X) :
    IsIso (X.fromSpecResidueField x ≫ f) ↔ f.residueDegree x = 1 := by
  have heq : X.fromSpecResidueField x ≫ f =
      Spec.map (f.residueFieldMap x) ≫ (Spec (.of K)).fromSpecResidueField (f x) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x).symm
  rw [heq, isIso_comp_right_iff, isIso_SpecMap_iff, f.residueDegree_eq_one_iff x]

/-- A morphism which is surjective on stalks, for instance a closed immersion, an open immersion
or an isomorphism, has residue degree one at every point: its residue-field maps are surjective
field homomorphisms. -/
@[simp]
theorem residueDegree_eq_one_of_surjectiveOnStalks (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) :
    f.residueDegree x = 1 := by
  refine (residueDegree_eq_one_iff f x).mpr ⟨(f.residueFieldMap x).hom.injective, fun z ↦ ?_⟩
  obtain ⟨s, rfl⟩ := X.residue_surjective x z
  obtain ⟨t, rfl⟩ := f.stalkMap_surjective x s
  refine ⟨Y.residue (f x) t, ?_⟩
  rw [← CategoryTheory.comp_apply, Scheme.residue_residueFieldMap, CategoryTheory.comp_apply]

/-- In a commutative square `g ≫ j = i ≫ f` whose maps `i` and `j` are surjective on stalks, for
instance closed immersions, `g` and `f` have the same residue degrees:
`[κ(x) : κ(g x)] = [κ(i x) : κ(f (i x))]`. -/
theorem residueDegree_eq_of_comp_eq {X' Y' : Scheme.{u}} {g : X' ⟶ Y'} {j : Y' ⟶ Y} {i : X' ⟶ X}
    {f : X ⟶ Y} [SurjectiveOnStalks i] [SurjectiveOnStalks j] (h : g ≫ j = i ≫ f) (x : X') :
    g.residueDegree x = f.residueDegree (i x) := by
  simpa using congrArg (fun φ ↦ φ.residueDegree x) h

/-- The residue degree of `f` at `x` is computed by any local ring `T` over `𝒪_{Y, f x}` isomorphic
to `𝒪_{X,x}` compatibly with the stalk map: it is the degree of the residue field of `T` over that
of `𝒪_{Y, f x}`. -/
theorem residueDegree_eq_finrank_residueField (f : X ⟶ Y) (x : X) {T : Type*} [CommRing T]
    [IsLocalRing T] [Algebra (Y.presheaf.stalk (f x)) T]
    [IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) T)] (e : T ≃+* X.presheaf.stalk x)
    (he : ∀ a, e (algebraMap _ T a) = f.stalkMap x a) :
    f.residueDegree x = Module.finrank (IsLocalRing.ResidueField (Y.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField T) := by
  dsimp only [residueDegree]
  let := (f.residueFieldMap x).hom.toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _)
    (IsLocalRing.ResidueField.mapEquiv e).symm (RingHom.ext fun a ↦ ?_)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
  -- Unfold the composed ring homs and `RingEquiv.refl`, the residue-field algebra maps
  -- (the target's is induced by `algebraMap _ T`, the source's by `f.residueFieldMap x`),
  -- `Scheme.Hom.residueFieldMap`, and the inverse of `ResidueField.mapEquiv e`.
  -- This exposes both maps as `ResidueField.map`; `map_residue` cannot rewrite through
  -- the algebra-map and equivalence wrappers until these definitions are exposed.
  change IsLocalRing.residue _ (algebraMap _ _ a) = IsLocalRing.ResidueField.map
    (e.symm : _ →+* T) (IsLocalRing.ResidueField.map (f.stalkMap x).hom (IsLocalRing.residue _ a))
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue, ← he]
  simp

/-- Let `U` be an affine open of `Y`, `V ≤ g⁻¹ U` an affine open of `X` containing `y`, and `T` a
localization of `Γ(X, V)` at the prime of `y`. Let `T` also be an algebra over `𝒪_{Y, g y}` such
that the two structures agree on sections of `U`: the germ at `g y` of a section `r` and the
restriction to `V` of its pullback `g^* r` have the same image in `T`. Then `T` is a local ring,
`𝒪_{Y, g y} → T` is a local homomorphism, and the residue degree of `g` at `y` is the
`Module.finrank` of the extension of residue fields it induces; both are `0` when that extension is
infinite. -/
theorem residueDegree_eq_finrank_of_isLocalization (g : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (y : X)
    (hy : y ∈ V) {T : Type*} [CommRing T] [Algebra (Y.presheaf.stalk (g y)) T] [Algebra Γ(X, V) T]
    [IsLocalization.AtPrime T (hV.primeIdealOf ⟨y, hy⟩).asIdeal]
    (hT : ∀ r, algebraMap (Y.presheaf.stalk (g y)) T (Y.presheaf.germ U (g y) (hVU hy) r) =
      algebraMap Γ(X, V) T (g.appLE U V hVU r)) :
    ∃ (_ : IsLocalRing T) (_ : IsLocalHom (algebraMap (Y.presheaf.stalk (g y)) T)),
      g.residueDegree y = Module.finrank (IsLocalRing.ResidueField (Y.presheaf.stalk (g y)))
        (IsLocalRing.ResidueField T) := by
  have hlocal : IsLocalRing T :=
    IsLocalization.AtPrime.isLocalRing T (hV.primeIdealOf ⟨y, hy⟩).asIdeal
  let := Y.presheaf.algebra_section_stalk ⟨g y, hVU hy⟩
  have := hU.isLocalization_stalk ⟨g y, hVU hy⟩
  let := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hV.isLocalization_stalk ⟨y, hy⟩
  let e := IsLocalization.algEquiv (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl T
    (X.presheaf.stalk y)
  have hcomp : (e : T →+* X.presheaf.stalk y).comp (algebraMap (Y.presheaf.stalk (g y)) T) =
      (g.stalkMap y).hom := by
    refine IsLocalization.ringHom_ext (hU.primeIdealOf ⟨g y, hVU hy⟩).asIdeal.primeCompl
      (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [Y.presheaf.stalk_open_algebraMap ⟨g y, hVU hy⟩, hT, AlgEquiv.commutes,
      X.presheaf.stalk_open_algebraMap ⟨y, hy⟩, ← ConcreteCategory.comp_apply (g.appLE U V hVU),
      g.appLE_germ, ConcreteCategory.comp_apply]
  have : IsLocalHom ((e : T →+* X.presheaf.stalk y).comp (algebraMap (Y.presheaf.stalk (g y)) T)) :=
    hcomp ▸ inferInstance
  have hloc := isLocalHom_of_comp (algebraMap (Y.presheaf.stalk (g y)) T)
    (e : T →+* X.presheaf.stalk y)
  exact ⟨hlocal, hloc,
    g.residueDegree_eq_finrank_residueField y e.toRingEquiv fun a ↦ congr($hcomp a)⟩

/-- A morphism which is an isomorphism over an open `U` of its target has residue degree one at
every point lying over `U`. -/
theorem residueDegree_eq_one_of_isIso_morphismRestrict (f : X ⟶ Y) {U : Y.Opens}
    [IsIso (f ∣_ U)] {x : X} (hx : f x ∈ U) : f.residueDegree x = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x' : (f ⁻¹ᵁ U).toScheme, (f ⁻¹ᵁ U).ι x' = x := ⟨⟨x, hx⟩, rfl⟩
  have h := residueDegree_comp (f ⁻¹ᵁ U).ι f x
  rw [← morphismRestrict_ι, residueDegree_comp] at h
  simp only [residueDegree_eq_one_of_surjectiveOnStalks, mul_one] at h
  exact h.symm

/-- For a morphism to the spectrum of a field, the residue degree at a point is the
base-field dimension of the residue field of its local ring, with the compatible algebra
structure on that local ring. -/
theorem finrank_residueField_stalk {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) [Algebra K (X.presheaf.stalk x)]
    (hx : algebraMap K (X.presheaf.stalk x) =
      (X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x)).hom.comp
        ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom) :
    Module.finrank K (IsLocalRing.ResidueField (X.presheaf.stalk x)) = f.residueDegree x := by
  let : Algebra K (X.residueField x) := Algebra.compHom (X.residueField x)
    ((X.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom)
  rw [f.residueDegree_eq_finrank]
  let q := CommRingCat.ofHom (IsLocalRing.residue (X.presheaf.stalk x))
  have : IsLocalHom q.hom := inferInstanceAs
    (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk x)))
  let e := X.descResidueField q
  have he : Function.Bijective e.hom := by
    refine ⟨e.hom.injective, fun a ↦ ?_⟩
    obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (R := X.presheaf.stalk x) a
    refine ⟨X.residue x t, ?_⟩
    rw [← ht, ← CommRingCat.comp_apply, Scheme.residue_descResidueField]
    rfl
  have hc : X.Γevaluation x ≫ e = X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) ≫ q := by
    dsimp only [Scheme.Γevaluation]
    rw [← X.germ_residue (U := ⊤) x trivial, Category.assoc, Scheme.residue_descResidueField]
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl K)
    (RingEquiv.ofBijective e.hom he) ?_).symm
  ext c
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.coe_refl, id_eq, RingEquiv.coe_ofBijective, Algebra.compHom_algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [IsScalarTower.algebraMap_apply K (X.presheaf.stalk x)
    (IsLocalRing.ResidueField (X.presheaf.stalk x)), hx, RingHom.comp_apply]
  exact (congrArg (fun g : Γ(X, ⊤) ⟶ CommRingCat.of
    (IsLocalRing.ResidueField (X.presheaf.stalk x)) ↦
      g (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom c)) hc).symm

/-- The residue degree of the morphism `Spec L ⟶ Spec K` of a field extension is the degree
`[L : K]` of the extension (both are `0` when the extension is infinite). -/
@[simp]
theorem residueDegree_SpecMap_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    (x : Spec (.of L)) :
    (Spec.map (CommRingCat.ofHom (algebraMap K L))).residueDegree x = Module.finrank K L := by
  let _ : Algebra K ((Spec (.of L)).residueField x) := Algebra.compHom _
    (((Spec (.of L)).Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of K)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop).hom)
  rw [residueDegree_eq_finrank]
  -- `κ(x) ≅ L` through `Γ(Spec L) ≅ L`, compatibly with `K` by naturality of `Γ(Spec -) ≅ -`.
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl K)
    (Spec.residueFieldIsoOfField x).symm.commRingCatIsoToRingEquiv ?_).symm
  ext c
  simp [RingHom.algebraMap_toAlgebra, Iso.commRingCatIsoToRingEquiv,
    Spec.residueFieldIsoOfField_inv, ← Scheme.ΓSpecIso_inv_naturality]

/-- The natural-number truncation of the length of `κ(x)` over `𝒪_{Y,y}` is the residue
degree `[κ(x) : κ(y)]` (both truncations are `0` when the extension is infinite). -/
theorem toNat_length_residueField_eq_residueDegree (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y) :
    letI := stalkAlgebraOfApplyEq f h
    (Module.length (Y.presheaf.stalk y) (ResidueField (X.presheaf.stalk x))).toNat =
      f.residueDegree x := by
  subst h
  let _ := f.stalkAlgebraOfApplyEq (rfl : f x = f x)
  have := f.isLocalHom_algebraMap_stalkAlgebraOfApplyEq (rfl : f x = f x)
  -- `𝒪_{Y,f x}` acts on `κ(x)` through `κ(f x)`, by Mathlib's residue-field scalar tower.
  rw [Module.length_eq_of_surjective (R := ResidueField (Y.presheaf.stalk (f x)))
    IsLocalRing.residue_surjective, Module.length_eq_rank, Cardinal.toNat_toENat]
  -- `Module.finrank` is by definition the `toNat` of the rank; compare through the identity
  -- equivalence of the source stalk.
  exact (f.residueDegree_eq_finrank_residueField x (RingEquiv.refl _)
    fun a ↦ by simp).symm

end AlgebraicGeometry.Scheme.Hom
