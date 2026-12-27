/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.Topology.JacobsonSpace
import TauCeti.RingTheory.FiniteType.ULift
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Closed points in the image of a finite-type morphism

A morphism locally of finite type into a Jacobson scheme maps closed points to closed
points. Conversely, every closed point in its image lifts to a closed point of the source:
the nonempty closed fiber contains a closed point in the Jacobson source. Thus its image
on closed points is exactly the closed-point part of its full topological image.

The file also records the affine charts of a morphism `X ⟶ Spec A` locally of finite type:
every point lies in an affine open `Spec R ⟶ X` with `R` of finite type over `A`
(`Scheme.Hom.exists_isOpenImmersion_finiteType`), and the sections over every affine open are of
finite type over `A` (`Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE`). For a general morphism
locally of finite type, the functions on an affine open `V ⊆ f⁻¹ U` over an affine open `U` are
generated as a ring by `Γ(Y, U)` and finitely many functions
(`Scheme.Hom.exists_finite_subring_closure_range_appLE_union_eq_top`), the form in which immersion
criteria for maps to projective bundles are stated. For a quasi-compact
source, `Scheme.Hom.exists_finite_affine_charts` gives a finite family of such charts. The structure
morphism `Spec B ⟶ Spec k` of a `k`-algebra `B` is locally of finite type exactly when `B` is of
finite type over `k` (`LocallyOfFiniteType.Spec_algebraMap_iff`, a case of
`LocallyOfFiniteType.SpecMap_iff` for any ring map), and it is registered as an instance in the
finite-type case (`LocallyOfFiniteType.Spec_algebraMap`), also after lifting both rings to a higher
universe (`LocallyOfFiniteType.SpecMap_ulift_algebraMap`).

`Scheme.Hom.exists_finite_extension_point` gives a point over a finite extension of the base
field for every nonempty scheme locally of finite type over that field. Such points are used
to represent field-valued Picard sections by line bundles after a finite extension.

Mathlib's cancellation `locallyOfFiniteType_of_comp` is registered as an instance of
`CategoryTheory.MorphismProperty.HasOfPostcompProperty`
(`locallyOfFiniteType_hasOfPostcompProperty`).

This complements Mathlib's `Scheme.Hom.closedPoints_subset_preimage_closedPoints` with the
lifting direction, needed to compare rational and topological orbit images.

## References

* The Stacks Project, Tag 01TB, morphisms locally of finite type into Jacobson schemes.
-/

public section

open CategoryTheory Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u v

/-- A morphism `f` of schemes is locally of finite type if `f ≫ g` is, for any `g`. -/
instance _root_.AlgebraicGeometry.locallyOfFiniteType_hasOfPostcompProperty :
    MorphismProperty.HasOfPostcompProperty @LocallyOfFiniteType.{u} ⊤ :=
  ⟨fun f g _ (_ : LocallyOfFiniteType (f ≫ g)) ↦ locallyOfFiniteType_of_comp f g⟩

section Chart

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) [LocallyOfFiniteType f]

/-- Every point of the source of a morphism `f : X ⟶ Spec A` locally of finite type lies in the
image of an affine open immersion `g : Spec R ⟶ X` such that `g ≫ f` is induced by a ring map
`A ⟶ R` of finite type. -/
theorem exists_isOpenImmersion_finiteType (x : X) :
    ∃ (R : CommRingCat.{u}) (g : Spec R ⟶ X) (_ : IsOpenImmersion g) (y : Spec R)
      (φ : A ⟶ R) (_ : Spec.map φ = g ≫ f), g y = x ∧ φ.hom.FiniteType := by
  obtain ⟨R, g, _, ⟨y, rfl⟩, -⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ f := ⟨_, Spec.map_preimage _⟩
  exact ⟨R, g, inferInstance, y, φ, hφ, rfl,
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)⟩

/-- On an affine open `U` of the source of a morphism `f : X ⟶ Spec A` locally of finite type,
the ring map `A ⟶ Γ(X, U)` induced by `f` is of finite type. -/
theorem finiteType_ΓSpecIso_inv_comp_appLE {U : X.Opens} (hU : IsAffineOpen U) :
    ((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top).hom.FiniteType :=
  (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
    (.of_surjective _ (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.surjective)

/-- On an affine open of a scheme locally of finite type over `R`, finitely many regular
functions generate the coordinate ring over the restricted coefficient map. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_polynomial_generators
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {R : Type u} [CommRing R]
    (c : R →+* Γ(X, ⊤))
    [LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))] :
    ∃ (K : Type u) (_ : Finite K) (g : K → Γ(X, U)),
      Function.Surjective (MvPolynomial.eval₂Hom
        ((X.presheaf.map (homOfLE le_top).op).hom.comp c) g) := by
  let φ : R →+* Γ(X, U) := (X.presheaf.map (homOfLE le_top).op).hom.comp c
  have hφ : φ.FiniteType := by
    have h := (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)).finiteType_ΓSpecIso_inv_comp_appLE hU
    convert h using 1
    ext r
    simp [φ, Scheme.Hom.appLE]
  let : Algebra R Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType R Γ(X, U) := hφ
  obtain ⟨K, hK, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp this
  let : Fintype K := hK
  refine ⟨K, inferInstance, fun k ↦ g (MvPolynomial.X k), ?_⟩
  have heq : g.toRingHom = MvPolynomial.eval₂Hom φ (fun k ↦ g (MvPolynomial.X k)) := by
    simpa only [AlgHom.toRingHom_eq_coe, MvPolynomial.coe_aeval_eq_eval₂Hom,
      RingHom.algebraMap_toAlgebra, Function.comp_def] using
      congrArg AlgHom.toRingHom (MvPolynomial.aeval_unique g)
  -- The scalar action is induced by the restricted coefficient homomorphism `φ`.
  change Function.Surjective (MvPolynomial.eval₂Hom φ (fun k ↦ g (MvPolynomial.X k)))
  rw [← heq]
  exact hg

/-- The morphism `Spec S ⟶ Spec R` induced by a ring map `f : R ⟶ S` is locally of finite type
if and only if `f` is of finite type. -/
@[simp]
theorem _root_.AlgebraicGeometry.LocallyOfFiniteType.SpecMap_iff {R S : CommRingCat.{u}}
    (f : R ⟶ S) : LocallyOfFiniteType (Spec.map f) ↔ f.hom.FiniteType :=
  HasRingHomProperty.Spec_iff

/-- The structure morphism `Spec B ⟶ Spec k` of a `k`-algebra `B` is locally of finite type if
and only if `B` is of finite type over `k`. -/
-- `high` priority: `Spec.algebraMap` is reducible, so `SpecMap_iff` would otherwise fire first
-- and leave `(algebraMap k B).FiniteType` rather than `Algebra.FiniteType k B`.
@[simp high]
theorem _root_.AlgebraicGeometry.LocallyOfFiniteType.Spec_algebraMap_iff {k B : Type u}
    [CommRing k] [CommRing B] [Algebra k B] :
    LocallyOfFiniteType (Spec.algebraMap k B) ↔ Algebra.FiniteType k B :=
  (LocallyOfFiniteType.SpecMap_iff _).trans RingHom.finiteType_algebraMap

/-- The structure morphism `Spec B ⟶ Spec k` of a `k`-algebra `B` of finite type is locally of
finite type. -/
instance _root_.AlgebraicGeometry.LocallyOfFiniteType.Spec_algebraMap {k B : Type u}
    [CommRing k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] :
    LocallyOfFiniteType (Spec.algebraMap k B) :=
  LocallyOfFiniteType.Spec_algebraMap_iff.mpr inferInstance

/-- The morphism `Spec (ULift B) ⟶ Spec (ULift k)` induced by the structure map of a `k`-algebra
`B` of finite type, lifted to a higher universe, is locally of finite type. -/
instance _root_.AlgebraicGeometry.LocallyOfFiniteType.SpecMap_ulift_algebraMap {k B : Type v}
    [CommRing k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B).ulift.{u, u})) :=
  (LocallyOfFiniteType.SpecMap_iff _).mpr
    (RingHom.FiniteType.ulift (RingHom.finiteType_algebraMap.mpr inferInstance))

/-- A quasi-compact scheme locally of finite type over `K` is covered by finitely many open
charts `Spec (A i)`, each `A i` a finitely generated `K`-algebra compatibly with the structure
morphism. -/
theorem exists_finite_affine_charts {K : Type u} [CommRing K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [QuasiCompact f] [LocallyOfFiniteType f] :
    ∃ (ι : Type u) (_ : Finite ι) (A : ι → Type u) (_ : ∀ i, CommRing (A i))
      (_ : ∀ i, Algebra K (A i)) (_ : ∀ i, Algebra.FiniteType K (A i))
      (φ : ∀ i, Spec (.of (A i)) ⟶ X), (∀ i, IsOpenImmersion (φ i)) ∧
        (∀ i, φ i ≫ f = Spec.algebraMap K (A i)) ∧ ∀ x, ∃ i y, φ i y = x := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := X.affineCover.finiteSubcover
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) :=
    (OpenCover.finiteSubcover_X X.affineCover i).symm ▸ inferInstance
  let φ (i : 𝒰.I₀) : Spec Γ(𝒰.X i, ⊤) ⟶ X := (𝒰.X i).isoSpec.inv ≫ 𝒰.f i
  let _ (i : 𝒰.I₀) : Algebra K Γ(𝒰.X i, ⊤) := (Spec.preimage (φ i ≫ f)).hom.toAlgebra
  have hφ (i : 𝒰.I₀) : φ i ≫ f = Spec.algebraMap K Γ(𝒰.X i, ⊤) := (Spec.map_preimage _).symm
  refine ⟨𝒰.I₀, inferInstance, fun i ↦ Γ(𝒰.X i, ⊤), inferInstance, inferInstance,
    fun i ↦ ?_, φ, fun i ↦ inferInstance, hφ, fun x ↦ ?_⟩
  · exact LocallyOfFiniteType.Spec_algebraMap_iff.mp (hφ i ▸ inferInstance)
  · obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    exact ⟨i, (𝒰.X i).isoSpec.hom y, by simp [φ, hy]⟩

end Chart

/-- For a morphism `f : X ⟶ Y` locally of finite type and affine opens `U` of `Y` and `V ⊆ f⁻¹ U`
of `X`, finitely many functions on `V` generate `Γ(X, V)` as a ring together with the image of
`Γ(Y, U)`. -/
theorem exists_finite_subring_closure_range_appLE_union_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    ∃ (K : Type u) (_ : Finite K) (g : K → Γ(X, V)),
      Subring.closure (Set.range (f.appLE U V e) ∪ Set.range g) = ⊤ := by
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  obtain ⟨G, hG⟩ := this.out
  have h := Algebra.adjoin_eq_ring_closure (R := Γ(Y, U)) (A := Γ(X, V)) ↑G
  rw [hG, Algebra.top_toSubring] at h
  refine ⟨G, inferInstance, Subtype.val, ?_⟩
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  exact h.symm

/-- A nonempty scheme locally of finite type over a field has a point defined over a finite
extension. The field point has finite composite to the base spectrum. -/
theorem exists_finite_extension_point {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [Nonempty X] :
    ∃ (K : Type u) (_ : Field K) (g : Spec (.of K) ⟶ X), IsFinite (g ≫ f) := by
  have := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty : (Set.univ : Set X).Nonempty) isClosed_univ.isLocallyClosed
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  exact ⟨X.residueField y, inferInstance, X.fromSpecResidueField y,
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance⟩

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [JacobsonSpace Y]

/-- The image on closed points is exactly the intersection of the full image with the
closed points of the target. -/
theorem image_closedPoints_eq_range_inter_closedPoints :
    f '' closedPoints X = Set.range f ∩ closedPoints Y := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, f.closedPoints_subset_preimage_closedPoints hx⟩
  · rintro ⟨hyf, hy⟩
    obtain ⟨x, hx, rfl⟩ := f.continuous.exists_isClosed_singleton_of_mem_range
      (IsClosed.isLocallyClosed hy) hyf
    exact ⟨x, hx, rfl⟩

end AlgebraicGeometry.Scheme.Hom
