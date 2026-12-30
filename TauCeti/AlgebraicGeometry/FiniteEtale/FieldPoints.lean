/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Limits
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Points of finite étale schemes with values in a separably closed field

Let `X` be a finite étale scheme over `Spec K`, for a commutative ring `K`. For a separably closed
field `M` over `K`, the set `X(M)` of `M`-valued points is finite, its cardinality is the degree of
`X` at the image of `Spec M`, and it does not change when `M` is replaced by a larger domain. If
`Spec K` is connected, for example if `K` is a field, then morphisms of finite étale schemes out of
`X` are determined by their values on `X(M)`.

If `K` itself is a separably closed field, then by full faithfulness of the sections functor, closed
immersions correspond to injections on rational points
(`isClosedImmersion_iff_postcomp_injective`). Testing multiplication on the product gives
`closedImmersionEquiv`, the corresponding bijection for monoid schemes, including group schemes.

## Main definitions

* `TauCeti.FiniteEtaleScheme.fiberEquivAlgPoints X M`: the identification of the geometric fibre of
  `X` at `Spec M` with `X(M)`.
* `TauCeti.FiniteEtaleScheme.isTerminalOfUniqueAlgPoints`: over a connected base, `X` is the base if
  `X(M)` is a single point.

## Main results

* `TauCeti.FiniteEtaleScheme.specOverMap_comp_bijective`: for `M` separably closed, the map
  `X(M) → X(M')` is bijective.
* `TauCeti.FiniteEtaleScheme.natCard_algPoints`: the cardinality of `X(M)` is the degree of `X`.
* `TauCeti.FiniteEtaleScheme.hom_ext_algPoints`: over a connected base, morphisms that agree on
  `X(M)` are equal.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Over (AlgPoints)
open TauCeti.AlgebraicGeometry (specOverMap specOverMap_left)
open scoped MonObj

universe u

namespace TauCeti.FiniteEtaleScheme

section AlgPoints

/-! ### Points over a commutative ring -/

variable {K : Type u} [CommRing K] {X Y : FiniteEtaleScheme (Spec (.of K))}

variable (X) in
/-- For an injective homomorphism `τ : M → N` of `K`-algebras, the map `X(M) → X(N)` is
injective. -/
theorem specOverMap_comp_injective {M N : Type u} [CommRing M] [Algebra K M] [CommRing N]
    [Algebra K N] {τ : M →ₐ[K] N} (hτ : Function.Injective τ) :
    Function.Injective (fun P : AlgPoints X.obj M ↦ (specOverMap τ ≫ P : AlgPoints X.obj N)) := by
  have : IsDominant (specOverMap τ).left := by
    rw [specOverMap_left]
    exact ⟨RingHom.denseRange_comap_of_injective _ hτ⟩
  exact fun P Q h ↦ Over.OverMorphism.ext <|
    ext_of_isDominant_of_isSeparated_of_formallyUnramified X.obj.hom
      ((Over.w P).trans (Over.w Q).symm) (specOverMap τ).left congr($(h).left)

variable (X) in
/-- **The points of a finite étale `K`-scheme do not change beyond a separably closed field.** For a
`K`-homomorphism `τ : Ω → M` from a separably closed field `Ω` over `K` to a domain `M`, the map
`X(Ω) → X(M)` is bijective. For a field `M` this is
`AlgebraicGeometry.bijective_homMk_comp_of_formallyUnramified`. -/
theorem specOverMap_comp_bijective {Ω M : Type u} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [CommRing M] [Algebra K M] [IsDomain M] (τ : Ω →ₐ[K] M) :
    Function.Bijective (fun P : AlgPoints X.obj Ω ↦ (specOverMap τ ≫ P : AlgPoints X.obj M)) := by
  -- Compare with the points in the field of fractions `F` of `M`.
  let F := FractionRing M
  let j : M →ₐ[K] F := IsScalarTower.toAlgHom K M F
  have h : Function.Bijective fun P : AlgPoints X.obj Ω ↦
      (specOverMap j ≫ specOverMap τ ≫ P : AlgPoints X.obj F) := by
    simpa only [Over.homMk_eta, TauCeti.AlgebraicGeometry.specOverMap_comp, Category.assoc] using
      bijective_homMk_comp_of_formallyUnramified X.obj (specOverMap (j.comp τ)).left
        (Spec.algebraMap K Ω) (t := Spec.algebraMap K F) (Over.w (specOverMap (j.comp τ)))
  exact h.of_comp_left (specOverMap_comp_injective X (IsFractionRing.injective M F))

variable (M : Type u) [Field M] [Algebra K M] [IsSepClosed M]

variable (X) in
/-- The geometric fibre of a finite étale `K`-scheme at `Spec M` is its set of points in `M`. This
is `fiberCompInclIso`, stated for points. -/
noncomputable def fiberEquivAlgPoints :
    (fiber (Spec.algebraMap K M)).obj X ≃ AlgPoints X.obj M :=
  ((fiberCompInclIso (Spec.algebraMap K M)).app X).toEquiv

/-- The point of `X` attached to an element of the geometric fibre is given by
`fiberCompInclIso`. -/
theorem fiberEquivAlgPoints_apply (y : (fiber (Spec.algebraMap K M)).obj X) :
    fiberEquivAlgPoints X M y = (fiberCompInclIso (Spec.algebraMap K M)).hom.app X y := by
  rw [fiberEquivAlgPoints, Iso.toEquiv_fun, Iso.app_hom]

/-- The identification of the geometric fibre with `X(M)` is natural in `X`. -/
@[simp]
theorem fiberEquivAlgPoints_map (f : X ⟶ Y) (y : (fiber (Spec.algebraMap K M)).obj X) :
    fiberEquivAlgPoints Y M ((fiber (Spec.algebraMap K M)).map f y) =
      fiberEquivAlgPoints X M y ≫ f.hom := by
  rw [fiberEquivAlgPoints_apply, fiberEquivAlgPoints_apply, fiberCompInclIso_hom_app_map]

/-- A finite étale `K`-scheme has finitely many points in every domain over `K`. -/
instance {M : Type u} [CommRing M] [Algebra K M] [IsDomain M] : Finite (AlgPoints X.obj M) :=
  -- The points in `M` are points in an algebraic closure `Ω` of the field of fractions of `M`.
  let Ω := AlgebraicClosure (FractionRing M)
  have : Finite (AlgPoints X.obj Ω) := .of_equiv _ (fiberEquivAlgPoints X Ω)
  have : FaithfulSMul M Ω := .trans M (FractionRing M) Ω
  .of_injective _ (specOverMap_comp_injective X (τ := IsScalarTower.toAlgHom K M Ω)
    (FaithfulSMul.algebraMap_injective M Ω))

variable (X) in
/-- **The number of points of a finite étale `K`-scheme in a separably closed field** `M` is its
degree at the image of `Spec M`. -/
theorem natCard_algPoints :
    Nat.card (AlgPoints X.obj M) = X.obj.hom.finrank (Spec.algebraMap K M default) := by
  rw [← natCard_fiber_obj, Nat.card_congr (fiberEquivAlgPoints X M)]

/-- A finite étale scheme over a connected `Spec K` with exactly one point in a separably closed
field over `K` is a terminal object, that is, it is `Spec K`. -/
noncomputable def isTerminalOfUniqueAlgPoints [PreconnectedSpace (Spec (.of K))]
    [Unique (AlgPoints X.obj M)] : Limits.IsTerminal X :=
  have : IsIso X.obj.hom := (isIso_hom_iff_natCard_fiber_obj_eq_one X (Spec.algebraMap K M)).2 <| by
    rw [natCard_fiber_obj, ← natCard_algPoints, Nat.card_unique]
  .isTerminalOfObj (finiteEtaleSchemeProperty _).ι _ <|
    Over.mkIdTerminal.ofIso (Over.isoMk (asIso X.obj.hom)).symm

/-- **Morphisms of finite étale schemes over a connected `Spec K` that agree on points in a
separably closed field over `K` are equal.** If `K` is a field, then
`TauCeti.AlgebraicGeometry.hom_ext_of_etale_of_isSepClosed` is the same statement for étale schemes
that need not be finite. -/
theorem hom_ext_algPoints [PreconnectedSpace (Spec (.of K))] {f g : X ⟶ Y}
    (h : ∀ P : AlgPoints X.obj M, P ≫ f.hom = P ≫ g.hom) : f = g := by
  have : ConnectedSpace (Spec (.of K)) := { toNonempty := ⟨Spec.algebraMap K M default⟩ }
  -- The geometric fibre functor at `Spec M` is faithful.
  refine (fiber (Spec.algebraMap K M)).map_injective (ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  apply (fiberEquivAlgPoints Y M).injective
  rw [fiberEquivAlgPoints_map, fiberEquivAlgPoints_map, h]

end AlgPoints

/-! ### Rational points over a separably closed field -/

variable {K : Type u} [Field K] [IsSepClosed K]

variable (X Y : FiniteEtaleScheme (Spec (.of K)))

/-- For finite étale schemes over a separably closed field, a map
is a closed immersion exactly when it is injective on rational points. -/
theorem isClosedImmersion_iff_postcomp_injective (f : X.obj ⟶ Y.obj) :
    IsClosedImmersion f.left ↔
      Function.Injective (fun x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj ↦ x ≫ f) := by
  constructor
  · intro h x y he
    exact (Over.mono_of_mono_left f).right_cancellation _ _ he
  · intro h
    let i : X ⟶ Y := ObjectProperty.homMk f
    let F := (finiteEtaleSchemeProperty (Spec (.of K))).ι ⋙
      coyoneda.obj (Opposite.op (𝟙_ (Over (Spec (.of K)))))
    have : F.Faithful := (fullyFaithfulSections K).faithful
    -- F.map i postcomposes sections with the underlying map f.
    have : Mono i := F.mono_of_mono_map ((CategoryTheory.mono_iff_injective (F.map i)).mpr h)
    exact isClosedImmersion_hom_left i

variable [MonObj X.obj] [MonObj Y.obj]

/-- A morphism of finite étale schemes with monoid structures over a separably closed
field is a monoid morphism if it preserves the operations on rational points. -/
theorem isMonHom_of_postcomp (f : X.obj ⟶ Y.obj)
    (φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj))
    (h : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj, x ≫ f = φ x) :
    IsMonHom f where
  one_hom := by rw [one_eq_one, one_eq_one, h, map_one]
  mul_hom := by
    -- The full subcategory uses the product in Over as its tensor product.
    apply (postcomp_bijective (X ⊗ X) Y).injective
    funext z
    simp [mul_eq_mul, ← Category.assoc, comp_mul, h]

/-- Closed immersions of finite étale monoid schemes over a separably closed field
correspond to injective monoid homomorphisms on rational points. -/
noncomputable def closedImmersionEquiv :
    {f : X.obj ⟶ Y.obj // IsMonHom f ∧ IsClosedImmersion f.left} ≃
      {φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj) //
        Function.Injective φ} :=
  Equiv.ofBijective (fun f ↦
    have := f.property.1
    ⟨IsMonHom.monoidHom f.val _, by
      simpa only [Function.Injective, IsMonHom.monoidHom_apply] using
        (isClosedImmersion_iff_postcomp_injective X Y f.val).mp f.property.2⟩) <| by
    constructor
    · intro f g e
      apply Subtype.ext
      apply (postcomp_bijective X Y).injective
      funext x
      simpa only [IsMonHom.monoidHom_apply] using DFunLike.congr_fun (congrArg Subtype.val e) x
    · rintro ⟨φ, hφ⟩
      obtain ⟨f, hf⟩ := (postcomp_bijective X Y).surjective φ
      refine ⟨⟨f, isMonHom_of_postcomp X Y f φ (congrFun hf),
        (isClosedImmersion_iff_postcomp_injective X Y f).mpr
          ((congrArg Function.Injective hf).mpr hφ)⟩, Subtype.ext (MonoidHom.ext ?_)⟩
      intro x
      rw [IsMonHom.monoidHom_apply]
      exact congrFun hf x

/-- The homomorphism on points acts by postcomposition. -/
@[simp]
theorem closedImmersionEquiv_apply
    (f : {f : X.obj ⟶ Y.obj // IsMonHom f ∧ IsClosedImmersion f.left})
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj) :
    (closedImmersionEquiv X Y f).val x = x ≫ f.val := by
  have := f.property.1
  exact IsMonHom.monoidHom_apply f.val _ x

/-- The closed immersion lifting an injection induces that injection on points. -/
@[simp]
theorem comp_closedImmersionEquiv_symm_val
    (φ : {φ : (𝟙_ (Over (Spec (.of K))) ⟶ X.obj) →* (𝟙_ (Over (Spec (.of K))) ⟶ Y.obj) //
      Function.Injective φ}) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X.obj) :
    x ≫ ((closedImmersionEquiv X Y).symm φ).val = φ.val x := by
  rw [← closedImmersionEquiv_apply X Y, Equiv.apply_symm_apply]

end TauCeti.FiniteEtaleScheme
