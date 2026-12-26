/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.Analysis.Complex.AppellHumbert.Proportional
public import TauCeti.Analysis.Complex.AppellHumbert.Pullback
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Theta coordinates along a family of complex points

Let `X` be a scheme, `M` a sheaf of modules on `X`, for instance a line bundle, with global
sections `s i`, and let `φ : V → X(ℂ)` be a family of complex points of `X` parametrized by a
complex normed space `V`. Let `L` be a subgroup of `V` and `D` an Appell–Humbert datum for `L`. A
family of vectors `θ : V → ι → ℂ` is a system of *theta coordinates of type `D` along `φ`* for the
sections `s` if each `θ_i` is a theta function for `D` and, for every `z`, the vector `θ z` is a
vector of homogeneous coordinates of the point `φ z` for the sections `s`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates`).

For a line bundle `M`, the function `θ_i` vanishes at `z` exactly when the section `s i` vanishes
at the point `φ z`, and theta coordinates of sections without common zero have no common zero.
Two systems of theta coordinates along the same family, of any types, differ by a nowhere
vanishing function. The product of a system of theta coordinates of type `D` with a nowhere
vanishing theta function of type `D'` is a system of theta coordinates of type `D' + D`. The
twisted translates by `a` of theta coordinates are theta coordinates along `z ↦ φ (z + a)`. Theta
coordinates pass to pull-backs: along a continuous linear map `A` of the parameter spaces that maps
the subgroup of the source into `L`, with the pulled-back type, and along a morphism of schemes
with a lift to the sections.

## Main definitions

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates`: `HasThetaCoordinates M s φ D θ` says that `θ` is
  a system of theta coordinates of type `D` along `φ` for the sections `s` of `M`.

## Main results

* `TauCeti.AlgebraicGeometry.hasThetaCoordinates_iff`: the definition, unfolded.
* `TauCeti.AlgebraicGeometry.hasThetaCoordinates_const`: homogeneous coordinates of a point are
  theta coordinates of the trivial type along the constant family.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero`: theta coordinates of sections
  without common zero have no common zero.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_nonvanishingLocus_eq_top_iff`: the point
  `φ z` lies in the locus where `s i` does not vanish exactly when `θ z i ≠ 0`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_eq_mul`: two systems of theta coordinates
  along the same family differ by a nowhere vanishing function.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.of_forall_eq_mul`: theta functions that are
  nowhere vanishing multiples of theta coordinates along `φ`, evaluated at `g w`, are theta
  coordinates along `φ ∘ g`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.mul`: the product with a nowhere vanishing theta
  function of type `D'` is a system of theta coordinates of type `D' + D`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.twistedTranslate`: the twisted translates by `a`
  of theta coordinates of type `D` are theta coordinates along the translated family
  `z ↦ φ (z + a)`, of the type whose semicharacter is that of `D` times `exp (2πi E (a, ·))`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_thetaSpace_sub_forall_eq_mul`: if the
  `θ_i` have no common zero, the function by which a second system `θ'` of type `D'` differs from
  `θ` is a theta function of type `D' - D`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_eq_mul_exp_mul`, with
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.riemannForm_eq` and
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.semichar_eq`: over a full lattice in a
  finite-dimensional space, the types of two such systems have the same Riemann form and the same
  semicharacter, and
  `θ' z i = c * exp ((D'.form z z - D.form z z) / 2) * θ z i` for a constant `c ≠ 0`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.isPositive`: over a full lattice in a
  finite-dimensional space, if the points `φ z` and `φ a` have a common vector of homogeneous
  coordinates only for `z ∈ a + L`, the Riemann form of the type is positive.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.of_isSectionLift`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_sections`: compatibility with a lift of a
  morphism of schemes, and with a reindexing of the sections, in particular with the choice of a
  subfamily.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorObj`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorPowProdSection`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.tensorPow`: the products `θ_i * θ'_j` of theta
  coordinates of types `D` and `D'` for sections of `M` and of `N` are theta coordinates of type
  `D + D'` for the products of the sections, which are sections of `M ⊗ N`; the products
  `∏ k, θ_(i k)` over `i : Fin m → ι` are theta coordinates of type `m • D` for the products of the
  sections `s (i k)`, which are sections of `Mᵐ`; in particular the powers `θ_i ^ n` are theta
  coordinates of type `n • D` for the tensor powers of the sections.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.hasThetaCoordinates_comp_iff`, with
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_isSectionLift`: for a lift `Φ` of a morphism
  `g : X' ⟶ X`, theta coordinates along a family of points of `X'` for the sections `Φ (s i)` are
  the same as theta coordinates along the image family of points of `X` for the sections `s i`.
* `CategoryTheory.Iso.hasThetaCoordinates_hom_app_iff`: for an isomorphism
  `e : M ≅ N` of sheaves of modules, theta coordinates for the sections `e (s i)` of `N` are the
  same as theta coordinates for the sections `s i` of `M`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.pullback`,
  `TauCeti.AlgebraicGeometry.HasThetaCoordinates.pullback_of_isSectionLift`: for a continuous
  linear map `A : W →L[ℂ] V` that maps a subgroup `K` of `W` into `L`, the functions `θ_i ∘ A` are
  theta coordinates of type `D.pullback A hA` along `φ ∘ A` for the same sections, and along a
  family of points of `X'` that a morphism `g : X' ⟶ X` maps to `φ ∘ A`, for the images of the
  sections under a lift of `g`.

## References

* D. Mumford, *Abelian Varieties*, §3, for theta functions as homogeneous coordinates of the
  points of a complex torus in a projective embedding.
* Compare `New.HasThetaCoords`, `New.HasThetaCoords.exists_theta_of_isSection` and
  `New.HasThetaCoords.riemannForm_eq_of_isFrame`
  (`Lib/Shimura/Uniformisation/HolomorphicFamilies`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for theta coordinates of a linear system along
  a family of complex points and for the comparison of two systems of them.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X X' : Scheme.{0}} {ι ι' : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : Submodule ℤ V}

/-- **Theta coordinates along a family of complex points.** For sections `s i` of a sheaf of
modules `M` on `X`, a family `φ` of complex points of `X` parametrized by `V`, and an
Appell–Humbert datum `D` for a subgroup `L` of `V`: the functions `θ_i` are theta functions for
`D`, and for every `z` the vector `θ z` is a vector of homogeneous coordinates of the point `φ z`
for the sections `s`. -/
structure HasThetaCoordinates (M : X.Modules) (s : ι → Γ(M, ⊤)) (φ : V → (Spec (.of ℂ) ⟶ X))
    (D : AppellHumbertData L) (θ : V → ι → ℂ) : Prop where
  /-- Each coordinate is a theta function for the datum. -/
  mem_thetaSpace (i : ι) : (fun z ↦ θ z i) ∈ D.thetaSpace
  /-- At each parameter the coordinates are homogeneous coordinates of the point. -/
  isHomogeneousCoordinates (z : V) :
    (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i)

/-- The definition of theta coordinates, unfolded: each coordinate is a theta function for the
datum, and at each parameter the coordinates are homogeneous coordinates of the point. -/
theorem hasThetaCoordinates_iff {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
    {D : AppellHumbertData L} {θ : V → ι → ℂ} :
    HasThetaCoordinates M s φ D θ ↔ (∀ i, (fun z ↦ θ z i) ∈ D.thetaSpace) ∧
      ∀ z, (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (θ z i) :=
  ⟨fun h ↦ ⟨h.mem_thetaSpace, h.isHomogeneousCoordinates⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Homogeneous coordinates of a complex point are theta coordinates of the trivial type along
the constant family at that point. -/
theorem hasThetaCoordinates_const {M : X.Modules} {s : ι → Γ(M, ⊤)} {x : Spec (.of ℂ) ⟶ X}
    {v : ι → ℂ}
    (hv : x.IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (v i)) :
    HasThetaCoordinates M s (fun _ : V ↦ x) (0 : AppellHumbertData L) fun _ ↦ v where
  mem_thetaSpace i := (0 : AppellHumbertData L).mem_thetaSpace_iff.2
    ⟨differentiable_const _, fun l z ↦ by rw [AppellHumbertData.factor_zero, one_mul]⟩
  isHomogeneousCoordinates _ := hv

namespace HasThetaCoordinates

variable {M : X.Modules} {s : ι → Γ(M, ⊤)} {φ : V → (Spec (.of ℂ) ⟶ X)}
  {D D' : AppellHumbertData L} {θ θ' : V → ι → ℂ}

/-- Theta coordinates are entire functions of the parameter. -/
theorem differentiable (h : HasThetaCoordinates M s φ D θ) (i : ι) :
    Differentiable ℂ fun z ↦ θ z i :=
  D.differentiable_of_mem_thetaSpace (h.mem_thetaSpace i)

/-- Theta coordinates are multiplied by the factor of automorphy under translation by the
lattice. -/
theorem apply_add (h : HasThetaCoordinates M s φ D θ) (l : L) (z : V) (i : ι) :
    θ (z + l) i = D.factor l z * θ z i :=
  D.apply_add_of_mem_thetaSpace (h.mem_thetaSpace i) l z

/-- For `c ≠ 0`, the multiple `c * θ z i` of the theta coordinates at `z` is again a vector of
homogeneous coordinates of the point `φ z`. -/
theorem isHomogeneousCoordinates_mul (h : HasThetaCoordinates M s φ D θ) (z : V) {c : ℂ}
    (hc : c ≠ 0) :
    (φ z).IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (c * θ z i) := by
  simpa only [IsUnit.unit_spec, map_mul] using (h.isHomogeneousCoordinates z).units_mul
    ((IsUnit.mk0 c hc).map (Scheme.ΓSpecIso (.of ℂ)).inv.hom).unit

/-- Theta coordinates for a family of sections are theta coordinates for each reindexing `s ∘ e`
of the family, in particular for each of its subfamilies. -/
theorem comp_sections (h : HasThetaCoordinates M s φ D θ) (e : ι' → ι) :
    HasThetaCoordinates M (s ∘ e) φ D fun z ↦ θ z ∘ e where
  mem_thetaSpace i := h.mem_thetaSpace (e i)
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).comp_sections e

open MonoidalCategory in
/-- **Theta coordinates of a tensor product.** If `θ` and `θ'` are systems of theta coordinates
along the same family, of types `D` and `D'`, for sections `s i` of `M` and `t j` of `N`, then the
products `θ_i * θ'_j` are theta coordinates of type `D + D'` for the products `s i ⊗ t j`, which
are sections of `M ⊗ N`. -/
theorem tensorObj {κ : Type*} {N : X.Modules} {t : κ → Γ(N, ⊤)} {θ' : V → κ → ℂ}
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates N t φ D' θ') :
    HasThetaCoordinates (M ⊗ N) (fun p : ι × κ ↦ Scheme.Modules.tmulRight M (t p.2) (s p.1)) φ
      (D + D') fun z p ↦ θ z p.1 * θ' z p.2 where
  mem_thetaSpace p := D.mul_mem_thetaSpace_add (h.mem_thetaSpace p.1) (h'.mem_thetaSpace p.2)
  isHomogeneousCoordinates z := by
    simpa only [map_mul] using
      (h.isHomogeneousCoordinates z).tensorObj (h'.isHomogeneousCoordinates z)

/-- **Theta coordinates of products of sections.** If `θ` is a system of theta coordinates of type
`D` for sections `s i` of `M`, then for each `i : Fin m → ι` the products `∏ k, θ_(i k)` are theta
coordinates of type `m • D` for the products `s (i 0) ⊗ ⋯ ⊗ s (i (m - 1))`, which are sections of
the tensor power `TauCeti.tensorPow M m`. -/
theorem tensorPowProdSection (h : HasThetaCoordinates M s φ D θ) (m : ℕ) :
    HasThetaCoordinates (TauCeti.tensorPow M m)
      (fun i : Fin m → ι ↦ Scheme.Modules.tensorPowProdSection (s ∘ i)) φ (m • D)
      fun z i ↦ ∏ k, θ z (i k) where
  mem_thetaSpace i := (m • D).mem_thetaSpace_iff.2
    ⟨fun z ↦ (HasFDerivAt.finsetProd fun k _ ↦
      (h.differentiable (i k) z).hasFDerivAt).differentiableAt, fun l z ↦ by
      simp only [h.apply_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, AppellHumbertData.factor_nsmul]⟩
  isHomogeneousCoordinates z := by
    simpa only [map_prod] using (h.isHomogeneousCoordinates z).tensorPowProdSection m

/-- **Theta coordinates of a tensor power.** If `θ` is a system of theta coordinates of type `D`
for sections `s i` of `M`, then the powers `θ_i ^ n` are theta coordinates of type `n • D` for the
tensor powers `(s i)ⁿ`, which are sections of the tensor power `TauCeti.tensorPow M n`. -/
theorem tensorPow (h : HasThetaCoordinates M s φ D θ) (n : ℕ) :
    HasThetaCoordinates (TauCeti.tensorPow M n) (fun i ↦ Scheme.Modules.tensorPowSection (s i) n) φ
      (n • D) fun z i ↦ θ z i ^ n := by
  -- the constant families `fun _ ↦ i` in `tensorPowProdSection`
  simpa only [Function.comp_def, Scheme.Modules.tensorPowProdSection_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using
    (h.tensorPowProdSection n).comp_sections fun i (_ : Fin n) ↦ i

/-- For a lift `Φ` of a morphism `g : X' ⟶ X`, theta coordinates along a family `φ'` of points of
`X'` for the sections `Φ (s i)` are theta coordinates along the image family of points of `X` for
the sections `s i`. -/
theorem of_isSectionLift {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : V → (Spec (.of ℂ) ⟶ X')} (hΦ : g.IsSectionLift M M' Φ)
    (h : HasThetaCoordinates M' (Φ ∘ s) φ' D θ) :
    HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ where
  mem_thetaSpace := h.mem_thetaSpace
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).of_isSectionLift hΦ

/-- For a lift `Φ` of a morphism `g : X' ⟶ X`, theta coordinates along the image in `X` of a
family `φ'` of points of `X'`, for the sections `s i`, are theta coordinates along `φ'` for the
sections `Φ (s i)`. -/
theorem comp_isSectionLift {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : V → (Spec (.of ℂ) ⟶ X')} (hΦ : g.IsSectionLift M M' Φ)
    (h : HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ) :
    HasThetaCoordinates M' (Φ ∘ s) φ' D θ where
  mem_thetaSpace := h.mem_thetaSpace
  isHomogeneousCoordinates z := (h.isHomogeneousCoordinates z).comp_isSectionLift hΦ

/-- **Theta coordinates and lifts of morphisms.** For a lift `Φ` of a morphism `g : X' ⟶ X` and a
family `φ'` of points of `X'`, theta coordinates along `φ'` for the sections `Φ (s i)` are the
same as theta coordinates along the image family of points of `X` for the sections `s i`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.hasThetaCoordinates_comp_iff
    {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)} {φ' : V → (Spec (.of ℂ) ⟶ X')}
    (hΦ : g.IsSectionLift M M' Φ) :
    HasThetaCoordinates M' (Φ ∘ s) φ' D θ ↔ HasThetaCoordinates M s (fun z ↦ φ' z ≫ g) D θ :=
  ⟨of_isSectionLift hΦ, comp_isSectionLift hΦ⟩

/-- **Theta coordinates and isomorphisms of sheaves.** For an isomorphism `e : M ≅ N` of sheaves
of modules, a system of functions is a system of theta coordinates for the images under `e` of
sections `s i` of `M` exactly when it is one for the sections `s i`. -/
@[simp]
theorem _root_.CategoryTheory.Iso.hasThetaCoordinates_hom_app_iff {N : X.Modules}
    (e : M ≅ N) :
    HasThetaCoordinates N (fun i ↦ e.hom.app ⊤ (s i)) φ D θ ↔ HasThetaCoordinates M s φ D θ := by
  simp only [hasThetaCoordinates_iff, Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff]

/-- **Reparametrisation and rescaling of theta coordinates.** Let `θ` be a system of theta
coordinates along a family `φ` parametrized by `V`, let `g : W → V` be any map from a second
complex normed space, and let `θ₁ : W → ι → ℂ` be theta functions of a type `D₁`, for a subgroup of
`W`, with `θ₁ w i = u w * θ (g w) i` for a nowhere vanishing function `u`. Then `θ₁` is a system of
theta coordinates of type `D₁` along `φ ∘ g`, for the same sections. -/
theorem of_forall_eq_mul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Submodule ℤ W}
    {D₁ : AppellHumbertData K} {θ₁ : W → ι → ℂ} (h : HasThetaCoordinates M s φ D θ) (g : W → V)
    {u : W → ℂ} (hu0 : ∀ w, u w ≠ 0) (hθ₁ : ∀ i, (fun w ↦ θ₁ w i) ∈ D₁.thetaSpace)
    (hθ₁u : ∀ w i, θ₁ w i = u w * θ (g w) i) : HasThetaCoordinates M s (φ ∘ g) D₁ θ₁ where
  mem_thetaSpace := hθ₁
  isHomogeneousCoordinates w := by
    -- A unit multiple of the coordinates `θ (g w)` of the point `φ (g w)`.
    simpa only [hθ₁u, Function.comp_apply] using h.isHomogeneousCoordinates_mul (g w) (hu0 w)

/-- **Theta coordinates pass to pull-backs along linear maps.** Let `A : W →L[ℂ] V` be a
continuous linear map that maps a subgroup `K` of `W` into `L`. If `θ` is a system of theta
coordinates of type `D` along `φ`, then `θ ∘ A` is a system of theta coordinates along `φ ∘ A`, of
the type `D.pullback A hA` for `K`, for the same sections. -/
theorem pullback {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {K : Submodule ℤ W}
    (h : HasThetaCoordinates M s φ D θ) (A : W →L[ℂ] V) (hA : Set.MapsTo A K L) :
    HasThetaCoordinates M s (φ ∘ A) (D.pullback A hA) fun w ↦ θ (A w) where
  mem_thetaSpace i := AppellHumbertData.comp_mem_thetaSpace_pullback (h.mem_thetaSpace i) A hA
  isHomogeneousCoordinates w := h.isHomogeneousCoordinates (A w)

/-- **Theta coordinates of a pulled-back linear system.** Let `g : X' ⟶ X` be a morphism with a
lift `Φ` from `M` to `M'`, and let `A : W →L[ℂ] V` be a continuous linear map that maps a subgroup
`K` of `W` into `L`. Let `φ'` be a family of points of `X'` parametrized by `W` that `g` maps to
the family `φ ∘ A`. If `θ` is a system of theta coordinates of type `D` along `φ` for the sections
`s i`, then `θ ∘ A` is a system of theta coordinates of type `D.pullback A hA` along `φ'` for the
sections `Φ (s i)`. -/
theorem pullback_of_isSectionLift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {K : Submodule ℤ W} {g : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    {φ' : W → (Spec (.of ℂ) ⟶ X')} (h : HasThetaCoordinates M s φ D θ)
    (hΦ : g.IsSectionLift M M' Φ) (A : W →L[ℂ] V) (hA : Set.MapsTo A K L)
    (hφ : ∀ w, φ' w ≫ g = φ (A w)) :
    HasThetaCoordinates M' (Φ ∘ s) φ' (D.pullback A hA) fun w ↦ θ (A w) := by
  have hφ' : (fun w ↦ φ' w ≫ g) = φ ∘ A := funext hφ
  exact comp_isSectionLift hΦ (by rw [hφ']; exact h.pullback A hA)

/-- **Theta coordinates times a nowhere vanishing theta function.** The product of a system of
theta coordinates of type `D` with a nowhere vanishing theta function of type `D'` is a system of
theta coordinates of type `D' + D`. -/
theorem mul (h : HasThetaCoordinates M s φ D θ) {u : V → ℂ} (hu : u ∈ D'.thetaSpace)
    (hu0 : ∀ z, u z ≠ 0) : HasThetaCoordinates M s φ (D' + D) fun z i ↦ u z * θ z i :=
  h.of_forall_eq_mul id hu0 (fun i ↦ D'.mul_mem_thetaSpace_add hu (h.mem_thetaSpace i))
    fun _ _ ↦ rfl

/-- **Theta coordinates of a translate.** Let `θ` be a system of theta coordinates of type `D`
along `φ`, and let `a : V`. The twisted translates
`z ↦ exp (-(B (a, z) + B (a, a) / 2)) * θ (z + a) i` of the coordinates are a system of theta
coordinates, for the same sections, along the translated family `z ↦ φ (z + a)`. Their type is
`D + ofAddChar (D.riemannChar a)`: the form `B` of `D` is unchanged and the semicharacter is
multiplied by `exp (2πi E (a, ·))`, for the Riemann form `E` of `D`. -/
theorem twistedTranslate (h : HasThetaCoordinates M s φ D θ) (a : V) :
    HasThetaCoordinates M s (fun z ↦ φ (z + a))
      (D + AppellHumbertData.ofAddChar (D.riemannChar a))
      fun z i ↦ D.twistedTranslate a (fun w ↦ θ w i) z :=
  h.of_forall_eq_mul (· + a) (fun _ ↦ Complex.exp_ne_zero _)
    (fun i ↦ AppellHumbertData.twistedTranslate_mem_thetaSpace (h.mem_thetaSpace i) a)
    fun z _ ↦ D.twistedTranslate_apply a _ z

/-- **Theta coordinates are unique up to a nowhere vanishing function.** Two systems of theta
coordinates along the same family for the same sections, of any types, differ by a nowhere
vanishing function. -/
theorem exists_eq_mul (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ') :
    ∃ u : V → ℂ, (∀ z, u z ≠ 0) ∧ ∀ z i, θ' z i = u z * θ z i := by
  choose u hu using fun z ↦ (h.isHomogeneousCoordinates z).exists_units_eq_mul
    (h'.isHomogeneousCoordinates z)
  refine ⟨fun z ↦ (Scheme.ΓSpecIso (.of ℂ)).hom (u z), fun z ↦ ?_, fun z i ↦ ?_⟩
  · exact ((u z).isUnit.map (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero
  · have := congrArg (Scheme.ΓSpecIso (.of ℂ)).hom (hu z i)
    simpa only [map_mul, Iso.inv_hom_id_apply] using this

/-- **The multiplier between two systems of theta coordinates is a theta function.** Let `θ` and
`θ'` be systems of theta coordinates of types `D` and `D'` along the same family for the same
sections, and suppose that the `θ_i` have no common zero. Then `θ' = u * θ` for a theta function
`u` of type `D' - D`. -/
theorem exists_mem_thetaSpace_sub_forall_eq_mul (h : HasThetaCoordinates M s φ D θ)
    (h' : HasThetaCoordinates M s φ D' θ') (hθ : ∀ z, ∃ i, θ z i ≠ 0) :
    ∃ u ∈ (D' - D).thetaSpace, ∀ z i, θ' z i = u z * θ z i := by
  obtain ⟨v, -, hv⟩ := h.exists_eq_mul h'
  obtain ⟨u, hu, huθ⟩ := AppellHumbertData.exists_mem_thetaSpace_sub_forall_eq_mul
    h.mem_thetaSpace h'.mem_thetaSpace hθ fun i j z ↦ by rw [hv z j, hv z i]; ring
  exact ⟨u, hu, fun z i ↦ congrFun (huθ i) z⟩

/-- **Theta coordinates without common zero determine the Riemann form and the semicharacter.**
Let `L` be a full lattice in a finite-dimensional space `V`, and let `θ` and `θ'` be systems of
theta coordinates of types `D` and `D'` along the same family for the same sections, such that the
`θ_i` have no common zero. Then `D` and `D'` have the same Riemann form and the same
semicharacter, and `θ' z i = c * exp ((D'.form z z - D.form z z) / 2) * θ z i` for a constant
`c ≠ 0`. The forms `D.form` and `D'.form` themselves may differ. -/
theorem exists_ne_zero_forall_eq_mul_exp_mul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) :
    D.riemannForm = D'.riemannForm ∧ D.semichar = D'.semichar ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ z i, θ' z i = c * Complex.exp ((D'.form z z - D.form z z) / 2) * θ z i := by
  obtain ⟨v, hv0, hv⟩ := h.exists_eq_mul h'
  obtain ⟨hE, hχ, c, hc, hcθ⟩ := AppellHumbertData.exists_ne_zero_forall_eq_mul_exp_mul
    h.mem_thetaSpace h'.mem_thetaSpace hθ
    (fun z ↦ (hθ z).imp fun i hi ↦ hv z i ▸ mul_ne_zero (hv0 z) hi)
    fun i j z ↦ by rw [hv z j, hv z i]; ring
  exact ⟨hE, hχ, c, hc, fun z i ↦ hcθ i z⟩

/-- Over a full lattice in a finite-dimensional space, two systems of theta coordinates along the
same family for the same sections, the first of them, `θ`, without common zero, have types with
the same Riemann form. -/
theorem riemannForm_eq [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) : D.riemannForm = D'.riemannForm :=
  (h.exists_ne_zero_forall_eq_mul_exp_mul h' hθ).1

/-- Over a full lattice in a finite-dimensional space, two systems of theta coordinates along the
same family for the same sections, the first of them, `θ`, without common zero, have types with
the same semicharacter. -/
theorem semichar_eq [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (h' : HasThetaCoordinates M s φ D' θ')
    (hθ : ∀ z, ∃ i, θ z i ≠ 0) : D.semichar = D'.semichar :=
  (h.exists_ne_zero_forall_eq_mul_exp_mul h' hθ).2.1

/-- **Theta coordinates that separate the points have a type with positive Riemann form.** Let `θ`
be a system of theta coordinates of type `D` along `φ`, for a full lattice `L` in a
finite-dimensional space, and let `a : V`. Suppose that the points `φ z` and `φ a` have a common
vector of homogeneous coordinates only for `z ∈ a + L`. Then the Riemann form of `D` is positive.

The hypothesis holds when two complex points of `X` with a common vector of homogeneous
coordinates are equal, as for a projective embedding, and `φ z = φ a` only for `z ∈ a + L`, as
for a homomorphism `φ` with kernel `L`. -/
theorem isPositive [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L]
    (h : HasThetaCoordinates M s φ D θ) (a : V)
    (ha : ∀ z v, (φ a).IsHomogeneousCoordinates M s v → (φ z).IsHomogeneousCoordinates M s v →
      z - a ∈ L) : D.IsPositive := by
  refine AppellHumbertData.isPositive_of_forall_sub_mem h.mem_thetaSpace a fun z c hc hz ↦
    ha z _ ?_ (h.isHomogeneousCoordinates z)
  -- the coordinates `θ z` of `φ z` are a nonzero multiple of the coordinates `θ a` of `φ a`
  simpa only [hz] using h.isHomogeneousCoordinates_mul a hc

section Invertible

variable [SheafOfModules.isInvertible X M]

/-- The point `φ z` lies in the locus where the section `s i` does not vanish exactly when the
theta coordinate `θ_i` does not vanish at `z`. -/
theorem preimage_nonvanishingLocus_eq_top_iff (h : HasThetaCoordinates M s φ D θ) (z : V) (i : ι) :
    φ z ⁻¹ᵁ M.nonvanishingLocus (s i) = ⊤ ↔ θ z i ≠ 0 :=
  (h.isHomogeneousCoordinates z).preimage_nonvanishingLocus_eq_top_iff i

/-- **Theta coordinates of sections without common zero have no common zero.** -/
theorem exists_ne_zero (h : HasThetaCoordinates M s φ D θ)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) (z : V) : ∃ i, θ z i ≠ 0 := by
  obtain ⟨i, hi⟩ := (h.isHomogeneousCoordinates z).exists_isUnit_of_isLocalRing hs
  refine ⟨i, fun h0 ↦ ?_⟩
  rw [h0, map_zero] at hi
  exact not_isUnit_zero hi

end Invertible

end HasThetaCoordinates

end TauCeti.AlgebraicGeometry
