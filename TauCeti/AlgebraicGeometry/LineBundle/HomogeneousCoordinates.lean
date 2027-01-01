/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Homogeneous coordinates of a point for sections of a line bundle

Let `M` be a sheaf of modules on a scheme `X`, for instance a line bundle, with global sections
`s i`, and let `x : T ⟶ X` be a `T`-point of `X`. The sections `s i` have no values at `x`, but
after a trivialization `x^* M ≅ 𝒪_T` they pull back to functions `v i` on `T`. Such a vector `v` is
a vector of *homogeneous coordinates* of `x` for the sections `s`
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`): in the terms of
`AlgebraicGeometry.Scheme.Hom.IsSectionLift`, it is the image of `s` under a lift of `x` from `M` to
the structure sheaf of `T`.

For a line bundle, homogeneous coordinates exist when the pull-back of its class along `x` is
trivial, in particular for points with values in a local ring, and two vectors of homogeneous
coordinates differ by a unit function on `T`. The coordinate `v i` is invertible exactly on the
preimage of the locus where `s i` does not vanish; so if the sections have no common zero, the
coordinates of a point `x : T ⟶ X` with `T` affine generate the unit ideal of the ring of functions
on `T`, and one of them is a unit for a point with values in a local ring. Homogeneous coordinates
are compatible with composition of points and with lifts of morphisms.

A vector `v` of homogeneous coordinates of `x` for the sections `s` comes with a lift of `x` to
the structure sheaf that maps `s` to `v`; a choice of one is the *evaluation* of the global
sections of `M` in the coordinates `v`
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval`). Where `s i` does not vanish, it is
the quotient of a section by `s i`, times `v i`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`: `x.IsHomogeneousCoordinates M s v` says
  that `v` is a vector of homogeneous coordinates of the point `x` for the sections `s` of `M`.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval`: for homogeneous coordinates `v`
  of `x` for the sections `s`, the evaluation `h.eval t` of a global section `t` of `M`, a
  function on `T`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_isHomogeneousCoordinates`,
  `AlgebraicGeometry.Scheme.Hom.exists_isHomogeneousCoordinates_of_isLocalRing`: existence, when
  the class of the line bundle pulls back to the trivial class, and for points with values in a
  local ring.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.isHomogeneousCoordinates`,
  `AlgebraicGeometry.Scheme.Hom.isHomogeneousCoordinates_appTop`: the images of the sections under
  a lift of `x` to the structure sheaf are homogeneous coordinates; for functions, seen as sections
  of the structure sheaf, these are their pull-backs along `x`.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_units_eq_mul`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.units_mul`: homogeneous coordinates are
  unique up to a unit function, and a unit multiple of homogeneous coordinates is one. The lemma
  `isHomogeneousCoordinates_iff_exists_units_eq_mul` of the same namespace combines the two: the
  vectors of homogeneous coordinates are exactly the unit multiples of one of them.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.preimage_nonvanishingLocus`: the preimage
  of the nonvanishing locus of `s i` is the basic open of the coordinate `v i`.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.preimage_nonvanishingLocus_eq_top_iff`:
  a point with values in a field maps into the nonvanishing locus of `s i` exactly when its
  coordinate `v i` is not zero.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.span_range_eq_top`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_isUnit`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_isUnit_of_isLocalRing`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.ΓSpecIso_hom_comp_ne_zero`: for
  sections without common zero, the coordinates of a point on an affine scheme generate the unit
  ideal, so for a point with values in a nontrivial ring they are not all zero; and one of them is
  a unit when the ring of functions is local, in particular for a point with values in a local ring.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.ΓSpecIso_hom_comp_ne_zero_iff`: the
  coordinates of a point with values in a field are not all zero exactly when the point does not map
  to a common zero of the sections.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_normalized_of_field`: for sections
  without common zero, a point with values in a field has coordinates that are each zero or a unit,
  one of them `1`, using `AlgebraicGeometry.Scheme.ΓSpec_eq_zero_or_isUnit` (every global function
  on the spectrum of a field is zero or a unit).
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.isSectionLift_eval`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_section`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_mul_apply`: the evaluation is a lift
  of the point to the structure sheaf that maps `s i` to `v i`, and it is the quotient by the
  sections `s i`, times `v i`, in every lift of the point.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_add`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_smul`: the evaluation is additive,
  and maps `r • t` to the pull-back of the function `r` along the point times the evaluation of
  `t`.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_base_smul`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_sum_smul`: for a point of a scheme
  over `Spec R` with values in `R`, the evaluation is linear over `R`, and the evaluation of a
  combination of the sections `s i` with coefficients in `R` is the same combination of the
  coordinates.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_units_eval_apply_eq_mul`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.preimage_nonvanishingLocus_eval`:
  the evaluation is compatible with a lift of a morphism up to a unit function, and the preimage
  of the nonvanishing locus of a section is the locus where its evaluation is invertible.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.comp`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.of_isSectionLift`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.comp_sections`: compatibility with
  composition of points, with a lift of a morphism `f : X' ⟶ X`, and with the choice of a
  subfamily of the sections.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.apply_eq_appLE_mul`: if the point maps
  into an open `U` on which `s j = r • s i` for a function `r` on `U`, then `v j` is `v i` times
  the pull-back of `r`; so quotients of homogeneous coordinates are values of functions.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.tensorObj`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.tensorPow`: the products `v i * w j` of
  homogeneous coordinates for sections of `M` and of `N` are homogeneous coordinates for the
  products `s i ⊗ t j` of the sections, which are sections of `M ⊗ N`, and the powers `v i ^ n`
  are homogeneous coordinates for the tensor powers of the sections.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.isHomogeneousCoordinates_comp_iff`, with
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.comp_isSectionLift`: for a lift `Φ` of
  `f : X' ⟶ X`, the homogeneous coordinates of a point `x'` of `X'` for the sections `Φ (s i)` are
  the homogeneous coordinates of the point `x' ≫ f` of `X` for the sections `s i`.
* `AlgebraicGeometry.Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff`,
  `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_units_sumElim`: homogeneous
  coordinates do not change under an isomorphism of the sheaf, and vectors of homogeneous
  coordinates for two families of sections of one sheaf become, after one of them is multiplied
  by a unit function, homogeneous coordinates for the two families together.

## References

* R. Hartshorne, *Algebraic Geometry*, II.7, for sections of line bundles and morphisms to
  projective space.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {T T' X X' : Scheme.{u}} {ι : Type*}

/-- **Homogeneous coordinates of a point.** For a point `x : T ⟶ X`, a sheaf of modules `M` on `X`
with global sections `s i`, and functions `v i` on `T`: `v` is a vector of homogeneous coordinates
of `x` for `s` if some lift of `x` from `M` to the structure sheaf of `T`, that is pull-back of
sections along `x` followed by an isomorphism `x^* M ≅ 𝒪_T`, maps each `s i` to `v i`. -/
def IsHomogeneousCoordinates (x : T ⟶ X) (M : X.Modules) (s : ι → Γ(M, ⊤)) (v : ι → Γ(T, ⊤)) :
    Prop :=
  ∃ Φ : Γ(M, ⊤) → Γ(𝟙_ T.Modules, ⊤), x.IsSectionLift M (𝟙_ T.Modules) Φ ∧ ∀ i, Φ (s i) = v i

/-- A vector of functions is a vector of homogeneous coordinates of `x` exactly when some lift of
`x` to the structure sheaf maps the sections to it. -/
theorem isHomogeneousCoordinates_iff {x : T ⟶ X} {M : X.Modules} {s : ι → Γ(M, ⊤)}
    {v : ι → Γ(T, ⊤)} :
    x.IsHomogeneousCoordinates M s v ↔
      ∃ Φ : Γ(M, ⊤) → Γ(𝟙_ T.Modules, ⊤), x.IsSectionLift M (𝟙_ T.Modules) Φ ∧
        ∀ i, Φ (s i) = v i :=
  Iff.rfl

/-- The images of the sections under a lift of `x` to the structure sheaf of `T` are homogeneous
coordinates of `x`. -/
theorem IsSectionLift.isHomogeneousCoordinates {x : T ⟶ X} {M : X.Modules}
    {Φ : Γ(M, ⊤) → Γ(𝟙_ T.Modules, ⊤)} (hΦ : x.IsSectionLift M (𝟙_ T.Modules) Φ)
    (s : ι → Γ(M, ⊤)) : x.IsHomogeneousCoordinates M s fun i ↦ Φ (s i) :=
  ⟨Φ, hΦ, fun _ ↦ rfl⟩

/-- For global functions `s i`, seen as sections of the structure sheaf, their pull-backs along a
point `x` are homogeneous coordinates of `x`. -/
theorem isHomogeneousCoordinates_appTop (x : T ⟶ X) (s : ι → Γ(X, ⊤)) :
    x.IsHomogeneousCoordinates (𝟙_ X.Modules) s fun i ↦ x.appTop (s i) :=
  (isSectionLift_appTop x).isHomogeneousCoordinates s

/-- **Existence of homogeneous coordinates.** If the class of a line bundle `L` pulls back to the
trivial class along a point `x`, every family of sections of `L` has homogeneous coordinates at
`x`. -/
theorem exists_isHomogeneousCoordinates (x : T ⟶ X) (L : InvertibleSheaf X)
    (hL : LineBundleClass.pullback x (LineBundleClass.mk L) = 1) (s : ι → Γ(L.obj, ⊤)) :
    ∃ v, x.IsHomogeneousCoordinates L.obj s v := by
  obtain ⟨Φ, hΦ⟩ := (exists_isSectionLift_iff (L' := 𝟙_ (InvertibleSheaf T))).2
    ((LineBundleClass.mk_tensorUnit T).trans hL.symm)
  exact ⟨_, hΦ.isHomogeneousCoordinates s⟩

/-- A family of sections of a line bundle has homogeneous coordinates at every point with values
in a local ring. -/
theorem exists_isHomogeneousCoordinates_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R]
    (x : Spec (.of R) ⟶ X) (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) :
    ∃ v, x.IsHomogeneousCoordinates L.obj s v :=
  exists_isHomogeneousCoordinates x L (Subsingleton.elim _ _) s

namespace IsHomogeneousCoordinates

variable {x : T ⟶ X} {M : X.Modules} {s : ι → Γ(M, ⊤)} {v v' : ι → Γ(T, ⊤)}

/-- A unit multiple of a vector of homogeneous coordinates is a vector of homogeneous
coordinates. -/
theorem units_mul (h : x.IsHomogeneousCoordinates M s v) (u : Γ(T, ⊤)ˣ) :
    x.IsHomogeneousCoordinates M s fun i ↦ u * v i := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  refine ⟨_, hΦ.units_smul u, fun i ↦ ?_⟩
  rw [Scheme.Modules.unit_smul_eq_mul, hv]

/-- **Homogeneous coordinates are unique up to a unit.** Two vectors of homogeneous coordinates of
a point for the same sections differ by a unit function. -/
theorem exists_units_eq_mul (h : x.IsHomogeneousCoordinates M s v)
    (h' : x.IsHomogeneousCoordinates M s v') : ∃ u : Γ(T, ⊤)ˣ, ∀ i, v' i = u * v i := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  obtain ⟨Ψ, hΨ, hv'⟩ := h'
  obtain ⟨u, hu⟩ := hΦ.exists_units_eq_mul hΨ
  exact ⟨u, fun i ↦ by rw [← hv', hu, hv]⟩

/-- Given a vector `v` of homogeneous coordinates of a point, the vectors of homogeneous
coordinates of the point for the same sections are the multiples of `v` by the unit functions. -/
theorem isHomogeneousCoordinates_iff_exists_units_eq_mul (h : x.IsHomogeneousCoordinates M s v) :
    x.IsHomogeneousCoordinates M s v' ↔ ∃ u : Γ(T, ⊤)ˣ, ∀ i, v' i = u * v i := by
  refine ⟨h.exists_units_eq_mul, ?_⟩
  rintro ⟨u, hu⟩
  obtain rfl : v' = _ := funext hu
  exact h.units_mul u

/-- Homogeneous coordinates of `x` are homogeneous coordinates of `y ≫ x` after pull-back of
functions along `y`. -/
theorem comp (h : x.IsHomogeneousCoordinates M s v) (y : T' ⟶ T) :
    (y ≫ x).IsHomogeneousCoordinates M s fun i ↦ y.appTop (v i) := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  exact ⟨_, hΦ.comp (isSectionLift_appTop y), fun i ↦ congrArg y.appTop (hv i)⟩

/-- For a lift `Φ` of a morphism `f : X' ⟶ X`, homogeneous coordinates of a point `x'` of `X'` for
the sections `Φ (s i)` are homogeneous coordinates of the point `x' ≫ f` of `X` for the sections
`s i`. -/
theorem of_isSectionLift {f : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) {x' : T ⟶ X'}
    (h : x'.IsHomogeneousCoordinates M' (Φ ∘ s) v) :
    (x' ≫ f).IsHomogeneousCoordinates M s v := by
  obtain ⟨Ψ, hΨ, hv⟩ := h
  exact ⟨Ψ ∘ Φ, hΦ.comp hΨ, hv⟩

/-- For a lift `Φ` of a morphism `f : X' ⟶ X`, homogeneous coordinates of the point `x' ≫ f` of
`X` for the sections `s i` are homogeneous coordinates of the point `x'` of `X'` for the sections
`Φ (s i)`. -/
theorem comp_isSectionLift {f : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)}
    (hΦ : f.IsSectionLift M M' Φ) {x' : T ⟶ X'}
    (h : (x' ≫ f).IsHomogeneousCoordinates M s v) :
    x'.IsHomogeneousCoordinates M' (Φ ∘ s) v := by
  obtain ⟨Θ, hΘ, hv⟩ := h
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_isSectionLift_comp_eq hΘ
  exact ⟨Ψ, hΨ, fun i ↦ (hΨΦ (s i)).trans (hv i)⟩

/-- **Homogeneous coordinates and lifts of morphisms.** For a lift `Φ` of a morphism
`f : X' ⟶ X`, a vector is a vector of homogeneous coordinates of a point `x'` of `X'` for the
sections `Φ (s i)` exactly when it is one of the point `x' ≫ f` of `X` for the sections `s i`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.IsSectionLift.isHomogeneousCoordinates_comp_iff
    {f : X' ⟶ X} {M' : X'.Modules} {Φ : Γ(M, ⊤) → Γ(M', ⊤)} (hΦ : f.IsSectionLift M M' Φ)
    {x' : T ⟶ X'} :
    x'.IsHomogeneousCoordinates M' (Φ ∘ s) v ↔ (x' ≫ f).IsHomogeneousCoordinates M s v :=
  ⟨of_isSectionLift hΦ, comp_isSectionLift hΦ⟩

/-- **Homogeneous coordinates and isomorphisms of sheaves.** For an isomorphism `e : M ≅ N` of
sheaves of modules on `X`, a vector is a vector of homogeneous coordinates of a point for the
images under `e` of the sections `s i` of `M` exactly when it is one for the sections `s i`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff
    {N : X.Modules} (e : M ≅ N) :
    x.IsHomogeneousCoordinates N (fun i ↦ e.hom.app ⊤ (s i)) v ↔
      x.IsHomogeneousCoordinates M s v :=
  (((isSectionLift_id M).comp_iso e).isHomogeneousCoordinates_comp_iff (s := s) (x' := x)).trans
    (by rw [Category.comp_id])

/-- Homogeneous coordinates of a point for a family of sections restrict to homogeneous
coordinates for each of its subfamilies, and more generally for each reindexing of the family. -/
theorem comp_sections {ι' : Type*} (h : x.IsHomogeneousCoordinates M s v) (e : ι' → ι) :
    x.IsHomogeneousCoordinates M (s ∘ e) (v ∘ e) := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  exact ⟨Φ, hΦ, fun i ↦ hv (e i)⟩

/-- **Quotients of homogeneous coordinates are values of functions.** Let `v` be a vector of
homogeneous coordinates of a point `x` that maps into an open `U` of `X`. If `s j = r • s i` on
`U` for a function `r` on `U`, then `v j` is `v i` multiplied by the pull-back of `r` along `x`. -/
theorem apply_eq_appLE_mul (h : x.IsHomogeneousCoordinates M s v) {U : X.Opens}
    (hU : ⊤ ≤ x ⁻¹ᵁ U) {r : Γ(X, U)} {i j : ι}
    (hr : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s j) =
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i)) :
    v j = x.appLE U ⊤ hU r * v i := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  rw [← hv, ← hv, hΦ.apply_eq_appLE_smul hU hr, Scheme.Modules.unit_smul_eq_mul]

/-- **Homogeneous coordinates of two families of sections.** If `v` and `w` are vectors of
homogeneous coordinates of a point for two families of sections `s i` and `t j` of the same sheaf,
then for some unit function `u` the vectors `v` and `u * w` together are homogeneous coordinates
of the point for the two families together. -/
theorem exists_units_sumElim {κ : Type*} {t : κ → Γ(M, ⊤)} {w : κ → Γ(T, ⊤)}
    (h : x.IsHomogeneousCoordinates M s v) (h' : x.IsHomogeneousCoordinates M t w) :
    ∃ u : Γ(T, ⊤)ˣ,
      x.IsHomogeneousCoordinates M (Sum.elim s t) (Sum.elim v fun j ↦ u * w j) := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  obtain ⟨u, hu⟩ := h'.exists_units_eq_mul (hΦ.isHomogeneousCoordinates t)
  exact ⟨u, Φ, hΦ, by rintro (i | j); exacts [hv i, hu j]⟩

/-- **Homogeneous coordinates of products of sections.** If `v` and `w` are vectors of homogeneous
coordinates of a point `x` for sections `s i` of `M` and `t j` of `N`, then the products
`v i * w j` are homogeneous coordinates of `x` for the products `s i ⊗ t j`, which are sections of
`M ⊗ N`. -/
theorem tensorObj {κ : Type*} {N : X.Modules} {t : κ → Γ(N, ⊤)} {w : κ → Γ(T, ⊤)}
    (h : x.IsHomogeneousCoordinates M s v) (h' : x.IsHomogeneousCoordinates N t w) :
    x.IsHomogeneousCoordinates (M ⊗ N)
      (fun p : ι × κ ↦ Scheme.Modules.tmulRight M (t p.2) (s p.1)) fun p ↦ v p.1 * w p.2 := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  obtain ⟨Ψ, hΨ, hw⟩ := h'
  obtain ⟨Θ, hΘ, hΘst⟩ := hΦ.exists_isSectionLift_tensorObj_unit hΨ
  exact ⟨Θ, hΘ, fun p ↦ by rw [hΘst, hv, hw]⟩

/-- **Homogeneous coordinates of products of sections.** If `v` is a vector of homogeneous
coordinates of a point for the sections `s i`, the products `∏ a, v (e a)` are homogeneous
coordinates of the point for the products of the sections `s (e a)`, which are sections of the
tensor power `Mᵐ`. -/
theorem tensorPowProdSection (h : x.IsHomogeneousCoordinates M s v) (m : ℕ) :
    x.IsHomogeneousCoordinates (TauCeti.tensorPow M m)
      (fun e : Fin m → ι ↦ Scheme.Modules.tensorPowProdSection (s ∘ e))
      fun e ↦ ∏ a, v (e a) := by
  induction m with
  | zero =>
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, map_one,
      Scheme.Modules.tensorPowProdSection_zero] using
      isHomogeneousCoordinates_appTop x fun _ : Fin 0 → ι ↦ (1 : Γ(X, ⊤))
  | succ m ih =>
    -- `tensorPow M (m + 1)` is reducibly `M ⊗ tensorPow M m`.
    have := (h.tensorObj ih).comp_sections fun e : Fin (m + 1) → ι ↦ (e 0, Fin.tail e)
    simpa only [Fin.prod_univ_succ, Function.comp_def, Scheme.Modules.tensorPowProdSection_succ,
      Fin.tail_def] using this

/-- **Homogeneous coordinates of tensor powers of sections.** If `v` is a vector of homogeneous
coordinates of a point `x` for sections `s i` of `M`, then the powers `v i ^ n` are homogeneous
coordinates of `x` for the tensor powers `(s i)ⁿ`, which are sections of the tensor power
`TauCeti.tensorPow M n`. These are the constant families of `tensorPowProdSection`. -/
theorem tensorPow (h : x.IsHomogeneousCoordinates M s v) (n : ℕ) :
    x.IsHomogeneousCoordinates (TauCeti.tensorPow M n)
      (fun i ↦ Scheme.Modules.tensorPowSection (s i) n) fun i ↦ v i ^ n := by
  -- `(s i)ⁿ` is the product of the constant family `fun _ : Fin n ↦ s i`.
  simpa only [Function.comp_def, Scheme.Modules.tensorPowProdSection_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using
    (h.tensorPowProdSection n).comp_sections fun i (_ : Fin n) ↦ i

section Invertible

variable [SheafOfModules.isInvertible X M]

/-- The preimage under a point `x` of the locus where the section `s i` does not vanish is the
locus where the homogeneous coordinate `v i` is invertible. -/
theorem preimage_nonvanishingLocus (h : x.IsHomogeneousCoordinates M s v) (i : ι) :
    x ⁻¹ᵁ M.nonvanishingLocus (s i) = T.basicOpen (v i) := by
  obtain ⟨Φ, hΦ, hv⟩ := h
  rw [← hΦ.nonvanishingLocus_apply, hv]
  exact Scheme.Modules.nonvanishingLocus_unit (v i)

/-- A point with values in a field maps into the locus where `s i` does not vanish exactly when
its homogeneous coordinate `v i` is not zero. -/
theorem preimage_nonvanishingLocus_eq_top_iff {K : Type u} [Field K] {x : Spec (.of K) ⟶ X}
    {v : ι → K} (h : x.IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (v i))
    (i : ι) : x ⁻¹ᵁ M.nonvanishingLocus (s i) = ⊤ ↔ v i ≠ 0 := by
  rw [h.preimage_nonvanishingLocus i]
  refine ⟨fun h1 h0 ↦ ?_, fun h0 ↦ Scheme.basicOpen_of_isUnit _ ((IsUnit.mk0 _ h0).map _)⟩
  rw [h0, map_zero, Scheme.basicOpen_zero] at h1
  exact bot_ne_top h1

/-- The homogeneous coordinates of a point with values in a field `K` are not all zero in `K` exactly
when one of the sections does not vanish at the image of the point of `Spec K`. -/
theorem ΓSpecIso_hom_comp_ne_zero_iff {K : Type u} [Field K] {x : Spec (.of K) ⟶ X}
    {v : ι → Γ(Spec (.of K), ⊤)} (h : x.IsHomogeneousCoordinates M s v) :
    (fun i ↦ (Scheme.ΓSpecIso (.of K)).hom (v i)) ≠ 0 ↔
      ∃ i, x (IsLocalRing.closedPoint K) ∈ M.nonvanishingLocus (s i) := by
  have h' : x.IsHomogeneousCoordinates M s fun i ↦
      (Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom (v i)) := by simpa using h
  refine Function.ne_iff.trans (exists_congr fun i ↦ ?_)
  rw [Pi.zero_apply, ← h'.preimage_nonvanishingLocus_eq_top_iff i]
  exact ⟨fun hi ↦ Scheme.Hom.mem_preimage.mp (hi ▸ TopologicalSpace.Opens.mem_top _),
    fun hi ↦ Scheme.preimage_eq_top_of_closedPoint_mem _ hi⟩

/-- If the sections have no common zero, the loci where the homogeneous coordinates of a point
`x : T ⟶ X` are invertible cover `T`. -/
theorem iSup_basicOpen_eq_top (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) : ⨆ i, T.basicOpen (v i) = ⊤ := by
  simp_rw [← h.preimage_nonvanishingLocus]
  rw [← Scheme.Hom.preimage_iSup, hs, Scheme.Hom.preimage_top]

/-- If the sections have no common zero, the homogeneous coordinates of a point `x : T ⟶ X` with
`T` affine generate the unit ideal of the ring of functions on `T`. -/
theorem span_range_eq_top [IsAffine T] (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) : Ideal.span (Set.range v) = ⊤ := by
  rw [← (isAffineOpen_top T).iSup_basicOpen_eq_self_iff, iSup_range']
  exact h.iSup_basicOpen_eq_top hs

/-- If the sections have no common zero, one of the homogeneous coordinates of a point
`x : T ⟶ X`, with `T` affine and its ring of functions local, is a unit. -/
theorem exists_isUnit [IsAffine T] [IsLocalRing Γ(T, ⊤)] (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) : ∃ i, IsUnit (v i) := by
  by_contra! hv
  refine (IsLocalRing.maximalIdeal.isMaximal Γ(T, ⊤)).ne_top (top_le_iff.1 ?_)
  rw [← h.span_range_eq_top hs, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact hv i

/-- If the sections have no common zero, one of the homogeneous coordinates of a point with values
in a local ring is a unit. -/
theorem exists_isUnit_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R]
    {x : Spec (.of R) ⟶ X} {v : ι → Γ(Spec (.of R), ⊤)} (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) : ∃ i, IsUnit (v i) :=
  have : IsLocalRing Γ(Spec (.of R), ⊤) :=
    .of_surjective' _ (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.surjective
  h.exists_isUnit hs

/-- If the sections have no common zero, the homogeneous coordinates of a point with values in a
nontrivial ring `R`, for instance a field, are not all zero in `R`. -/
theorem ΓSpecIso_hom_comp_ne_zero {R : Type u} [CommRing R] [Nontrivial R]
    {x : Spec (.of R) ⟶ X} {v : ι → Γ(Spec (.of R), ⊤)} (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) :
    (fun i ↦ (Scheme.ΓSpecIso (.of R)).hom (v i)) ≠ 0 := by
  intro h0
  have hv : v = 0 := funext fun i ↦ by
    simpa using congrArg (Scheme.ΓSpecIso (.of R)).inv (congrFun h0 i)
  have : Nontrivial Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.nontrivial
  refine bot_ne_top (α := Ideal Γ(Spec (.of R), ⊤)) ?_
  rw [← h.span_range_eq_top hs, eq_comm, Ideal.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  exact congrFun hv i

/-- **Normalized coordinates at a point with values in a field.** If the sections have no common
zero, a point with values in a field has homogeneous coordinates that are each zero or a unit,
with one of them equal to `1`: divide by a coordinate that is a unit. -/
theorem exists_normalized_of_field {K : Type u} [Field K] {x : Spec (.of K) ⟶ X}
    {v : ι → Γ(Spec (.of K), ⊤)} (h : x.IsHomogeneousCoordinates M s v)
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤) :
    ∃ (w : ι → Γ(Spec (.of K), ⊤)) (i : ι), x.IsHomogeneousCoordinates M s w ∧ w i = 1 ∧
      ∀ j, w j = 0 ∨ IsUnit (w j) := by
  obtain ⟨i, hi⟩ := h.exists_isUnit_of_isLocalRing hs
  exact ⟨_, i, h.units_mul hi.unit⁻¹, hi.val_inv_mul, fun _ ↦ Scheme.ΓSpec_eq_zero_or_isUnit _⟩

end Invertible

section Eval

/-- **Evaluation of sections in homogeneous coordinates.** For a vector `v` of homogeneous
coordinates of a point `x : T ⟶ X` for the sections `s`, a lift of `x` to the structure sheaf of
`T` that maps each `s i` to `v i`, chosen once and for all: it assigns a function on `T` to every
global section of `M`. When one of the `v i` is a unit, it does not depend on the choice
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.eval_mul_apply`). -/
noncomputable def eval (h : x.IsHomogeneousCoordinates M s v) : Γ(M, ⊤) → Γ(T, ⊤) :=
  (isHomogeneousCoordinates_iff.1 h).choose

/-- The evaluation in homogeneous coordinates is a lift of the point to the structure sheaf. -/
theorem isSectionLift_eval (h : x.IsHomogeneousCoordinates M s v) :
    x.IsSectionLift M (𝟙_ T.Modules) h.eval :=
  (isHomogeneousCoordinates_iff.1 h).choose_spec.1

/-- The evaluation in the homogeneous coordinates `v` maps the section `s i` to `v i`. -/
@[simp]
theorem eval_section (h : x.IsHomogeneousCoordinates M s v) (i : ι) : h.eval (s i) = v i :=
  (isHomogeneousCoordinates_iff.1 h).choose_spec.2 i

/-- The evaluation in homogeneous coordinates is additive. -/
@[simp]
theorem eval_add (h : x.IsHomogeneousCoordinates M s v) (t t' : Γ(M, ⊤)) :
    h.eval (t + t') = h.eval t + h.eval t' :=
  h.isSectionLift_eval.map_add t t'

/-- The evaluation in homogeneous coordinates maps the zero section to zero. -/
@[simp]
theorem eval_zero (h : x.IsHomogeneousCoordinates M s v) : h.eval 0 = 0 :=
  h.isSectionLift_eval.map_zero

/-- The evaluation in homogeneous coordinates of the product `r • t` of a section with a global
function `r` on `X` is the pull-back of `r` along the point times the evaluation of `t`. -/
theorem eval_smul (h : x.IsHomogeneousCoordinates M s v) (r : Γ(X, ⊤)) (t : Γ(M, ⊤)) :
    h.eval (r • t) = x.appTop r * h.eval t :=
  h.isSectionLift_eval.map_smul_eq_mul r t

/-- The evaluation in homogeneous coordinates maps a finite sum of sections to the sum of their
evaluations. -/
@[simp]
theorem eval_sum {κ : Type*} (h : x.IsHomogeneousCoordinates M s v) (S : Finset κ)
    (t : κ → Γ(M, ⊤)) : h.eval (∑ j ∈ S, t j) = ∑ j ∈ S, h.eval (t j) :=
  map_sum (AddMonoidHom.mk' h.eval h.eval_add) t S

/-- **The evaluation is linear over the base ring.** At a point `y` of a scheme over `Spec R` with
values in `R`, the evaluation in homogeneous coordinates of the product of a section `t` with the
constant function `r : R` is `r` times the evaluation of `t`. -/
theorem eval_base_smul {R : CommRingCat.{u}} {p : X ⟶ Spec R} {y : Spec R ⟶ X}
    {v : ι → Γ(Spec R, ⊤)} (h : y.IsHomogeneousCoordinates M s v) (hy : y ≫ p = 𝟙 _) (r : R)
    (t : Γ(M, ⊤)) :
    h.eval (((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom r • t) =
      (Scheme.ΓSpecIso R).inv r * h.eval t := by
  have hc : (Scheme.ΓSpecIso R).inv ≫ p.appTop ≫ y.appTop = (Scheme.ΓSpecIso R).inv := by
    rw [← Scheme.Hom.comp_appTop, hy, Scheme.Hom.id_appTop, Category.comp_id]
  rw [eval_smul]
  congr 1
  simpa using ConcreteCategory.congr_hom hc r

/-- **Evaluation of a combination of the sections over the base ring.** If a point `y` of a scheme
over `Spec R` with values in `R` has homogeneous coordinates `θ` for the sections `s i`, the
evaluation at `y` of `∑ i, μ i • s i` is `∑ i, μ i * θ i`. -/
theorem eval_sum_smul [Fintype ι] {R : CommRingCat.{u}} {p : X ⟶ Spec R} {y : Spec R ⟶ X}
    {θ : ι → R} (h : y.IsHomogeneousCoordinates M s fun i ↦ (Scheme.ΓSpecIso R).inv (θ i))
    (hy : y ≫ p = 𝟙 _) (μ : ι → R) :
    h.eval (∑ i, ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom (μ i) • s i) =
      (Scheme.ΓSpecIso R).inv (∑ i, μ i * θ i) := by
  simp only [eval_sum, h.eval_base_smul hy, eval_section, map_sum, map_mul]

/-- The evaluations of any family of sections are homogeneous coordinates of the point for that
family. -/
theorem isHomogeneousCoordinates_eval {κ : Type*} (h : x.IsHomogeneousCoordinates M s v)
    (t : κ → Γ(M, ⊤)) : x.IsHomogeneousCoordinates M t fun j ↦ h.eval (t j) :=
  h.isSectionLift_eval.isHomogeneousCoordinates t

/-- **The evaluation is the quotient by the coordinates, times `v`.** For every lift `Ψ` of the
point to the structure sheaf, the evaluation `h.eval t` of a section `t` satisfies
`h.eval t * Ψ (s i) = v i * Ψ t`: where `Ψ (s i)` is invertible, it is `v i` times the quotient of
`Ψ t` by `Ψ (s i)`. -/
theorem eval_mul_apply (h : x.IsHomogeneousCoordinates M s v) {Ψ : Γ(M, ⊤) → Γ(T, ⊤)}
    (hΨ : x.IsSectionLift M (𝟙_ T.Modules) Ψ) (t : Γ(M, ⊤)) (i : ι) :
    h.eval t * Ψ (s i) = v i * Ψ t := by
  obtain ⟨u, hu⟩ := h.isSectionLift_eval.exists_units_eq_mul hΨ
  rw [hu, hu, eval_section]
  ring

/-- **Evaluation and lifts of morphisms.** Let `Λ` be a lift of a morphism `f : X' ⟶ X` from `M`
to `M'`, and `x'` a point of `X'` with image `y` in `X`. Then the evaluation of the sections
`Λ t` in homogeneous coordinates of `x'` is the evaluation of the sections `t` in homogeneous
coordinates of `y`, up to a unit function that does not depend on `t`. -/
theorem exists_units_eval_apply_eq_mul {f : X' ⟶ X} {M' : X'.Modules}
    {Λ : Γ(M, ⊤) → Γ(M', ⊤)} (hΛ : f.IsSectionLift M M' Λ) {x' : T ⟶ X'} {y : T ⟶ X}
    (hy : x' ≫ f = y) {ι' : Type*} {s' : ι' → Γ(M', ⊤)} {v' : ι' → Γ(T, ⊤)}
    (h : y.IsHomogeneousCoordinates M s v) (h' : x'.IsHomogeneousCoordinates M' s' v') :
    ∃ u : Γ(T, ⊤)ˣ, ∀ t, h'.eval (Λ t) = u * h.eval t := by
  subst hy
  exact h.isSectionLift_eval.exists_units_eq_mul (hΛ.comp h'.isSectionLift_eval)

/-- The preimage under a point `x` of the locus where a section `t` does not vanish is the locus
where its evaluation in homogeneous coordinates of `x` is invertible. -/
theorem preimage_nonvanishingLocus_eval [SheafOfModules.isInvertible X M]
    (h : x.IsHomogeneousCoordinates M s v) (t : Γ(M, ⊤)) :
    x ⁻¹ᵁ M.nonvanishingLocus t = T.basicOpen (h.eval t) :=
  (h.isHomogeneousCoordinates_eval fun _ : Unit ↦ t).preimage_nonvanishingLocus ()

end Eval

end IsHomogeneousCoordinates

end AlgebraicGeometry.Scheme.Hom
