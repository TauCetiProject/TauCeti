/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import Mathlib.AlgebraicGeometry.Gluing
import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike.Coefficient
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Homomorphisms between diagonalizable group schemes

For finitely generated abelian groups `M` and `N` and a scheme `S`, every homomorphism
`φ : N →+ M` induces `D(φ) : D_S(M) ⟶ D_S(N)`. Over a connected base, these are all the
homomorphisms of group schemes, and distinct `φ` induce distinct `D(φ)`: `φ ↦ D(φ)` is a
bijection from `N →+ M` onto the homomorphisms `D_S(M) ⟶ D_S(N)`. For instance the
endomorphisms of `𝔾_m = D_S(ℤ)` over a connected base are the power maps `t ↦ tⁿ`.

Both hypotheses are needed. Over the empty scheme there is a single homomorphism, while `N →+ M`
may have many elements, so nonemptiness is needed for injectivity in general. Over a disconnected
base such as `Spec (k × k)`, a homomorphism may be `D(φ)` over one component and `D(ψ)` over the
other. Over an arbitrary base, the homomorphisms `D_S(M) ⟶ D_S(N)` correspond exactly to the
locally constant functions `g : S → Hom(N, M)`, the homomorphism attached to `g` being `D(g s)`
over the fibre of `g` through `s`. So over `Spec (k × k)` the endomorphisms of `𝔾_m` form `ℤ²`,
and over a connected base the locally constant functions are the constants `φ`, which give
`D(φ)`.

Injectivity is checked on the fibre at a point, where it is the faithfulness of
`TauCeti.DiagonalizableGroup.schemeFunctor` over a field. For surjectivity, a homomorphism
`f : D_S(M) ⟶ D_S(N)` restricted to an affine open `Spec R` of `S` is the spectrum of a morphism of
Hopf algebras `R[N] ⟶ R[M]`. By `TauCeti.MonoidAlgebra.exists_smul_bialgHom_single_eq`, every
point of `Spec R` has a basic open neighbourhood `D(r)` over which this morphism is induced by a
homomorphism `φ : N →+ M`, so that `f` agrees with `D(φ)` after base change to `Spec R[1/r]`. Two
such neighbourhoods that meet give the same `φ`, by injectivity over their nonempty
intersection. So the resulting function `S → Hom(N, M)` is locally constant. Conversely, a locally
constant `g` gives a morphism which is `D(a)` on the preimage in `D_S(M)` of the fibre of `g`
over `a`, since `D_S(M)` is the coproduct of these clopen subschemes
(`LocallyConstant.isIso_sigmaDesc_fiberClopens`). This morphism is a homomorphism because it is
one after base change to each fibre of `g`
(`AlgebraicGeometry.Scheme.OpenCover.isMonHom_of_pullback_map_eq`). The two constructions are
inverse, as homomorphisms agreeing on an open cover of `S` are equal. The correspondence commutes
with base change along any `t : T ⟶ S`: on underlying schemes, this is checked on the preimage
in `D_T(M)` of each fibre of `g ∘ t`, which maps into the preimage in `D_S(M)` of the
corresponding fibre of `g`.

## Main declarations

* `TauCeti.GroupScheme.diagonalizableMap_injective` and `diagonalizableMap_inj`: over a nonempty
  base, `φ ↦ D(φ)` is injective.
* `TauCeti.GroupScheme.diagonalizableMapLocallyConstantEquiv`: over an arbitrary base, the
  homomorphisms `D_S(M) ⟶ D_S(N)` are equivalent to the locally constant functions
  `S → Hom(N, M)`, characterized by
  `TauCeti.GroupScheme.mapGrp_map_diagonalizableMapLocallyConstantEquiv` and
  `TauCeti.GroupScheme.diagonalizableMapLocallyConstantEquiv_symm_apply_eq_iff`, sending constant
  functions to the `D(φ)` (`diagonalizableMapLocallyConstantEquiv_const`) and pointwise
  composition to composition (`diagonalizableMapLocallyConstantEquiv_comp`,
  `diagonalizableMapLocallyConstantEquiv_symm_comp`), and compatible with base change along any
  `t : T ⟶ S` (`diagonalizableMapLocallyConstantEquiv_comap`,
  `diagonalizableMapLocallyConstantEquiv_symm_comap`).
* `TauCeti.GroupScheme.diagonalizableMap_surjective`: over a preconnected base, every
  homomorphism `D_S(M) ⟶ D_S(N)` is `D(φ)` for some `φ : N →+ M`.
* `TauCeti.GroupScheme.diagonalizableMap_bijective`: over a connected base, `φ ↦ D(φ)` is a
  bijection, packaged as the equivalence `TauCeti.GroupScheme.diagonalizableMapEquiv`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. VIII, 1.5 and 1.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {M N : Type u} [AddCommGroup M] [AddGroup.FG M] [AddCommGroup N]
  [AddGroup.FG N]

variable (S) in
/-- **Over a nonempty base, `φ ↦ D(φ)` is injective**: distinct homomorphisms `N →+ M` induce
distinct homomorphisms `D_S(M) ⟶ D_S(N)`. Over the empty scheme every `D(φ)` is the unique
homomorphism, so nonemptiness is needed. -/
@[grind inj]
theorem diagonalizableMap_injective [Nonempty S] :
    Function.Injective (diagonalizableMap S : (N →+ M) → _) := by
  intro φ ψ h
  obtain ⟨s⟩ := ‹Nonempty S›
  have := diagonalizableFiberIso_hom_naturality (M := M) (N := N) s φ
  rw [h, diagonalizableFiberIso_hom_naturality, cancel_epi,
    DiagonalizableGroup.groupSchemeMap_inj] at this
  exact AddMonoidHom.toMultiplicative.injective (congrArg (fun f ↦ f.hom.hom) this).symm

variable (S) in
/-- Over a nonempty base, `D(φ) = D(ψ)` exactly when `φ = ψ`. -/
@[simp]
theorem diagonalizableMap_inj [Nonempty S] {φ ψ : N →+ M} :
    diagonalizableMap S φ = diagonalizableMap S ψ ↔ φ = ψ :=
  (diagonalizableMap_injective S).eq_iff

/-- Over an affine base `Spec R`, every homomorphism `D(M) ⟶ D(N)` agrees with some `D(φ)` after
base change to a basic open neighbourhood `Spec R[1/r]` of any given point. -/
private theorem exists_mapGrp_map_spec_eq (R : Type u) [CommRing R]
    (f : diagonalizable (Spec (CommRingCat.of R)) M ⟶ diagonalizable (Spec (CommRingCat.of R)) N)
    (x : PrimeSpectrum R) :
    ∃ r : R, r ∉ x.asIdeal ∧ ∃ φ : N →+ M,
      (Over.pullback (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away r))))).mapGrp.map f =
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (algebraMap R (Localization.Away r))))).mapGrp.map (diagonalizableMap _ φ) := by
  -- Identify `D(M)` with the spectrum of the group algebra `R[M]`, and `f` with the spectrum of a
  -- morphism `K : R[N] ⟶ R[M]` of Hopf algebras.
  let iM := diagonalizableSpecIso M R ≪≫ eqToIso (DiagonalizableGroup.groupScheme_def R _)
  let iN := diagonalizableSpecIso N R ≪≫ eqToIso (DiagonalizableGroup.groupScheme_def R _)
  let K := (hopfSpec.fullyFaithful (R := CommRingCat.of R)).preimage (iM.inv ≫ f ≫ iN.hom)
  obtain ⟨r, hr, ψ, hψ⟩ :=
    TauCeti.MonoidAlgebra.exists_smul_bialgHom_single_eq K.unop.hom x.isPrime
  let φ : N →+ M := AddMonoidHom.toMultiplicative.symm (ψ : Multiplicative N →* Multiplicative M)
  refine ⟨r, hr, φ, ?_⟩
  have hf : f = iM.hom ≫ (hopfSpec (CommRingCat.of R)).map K.unop.op ≫ iN.inv := by
    rw [Quiver.Hom.op_unop, Functor.FullyFaithful.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hD : diagonalizableMap _ φ =
      iM.hom ≫ (hopfSpec (CommRingCat.of R)).map
        (DiagonalizableGroup.coordinateMap R (FGCommGrpCat.ofHom ψ)).hom.op ≫ iN.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    simp only [iM, iN, φ, Iso.trans_hom, eqToIso.hom, diagonalizableSpecIso_hom_naturality_assoc,
      Equiv.apply_symm_apply, DiagonalizableGroup.groupSchemeMap_def, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hf, hD, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  congr 2
  refine AffineGroupSchemeCat.mapGrp_map_hopfSpec_eq_of_smul_eq
    (IsLocalization.Away.algebraMap_isUnit r) fun a ↦ ?_
  induction a using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | single g c =>
    rw [← mul_one c, ← _root_.MonoidAlgebra.smul_single', map_smul, smul_comm, hψ g]
    simp [mul_comm]

/-- Every homomorphism `D_S(M) ⟶ D_S(N)` agrees with some `D(φ)` after base change to an open
neighbourhood of any given point of `S`. -/
private theorem exists_mapGrp_map_eq (f : diagonalizable S M ⟶ diagonalizable S N) (s : S) :
    ∃ φ : N →+ M, ∃ (T : Scheme.{u}) (t : T ⟶ S), IsOpenImmersion t ∧ s ∈ Set.range t ∧
      (Over.pullback t).mapGrp.map f = (Over.pullback t).mapGrp.map (diagonalizableMap S φ) := by
  let 𝒰 := S.affineOpenCover
  obtain ⟨x, hx⟩ := 𝒰.covers s
  let t₀ := 𝒰.f (𝒰.idx s)
  obtain ⟨f₀, hf⟩ : ∃ f₀, (Over.pullback t₀).mapGrp.map f =
      (diagonalizableBaseChangeIso M t₀).hom ≫ f₀ ≫ (diagonalizableBaseChangeIso N t₀).inv :=
    ⟨(diagonalizableBaseChangeIso M t₀).inv ≫ (Over.pullback t₀).mapGrp.map f ≫
      (diagonalizableBaseChangeIso N t₀).hom, by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]⟩
  obtain ⟨r, hr, φ, hφ⟩ := exists_mapGrp_map_spec_eq (𝒰.X (𝒰.idx s)) f₀ x
  refine ⟨φ, _,
    Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X (𝒰.idx s)) (Localization.Away r))) ≫ t₀,
    inferInstance, ?_, Over.mapGrp_map_pullback_comp_eq _ _ ?_⟩
  · obtain ⟨y, hy⟩ : x ∈ Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X (𝒰.idx s)) (Localization.Away r)))) := by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_localizationAway]
      exact hr
    exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, hx]⟩
  · have hD : (Over.pullback t₀).mapGrp.map (diagonalizableMap S φ) =
        (diagonalizableBaseChangeIso M t₀).hom ≫ diagonalizableMap _ φ ≫
          (diagonalizableBaseChangeIso N t₀).inv := by
      rw [← diagonalizableBaseChangeIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hf, hD, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    -- `hφ` is stated over `Spec (CommRingCat.of R)`, definitionally the base `Spec R` here.
    exact congrArg (fun c ↦ _ ≫ c ≫ _) hφ

/-- If a homomorphism `D_S(M) ⟶ D_S(N)` agrees with `D(φ)` after base change along `t` and with
`D(ψ)` after base change along `t'`, and the images of `t` and `t'` meet, then `φ = ψ`. -/
private theorem eq_of_mapGrp_map_eq {f : diagonalizable S M ⟶ diagonalizable S N}
    {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S} {s : S} (hs : s ∈ Set.range t)
    (hs' : s ∈ Set.range t') {φ ψ : N →+ M}
    (h : (Over.pullback t).mapGrp.map f = (Over.pullback t).mapGrp.map (diagonalizableMap S φ))
    (h' : (Over.pullback t').mapGrp.map f =
      (Over.pullback t').mapGrp.map (diagonalizableMap S ψ)) :
    φ = ψ := by
  obtain ⟨y, rfl⟩ := hs
  obtain ⟨y', hy'⟩ := hs'
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y y' hy'.symm
  have : Nonempty ↥(pullback t t') := ⟨z⟩
  have h₁ := Over.mapGrp_map_pullback_comp_eq (pullback.fst t t') t
    (congrArg (Over.pullback (pullback.fst t t')).mapGrp.map h)
  -- `rw [← pullback.condition] at h₂` fails, as the instance argument of `Over.pullback` depends
  -- on the composite, so the transport goes through an explicit motive.
  have h₂ := Eq.subst (motive := fun u : pullback t t' ⟶ S ↦ (Over.pullback u).mapGrp.map f =
      (Over.pullback u).mapGrp.map (diagonalizableMap S ψ)) pullback.condition.symm
    (Over.mapGrp_map_pullback_comp_eq (pullback.snd t t') t'
      (congrArg (Over.pullback (pullback.snd t t')).mapGrp.map h'))
  apply diagonalizableMap_injective (pullback t t')
  rw [← cancel_epi (diagonalizableBaseChangeIso M (pullback.fst t t' ≫ t)).hom,
    ← diagonalizableBaseChangeIso_hom_naturality, ← diagonalizableBaseChangeIso_hom_naturality,
    ← h₁, h₂]

/-! ### Homomorphisms over an arbitrary base -/

/-- The locally constant function `g` on `S` pulled back to `D_S(M)`. Its fibres are the preimages
in `D_S(M)` of the fibres of `g`. -/
private noncomputable abbrev comapDiagonalizable (g : LocallyConstant S (N →+ M)) :
    LocallyConstant (diagonalizable S M).X.left (N →+ M) :=
  g.comap (diagonalizable S M).X.hom.base.hom

/-- The morphism of schemes `D_S(M) ⟶ D_S(N)` which is `D(a)` over the fibre of `g` over `a`,
built from the decomposition of `D_S(M)` as the coproduct of the fibres of
`comapDiagonalizable g`. -/
private noncomputable def glueDiagonalizableMapLeft (g : LocallyConstant S (N →+ M)) :
    (diagonalizable S M).X.left ⟶ (diagonalizable S N).X.left :=
  inv (Sigma.desc fun a ↦ Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens) ≫
    Sigma.desc fun a ↦ Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens ≫
      (diagonalizableMap S a).hom.hom.left

private theorem ι_glueDiagonalizableMapLeft (g : LocallyConstant S (N →+ M)) (a : N →+ M) :
    Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens ≫
        glueDiagonalizableMapLeft g =
      Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens ≫
        (diagonalizableMap S a).hom.hom.left := by
  rw [glueDiagonalizableMapLeft, LocallyConstant.ι_inv_sigmaDesc_fiberClopens_assoc,
    Sigma.ι_comp_desc]

/-- `glueDiagonalizableMapLeft g` as a morphism over `S`. -/
private noncomputable def glueDiagonalizableMap (g : LocallyConstant S (N →+ M)) :
    (diagonalizable S M).X ⟶ (diagonalizable S N).X :=
  Over.homMk (glueDiagonalizableMapLeft g) (by
    rw [glueDiagonalizableMapLeft, Category.assoc, IsIso.inv_comp_eq]
    ext a : 1
    simp)

private theorem glueDiagonalizableMap_left (g : LocallyConstant S (N →+ M)) :
    (glueDiagonalizableMap g).left = glueDiagonalizableMapLeft g :=
  rfl

/-- After base change to the fibre of `g` over `a`, `glueDiagonalizableMap g` is `D(a)`. -/
private theorem pullback_map_glueDiagonalizableMap (g : LocallyConstant S (N →+ M))
    (a : N →+ M) :
    (Over.pullback (Scheme.Opens.ι (g.fiberClopens a).toOpens)).map (glueDiagonalizableMap g) =
      (Over.pullback (Scheme.Opens.ι (g.fiberClopens a).toOpens)).map
        (diagonalizableMap S a).hom.hom := by
  rw [Over.pullback_map_eq_map_iff_counit_comp_eq]
  ext1
  -- The restriction of `D_S(M)` to the fibre of `g` over `a` lands in the fibre of
  -- `comapDiagonalizable g` over `a`.
  have hsub : Set.range
      ((Over.mapPullbackAdj (Scheme.Opens.ι (g.fiberClopens a).toOpens)).counit.app
        (diagonalizable S M).X).left ⊆
          Set.range (Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens) := by
    rintro _ ⟨z, rfl⟩
    have hz := g.apply_ι_fiberClopens a
      (pullback.snd (diagonalizable S M).X.hom (Scheme.Opens.ι (g.fiberClopens a).toOpens) z)
    rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply] at hz
    rw [LocallyConstant.mem_range_ι_fiberClopens]
    simpa using hz
  rw [Over.comp_left, Over.comp_left, ← IsOpenImmersion.lift_fac _ _ hsub, Category.assoc,
    Category.assoc, glueDiagonalizableMap_left, ι_glueDiagonalizableMapLeft]

private instance isMonHom_glueDiagonalizableMap (g : LocallyConstant S (N →+ M)) :
    IsMonHom (glueDiagonalizableMap g) :=
  (S.openCoverOfIsOpenCover _ (.mk g.iSup_toOpens_fiberClopens)).isMonHom_of_pullback_map_eq _
    (fun a ↦ (diagonalizableMap S a).hom.hom) (pullback_map_glueDiagonalizableMap g)

/-- After base change along a morphism `t` on whose image `g` takes the constant value `φ`, the
glued homomorphism is `D(φ)`. -/
private theorem mapGrp_map_homMk_glueDiagonalizableMap (g : LocallyConstant S (N →+ M))
    {T : Scheme.{u}} (t : T ⟶ S) {φ : N →+ M} (h : ∀ x, g (t x) = φ) :
    (Over.pullback t).mapGrp.map (Grp.homMk (glueDiagonalizableMap g)) =
      (Over.pullback t).mapGrp.map (diagonalizableMap S φ) := by
  refine mapGrp_map_pullback_eq_of_range_subset
    (t := Scheme.Opens.ι (g.fiberClopens φ).toOpens) ?_
    (Grp.hom_ext _ _ (pullback_map_glueDiagonalizableMap g φ))
  rintro _ ⟨x, rfl⟩
  exact (g.mem_range_ι_fiberClopens φ).mpr (h x)

/-- On underlying schemes, the glued morphism of `g.comap t` commutes with the morphisms
`D_T(M) ⟶ D_S(M)` and `D_T(N) ⟶ D_S(N)` induced by `t : T ⟶ S`. -/
private theorem glueDiagonalizableMapLeft_comap_diagonalizableBaseChangeMap
    (g : LocallyConstant S (N →+ M)) {T : Scheme.{u}} (t : T ⟶ S) :
    glueDiagonalizableMapLeft (g.comap t.base.hom) ≫ diagonalizableBaseChangeMap N t =
      diagonalizableBaseChangeMap M t ≫ glueDiagonalizableMapLeft g := by
  rw [← cancel_epi (Sigma.desc fun a ↦ Scheme.Opens.ι
    ((comapDiagonalizable (g.comap t.base.hom)).fiberClopens a).toOpens)]
  ext a : 1
  -- The fibre over `a` in `D_T(M)` maps into the fibre over `a` in `D_S(M)`.
  have hsub : Set.range (Scheme.Opens.ι
      ((comapDiagonalizable (g.comap t.base.hom)).fiberClopens a).toOpens ≫
        diagonalizableBaseChangeMap M t) ⊆
          Set.range (Scheme.Opens.ι ((comapDiagonalizable g).fiberClopens a).toOpens) := by
    rintro _ ⟨z, rfl⟩
    have hz := (comapDiagonalizable (g.comap t.base.hom)).apply_ι_fiberClopens a z
    rw [LocallyConstant.mem_range_ι_fiberClopens, Scheme.Hom.comp_apply,
      LocallyConstant.coe_comap_apply, ← Scheme.Hom.comp_apply, diagonalizableBaseChangeMap_hom,
      Scheme.Hom.comp_apply]
    exact hz
  have hfac := IsOpenImmersion.lift_fac _ _ hsub
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc,
    reassoc_of% ι_glueDiagonalizableMapLeft (g.comap t.base.hom) a,
    diagonalizableMap_left_diagonalizableBaseChangeMap, ← reassoc_of% hfac,
    ← reassoc_of% hfac, ι_glueDiagonalizableMapLeft]

/-- The homomorphism `N →+ M` that a homomorphism `f : D_S(M) ⟶ D_S(N)` induces near each point
of `S`, as a locally constant function on `S`. -/
private noncomputable def localDiagonalizableMap (f : diagonalizable S M ⟶ diagonalizable S N) :
    LocallyConstant S (N →+ M) where
  toFun s := (exists_mapGrp_map_eq f s).choose
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr fun s ↦ by
    obtain ⟨T, t, ht, hs, hφ⟩ := (exists_mapGrp_map_eq f s).choose_spec
    have := ht
    exact ⟨Set.range t, t.isOpenEmbedding.isOpen_range, hs, fun s' hs' ↦
      have ⟨_, _, _, hs'', hφ'⟩ := (exists_mapGrp_map_eq f s').choose_spec
      eq_of_mapGrp_map_eq hs'' hs' hφ' hφ⟩

private theorem localDiagonalizableMap_apply_eq_iff
    (f : diagonalizable S M ⟶ diagonalizable S N) (s : S) (φ : N →+ M) :
    localDiagonalizableMap f s = φ ↔ ∃ (T : Scheme.{u}) (t : T ⟶ S), IsOpenImmersion t ∧
      s ∈ Set.range t ∧
        (Over.pullback t).mapGrp.map f = (Over.pullback t).mapGrp.map (diagonalizableMap S φ) := by
  obtain ⟨T, t, ht, hs, hφ⟩ := (exists_mapGrp_map_eq f s).choose_spec
  refine ⟨fun h ↦ h ▸ ⟨T, t, ht, hs, hφ⟩, fun ⟨T', t', _, hs', hφ'⟩ ↦ ?_⟩
  exact eq_of_mapGrp_map_eq hs hs' hφ hφ'

variable (S M N) in
/-- **Homomorphisms of diagonalizable groups over an arbitrary base** (SGA 3, Exp. VIII, 1.5):
the homomorphisms `D_S(M) ⟶ D_S(N)` are equivalent to the locally constant functions
`S → Hom(N, M)`. A locally constant `g` goes to the homomorphism which is `D(g s)` over the fibre
of `g` through `s` (`TauCeti.GroupScheme.mapGrp_map_diagonalizableMapLocallyConstantEquiv`), and
a homomorphism `f` goes to the function whose value at `s` is the `φ` with `f` equal to `D(φ)`
over a neighbourhood of `s`
(`TauCeti.GroupScheme.diagonalizableMapLocallyConstantEquiv_symm_apply_eq_iff`). -/
noncomputable def diagonalizableMapLocallyConstantEquiv :
    LocallyConstant S (N →+ M) ≃ (diagonalizable S M ⟶ diagonalizable S N) where
  toFun g := Grp.homMk (glueDiagonalizableMap g)
  invFun := localDiagonalizableMap
  left_inv g := LocallyConstant.ext fun s ↦ (localDiagonalizableMap_apply_eq_iff _ s _).mpr
    ⟨_, Scheme.Opens.ι (g.fiberClopens (g s)).toOpens, inferInstance,
      (g.mem_range_ι_fiberClopens _).mpr rfl,
      Grp.hom_ext _ _ (pullback_map_glueDiagonalizableMap g (g s))⟩
  right_inv f := by
    choose T t ht hs hφ using fun s ↦
      (localDiagonalizableMap_apply_eq_iff f s (localDiagonalizableMap f s)).mp rfl
    have := ht
    refine Scheme.OpenCover.grp_hom_ext (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) S T t
      fun s ↦ ⟨s, hs s⟩) fun s ↦ ((mapGrp_map_homMk_glueDiagonalizableMap _ (t s)
        fun x ↦ ?_).trans (hφ s).symm)
    exact (localDiagonalizableMap_apply_eq_iff f _ _).mpr ⟨T s, t s, ht s, ⟨x, rfl⟩, hφ s⟩

/-- Over a neighbourhood of every point `s`, a homomorphism `f : D_S(M) ⟶ D_S(N)` is `D(φ)` for
the value `φ` at `s` of the locally constant function corresponding to `f`, and that value is
the only `φ` with this property. -/
theorem diagonalizableMapLocallyConstantEquiv_symm_apply_eq_iff
    (f : diagonalizable S M ⟶ diagonalizable S N) (s : S) (φ : N →+ M) :
    (diagonalizableMapLocallyConstantEquiv S M N).symm f s = φ ↔
      ∃ (T : Scheme.{u}) (t : T ⟶ S), IsOpenImmersion t ∧ s ∈ Set.range t ∧
        (Over.pullback t).mapGrp.map f = (Over.pullback t).mapGrp.map (diagonalizableMap S φ) :=
  localDiagonalizableMap_apply_eq_iff f s φ

/-- After base change along a morphism `t : T ⟶ S` on whose image the locally constant function
`g` takes the constant value `φ`, the homomorphism corresponding to `g` is `D(φ)`. -/
theorem mapGrp_map_diagonalizableMapLocallyConstantEquiv (g : LocallyConstant S (N →+ M))
    {T : Scheme.{u}} (t : T ⟶ S) {φ : N →+ M} (h : ∀ x, g (t x) = φ) :
    (Over.pullback t).mapGrp.map (diagonalizableMapLocallyConstantEquiv S M N g) =
      (Over.pullback t).mapGrp.map (diagonalizableMap S φ) :=
  mapGrp_map_homMk_glueDiagonalizableMap g t h

/-- **The equivalence commutes with base change**: for `t : T ⟶ S`, the homomorphism
`D_T(M) ⟶ D_T(N)` corresponding to the pulled back function `g ∘ t` is the base change along `t`
of the homomorphism corresponding to `g`, transported along `diagonalizableBaseChangeIso`. -/
theorem diagonalizableMapLocallyConstantEquiv_comap (g : LocallyConstant S (N →+ M))
    {T : Scheme.{u}} (t : T ⟶ S) :
    diagonalizableMapLocallyConstantEquiv T M N (g.comap t.base.hom) =
      (diagonalizableBaseChangeIso M t).inv ≫
        (Over.pullback t).mapGrp.map (diagonalizableMapLocallyConstantEquiv S M N g) ≫
          (diagonalizableBaseChangeIso N t).hom := by
  rw [← Category.assoc, ← Iso.comp_inv_eq]
  -- On underlying schemes, compare the components in `D_S(N)` and in `T` of the pullback
  -- `D_S(N) ×_S T`.
  have key : glueDiagonalizableMapLeft (g.comap t.base.hom) ≫ diagonalizableToPullback N t =
      diagonalizableToPullback M t ≫ ((Over.pullback t).map (glueDiagonalizableMap g)).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, diagonalizableToPullback_fst,
        glueDiagonalizableMapLeft_comap_diagonalizableBaseChangeMap]
      simp only [Category.assoc, Over.pullback_map_left, pullback.lift_fst,
        diagonalizableToPullback_fst_assoc, glueDiagonalizableMap_left]
    · rw [Category.assoc, diagonalizableToPullback_snd]
      simp only [Category.assoc, Over.pullback_map_left, pullback.lift_snd,
        diagonalizableToPullback_snd]
      exact Over.w (glueDiagonalizableMap (g.comap t.base.hom))
  rw [diagonalizableToPullback_def, diagonalizableToPullback_def] at key
  exact Grp.hom_ext _ _ (Over.OverMorphism.ext key)

/-- The locally constant function corresponding to the base change along `t : T ⟶ S` of a
homomorphism `f : D_S(M) ⟶ D_S(N)` is the function corresponding to `f`, composed with `t`. -/
theorem diagonalizableMapLocallyConstantEquiv_symm_comap
    (f : diagonalizable S M ⟶ diagonalizable S N) {T : Scheme.{u}} (t : T ⟶ S) :
    (diagonalizableMapLocallyConstantEquiv T M N).symm
        ((diagonalizableBaseChangeIso M t).inv ≫ (Over.pullback t).mapGrp.map f ≫
          (diagonalizableBaseChangeIso N t).hom) =
      ((diagonalizableMapLocallyConstantEquiv S M N).symm f).comap t.base.hom := by
  rw [Equiv.symm_apply_eq, diagonalizableMapLocallyConstantEquiv_comap, Equiv.apply_symm_apply]

/-- The locally constant function corresponding to `D(φ)` is the constant function `φ`. -/
@[simp]
theorem diagonalizableMapLocallyConstantEquiv_symm_diagonalizableMap (φ : N →+ M) :
    (diagonalizableMapLocallyConstantEquiv S M N).symm (diagonalizableMap S φ) =
      LocallyConstant.const S φ :=
  LocallyConstant.ext fun s ↦ (diagonalizableMapLocallyConstantEquiv_symm_apply_eq_iff _ s φ).mpr
    ⟨S, 𝟙 S, inferInstance, ⟨s, rfl⟩, rfl⟩

/-- The homomorphism corresponding to the constant function `φ` is `D(φ)`. -/
@[simp]
theorem diagonalizableMapLocallyConstantEquiv_const (φ : N →+ M) :
    diagonalizableMapLocallyConstantEquiv S M N (LocallyConstant.const S φ) =
      diagonalizableMap S φ :=
  ((diagonalizableMapLocallyConstantEquiv S M N).eq_symm_apply).mp
    (diagonalizableMapLocallyConstantEquiv_symm_diagonalizableMap φ).symm

/-- The identity homomorphism of `D_S(M)` corresponds to the constant function `AddMonoidHom.id M`.
-/
theorem diagonalizableMapLocallyConstantEquiv_const_id :
    diagonalizableMapLocallyConstantEquiv S M M (LocallyConstant.const S (AddMonoidHom.id M)) =
      𝟙 _ := by
  rw [diagonalizableMapLocallyConstantEquiv_const, diagonalizableMap_id]

/-- The locally constant function corresponding to the identity homomorphism of `D_S(M)` is the
constant function `AddMonoidHom.id M`. -/
@[simp]
theorem diagonalizableMapLocallyConstantEquiv_symm_id :
    (diagonalizableMapLocallyConstantEquiv S M M).symm (𝟙 _) =
      LocallyConstant.const S (AddMonoidHom.id M) := by
  rw [← diagonalizableMap_id, diagonalizableMapLocallyConstantEquiv_symm_diagonalizableMap]

/-- Composition of homomorphisms `D_S(M) ⟶ D_S(N) ⟶ D_S(P)` corresponds to pointwise
composition of locally constant functions `S → Hom(N, M)` and `S → Hom(P, N)`. -/
theorem diagonalizableMapLocallyConstantEquiv_comp {P : Type u} [AddCommGroup P] [AddGroup.FG P]
    (g : LocallyConstant S (N →+ M)) (h : LocallyConstant S (P →+ N)) :
    diagonalizableMapLocallyConstantEquiv S M P
        ⟨fun s ↦ (g s).comp (h s), g.isLocallyConstant.comp₂ h.isLocallyConstant _⟩ =
      diagonalizableMapLocallyConstantEquiv S M N g ≫
        diagonalizableMapLocallyConstantEquiv S N P h := by
  -- Over the common fibres of `g` and `h`, both sides are `D(g s) ≫ D(h s)`.
  let q : LocallyConstant S ((N →+ M) × (P →+ N)) :=
    ⟨fun s ↦ (g s, h s), g.isLocallyConstant.prodMk h.isLocallyConstant⟩
  refine Scheme.OpenCover.grp_hom_ext
    (S.openCoverOfIsOpenCover _ (.mk q.iSup_toOpens_fiberClopens))
    fun (p : (N →+ M) × (P →+ N)) ↦ ?_
  have hq := q.apply_ι_fiberClopens p
  rw [Functor.map_comp, mapGrp_map_diagonalizableMapLocallyConstantEquiv g _ fun x ↦
      congrArg Prod.fst (hq x), mapGrp_map_diagonalizableMapLocallyConstantEquiv h _ fun x ↦
      congrArg Prod.snd (hq x), ← Functor.map_comp, ← diagonalizableMap_comp]
  exact mapGrp_map_diagonalizableMapLocallyConstantEquiv _ _ fun x ↦
    congrArg (fun p ↦ p.1.comp p.2) (hq x)

/-- The value at `s` of the locally constant function corresponding to a composite
`f ≫ f'` of homomorphisms is the composite of the values of those corresponding to `f` and
`f'`. -/
@[simp]
theorem diagonalizableMapLocallyConstantEquiv_symm_comp {P : Type u} [AddCommGroup P]
    [AddGroup.FG P] (f : diagonalizable S M ⟶ diagonalizable S N)
    (f' : diagonalizable S N ⟶ diagonalizable S P) (s : S) :
    (diagonalizableMapLocallyConstantEquiv S M P).symm (f ≫ f') s =
      ((diagonalizableMapLocallyConstantEquiv S M N).symm f s).comp
        ((diagonalizableMapLocallyConstantEquiv S N P).symm f' s) := by
  obtain ⟨g, rfl⟩ := (diagonalizableMapLocallyConstantEquiv S M N).surjective f
  obtain ⟨h, rfl⟩ := (diagonalizableMapLocallyConstantEquiv S N P).surjective f'
  rw [← diagonalizableMapLocallyConstantEquiv_comp]
  simp only [Equiv.symm_apply_apply, LocallyConstant.coe_mk]

variable (S) in
/-- **Over a preconnected base, every homomorphism `D_S(M) ⟶ D_S(N)` is `D(φ)`** for some
`φ : N →+ M` (SGA 3, Exp. VIII, 1.6), since a locally constant function on `S` is constant. Over
a disconnected base such as `Spec (k × k)` this fails: a homomorphism may be `D(φ)` over one
component and `D(ψ)` over the other. -/
theorem diagonalizableMap_surjective [PreconnectedSpace S] :
    Function.Surjective (diagonalizableMap S : (N →+ M) → _) := by
  intro f
  obtain ⟨φ, hφ⟩ := ((diagonalizableMapLocallyConstantEquiv S M N).symm f).exists_eq_const
  exact ⟨φ, by rw [← diagonalizableMapLocallyConstantEquiv_const, ← hφ, Equiv.apply_symm_apply]⟩

variable (S) in
/-- **Homomorphisms of diagonalizable groups over a connected base** (SGA 3, Exp. VIII, 1.6):
over a connected, hence nonempty, base `S`, `φ ↦ D(φ)` is a bijection from `N →+ M` onto the
homomorphisms `D_S(M) ⟶ D_S(N)`. -/
theorem diagonalizableMap_bijective [ConnectedSpace S] :
    Function.Bijective (diagonalizableMap S : (N →+ M) → _) :=
  ⟨diagonalizableMap_injective S, diagonalizableMap_surjective S⟩

variable (S M N) in
/-- Over a connected base `S`, the homomorphisms `D_S(M) ⟶ D_S(N)` are equivalent to the group
homomorphisms `N →+ M`, through `φ ↦ D(φ)`. -/
noncomputable def diagonalizableMapEquiv [ConnectedSpace S] :
    (N →+ M) ≃ (diagonalizable S M ⟶ diagonalizable S N) :=
  Equiv.ofBijective _ (diagonalizableMap_bijective S)

/-- The equivalence `diagonalizableMapEquiv` sends `φ` to `D(φ)`. -/
@[simp]
theorem diagonalizableMapEquiv_apply [ConnectedSpace S] (φ : N →+ M) :
    diagonalizableMapEquiv S M N φ = diagonalizableMap S φ :=
  (rfl)

/-- Over a connected base, `D(φ)` for the `φ` that `diagonalizableMapEquiv` assigns to a
homomorphism `f : D_S(M) ⟶ D_S(N)` is `f` itself. -/
@[simp]
theorem diagonalizableMap_diagonalizableMapEquiv_symm [ConnectedSpace S]
    (f : diagonalizable S M ⟶ diagonalizable S N) :
    diagonalizableMap S ((diagonalizableMapEquiv S M N).symm f) = f :=
  (diagonalizableMapEquiv S M N).apply_symm_apply f

/-- Over a connected base, `diagonalizableMapEquiv` sends `D(φ)` back to `φ`. -/
@[simp]
theorem diagonalizableMapEquiv_symm_diagonalizableMap [ConnectedSpace S] (φ : N →+ M) :
    (diagonalizableMapEquiv S M N).symm (diagonalizableMap S φ) = φ :=
  (diagonalizableMapEquiv S M N).symm_apply_apply φ

end TauCeti.GroupScheme
