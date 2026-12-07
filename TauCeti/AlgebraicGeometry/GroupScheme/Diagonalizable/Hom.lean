/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike.Coefficient
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
import TauCeti.CategoryTheory.Comma.Over

/-!
# Homomorphisms between diagonalizable group schemes

For finitely generated abelian groups `M` and `N` and a scheme `S`, every homomorphism
`φ : N →+ M` induces `D(φ) : D_S(M) ⟶ D_S(N)`. Over a connected base, these are all the
homomorphisms of group schemes, and distinct `φ` induce distinct `D(φ)`: `φ ↦ D(φ)` is a
bijection from `N →+ M` onto the homomorphisms `D_S(M) ⟶ D_S(N)`. For instance the
endomorphisms of `𝔾_m = D_S(ℤ)` over a connected base are the power maps `t ↦ tⁿ`.

Both hypotheses are needed. Over the empty scheme there is a single homomorphism, while `N →+ M`
may have many elements: injectivity holds exactly over a nonempty base. Over a disconnected base
such as `Spec (k × k)`, a homomorphism may be `D(φ)` over one component and `D(ψ)` over the other:
in general homomorphisms correspond to locally constant functions `S → Hom(N, M)`.

Injectivity is checked on the fibre at a point, where it is the faithfulness of
`TauCeti.DiagonalizableGroup.schemeFunctor` over a field. For surjectivity, a homomorphism
`f : D_S(M) ⟶ D_S(N)` restricted to an affine open `Spec R` of `S` is the spectrum of a morphism of
Hopf algebras `R[N] ⟶ R[M]`. By `TauCeti.MonoidAlgebra.exists_smul_bialgHom_single_eq`, every
point of `Spec R` has a basic open neighbourhood `D(r)` over which this morphism is induced by a
homomorphism `φ : N →+ M`, so that `f` agrees with `D(φ)` after base change to `Spec R[1/r]`. Two
such neighbourhoods that meet give the same `φ`, by injectivity over their nonempty
intersection. So the resulting function `S → Hom(N, M)` is locally constant, hence constant on the
connected `S`, and `f` agrees with `D(φ)` on an open cover of `S`.

## Main declarations

* `TauCeti.GroupScheme.diagonalizableMap_injective` and `diagonalizableMap_inj`: over a nonempty
  base, `φ ↦ D(φ)` is injective.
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

/-- Homomorphisms that agree after base change along `g` and then along `f` agree after base
change along `f ≫ g`. -/
private theorem mapGrp_map_pullback_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {G H : Grp (Over Z)} {a b : G ⟶ H}
    (h : (Over.pullback f).mapGrp.map ((Over.pullback g).mapGrp.map a) =
      (Over.pullback f).mapGrp.map ((Over.pullback g).mapGrp.map b)) :
    (Over.pullback (f ≫ g)).mapGrp.map a = (Over.pullback (f ≫ g)).mapGrp.map b := by
  rw [← NatIso.naturality_2 (Over.mapGrpPullbackComp f g) a,
    ← NatIso.naturality_2 (Over.mapGrpPullbackComp f g) b, Functor.comp_map, Functor.comp_map, h]

/-- Homomorphisms of group schemes over `S` that agree after base change to the members of an open
cover of `S` are equal. -/
private theorem eq_of_mapGrp_map_pullback_eq {G H : Grp (Over S)} {a b : G ⟶ H}
    (T : S → Scheme.{u}) (t : ∀ s, T s ⟶ S) [∀ s, IsOpenImmersion (t s)]
    (hs : ∀ s, s ∈ Set.range (t s))
    (h : ∀ s, (Over.pullback (t s)).mapGrp.map a = (Over.pullback (t s)).mapGrp.map b) :
    a = b := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  -- The first projections `G ×_S T s ⟶ G` form an open cover of the scheme underlying `G`.
  let 𝒰 : G.X.left.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) G.X.left
    (fun y ↦ pullback G.X.hom (t (G.X.hom y))) (fun y ↦ pullback.fst _ _) fun y ↦ by
      obtain ⟨z, hz⟩ := hs (G.X.hom y)
      obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback y z hz.symm
      exact ⟨y, w, hw⟩
  refine 𝒰.hom_ext _ _ fun y ↦ ?_
  -- `𝒰.f y` is by definition the first projection `pullback.fst G.X.hom (t (G.X.hom y))`.
  exact (Over.isPullback_pullback_map_left (t (G.X.hom y)) a.hom.hom).w.symm.trans
    ((congrArg (fun c ↦ c.hom.hom.left ≫ pullback.fst _ _) (h (G.X.hom y))).trans
      (Over.isPullback_pullback_map_left _ b.hom.hom).w)

variable (S) in
/-- **Over a nonempty base, `φ ↦ D(φ)` is injective**: distinct homomorphisms `N →+ M` induce
distinct homomorphisms `D_S(M) ⟶ D_S(N)`. Over the empty scheme every `D(φ)` is the unique
homomorphism, so nonemptiness is needed. -/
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

/-- Morphisms of commutative Hopf algebras over `R` that agree after multiplication by `r` induce
morphisms of their spectra that agree after base change to `Spec R[1/r]`. -/
private theorem mapGrp_map_hopfSpec_eq_of_smul_eq {R : Type u} [CommRing R]
    {A B : CommHopfAlgCat.{u} R} (r : R) {F F' : A ⟶ B} (h : ∀ a, r • F.hom a = r • F'.hom a) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).mapGrp.map
        ((hopfSpec (CommRingCat.of R)).map F.op) =
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).mapGrp.map
        ((hopfSpec (CommRingCat.of R)).map F'.op) := by
  rw [← cancel_mono (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso _).hom,
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_naturality,
    AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso_hom_naturality]
  congr 3
  apply _root_.CommHopfAlgCat.hom_ext
  rw [CommHopfAlgCat.hom_baseChangeMap, CommHopfAlgCat.hom_baseChangeMap]
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    simp only [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]
    -- `r` is a unit in `R[1/r]`, and `r • (s ⊗ y) = s ⊗ (r • y)`.
    refine
      ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r).smul_left_cancel).mp ?_
    rw [algebraMap_smul, algebraMap_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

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
  refine mapGrp_map_hopfSpec_eq_of_smul_eq r fun a ↦ ?_
  induction a using _root_.MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | single g c =>
    rw [← mul_one c, ← smul_eq_mul, ← _root_.MonoidAlgebra.smul_single, map_smul, map_smul,
      smul_comm r c, smul_comm r c, hψ g]
    simp

/-- Every homomorphism `D_S(M) ⟶ D_S(N)` agrees with some `D(φ)` after base change to an open
neighbourhood of any given point of `S`. -/
private theorem exists_mapGrp_map_eq (f : diagonalizable S M ⟶ diagonalizable S N) (s : S) :
    ∃ (T : Scheme.{u}) (t : T ⟶ S), IsOpenImmersion t ∧ s ∈ Set.range t ∧ ∃ φ : N →+ M,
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
  refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap (𝒰.X (𝒰.idx s)) (Localization.Away r))) ≫ t₀,
    inferInstance, ?_, φ, mapGrp_map_pullback_comp_eq _ _ ?_⟩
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
  have h₁ := mapGrp_map_pullback_comp_eq (pullback.fst t t') t
    (congrArg (Over.pullback (pullback.fst t t')).mapGrp.map h)
  have h₂ := mapGrp_map_pullback_comp_eq (pullback.snd t t') t'
    (congrArg (Over.pullback (pullback.snd t t')).mapGrp.map h')
  rw [← pullback.condition] at h₂
  apply diagonalizableMap_injective (pullback t t')
  rw [← cancel_epi (diagonalizableBaseChangeIso M (pullback.fst t t' ≫ t)).hom,
    ← diagonalizableBaseChangeIso_hom_naturality, ← diagonalizableBaseChangeIso_hom_naturality,
    ← h₁, h₂]

variable (S) in
/-- **Over a preconnected base, every homomorphism `D_S(M) ⟶ D_S(N)` is `D(φ)`** for some
`φ : N →+ M` (SGA 3, Exp. VIII, 1.6). Over a disconnected base such as `Spec (k × k)` this
fails: a homomorphism may be `D(φ)` over one component and `D(ψ)` over the other. -/
theorem diagonalizableMap_surjective [PreconnectedSpace S] :
    Function.Surjective (diagonalizableMap S : (N →+ M) → _) := by
  intro f
  choose T t ht hs φ hφ using exists_mapGrp_map_eq f
  have hloc : IsLocallyConstant φ := (IsLocallyConstant.iff_exists_open φ).mpr fun s ↦
    have := ht s
    ⟨Set.range (t s), (t s).isOpenEmbedding.isOpen_range, hs s, fun s' hs' ↦
      eq_of_mapGrp_map_eq (hs s') hs' (hφ s') (hφ s)⟩
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, ∀ s, φ s = φ₀ := by
    rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
    · exact ⟨0, fun s ↦ hS.elim s⟩
    · exact ⟨φ s₀, fun s ↦ hloc.apply_eq_of_preconnectedSpace s s₀⟩
  have := ht
  exact ⟨φ₀, (eq_of_mapGrp_map_pullback_eq T t hs fun s ↦ hφ₀ s ▸ hφ s).symm⟩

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

end TauCeti.GroupScheme
