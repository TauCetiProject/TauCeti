/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Points
public import TauCeti.Data.ZMod.MonoidHomEquiv
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Primitive sections of the group scheme of roots of unity

Let `N ≥ 1` and let `ζ` be a section of `μ_N` over a scheme `S`. It is **primitive** when none of
`ζ, ζ², …, ζ^(N - 1)` meets the identity section (`TauCeti.GroupScheme.IsPrimitiveSection`). Over a
field these are the primitive `N`-th roots of unity in the usual sense
(`TauCeti.GroupScheme.isPrimitiveSection_iff_isPrimitiveRoot`), and in general the condition says
that `ζ` is a primitive root of unity in every residue field, so it is stable under base change
(`TauCeti.GroupScheme.IsPrimitiveSection.pullback`). For instance `exp(2πi/N)` gives a primitive
section over `Spec ℂ`, by `IsPrimitiveRoot.isPrimitiveSection`.

The points of `S` at which a section `ζ` is primitive form an open subscheme, the **primitive
locus** of `ζ` (`TauCeti.GroupScheme.primitiveLocus`), whose formation commutes with base change.
Applied to the tautological section of `μ_N` over the scheme `μ_N` itself
(`TauCeti.GroupScheme.muTautologicalSection`), it gives the scheme of primitive `N`-th roots of
unity over `S`. Where `N` is invertible this scheme is finite étale and surjective over `S`, so
`μ_N` acquires a primitive section after a finite étale cover of `S`
(`TauCeti.GroupScheme.exists_isPrimitiveSection`).

If `S` carries a primitive section `ζ`, then `N` is invertible on `S`, so `μ_N` is étale, and every
root of unity in a field over `S` is a power of `ζ`. Hence the sections `ζ^a`, for `a ∈ ℤ/Nℤ`,
exhibit `μ_N` as the disjoint union of `N` copies of `S`
(`TauCeti.GroupScheme.IsPrimitiveSection.isSplitBy`). Consequently evaluation at `ζ` identifies the
homomorphisms from `μ_N` to a monoid scheme `H` over `S` with the sections of `H` killed by `N`
(`TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`).

## Main definitions

* `TauCeti.GroupScheme.IsPrimitiveSection ζ`: the section `ζ` of `μ_N` is a primitive `N`-th root of
  unity in every fibre.
* `TauCeti.GroupScheme.primitiveLocus ζ`: the open subscheme of `S` over which `ζ` is primitive.
* `TauCeti.GroupScheme.muTautologicalSection S N`: the section of `μ_N` over the scheme `μ_N` given
  by the diagonal.
* `TauCeti.GroupScheme.muSectionHom ζ`: the homomorphism `a ↦ ζ ^ a` from `ℤ/Nℤ` to the sections of
  `μ_N`.
* `TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`: homomorphisms `μ_N ⟶ H` are the sections of
  `H` killed by `N`, through evaluation at `ζ`.

## Main results

* `TauCeti.GroupScheme.isPrimitiveSection_muSectionPullback_iff`: the base change of `ζ` along `f`
  is primitive exactly when `f` lands in the primitive locus of `ζ`.
* `TauCeti.GroupScheme.exists_isPrimitiveSection`: if `N` is invertible on `S`, then `μ_N` has a
  primitive section over a finite étale surjective `S`-scheme.
* `TauCeti.GroupScheme.isPrimitiveSection_iff_isPrimitiveRoot`: the comparison with
  `IsPrimitiveRoot` over a field.
* `TauCeti.GroupScheme.IsPrimitiveSection.natCast_residueField_ne_zero`: `N` is invertible in every
  residue field of a base carrying a primitive section.
* `TauCeti.GroupScheme.IsPrimitiveSection.isSplitBy`: a primitive section splits `μ_N`.
* `TauCeti.GroupScheme.isOpenImmersion_left_of_forall_pow_left_apply_ne`: a homomorphism `f` from
  `μ_N` to an unramified monoid scheme is an open immersion if none of `f(ζ), …, f(ζ)^(N - 1)` meets
  the identity section.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable {S S' : Scheme.{u}} {N : ℕ} [NeZero N]

/-! ### Primitive sections -/

/-- A section `ζ` of `μ_N` over `S` is **primitive** when none of `ζ, ζ², …, ζ^(N - 1)` meets the
identity section at any point of `S`: in every residue field of `S` it is a primitive `N`-th root of
unity (see `isPrimitiveSection_iff_isPrimitiveRoot` for the case of a field). -/
def IsPrimitiveSection (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) : Prop :=
  ∀ k : ℕ, 0 < k → k < N → ∀ s : S, (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s

/-- The defining condition of a primitive section. -/
theorem isPrimitiveSection_iff {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} :
    IsPrimitiveSection ζ ↔ ∀ k : ℕ, 0 < k → k < N → ∀ s : S,
      (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s := Iff.rfl

/-! ### The primitive locus of a section -/

section PrimitiveLocus

variable (ζ : 𝟙_ (Over S) ⟶ (mu S N).X)

/-- The primitive locus is the complement of the finitely many closed subsets on which `ζ ^ k`, for
`0 < k < N`, agrees with the identity section. -/
private theorem setOf_forall_pow_left_ne_eq :
    {s : S | ∀ k : ℕ, 0 < k → k < N → (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s} =
      ⋂ k ∈ Set.Ioo 0 N, (Set.range (equalizer.ι (ζ ^ k) 1).left)ᶜ := by
  ext s
  simp only [AlgebraicGeometry.range_equalizer_ι_left_of_section, Set.mem_iInter, Set.mem_Ioo,
    and_imp]
  -- on the right `s` is a point of `(𝟙_ (Over S)).left`, which is `S` by definition of the slice
  -- category
  exact Iff.rfl

/-- The **primitive locus** of a section `ζ` of `μ_N` over `S`: the open subscheme of the points of
`S` at which none of `ζ, ζ², …, ζ^(N - 1)` meets the identity section. -/
noncomputable def primitiveLocus : S.Opens where
  carrier := {s | ∀ k : ℕ, 0 < k → k < N →
    (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s}
  is_open' := by
    rw [setOf_forall_pow_left_ne_eq]
    exact (Set.finite_Ioo 0 N).isOpen_biInter fun k _ ↦
      (equalizer.ι (ζ ^ k) 1).left.isClosedEmbedding.isClosed_range.isOpen_compl

variable {ζ} in
/-- The defining condition of the primitive locus. -/
theorem mem_primitiveLocus_iff {s : S} : s ∈ primitiveLocus ζ ↔ ∀ k : ℕ, 0 < k → k < N →
    (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s :=
  Iff.rfl

/-- The set of points of the primitive locus. -/
theorem coe_primitiveLocus : (primitiveLocus ζ : Set S) = {s | ∀ k : ℕ, 0 < k → k < N →
    (ζ ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ (mu S N).X).left s} :=
  (rfl)

variable {ζ} in
/-- A section is primitive exactly when its primitive locus is the whole base. -/
@[simp]
theorem primitiveLocus_eq_top_iff : primitiveLocus ζ = ⊤ ↔ IsPrimitiveSection ζ := by
  simp only [TopologicalSpace.Opens.ext_iff, TopologicalSpace.Opens.coe_top, Set.eq_univ_iff_forall,
    SetLike.mem_coe, mem_primitiveLocus_iff, isPrimitiveSection_iff]
  exact ⟨fun h k hk hkN s ↦ h s k hk hkN, fun h s k hk hkN ↦ h k hk hkN s⟩

/-- **The primitive locus commutes with base change.** -/
@[simp]
theorem primitiveLocus_muSectionPullback (f : S' ⟶ S) :
    primitiveLocus (muSectionPullback N f ζ) = f ⁻¹ᵁ primitiveLocus ζ := by
  ext s
  simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, mem_primitiveLocus_iff, ← map_pow]
  rw [← map_one (muSectionPullback N f)]
  exact forall₃_congr fun k _ _ ↦ not_congr <| AlgebraicGeometry.left_apply_eq_iff_of_isPullback
    (isPullback_diagonalizableBaseChangeMap _ f) (muSectionPullback_left_comp f _)
    (muSectionPullback_left_comp f _) s

variable {ζ} in
/-- The base change of `ζ` along `f` is primitive exactly when `f` lands in the primitive locus of
`ζ`. -/
theorem isPrimitiveSection_muSectionPullback_iff (f : S' ⟶ S) :
    IsPrimitiveSection (muSectionPullback N f ζ) ↔ Set.range f ⊆ primitiveLocus ζ := by
  rw [← primitiveLocus_eq_top_iff, primitiveLocus_muSectionPullback,
    ← TopologicalSpace.Opens.coe_eq_univ, Scheme.Hom.coe_preimage, Set.preimage_eq_univ_iff]

/-- Where `N` is invertible, `μ_N` is étale and the primitive locus is closed as well as open. -/
theorem isClosed_primitiveLocus (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    IsClosed (primitiveLocus ζ : Set S) := by
  have : Etale (mu S N).X.hom :=
    etale_mu_iff.mpr ((Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mpr hN)
  rw [coe_primitiveLocus, setOf_forall_pow_left_ne_eq]
  refine isClosed_biInter fun k _ ↦ ?_
  exact (equalizer.ι (ζ ^ k) 1).left.isOpenEmbedding.isOpen_range.isClosed_compl

end PrimitiveLocus

/-- Primitive sections are stable under base change. -/
theorem IsPrimitiveSection.pullback {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} (hζ : IsPrimitiveSection ζ)
    (f : S' ⟶ S) : IsPrimitiveSection (muSectionPullback N f ζ) := by
  rw [isPrimitiveSection_muSectionPullback_iff, primitiveLocus_eq_top_iff.mpr hζ,
    TopologicalSpace.Opens.coe_top]
  exact Set.subset_univ _

section Field

variable {K : Type u} [Field K]

/-- **Over a field, primitive sections of `μ_N` are primitive `N`-th roots of unity.** -/
theorem isPrimitiveSection_iff_isPrimitiveRoot
    {ζ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X} :
    IsPrimitiveSection ζ ↔ IsPrimitiveRoot (muPointsMulEquiv K N ζ : Kˣ) N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  have hk (k : ℕ) : ζ ^ k = 1 ↔ (muPointsMulEquiv K N ζ : Kˣ) ^ k = 1 := by
    rw [← map_eq_one_iff _ (muPointsMulEquiv K N).injective, map_pow, ← Subgroup.coe_pow,
      OneMemClass.coe_eq_one]
  simp only [isPrimitiveSection_iff, ne_eq, AlgebraicGeometry.left_apply_eq_iff_eq, hk]
  refine ⟨fun h ↦ (IsPrimitiveRoot.iff (NeZero.pos N)).mpr
    ⟨by rw [← hk, mu_pow_eq_one], fun k h0 h1 ↦ h k h0 h1 p⟩,
    fun h k h0 h1 _ ↦ h.pow_ne_one_of_pos_of_lt h0.ne' h1⟩

/-- The section of `μ_N` given by a primitive `N`-th root of unity in a field is primitive. -/
theorem _root_.IsPrimitiveRoot.isPrimitiveSection {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    IsPrimitiveSection ((muPointsMulEquiv K N).symm hζ.toRootsOfUnity) := by
  rw [isPrimitiveSection_iff_isPrimitiveRoot, MulEquiv.apply_symm_apply]
  exact IsPrimitiveRoot.coe_units_iff.mp hζ

end Field

/-! ### The splitting by the powers of a primitive section -/

/-- The homomorphism `a ↦ ζ ^ a` from `ℤ/Nℤ` to the sections of `μ_N` given by a section `ζ`. -/
noncomputable def muSectionHom (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ (mu S N).X) :=
  (zmodMonoidHomEquiv N _).symm ⟨ζ, mu_pow_eq_one ζ⟩

/-- `muSectionHom ζ` sends `a` to `ζ ^ a`. -/
theorem muSectionHom_apply (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) (a : Multiplicative (ZMod N)) :
    muSectionHom ζ a = ζ ^ a.toAdd.val := by
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  rw [toAdd_ofAdd, muSectionHom, zmodMonoidHomEquiv_symm_apply]

/-- `muSectionHom ζ` sends `1` to `ζ`. -/
@[simp]
theorem muSectionHom_ofAdd_one (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    muSectionHom ζ (.ofAdd 1) = ζ := by
  rw [muSectionHom, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

namespace IsPrimitiveSection

variable {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} (hζ : IsPrimitiveSection ζ)
include hζ

/-- A scheme carrying a primitive section of `μ_N` has `N` nonzero in every residue field. -/
theorem natCast_residueField_ne_zero (s : S) : (N : S.residueField s) ≠ 0 :=
  (IsPrimitiveRoot.coe_units_iff.mpr <| isPrimitiveSection_iff_isPrimitiveRoot.mp
    (hζ.pullback (S.fromSpecResidueField s))).neZero'.out

/-- `μ_N` is étale over a scheme carrying a primitive section. -/
theorem etale_mu_hom : Etale (mu S N).X.hom := by
  rw [etale_mu_iff, Scheme.isInvertibleOn_iff_forall_residueField_ne_zero]
  exact hζ.natCast_residueField_ne_zero

/-- Every point of `μ_N` lies on a power of a primitive section: the roots of unity in a field are
the powers of a primitive one. -/
theorem exists_pow_left_apply_eq (z : (mu S N).X.left) :
    ∃ (k : ℕ) (s : S), (ζ ^ k).left s = z := by
  -- the point `z`, valued in its residue field `K`, is a section `ξ` of `μ_{N,K}`
  let K := (mu S N).X.left.residueField z
  let t : Spec (.of K) ⟶ (mu S N).X.left := (mu S N).X.left.fromSpecResidueField z
  let f : Spec (.of K) ⟶ S := t ≫ (mu S N).X.hom
  have hpb := isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f
  let ξ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X :=
    Over.homMk (hpb.lift t (𝟙 _) (Category.id_comp f).symm) (hpb.lift_snd _ _ _)
  have hξ : ξ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = t := hpb.lift_fst _ _ _
  obtain ⟨k, -, hk⟩ := (isPrimitiveSection_iff_isPrimitiveRoot.mp
    (hζ.pullback f)).eq_pow_of_mem_rootsOfUnity (muPointsMulEquiv K N ξ).property
  have hk' : muSectionPullback N f (ζ ^ k) = ξ := (muPointsMulEquiv K N).injective <|
    Subtype.ext <| by rw [map_pow, map_pow, Subgroup.coe_pow, hk]
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  refine ⟨k, f p, ?_⟩
  have h := muSectionPullback_left_comp f (ζ ^ k)
  rw [hk', hξ] at h
  rw [← Scheme.Hom.comp_apply, ← h]
  exact Scheme.fromSpecResidueField_apply z p

/-- **A primitive section splits `μ_N`**: the sections `ζ^a`, for `a ∈ ℤ/Nℤ`, exhibit `μ_N` as the
disjoint union of `N` copies of `S`. -/
theorem isSplitBy : IsSplitBy (muSectionHom ζ) := by
  have := hζ.etale_mu_hom
  refine isSplitBy_of_unramified (fun a s h ↦ ?_) fun z ↦ ?_
  · by_contra ha
    rw [muSectionHom_apply] at h
    exact isPrimitiveSection_iff.mp hζ _ (ZMod.val_pos.mpr (mt toAdd_eq_zero.mp ha))
      (ZMod.val_lt _) s h
  · obtain ⟨k, s, h⟩ := hζ.exists_pow_left_apply_eq z
    exact ⟨.ofAdd 1 ^ k, s, by rw [map_pow, muSectionHom_ofAdd_one, h]⟩

variable {H : Over S}

/-- **Homomorphisms out of `μ_N` in the presence of a primitive root.** If `ζ` is a primitive
section of `μ_N` over `S`, evaluation `f ↦ f(ζ)` identifies the homomorphisms from `μ_N` to a monoid
scheme `H` over `S` with the sections of `H` killed by `N`. -/
noncomputable def homEquiv [MonObj H] :
    {f : (mu S N).X ⟶ H // IsMonHom f} ≃ {P : 𝟙_ (Over S) ⟶ H // P ^ N = 1} where
  toFun f := ⟨ζ ≫ f.val, have := f.property; mu_comp_pow_eq_one ζ f.val⟩
  invFun P := ⟨hζ.isSplitBy.desc ((zmodMonoidHomEquiv N (𝟙_ (Over S) ⟶ H)).symm P),
    hζ.isSplitBy.isMonHom_desc _⟩
  left_inv f := by
    have := f.property
    refine Subtype.ext (hζ.isSplitBy.eq_desc_iff.mpr fun a ↦ ?_).symm
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
    rw [muSectionHom_apply, MonObj.pow_comp, zmodMonoidHomEquiv_symm_apply, toAdd_ofAdd]
  right_inv P := Subtype.ext <| by
    have h := hζ.isSplitBy.comp_desc ((zmodMonoidHomEquiv N (𝟙_ (Over S) ⟶ H)).symm P) (.ofAdd 1)
    rwa [muSectionHom_ofAdd_one, zmodMonoidHomEquiv_symm_apply_ofAdd_one] at h

/-- `homEquiv` evaluates a homomorphism at `ζ`. -/
@[simp]
theorem coe_homEquiv_apply [MonObj H] (f : {f : (mu S N).X ⟶ H // IsMonHom f}) :
    (hζ.homEquiv f : 𝟙_ (Over S) ⟶ H) = ζ ≫ f.val :=
  (rfl)

/-- The homomorphism associated to a section `P` killed by `N` carries `ζ` to `P`. -/
@[reassoc (attr := simp)]
theorem comp_homEquiv_symm [MonObj H] (P : {P : 𝟙_ (Over S) ⟶ H // P ^ N = 1}) :
    ζ ≫ (hζ.homEquiv.symm P).val = P.val :=
  congrArg Subtype.val (hζ.homEquiv.apply_symm_apply P)

end IsPrimitiveSection

/-- Let `ζ` be a section of `μ_N` and `f` a homomorphism from `μ_N` to an unramified monoid scheme.
If none of `f(ζ), …, f(ζ)^(N - 1)` meets the identity section, then `f` is an open immersion. The
section `ζ` is then primitive. -/
theorem isOpenImmersion_left_of_forall_pow_left_apply_ne {ζ : 𝟙_ (Over S) ⟶ (mu S N).X}
    {H : Over S} [MonObj H] [AlgebraicGeometry.Unramified H.hom] (f : (mu S N).X ⟶ H) [IsMonHom f]
    (hf : ∀ k : ℕ, 0 < k → k < N → ∀ s : S,
      ((ζ ≫ f) ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ H).left s) : IsOpenImmersion f.left := by
  have hζ : IsPrimitiveSection ζ := by
    refine isPrimitiveSection_iff.mpr fun k hk hkN s h ↦ hf k hk hkN s ?_
    rw [← MonObj.pow_comp, ← MonObj.one_comp f, Over.comp_left, Over.comp_left,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]
  refine hζ.isSplitBy.isOpenImmersion_left_of_unramified f fun a s h ↦ ?_
  by_contra ha
  rw [muSectionHom_apply, MonObj.pow_comp] at h
  exact hf _ (ZMod.val_pos.mpr (mt toAdd_eq_zero.mp ha)) (ZMod.val_lt _) s h

/-! ### Primitive sections exist after a finite étale cover -/

section Tautological

variable (S N) in
/-- The **tautological section** of `μ_N` over the scheme `μ_N` itself: the section of
`μ_N ×_S μ_N` over `μ_N` given by the diagonal. Every section of a base change of `μ_N` is a base
change of it (`eq_muSectionPullback_muTautologicalSection_iff`). -/
noncomputable def muTautologicalSection :
    𝟙_ (Over (mu S N).X.left) ⟶ (mu (mu S N).X.left N).X :=
  Over.homMk ((isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (mu S N).X.hom).lift
    (𝟙 _) (𝟙 _) (by simp)) (IsPullback.lift_snd _ _ _ _)

/-- The tautological section, followed by the projection to `μ_N`, is the identity. -/
@[reassoc (attr := simp)]
theorem muTautologicalSection_left_comp :
    (muTautologicalSection S N).left ≫
      diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (mu S N).X.hom = 𝟙 (mu S N).X.left :=
  IsPullback.lift_fst _ _ _ _

/-- **The universal property of the tautological section.** For a point `z` of `μ_N` with values in
`S'`, the base change of the tautological section along `z` is the only section of `μ_{N,S'}` whose
composite with the projection to `μ_N` is `z`. -/
theorem eq_muSectionPullback_muTautologicalSection_iff (z : S' ⟶ (mu S N).X.left)
    {ζ : 𝟙_ (Over S') ⟶ (mu S' N).X} :
    ζ = muSectionPullback N z (muTautologicalSection S N) ↔
      ζ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) (z ≫ (mu S N).X.hom) = z := by
  have hζ : ζ.left ≫ (mu S' N).X.hom = 𝟙 S' := Over.w ζ
  have hτ : (muTautologicalSection S N).left ≫ (mu _ N).X.hom = 𝟙 (mu S N).X.left :=
    Over.w (muTautologicalSection S N)
  rw [eq_muSectionPullback_iff, diagonalizableBaseChangeMap_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ (isPullback_diagonalizableBaseChangeMap
    (ULift.{u} (ZMod N)) (mu S N).X.hom).hom_ext ?_ ?_⟩
  · rw [reassoc_of% h, muTautologicalSection_left_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, muTautologicalSection_left_comp, Category.comp_id, h]
  · rw [Category.assoc, diagonalizableBaseChangeMap_hom, reassoc_of% hζ, Category.assoc, hτ,
      Category.comp_id]
    -- the identity is that of `(𝟙_ (Over S')).left`, which is `S'` by definition
    exact Category.id_comp z

/-- **The primitive locus of the tautological section is universal.** If `μ_{N,S'}` has a primitive
section, then `S' ⟶ S` factors through the primitive locus of the tautological section. -/
theorem IsPrimitiveSection.exists_comp_eq (f : S' ⟶ S) {ζ : 𝟙_ (Over S') ⟶ (mu S' N).X}
    (hζ : IsPrimitiveSection ζ) :
    ∃ v : S' ⟶ primitiveLocus (muTautologicalSection S N),
      v ≫ (primitiveLocus (muTautologicalSection S N)).ι ≫ (mu S N).X.hom = f := by
  -- `ζ` is the pull-back of the tautological section along the point `z` of `μ_N` it defines
  obtain ⟨z, rfl, hz⟩ : ∃ z : S' ⟶ (mu S N).X.left, z ≫ (mu S N).X.hom = f ∧
      ζ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = z := by
    refine ⟨_, ?_, rfl⟩
    have h : ζ.left ≫ (mu S' N).X.hom = 𝟙 S' := Over.w ζ
    rw [Category.assoc, diagonalizableBaseChangeMap_hom, reassoc_of% h]
    -- the identity is that of `(𝟙_ (Over S')).left`, which is `S'` by definition
    exact Category.id_comp f
  rw [(eq_muSectionPullback_muTautologicalSection_iff z).mpr hz,
    isPrimitiveSection_muSectionPullback_iff] at hζ
  exact ⟨IsOpenImmersion.lift (primitiveLocus (muTautologicalSection S N)).ι z
    (by simpa using hζ), IsOpenImmersion.lift_fac_assoc _ _ _ _⟩

/-- **Primitive roots of unity exist étale locally.** If `N` is invertible on `S`, there is a finite
étale surjective morphism `S' ⟶ S` such that `μ_N` has a primitive section over `S'`. One may take
for `S'` the primitive locus of the tautological section, the scheme of primitive `N`-th roots of
unity. -/
theorem exists_isPrimitiveSection (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    ∃ (S' : Scheme.{u}) (p : S' ⟶ S) (ζ : 𝟙_ (Over S') ⟶ (mu S' N).X),
      IsFinite p ∧ Etale p ∧ Surjective p ∧ IsPrimitiveSection ζ := by
  have : Etale (mu S N).X.hom :=
    etale_mu_iff.mpr ((Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mpr hN)
  let U := primitiveLocus (muTautologicalSection S N)
  have : IsClosedImmersion U.ι := (Scheme.Opens.isClosedImmersion_ι_iff U).mpr <|
    isClosed_primitiveLocus _ fun z ↦ (mu S N).X.hom.natCast_residueField_ne_zero_iff.mpr (hN _)
  refine ⟨U, U.ι ≫ (mu S N).X.hom, muSectionPullback N U.ι (muTautologicalSection S N),
    inferInstance, inferInstance, ⟨fun s ↦ ?_⟩,
    (isPrimitiveSection_muSectionPullback_iff _).mpr (by simp [U])⟩
  have : NeZero (N : S.residueField s) := ⟨hN s⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (S.residueField s)) N
  obtain ⟨v, hv⟩ := hζ.isPrimitiveSection.exists_comp_eq (S.fromSpecAlgebraicClosure s)
  obtain ⟨p⟩ : Nonempty (Spec (.of (AlgebraicClosure (S.residueField s)))) := inferInstance
  exact ⟨v p, by rw [← Scheme.Hom.comp_apply, hv, Scheme.fromSpecAlgebraicClosure_apply]⟩

end Tautological

end TauCeti.GroupScheme
