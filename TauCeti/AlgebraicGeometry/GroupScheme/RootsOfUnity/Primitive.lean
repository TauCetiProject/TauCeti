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
unity over `S` (`TauCeti.GroupScheme.IsPrimitiveSection.existsUnique_comp_ι_eq`). It is used to show
that, where `N` is invertible, `μ_N` acquires a primitive section after a finite étale cover of `S`
(`TauCeti.GroupScheme.exists_isPrimitiveSection`). Over an affine base `Spec R` in which `N` is
invertible, the scheme `Spec R[X]/(Φ_N)` of `TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Primitive`
is another description of it; in general the two differ, since no root of unity is primitive in a
residue field whose characteristic divides `N`.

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
* `TauCeti.GroupScheme.muSectionHom ζ`: the homomorphism `a ↦ ζ ^ a` from `ℤ/Nℤ` to the sections of
  `μ_N`.
* `TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`: homomorphisms `μ_N ⟶ H` are the sections of
  `H` killed by `N`, through evaluation at `ζ`.

## Main results

* `TauCeti.GroupScheme.isPrimitiveSection_muSectionPullback_iff`: the base change of `ζ` along `f`
  is primitive exactly when `f` lands in the primitive locus of `ζ`.
* `TauCeti.GroupScheme.IsPrimitiveSection.existsUnique_comp_ι_eq`: a primitive section over `S'`,
  as a point of `μ_N`, factors uniquely through the primitive locus of the tautological section.
* `TauCeti.GroupScheme.exists_isPrimitiveSection`: if `N` is invertible on `S`, then `μ_N` has a
  primitive section over a finite étale surjective `S`-scheme.
* `TauCeti.GroupScheme.isPrimitiveSection_iff_isPrimitiveRoot`: the comparison with
  `IsPrimitiveRoot` over a field;
  `TauCeti.GroupScheme.IsPrimitiveSection.isPrimitiveRoot`: one direction over a nontrivial ring.
* `TauCeti.GroupScheme.IsPrimitiveSection.exists_eq_pow`: over a domain, primitive sections are
  powers of each other.
* `TauCeti.GroupScheme.IsPrimitiveSection.natCast_residueField_ne_zero`: `N` is invertible in every
  residue field of a base carrying a primitive section;
  `TauCeti.GroupScheme.IsPrimitiveSection.isUnit_natCast`: over `Spec R`, it is a unit in `R`.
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

/-- Every section of `μ₁` is primitive. -/
theorem isPrimitiveSection_mu_one (ζ : 𝟙_ (Over S) ⟶ (mu S 1).X) : IsPrimitiveSection ζ :=
  isPrimitiveSection_iff.mpr fun _ _ _ ↦ by omega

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
@[simp]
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
  refine forall₃_congr fun k _ _ ↦ not_congr ?_
  rw [AlgebraicGeometry.left_apply_eq_iff_of_isPullback
    (isPullback_diagonalizableBaseChangeMap _ f) _ (muSectionPullback_left_comp f _),
    ← Scheme.Hom.comp_apply, muSectionPullback_left_comp, Scheme.Hom.comp_apply]

variable {ζ} in
/-- The base change of `ζ` along `f` is primitive exactly when `f` lands in the primitive locus of
`ζ`. -/
theorem isPrimitiveSection_muSectionPullback_iff (f : S' ⟶ S) :
    IsPrimitiveSection (muSectionPullback N f ζ) ↔ Set.range f ⊆ primitiveLocus ζ := by
  rw [← primitiveLocus_eq_top_iff, primitiveLocus_muSectionPullback,
    ← TopologicalSpace.Opens.coe_eq_univ, Scheme.Hom.coe_preimage, Set.preimage_eq_univ_iff]

/-- Where `N` is invertible, the primitive locus is closed as well as open. -/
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

section Ring

variable {R : Type u} [CommRing R]

private theorem pow_eq_one_iff_muPointsMulEquiv
    (ζ : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X) (k : ℕ) :
    ζ ^ k = 1 ↔ (muPointsMulEquiv R N ζ : Rˣ) ^ k = 1 := by
  rw [← map_eq_one_iff _ (muPointsMulEquiv R N).injective, map_pow, ← Subgroup.coe_pow,
    OneMemClass.coe_eq_one]

/-- A primitive section of `μ_N` over a nontrivial ring is a primitive `N`-th root of unity. -/
theorem IsPrimitiveSection.isPrimitiveRoot [Nontrivial R]
    {ζ : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X} (hζ : IsPrimitiveSection ζ) :
    IsPrimitiveRoot (muPointsMulEquiv R N ζ : Rˣ) N := by
  obtain ⟨p⟩ : Nonempty (Spec (.of R)) := inferInstance
  exact (IsPrimitiveRoot.iff (NeZero.pos N)).mpr
    ⟨by rw [← pow_eq_one_iff_muPointsMulEquiv, mu_pow_eq_one], fun k h0 h1 h ↦
      isPrimitiveSection_iff.mp hζ k h0 h1 p
        (by rw [(pow_eq_one_iff_muPointsMulEquiv ζ k).mpr h])⟩

/-- Over an integral domain, any two primitive sections of `μ_N` are powers of each other, with
exponents prime to `N`. -/
theorem IsPrimitiveSection.exists_eq_pow [IsDomain R]
    {ζ ξ : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X} (hζ : IsPrimitiveSection ζ)
    (hξ : IsPrimitiveSection ξ) : ∃ j : ℕ, j.Coprime N ∧ ξ = ζ ^ j := by
  obtain ⟨j, -, hj, h⟩ :=
    (IsPrimitiveRoot.coe_units_iff.mpr hζ.isPrimitiveRoot).isPrimitiveRoot_iff.mp
      (IsPrimitiveRoot.coe_units_iff.mpr hξ.isPrimitiveRoot)
  exact ⟨j, hj, (muPointsMulEquiv R N).injective <| Subtype.ext <| Units.ext <| by
    rw [map_pow, Subgroup.coe_pow, Units.val_pow_eq_pow_val, h]⟩

end Ring

section Field

variable {K : Type u} [Field K]

/-- **Over a field, primitive sections of `μ_N` are primitive `N`-th roots of unity.** -/
theorem isPrimitiveSection_iff_isPrimitiveRoot
    {ζ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X} :
    IsPrimitiveSection ζ ↔ IsPrimitiveRoot (muPointsMulEquiv K N ζ : Kˣ) N := by
  refine ⟨fun h ↦ h.isPrimitiveRoot, fun h ↦ ?_⟩
  simp only [isPrimitiveSection_iff, ne_eq, AlgebraicGeometry.left_apply_eq_iff_eq,
    pow_eq_one_iff_muPointsMulEquiv]
  exact fun k h0 h1 _ ↦ h.pow_ne_one_of_pos_of_lt h0.ne' h1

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

omit hζ in
/-- If `μ_N` has a primitive section over the spectrum of a ring `R`, then `N` is a unit in `R`. -/
theorem isUnit_natCast {R : Type u} [CommRing R]
    {ζ : 𝟙_ (Over (Spec (.of R))) ⟶ (mu (Spec (.of R)) N).X} (hζ : IsPrimitiveSection ζ) :
    IsUnit (N : R) :=
  (Scheme.isInvertibleOn_Spec_iff N (.of R)).mp <|
    (Scheme.isInvertibleOn_iff_forall_residueField_ne_zero N _).mpr hζ.natCast_residueField_ne_zero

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
  let ξ := muSectionPullback N t (muTautologicalSection S N)
  have hξ : ξ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = t :=
    (eq_muSectionPullback_muTautologicalSection_iff t).mp rfl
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

/-- **The primitive locus of the tautological section is universal.** Let `ζ` be a primitive section
of `μ_{N,S'}`, for `f : S' ⟶ S`. The point of `μ_{N,S}` with values in `S'` which `ζ` defines
factors uniquely through the primitive locus of the tautological section. -/
theorem IsPrimitiveSection.existsUnique_comp_ι_eq (f : S' ⟶ S)
    {ζ : 𝟙_ (Over S') ⟶ (mu S' N).X} (hζ : IsPrimitiveSection ζ) :
    ∃! v : S' ⟶ primitiveLocus (muTautologicalSection S N),
      v ≫ (primitiveLocus (muTautologicalSection S N)).ι =
        ζ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f := by
  -- `ζ` is the pull-back of the tautological section along the point `z` of `μ_N` it defines
  obtain ⟨z, rfl, hz⟩ : ∃ z : S' ⟶ (mu S N).X.left, z ≫ (mu S N).X.hom = f ∧
      ζ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = z :=
    ⟨_, by simp, rfl⟩
  rw [(eq_muSectionPullback_muTautologicalSection_iff z).mpr hz,
    isPrimitiveSection_muSectionPullback_iff] at hζ
  have h := IsOpenImmersion.lift_fac (primitiveLocus (muTautologicalSection S N)).ι z
    (by simpa using hζ)
  rw [hz]
  exact ⟨_, h, fun v hv ↦ (cancel_mono _).mp (hv.trans h.symm)⟩

/-- **Primitive roots of unity exist étale locally.** If `N` is invertible on `S`, there is a finite
étale surjective morphism `S' ⟶ S` such that `μ_N` has a primitive section over `S'`. -/
theorem exists_isPrimitiveSection (hN : ∀ s : S, (N : S.residueField s) ≠ 0) :
    ∃ (S' : Scheme.{u}) (p : S' ⟶ S) (ζ : 𝟙_ (Over S') ⟶ (mu S' N).X),
      IsFinite p ∧ Etale p ∧ Surjective p ∧ IsPrimitiveSection ζ := by
  have : Etale (mu S N).X.hom :=
    etale_mu_iff.mpr ((Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mpr hN)
  -- the cover is the scheme of primitive `N`-th roots of unity
  let U := primitiveLocus (muTautologicalSection S N)
  have : IsClosedImmersion U.ι := (Scheme.Opens.isClosedImmersion_ι_iff U).mpr <|
    isClosed_primitiveLocus _ fun z ↦ (mu S N).X.hom.natCast_residueField_ne_zero_iff.mpr (hN _)
  refine ⟨U, U.ι ≫ (mu S N).X.hom, muSectionPullback N U.ι (muTautologicalSection S N),
    inferInstance, inferInstance, Scheme.Hom.surjective_of_geometricPoint_lifts _ fun K _ _ t ↦ ?_,
    (isPrimitiveSection_muSectionPullback_iff _).mpr (by simp [U])⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  have : NeZero (N : K) := ⟨(Spec.natCast_residueField_ne_zero_iff p).mp
    (t.natCast_residueField_ne_zero_iff.mpr (hN _))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  obtain ⟨v, hv, -⟩ := hζ.isPrimitiveSection.existsUnique_comp_ι_eq t
  exact ⟨v, by simp [U, reassoc_of% hv]⟩

end TauCeti.GroupScheme
