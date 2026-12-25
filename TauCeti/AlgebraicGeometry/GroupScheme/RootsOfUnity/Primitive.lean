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
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Primitive sections of the group scheme of roots of unity

Let `N ≥ 1` and let `ζ` be a section of `μ_N` over a scheme `S`. It is **primitive** when none of
`ζ, ζ², …, ζ^(N - 1)` meets the identity section (`TauCeti.GroupScheme.IsPrimitiveSection`). Over a
field these are the primitive `N`-th roots of unity in the usual sense
(`TauCeti.GroupScheme.isPrimitiveSection_iff_isPrimitiveRoot`), and in general the condition says
that `ζ` is a primitive root of unity in every residue field, so it is stable under base change
(`TauCeti.GroupScheme.IsPrimitiveSection.pullback`). For instance `exp(2πi/N)` gives a primitive
section over `Spec ℂ`, by `IsPrimitiveRoot.isPrimitiveSection`.

If `S` carries a primitive section `ζ`, then `N` is invertible on `S`, so `μ_N` is étale, and every
root of unity in a field over `S` is a power of `ζ`. Hence the sections `ζ^a`, for `a ∈ ℤ/Nℤ`,
exhibit `μ_N` as the disjoint union of `N` copies of `S`
(`TauCeti.GroupScheme.IsPrimitiveSection.isSplitBy`). Consequently evaluation at `ζ` identifies the
homomorphisms from `μ_N` to a monoid scheme `H` over `S` with the sections of `H` killed by `N`
(`TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`).

## Main definitions

* `TauCeti.GroupScheme.IsPrimitiveSection ζ`: the section `ζ` of `μ_N` is a primitive `N`-th root of
  unity in every fibre.
* `TauCeti.GroupScheme.muSectionHom ζ`: the homomorphism `a ↦ ζ ^ a` from `ℤ/Nℤ` to the sections of
  `μ_N`.
* `TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`: homomorphisms `μ_N ⟶ H` are the sections of
  `H` killed by `N`, through evaluation at `ζ`.

## Main results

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

/-- Every section of `μ₁` is primitive. -/
theorem isPrimitiveSection_mu_one (ζ : 𝟙_ (Over S) ⟶ (mu S 1).X) : IsPrimitiveSection ζ :=
  isPrimitiveSection_iff.mpr fun _ _ _ ↦ by omega

/-- Primitive sections are stable under base change. -/
theorem IsPrimitiveSection.pullback {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} (hζ : IsPrimitiveSection ζ)
    (f : S' ⟶ S) : IsPrimitiveSection (muSectionPullback N f ζ) := by
  rw [isPrimitiveSection_iff] at hζ ⊢
  intro k hk hkN s hs
  refine hζ k hk hkN (f s) ?_
  have key (x : 𝟙_ (Over S) ⟶ (mu S N).X) :
      diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f ((muSectionPullback N f x).left s) =
        x.left (f s) := by
    simpa only [Scheme.Hom.comp_apply] using congr($(muSectionPullback_left_comp f x) s)
  rw [← key, ← key, map_pow, map_one, hs]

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

/-- If `μ_N` has a primitive section over the spectrum of a field `K`, then `N` is nonzero in
`K`. -/
theorem IsPrimitiveSection.natCast_ne_zero
    {ζ : 𝟙_ (Over (Spec (.of K))) ⟶ (mu (Spec (.of K)) N).X} (hζ : IsPrimitiveSection ζ) :
    (N : K) ≠ 0 :=
  (IsPrimitiveRoot.coe_units_iff.mpr <|
    isPrimitiveSection_iff_isPrimitiveRoot.mp hζ).neZero'.out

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
  (hζ.pullback (S.fromSpecResidueField s)).natCast_ne_zero

/-- `μ_N` is étale over a scheme carrying a primitive section. -/
theorem etale_mu_hom : Etale (mu S N).X.hom := by
  rw [etale_diagonalizable_iff, Nat.card_ulift, Nat.card_zmod,
    Scheme.isInvertibleOn_iff_forall_residueField_ne_zero]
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

end TauCeti.GroupScheme
