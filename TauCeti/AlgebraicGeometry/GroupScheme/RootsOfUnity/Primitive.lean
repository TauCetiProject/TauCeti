/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Points
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections
public import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Power
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# Primitive sections of the group scheme of roots of unity

Let `N ≥ 1` and let `ζ` be a section of `μ_N` over a scheme `S`. It is **primitive** when none of
`ζ, ζ², …, ζ^(N - 1)` meets the identity section (`TauCeti.GroupScheme.IsPrimitiveSection`). Over a
field these are the primitive `N`-th roots of unity in the usual sense
(`TauCeti.GroupScheme.isPrimitiveSection_iff_isPrimitiveRoot`), and in general the condition says
that `ζ` is a primitive root of unity in every residue field, so it is stable under base change
(`TauCeti.GroupScheme.IsPrimitiveSection.pullback`). For instance `exp(2πi/N)` is a primitive
section over `Spec ℂ` (`TauCeti.GroupScheme.isPrimitiveSection_exp`).

If `S` carries a primitive section `ζ`, then `N` is invertible on `S`, so `μ_N` is étale, and every
root of unity in a field over `S` is a power of `ζ`. Hence the powers of `ζ` identify `μ_N` with the
constant group scheme `ℤ/Nℤ` (`TauCeti.GroupScheme.IsPrimitiveSection.isSplitBy`). Consequently
evaluation at `ζ` identifies the homomorphisms from `μ_N` to a group scheme `H` over `S` with the
sections of `H` killed by `N` (`TauCeti.GroupScheme.IsPrimitiveSection.homEquiv`).

Two facts about `μ_N` hold over every base: its points are killed by `N`
(`TauCeti.GroupScheme.mu_pow_eq_one`), and the power map `[a]` carries a point `x` to `x ^ a`
(`TauCeti.GroupScheme.comp_muPow`).

## Main definitions

* `TauCeti.GroupScheme.muSectionPullback N f`: base change of sections of `μ_N` along `f`.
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

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

variable {S S' S'' : Scheme.{u}} {N : ℕ} [NeZero N]

/-! ### Powers of points -/

/-- Every point of `μ_N` is killed by `N`, over every base. -/
theorem mu_pow_eq_one {T : Over S} (x : T ⟶ (mu S N).X) : x ^ N = 1 :=
  pow_eq_one_of_nsmul_eq_zero (fun m ↦ ULift.ext (by simp)) x

/-- The image of a point of `μ_N` under a homomorphism is killed by `N`. -/
theorem comp_pow_eq_one {T H : Over S} [MonObj H] (x : T ⟶ (mu S N).X) (f : (mu S N).X ⟶ H)
    [IsMonHom f] : (x ≫ f) ^ N = 1 := by
  rw [← MonObj.pow_comp, mu_pow_eq_one, MonObj.one_comp]

/-- The power map `[a]` of `μ_N` carries a point `x` to `x ^ a`. -/
theorem comp_muPow {T : Over S} (x : T ⟶ (mu S N).X) (a : ZMod N) :
    x ≫ (muPow S N a).hom.hom = x ^ a.val := by
  have h : AddMonoidHom.mulLeft (ULift.up a) = a.val • AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun m ↦ ULift.ext <| by
      simp only [AddMonoidHom.coe_mulLeft, ULift.mul_down, AddMonoidHom.smul_apply,
        AddMonoidHom.id_apply, ULift.smul_down]
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [muPow_def, h, comp_diagonalizableMap_nsmul_id]

/-! ### Base change of sections -/

/-- **Base change of sections of `μ_N`** along `f : S' ⟶ S`, as a homomorphism of groups. -/
noncomputable def muSectionPullback (N : ℕ) [NeZero N] (f : S' ⟶ S) :
    (𝟙_ (Over S) ⟶ (mu S N).X) →* (𝟙_ (Over S') ⟶ (mu S' N).X) :=
  Over.sectionsPullback (isPullback_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f)
    (mul_left_diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f)

/-- The base change of `ζ` along `f`, followed by `μ_{N,S'} ⟶ μ_{N,S}`, is `f` followed by `ζ`. -/
@[reassoc (attr := simp)]
theorem muSectionPullback_left_comp (f : S' ⟶ S) (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    (muSectionPullback N f ζ).left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f =
      f ≫ ζ.left :=
  Over.sectionsPullback_left_comp _ _ ζ

/-- The base change of `ζ` along `f` is the only section of `μ_{N,S'}` whose composite with
`μ_{N,S'} ⟶ μ_{N,S}` is `f` followed by `ζ`. -/
theorem eq_muSectionPullback_iff (f : S' ⟶ S) {ζ : 𝟙_ (Over S) ⟶ (mu S N).X}
    {ξ : 𝟙_ (Over S') ⟶ (mu S' N).X} :
    ξ = muSectionPullback N f ζ ↔
      ξ.left ≫ diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f = f ≫ ζ.left :=
  Over.eq_sectionsPullback_iff _ _

/-- Base change of sections of `μ_N` along a composite is iterated base change. -/
theorem muSectionPullback_comp (f : S' ⟶ S) (f' : S'' ⟶ S') (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    muSectionPullback N (f' ≫ f) ζ = muSectionPullback N f' (muSectionPullback N f ζ) := by
  refine ((eq_muSectionPullback_iff _).mpr ?_).symm
  rw [diagonalizableBaseChangeMap_comp, muSectionPullback_left_comp_assoc,
    muSectionPullback_left_comp, Category.assoc]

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

/-- Primitive sections are stable under base change. -/
theorem IsPrimitiveSection.pullback {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} (hζ : IsPrimitiveSection ζ)
    (f : S' ⟶ S) : IsPrimitiveSection (muSectionPullback N f ζ) := by
  intro k hk hkN s hs
  refine hζ k hk hkN (f s) ?_
  have key (x : 𝟙_ (Over S) ⟶ (mu S N).X) :
      diagonalizableBaseChangeMap (ULift.{u} (ZMod N)) f ((muSectionPullback N f x).left s) =
        x.left (f s) :=
    congr($(muSectionPullback_left_comp f x) s)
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
  simp only [isPrimitiveSection_iff, ne_eq, left_apply_eq_iff_eq, hk]
  refine ⟨fun h ↦ (IsPrimitiveRoot.iff (NeZero.pos N)).mpr
    ⟨by rw [← hk, mu_pow_eq_one], fun k h0 h1 ↦ h k h0 h1 p⟩,
    fun h k h0 h1 _ ↦ h.pow_ne_one_of_pos_of_lt h0.ne' h1⟩

/-- The section of `μ_N` given by a primitive `N`-th root of unity in a field is primitive. -/
theorem _root_.IsPrimitiveRoot.isPrimitiveSection {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    IsPrimitiveSection ((muPointsMulEquiv K N).symm hζ.toRootsOfUnity) := by
  rw [isPrimitiveSection_iff_isPrimitiveRoot, MulEquiv.apply_symm_apply]
  exact IsPrimitiveRoot.coe_units_iff.mp hζ

end Field

/-- The root of unity `exp(2πi/N)` is a primitive section of `μ_N` over `Spec ℂ`. -/
theorem isPrimitiveSection_exp (N : ℕ) [NeZero N] :
    IsPrimitiveSection ((muPointsMulEquiv ℂ N).symm
      (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity) :=
  (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).isPrimitiveSection

/-! ### The splitting by the powers of a primitive section -/

/-- The homomorphism `a ↦ ζ ^ a` from `ℤ/Nℤ` to the sections of `μ_N` given by a section `ζ`. -/
noncomputable def muSectionHom (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ (mu S N).X) :=
  (zmodMonoidHomEquiv N _).symm ⟨ζ, mu_pow_eq_one ζ⟩

/-- `muSectionHom ζ` sends `a` to `ζ ^ a`. -/
theorem muSectionHom_apply (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) (a : Multiplicative (ZMod N)) :
    muSectionHom ζ a = ζ ^ a.toAdd.val :=
  zmodMonoidHomEquiv_symm_apply _ _

/-- `muSectionHom ζ` sends `1` to `ζ`. -/
@[simp]
theorem muSectionHom_ofAdd_one (ζ : 𝟙_ (Over S) ⟶ (mu S N).X) :
    muSectionHom ζ (.ofAdd 1) = ζ :=
  zmodMonoidHomEquiv_symm_apply_ofAdd_one _

namespace IsPrimitiveSection

variable {ζ : 𝟙_ (Over S) ⟶ (mu S N).X} (hζ : IsPrimitiveSection ζ)
include hζ

/-- A scheme carrying a primitive section of `μ_N` has `N` nonzero in every residue field. -/
theorem natCast_residueField_ne_zero (s : S) : (N : S.residueField s) ≠ 0 :=
  (IsPrimitiveRoot.coe_units_iff.mpr <| isPrimitiveSection_iff_isPrimitiveRoot.mp
    (hζ.pullback (S.fromSpecResidueField s))).neZero'.out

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
  exact congr($h.symm p).trans (Scheme.fromSpecResidueField_apply z p)

/-- **A primitive section splits `μ_N`**: its powers identify `μ_N` with the constant group scheme
`ℤ/Nℤ`. -/
theorem isSplitBy : IsSplitBy (muSectionHom ζ) := by
  have := hζ.etale_mu_hom
  refine isSplitBy_of_etale (fun a s h ↦ ?_) fun z ↦ ?_
  · by_contra ha
    rw [muSectionHom_apply] at h
    refine hζ _ (Nat.pos_of_ne_zero fun h0 ↦ ha ?_) (ZMod.val_lt _) s h
    exact (ZMod.val_eq_zero _).mp h0
  · obtain ⟨k, s, h⟩ := hζ.exists_pow_left_apply_eq z
    exact ⟨.ofAdd 1 ^ k, s, by rw [map_pow, muSectionHom_ofAdd_one, h]⟩

variable {H : Over S}

/-- **Homomorphisms out of `μ_N` in the presence of a primitive root.** If `ζ` is a primitive
section of `μ_N` over `S`, evaluation `f ↦ f(ζ)` identifies the homomorphisms from `μ_N` to a monoid
scheme `H` over `S` with the sections of `H` killed by `N`. -/
noncomputable def homEquiv [MonObj H] :
    {f : (mu S N).X ⟶ H // IsMonHom f} ≃ {P : 𝟙_ (Over S) ⟶ H // P ^ N = 1} where
  toFun f := ⟨ζ ≫ f.val, have := f.property; comp_pow_eq_one ζ f.val⟩
  invFun P := ⟨hζ.isSplitBy.desc ((zmodMonoidHomEquiv N (𝟙_ (Over S) ⟶ H)).symm P),
    hζ.isSplitBy.isMonHom_desc _⟩
  left_inv f := by
    have := f.property
    refine Subtype.ext (hζ.isSplitBy.eq_desc_iff.mpr fun a ↦ ?_).symm
    rw [muSectionHom_apply, MonObj.pow_comp]
    exact (zmodMonoidHomEquiv_symm_apply ⟨ζ ≫ f.val, comp_pow_eq_one ζ f.val⟩ a.toAdd).symm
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

/-- A homomorphism `f` from `μ_N` to an étale group scheme is an open immersion if none of
`f(ζ), …, f(ζ)^(N - 1)` meets the identity section, for a primitive section `ζ`. -/
theorem isOpenImmersion_left [GrpObj H] [Etale H.hom] (f : (mu S N).X ⟶ H) [IsMonHom f]
    (hf : ∀ k : ℕ, 0 < k → k < N → ∀ s : S,
      ((ζ ≫ f) ^ k).left s ≠ (1 : 𝟙_ (Over S) ⟶ H).left s) : IsOpenImmersion f.left := by
  refine hζ.isSplitBy.isOpenImmersion_left_of_etale f fun a s h ↦ ?_
  by_contra ha
  rw [muSectionHom_apply, MonObj.pow_comp] at h
  exact hf _ (Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero _).mp h0)) (ZMod.val_lt _) s h

end IsPrimitiveSection

end TauCeti.GroupScheme
