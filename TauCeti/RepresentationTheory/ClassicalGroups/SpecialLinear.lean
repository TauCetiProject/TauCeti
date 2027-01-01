/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Scalar
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.Irreducible.CentralRestriction
import TauCeti.RepresentationTheory.Subrepresentation.ProportionalOperators
-- `FiniteField.card_cast_subgroup_card_ne_zero`: a finite group of units has invertible order.
import Mathlib.FieldTheory.Finite.Basic
-- `Representation.isInternal_charEigenspace_pow`, the decomposition by the powers of a faithful
-- character, applied to the group of determinant-one scalar matrices.
import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Restriction from `GL` to `SL`, and extension back

Every finite-dimensional irreducible representation of the general linear group over
an algebraically closed field stays irreducible on the special linear group. Scalar
matrices act by scalars by Schur's lemma, and every invertible matrix is a scalar
multiple of a determinant-one matrix. Thus restriction introduces no new invariant
subspaces. No rationality or characteristic assumption is needed for this result.

Restriction does lose the determinant: twisting by a power of `det` does not change the
restriction to `SL` (`Representation.charTwist_det_zpow_comp_toGL`). For representations on which
the scalar matrices act through characters `z ↦ z ^ a` and `z ↦ z ^ b`, this is the only
information lost. A linear map intertwining the two restrictions intertwines the `GL` actions
once the first is twisted by `det ^ t`, where `b = a + |ι| t`, because every invertible matrix is a
determinant-one matrix times a scalar matrix. Such a `t` exists as soon as the intertwiner is
nonzero: a primitive `|ι|`-th root of unity `ζ` gives the scalar matrix `ζ` of determinant one, on
which the intertwiner forces `ζ ^ a = ζ ^ b`. So the restrictions are equivalent exactly when one
representation is a determinant twist of the other
(`Representation.nonempty_equiv_comp_toGL_iff`). The root of unity is what fails when the
characteristic divides `|ι|`, and that hypothesis cannot be dropped: over an algebraically closed
field of characteristic `2`, the determinant of `GL₂` followed by the inverse of the Frobenius is a
character that is trivial on `SL₂` but on which the scalar `z` acts by `z ^ 1`.

Conversely, over an algebraically closed field, a representation `ρ` of `SL` extends to `GL` as
soon as the determinant-one scalar matrices act on it by a power character `z ↦ z ^ a`. Every
invertible matrix is then a product `toGL s * scalar z`, and the operator `z ^ a • ρ s` does not
depend on the factorization, because two factorizations differ by a determinant-one scalar matrix
(`Representation.extendToGL`). The extension has the same invariant subspaces as `ρ`, so one is
irreducible, or completely reducible, exactly when the other is.

Over any field, algebraically closed or not, an arbitrary representation of `SL` is the sum of its
parts of central weight `a` (`Representation.centralWeightSubrepresentation`), the
subrepresentations on which the determinant-one scalar matrices act by `z ↦ z ^ a`. Indeed, for
nonempty `ι` these matrices form a finite group isomorphic to the `|ι|`-th roots of unity in the
field. Its order is invertible in the field, so the representation decomposes under the powers of
the faithful character `z ↦ z` (`Representation.isInternal_charEigenspace_pow`), and the summands
lie in these parts. For empty `ι` the group `SL` is trivial, and the whole representation has
central weight `0`. An irreducible `ρ` equals one of them
(`Representation.IsIrreducible.exists_forall_apply_eq_zpow_smul`). Over an algebraically closed
field, each part extends to `GL` by the previous paragraph.

## Main definitions

* `Representation.extendToGL`: over an algebraically closed field, the extension to `GL` of a
  representation of `SL` on which the determinant-one scalar matrices act by `z ↦ z ^ a`, with
  every scalar matrix acting by `z ^ a`.
* `Representation.subrepresentationExtendToGLOrderIso`: the correspondence between the invariant
  subspaces of the extension and those of the original representation.
* `Representation.centralWeightSubrepresentation`: the subrepresentation of a representation of
  `SL` on which the determinant-one scalar matrices act by `z ↦ z ^ a`.

## Main results

* `Representation.isIrreducible_comp_toGL_iff`: a finite-dimensional representation of `GL` is
  irreducible on `SL` exactly when it is irreducible. The version
  `Representation.isIrreducible_comp_toGL_iff_of_roots` allows matrices over any commutative ring
  in which, in positive rank, every unit has a root of degree the matrix size.
* `Representation.charTwist_det_zpow_comp_toGL`: a determinant twist has the same restriction to
  `SL`.
* `Representation.dvd_sub_of_isIntertwiningMap_comp_toGL` and
  `Representation.isIntertwiningMap_charTwist_det_zpow_of_comp_toGL`: a nonzero intertwiner of
  the restrictions forces the scalar exponents to agree modulo `|ι|`, and then intertwines the
  matching determinant twist on all of `GL`.
* `Representation.nonempty_equiv_comp_toGL_iff`: two representations of `GL` with scalar central
  characters restrict to equivalent representations of `SL` exactly when one is equivalent to a
  determinant twist of the other.
* `Representation.extendToGL_comp_toGL` and `Representation.extendToGL_scalar`: the extension
  restricts to the original representation, and scalar matrices act on it by `z ↦ z ^ a`.
* `Representation.existsUnique_comp_toGL_eq_and_apply_scalar`: the extension with a prescribed
  scalar character is unique.
* `Representation.isIrreducible_extendToGL_iff` and
  `Representation.isSemisimpleRepresentation_extendToGL_iff`: the extension is irreducible, or
  completely reducible, exactly when the original representation is.
* `Representation.iSup_toSubmodule_centralWeightSubrepresentation`: every representation of `SL`
  over a field is the sum of its parts of central weight `a`.
* `Representation.IsIrreducible.exists_forall_apply_eq_zpow_smul`: on an irreducible
  representation of `SL`, the determinant-one scalar matrices act by a power character.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2 (1999), Chapter 7, Appendix 2, pp. 444–445.
* The decomposition into parts of central weight `a` follows the eigenprojections of the central
  element `ζ I` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CompleteReducibilitySL.lean`, by Colin
  Defant (Apache-2.0).
-/

public section

namespace Representation

variable {ι k V : Type*} [Fintype ι] [DecidableEq ι] [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Let `K` be a commutative ring in which, in positive rank, every unit has a root of degree the
matrix size. A finite-dimensional representation of `GL ι K` over an algebraically closed field `k`
is irreducible on `SL ι K` exactly when it is irreducible on `GL ι K`. -/
theorem isIrreducible_comp_toGL_iff_of_roots {K : Type*} [CommRing K]
    (hK : Nonempty ι → ∀ u : Kˣ, ∃ z : Kˣ, z ^ Fintype.card ι = u)
    (ρ : Representation k (Matrix.GeneralLinearGroup ι K) V) :
    Representation.IsIrreducible (ρ.comp Matrix.SpecialLinearGroup.toGL) ↔ ρ.IsIrreducible := by
  refine isIrreducible_comp_iff_of_forall_exists_mem_center ρ _ fun g ↦ ?_
  obtain ⟨s, z, rfl⟩ := g.exists_toGL_mul_scalar_eq_of_roots hK
  exact ⟨_, TauCeti.scalar_mem_center z, s, (Matrix.GeneralLinearGroup.scalar_commute z _).symm⟩

/-- A finite-dimensional representation of `GL ι K` over an algebraically closed field `k` is
irreducible on `SL ι K` exactly when it is irreducible on `GL ι K`, including in rank zero. The
matrix field `K` is algebraically closed, and need not be `k`. -/
@[simp]
theorem isIrreducible_comp_toGL_iff {K : Type*} [Field K] [IsAlgClosed K]
    (ρ : Representation k (Matrix.GeneralLinearGroup ι K) V) :
    Representation.IsIrreducible (ρ.comp Matrix.SpecialLinearGroup.toGL) ↔ ρ.IsIrreducible :=
  isIrreducible_comp_toGL_iff_of_roots
    (fun _ => IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero) ρ

section CommRing

open Matrix

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
  [AddCommGroup V] [Module K V]

/-- **A determinant twist is invisible on `SL`**: twisting a representation of `GL` by a power of
the determinant does not change its restriction to the special linear group. -/
@[simp]
theorem charTwist_det_zpow_comp_toGL (ρ : Representation K (GL ι K) V) (t : ℤ) :
    (charTwist ((GeneralLinearGroup.det : GL ι K →* Kˣ) ^ t) ρ).comp SpecialLinearGroup.toGL =
      ρ.comp SpecialLinearGroup.toGL := by
  ext s v
  simp

end CommRing

section Twist

open Matrix

variable {ι K V W : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K (GL ι K) V} {σ : Representation K (GL ι K) W}

/-- **A nonzero intertwiner of the restrictions to `SL` matches the scalar exponents modulo the
matrix size.** If scalar matrices act on `ρ` by `z ↦ z ^ a` and on `σ` by `z ↦ z ^ b`, and a nonzero
linear map intertwines the restrictions of `ρ` and `σ` to `SL ι K`, then `|ι|` divides `b - a`: a
primitive `|ι|`-th root of unity `ζ` is a scalar matrix of determinant one, and the intertwiner
forces `ζ ^ a = ζ ^ b`. -/
theorem dvd_sub_of_isIntertwiningMap_comp_toGL [NeZero (Fintype.card ι)]
    [HasEnoughRootsOfUnity K (Fintype.card ι)] {a b : ℤ}
    (ha : ∀ (z : Kˣ) (v : V), ρ (GeneralLinearGroup.scalar ι z) v = ((z ^ a : Kˣ) : K) • v)
    (hb : ∀ (z : Kˣ) (w : W), σ (GeneralLinearGroup.scalar ι z) w = ((z ^ b : Kˣ) : K) • w)
    {f : V →ₗ[K] W}
    (hf : IsIntertwiningMap (ρ.comp SpecialLinearGroup.toGL) (σ.comp SpecialLinearGroup.toGL) f)
    (hf0 : f ≠ 0) :
    (Fintype.card ι : ℤ) ∣ b - a := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card ι)
  let u : Kˣ := (hζ.isUnit (NeZero.ne _)).unit
  have hu : IsPrimitiveRoot u (Fintype.card ι) := IsPrimitiveRoot.coe_units_iff.mp hζ
  -- The scalar matrix `u` has determinant `u ^ |ι| = 1`, so it lies in `SL ι K`.
  let s : SpecialLinearGroup ι K :=
    ⟨GeneralLinearGroup.scalar ι u, by
      rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.det_scalar, hu.pow_eq_one,
        Units.val_one]⟩
  have hs : SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι u := Units.ext rfl
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf0 (LinearMap.ext h)
  have h := hf.isIntertwining s v
  simp only [MonoidHom.coe_comp, Function.comp_apply, hs, ha, hb, map_smul] at h
  have hab : u ^ a = u ^ b := Units.ext (smul_left_injective K hv h)
  rw [← hu.zpow_eq_one_iff_dvd, _root_.zpow_sub, hab, mul_inv_cancel]

/-- **An intertwiner of the restrictions to `SL` intertwines a determinant twist on all of `GL`.**
If scalar matrices act on `ρ` by `z ↦ z ^ a` and on `σ` by `z ↦ z ^ (a + |ι| t)`, then a linear map
intertwining the restrictions of `ρ` and `σ` to `SL ι K` intertwines the twist of `ρ` by `det ^ t`
with `σ`, since over an algebraically closed field every invertible matrix is a determinant-one
matrix times a scalar matrix. -/
theorem isIntertwiningMap_charTwist_det_zpow_of_comp_toGL [IsAlgClosed K] {a t : ℤ}
    (ha : ∀ (z : Kˣ) (v : V), ρ (GeneralLinearGroup.scalar ι z) v = ((z ^ a : Kˣ) : K) • v)
    (hb : ∀ (z : Kˣ) (w : W),
      σ (GeneralLinearGroup.scalar ι z) w = ((z ^ (a + Fintype.card ι * t) : Kˣ) : K) • w)
    {f : V →ₗ[K] W}
    (hf : IsIntertwiningMap (ρ.comp SpecialLinearGroup.toGL) (σ.comp SpecialLinearGroup.toGL) f) :
    (charTwist ((GeneralLinearGroup.det : GL ι K →* Kˣ) ^ t) ρ).IsIntertwiningMap σ f := by
  refine ⟨fun g v => ?_⟩
  obtain ⟨s, z, rfl⟩ := g.exists_toGL_mul_scalar_eq
  have hs := hf.isIntertwining s v
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hs
  simp only [charTwist_apply_apply, pow_apply, map_mul, mul_apply_eq_comp, ha, hb,
    map_smul, hs, SpecialLinearGroup.coeToGL_det, GeneralLinearGroup.det_scalar, smul_smul]
  rw [← Units.val_mul, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add, add_comm,
    _root_.one_zpow, Units.val_one, mul_one]

/-- **Two representations of `GL` restrict to equivalent representations of `SL` exactly when one
is a determinant twist of the other.** Let scalar matrices act on a nonzero `ρ` by `z ↦ z ^ a` and
on `σ` by `z ↦ z ^ b`, over an algebraically closed field whose characteristic does not divide
`|ι|`. Then the restrictions of `ρ` and `σ` to `SL ι K` are equivalent exactly when
`b = a + |ι| t` for an integer `t` such that the twist of `ρ` by `det ^ t` is equivalent to `σ`. -/
theorem nonempty_equiv_comp_toGL_iff [IsAlgClosed K] [NeZero (Fintype.card ι : K)] [Nontrivial V]
    {a b : ℤ}
    (ha : ∀ (z : Kˣ) (v : V), ρ (GeneralLinearGroup.scalar ι z) v = ((z ^ a : Kˣ) : K) • v)
    (hb : ∀ (z : Kˣ) (w : W), σ (GeneralLinearGroup.scalar ι z) w = ((z ^ b : Kˣ) : K) • w) :
    Nonempty (Equiv (ρ.comp SpecialLinearGroup.toGL) (σ.comp SpecialLinearGroup.toGL)) ↔
      ∃ t : ℤ, b = a + Fintype.card ι * t ∧
        Nonempty ((charTwist ((GeneralLinearGroup.det : GL ι K →* Kˣ) ^ t) ρ).Equiv σ) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨t, _, ⟨e⟩⟩ => ?_⟩
  · have : NeZero (Fintype.card ι) := .of_neZero_natCast K
    have he : IsIntertwiningMap (ρ.comp SpecialLinearGroup.toGL) (σ.comp SpecialLinearGroup.toGL)
        e.toLinearMap := ⟨IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap⟩
    have he0 : e.toLinearMap ≠ 0 := fun h => by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (e.injective (by simpa using LinearMap.congr_fun h v))
    obtain ⟨t, ht⟩ := dvd_sub_of_isIntertwiningMap_comp_toGL ha hb he he0
    have hbt : b = a + Fintype.card ι * t := by omega
    subst hbt
    exact ⟨t, rfl, ⟨Equiv.mk e.toLinearEquiv fun g => LinearMap.ext
      ((isIntertwiningMap_charTwist_det_zpow_of_comp_toGL ha hb he).isIntertwining g)⟩⟩
  · rw [← charTwist_det_zpow_comp_toGL ρ t]
    exact ⟨Equiv.mk e.toLinearEquiv fun s => LinearMap.ext fun v =>
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (SpecialLinearGroup.toGL s) v⟩

end Twist

section Extension

open Matrix

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommMonoid V] [Module K V]

/-- If the determinant-one scalar matrices act on `ρ` by `z ↦ z ^ a`, two factorizations of the
same invertible matrix as a determinant-one matrix times a scalar matrix give the same operator
`z ^ a • ρ s`. -/
private theorem zpow_smul_eq_of_toGL_mul_scalar_eq {ρ : Representation K (SpecialLinearGroup ι K) V}
    {a : ℤ} (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v)
    {s s' : SpecialLinearGroup ι K} {z z' : Kˣ}
    (h : SpecialLinearGroup.toGL s * GeneralLinearGroup.scalar ι z =
      SpecialLinearGroup.toGL s' * GeneralLinearGroup.scalar ι z') :
    ((z ^ a : Kˣ) : K) • ρ s = ((z' ^ a : Kˣ) : K) • ρ s' := by
  have hu : SpecialLinearGroup.toGL (s'⁻¹ * s) = GeneralLinearGroup.scalar ι (z' * z⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq, h]
  have hs : s = s' * (s'⁻¹ * s) := by group
  ext v
  conv_lhs => rw [hs, map_mul]
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, ha _ _ hu, map_smul, smul_smul]
  rw [← Units.val_mul, ← mul_zpow, mul_comm z, inv_mul_cancel_right]

variable [IsAlgClosed K] (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
  (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
    SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
      ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v)

/-- The operator `z ^ a • ρ s` attached to the chosen factorization `g = toGL s * scalar z`. This
is an implementation detail of `Representation.extendToGL`, whose interface is
`Representation.extendToGL_toGL_mul_scalar`. -/
private noncomputable def extendToGLFun (g : GL ι K) : Module.End K V :=
  ((g.exists_toGL_mul_scalar_eq.choose_spec.choose ^ a : Kˣ) : K) •
    ρ g.exists_toGL_mul_scalar_eq.choose

variable {ρ a}

include ha in
private theorem extendToGLFun_eq {g : GL ι K} {s : SpecialLinearGroup ι K} {z : Kˣ}
    (h : SpecialLinearGroup.toGL s * GeneralLinearGroup.scalar ι z = g) :
    extendToGLFun ρ a g = ((z ^ a : Kˣ) : K) • ρ s :=
  zpow_smul_eq_of_toGL_mul_scalar_eq ha
    (g.exists_toGL_mul_scalar_eq.choose_spec.choose_spec.trans h.symm)

variable (ρ a)

/-- **The extension of a representation of `SL` to `GL`.** Over an algebraically closed field,
every invertible matrix factors as `toGL s * scalar z` with `s` of determinant one
(`Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq`). If the determinant-one scalar matrices
act on `ρ` by `z ↦ z ^ a`, then `toGL s * scalar z ↦ z ^ a • ρ s` does not depend on the
factorization, and it is a representation of `GL ι K` restricting to `ρ`
(`Representation.extendToGL_comp_toGL`) on which every scalar matrix `z` acts by `z ^ a`
(`Representation.extendToGL_scalar`). -/
noncomputable def extendToGL : Representation K (GL ι K) V where
  toFun := extendToGLFun ρ a
  map_one' := by
    rw [extendToGLFun_eq ha (s := 1) (z := 1) (by rw [map_one, map_one, one_mul]), _root_.one_zpow,
      Units.val_one, one_smul, map_one]
  map_mul' g h := by
    obtain ⟨s, z, rfl⟩ := g.exists_toGL_mul_scalar_eq
    obtain ⟨t, w, rfl⟩ := h.exists_toGL_mul_scalar_eq
    rw [extendToGLFun_eq ha rfl, extendToGLFun_eq ha rfl,
      extendToGLFun_eq ha (s := s * t) (z := z * w) (by
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (SpecialLinearGroup.toGL t),
          ← GeneralLinearGroup.scalar_commute z (SpecialLinearGroup.toGL t)]
        simp only [mul_assoc]),
      map_mul, mul_zpow, Units.val_mul, smul_mul_smul_comm, mul_smul]

/-- On a factorization `toGL s * scalar z`, the extension acts by `z ^ a • ρ s`. -/
theorem extendToGL_toGL_mul_scalar (s : SpecialLinearGroup ι K) (z : Kˣ) :
    extendToGL ρ a ha (SpecialLinearGroup.toGL s * GeneralLinearGroup.scalar ι z) =
      ((z ^ a : Kˣ) : K) • ρ s :=
  extendToGLFun_eq ha rfl

/-- **The extension restricts to the original representation** on `SL ι K`. -/
@[simp]
theorem extendToGL_comp_toGL : (extendToGL ρ a ha).comp SpecialLinearGroup.toGL = ρ := by
  ext s v
  have h := extendToGL_toGL_mul_scalar ρ a ha s 1
  rw [map_one, mul_one] at h
  simp [h]

/-- The extension acts on a determinant-one matrix by the original representation. -/
@[simp]
theorem extendToGL_toGL (s : SpecialLinearGroup ι K) :
    extendToGL ρ a ha (SpecialLinearGroup.toGL s) = ρ s :=
  congrArg (· s) (extendToGL_comp_toGL ρ a ha)

/-- **A scalar matrix `z` acts on the extension by `z ^ a`.** -/
@[simp]
theorem extendToGL_scalar (z : Kˣ) (v : V) :
    extendToGL ρ a ha (GeneralLinearGroup.scalar ι z) v = ((z ^ a : Kˣ) : K) • v := by
  have h := extendToGL_toGL_mul_scalar ρ a ha 1 z
  rw [map_one, one_mul] at h
  simp [h]

include ha in
/-- **Extending a representation of `SL` to `GL` with a prescribed scalar character is unique.**
Over an algebraically closed field, a representation of `SL` on which the determinant-one scalar
matrices act by `z ↦ z ^ a` extends uniquely to a representation of `GL` on which every scalar
matrix acts by `z ↦ z ^ a`. The extension is `Representation.extendToGL`. -/
theorem existsUnique_comp_toGL_eq_and_apply_scalar :
    ∃! σ : Representation K (GL ι K) V, σ.comp SpecialLinearGroup.toGL = ρ ∧
      ∀ (z : Kˣ) (v : V), σ (GeneralLinearGroup.scalar ι z) v = ((z ^ a : Kˣ) : K) • v := by
  refine ⟨extendToGL ρ a ha, ⟨extendToGL_comp_toGL ρ a ha, extendToGL_scalar ρ a ha⟩,
    fun σ ⟨hσ, hσz⟩ => MonoidHom.ext fun g => LinearMap.ext fun v => ?_⟩
  obtain ⟨s, z, rfl⟩ := g.exists_toGL_mul_scalar_eq
  rw [map_mul, mul_apply_eq_comp, hσz, map_smul, ← MonoidHom.comp_apply, hσ,
    extendToGL_toGL_mul_scalar, LinearMap.smul_apply]

end Extension

section ExtensionSubrepresentation

open Matrix

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι] [Field K] [IsAlgClosed K]

section AddCommMonoid

variable [AddCommMonoid V] [Module K V]

/-- **A representation of `SL ι K` and its extension to `GL ι K` have the same invariant
subspaces**, since every scalar matrix acts on the extension by a scalar. Both directions keep the
underlying submodule. -/
noncomputable def subrepresentationExtendToGLOrderIso
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
    (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v) :
    Subrepresentation (extendToGL ρ a ha) ≃o Subrepresentation ρ :=
  subrepresentationOrderIsoOfSMul _ ρ
    (fun g => by
      obtain ⟨s, z, rfl⟩ := g.exists_toGL_mul_scalar_eq
      exact ⟨s, _, extendToGL_toGL_mul_scalar ρ a ha s z⟩)
    fun s => ⟨SpecialLinearGroup.toGL s, 1, by simp⟩

/-- The invariant subspace of `SL ι K` attached to one of the extension has the same underlying
submodule. -/
@[simp]
theorem subrepresentationExtendToGLOrderIso_apply_toSubmodule
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
    (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v)
    (S : Subrepresentation (extendToGL ρ a ha)) :
    (subrepresentationExtendToGLOrderIso ρ a ha S).toSubmodule = S.toSubmodule :=
  toSubmodule_subrepresentationOrderIsoOfSMul ..

/-- The invariant subspace of the extension attached to one of `SL ι K` has the same underlying
submodule. -/
@[simp]
theorem subrepresentationExtendToGLOrderIso_symm_apply_toSubmodule
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
    (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v)
    (S : Subrepresentation ρ) :
    ((subrepresentationExtendToGLOrderIso ρ a ha).symm S).toSubmodule = S.toSubmodule :=
  toSubmodule_subrepresentationOrderIsoOfSMul_symm ..

end AddCommMonoid

variable [AddCommGroup V] [Module K V]

/-- The extension is irreducible exactly when the original representation of `SL ι K` is: both
have the same invariant subspaces, since every scalar matrix acts on the extension by a scalar. -/
@[simp]
theorem isIrreducible_extendToGL_iff (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
    (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v) :
    (extendToGL ρ a ha).IsIrreducible ↔ ρ.IsIrreducible :=
  (subrepresentationExtendToGLOrderIso ρ a ha).isSimpleOrder_iff

/-- **The extension is completely reducible exactly when the original representation of `SL ι K`
is**, over an algebraically closed field: both have the same invariant subspaces. -/
@[simp]
theorem isSemisimpleRepresentation_extendToGL_iff
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ)
    (ha : ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v) :
    (extendToGL ρ a ha).IsSemisimpleRepresentation ↔ ρ.IsSemisimpleRepresentation :=
  (subrepresentationExtendToGLOrderIso ρ a ha).complementedLattice_iff

end ExtensionSubrepresentation

section CentralWeight

open Matrix TauCeti.Matrix.SpecialLinearGroup

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι]

/-- **The part of central weight `a`** of a representation of `SL ι K`: the subrepresentation of
the vectors on which every scalar matrix `z` of determinant one acts by `z ^ a`. The scalars `z`
satisfy `z ^ |ι| = 1`, so it depends only on `a` modulo `|ι|`. -/
def centralWeightSubrepresentation [CommRing K] [AddCommMonoid V] [Module K V]
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ) : Subrepresentation ρ where
  toSubmodule := weightSpace (ρ.comp (scalarRootsOfUnity ι K))
    ((Units.coeHom K).comp ((rootsOfUnity (Fintype.card ι) K).subtype ^ a))
  apply_mem_toSubmodule g v hv := map_mem_weightSpace_of_commute hv fun z => by
    have hcomm : Commute (scalarRootsOfUnity ι K z) g := SpecialLinearGroup.toGL_injective <| by
      rw [map_mul, map_mul, toGL_scalarRootsOfUnity, GeneralLinearGroup.scalar_commute]
    exact hcomm.map ρ

/-- The part of central weight `a` is the weight space, for the character `z ↦ z ^ a`, of the group
of `|ι|`-th roots of unity acting by scalar matrices. -/
theorem toSubmodule_centralWeightSubrepresentation [CommRing K] [AddCommMonoid V] [Module K V]
    (ρ : Representation K (SpecialLinearGroup ι K) V) (a : ℤ) :
    (ρ.centralWeightSubrepresentation a).toSubmodule =
      weightSpace (ρ.comp (scalarRootsOfUnity ι K))
        ((Units.coeHom K).comp ((rootsOfUnity (Fintype.card ι) K).subtype ^ a)) :=
  (rfl)

/-- A vector has central weight `a` when every scalar matrix `z` of determinant one acts on it by
`z ^ a`. -/
@[simp]
theorem mem_centralWeightSubrepresentation [CommRing K] [AddCommMonoid V] [Module K V]
    {ρ : Representation K (SpecialLinearGroup ι K) V} {a : ℤ} {v : V} :
    v ∈ ρ.centralWeightSubrepresentation a ↔ ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ρ s v = ((z ^ a : Kˣ) : K) • v := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_centralWeightSubrepresentation,
    mem_weightSpace]
  refine ⟨fun h s z hs => ?_, fun h z => ?_⟩
  · obtain ⟨hz, rfl⟩ := toGL_eq_scalar_iff.mp hs
    simpa using h ⟨z, hz⟩
  · simpa using h _ _ (toGL_scalarRootsOfUnity z)

variable [Field K] [AddCommGroup V] [Module K V]

/-- **A representation of `SL ι K` over a field is the sum of its parts of central weight `a`**,
`a ∈ ℤ`. For nonempty `ι` the scalar matrices of determinant one form a group isomorphic to the
`|ι|`-th roots of unity of `K`, whose order is invertible in `K`, so the representation decomposes
under the powers of the inclusion character. For empty `ι` the group is trivial, and the whole
representation has central weight `0`. No hypothesis on the field, on the dimension or on the
representation is needed. -/
theorem iSup_toSubmodule_centralWeightSubrepresentation
    (ρ : Representation K (SpecialLinearGroup ι K) V) :
    ⨆ a : ℤ, (ρ.centralWeightSubrepresentation a).toSubmodule = ⊤ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · refine top_le_iff.mp fun v _ => Submodule.mem_iSup_of_mem 0 ?_
    rw [Subrepresentation.mem_toSubmodule, mem_centralWeightSubrepresentation]
    intro s z _
    rw [Subsingleton.elim s 1, map_one, one_apply_eq_self, zpow_zero, Units.val_one, one_smul]
  have : NeZero (Fintype.card ι) := ⟨(Fintype.card_pos_iff.mpr ⟨i⟩).ne'⟩
  let H := rootsOfUnity (Fintype.card ι) K
  have hcard : IsUnit (Nat.card H : K) := by
    let := Fintype.ofFinite H
    rw [isUnit_iff_ne_zero, Nat.card_eq_fintype_card]
    exact FiniteField.card_cast_subgroup_card_ne_zero H
  have hint := isInternal_charEigenspace_pow (ρ.comp (scalarRootsOfUnity ι K)) (χ := H.subtype)
    H.subtype_injective hcard
  rw [← top_le_iff, ← hint.submodule_iSup_eq_top]
  refine iSup_le fun j v hv => Submodule.mem_iSup_of_mem ((j : ℕ) : ℤ) ?_
  rw [toSubmodule_centralWeightSubrepresentation, mem_weightSpace]
  simpa using (mem_charEigenspace_iff _ _).mp hv

/-- **The determinant-one scalar matrices act on an irreducible representation of `SL` by a power
character.** Let `ρ` be an irreducible representation of `SL ι K` over a field. Then there is an
integer `a` such that every scalar matrix `z` of determinant one acts by `z ^ a`. For nonempty `ι`
these scalars `z` are the `|ι|`-th roots of unity; for empty `ι` the group is trivial and `a = 0`
works. When `K` is algebraically closed, `Representation.extendToGL` therefore extends `ρ` to
`GL ι K`. -/
theorem IsIrreducible.exists_forall_apply_eq_zpow_smul
    (ρ : Representation K (SpecialLinearGroup ι K) V) [hρ : ρ.IsIrreducible] :
    ∃ a : ℤ, ∀ (s : SpecialLinearGroup ι K) (z : Kˣ),
      SpecialLinearGroup.toGL s = GeneralLinearGroup.scalar ι z →
        ∀ v, ρ s v = ((z ^ a : Kˣ) : K) • v := by
  have := hρ.nontrivial
  -- Some part of central weight `a` is nonzero, hence everything.
  obtain ⟨a, ha⟩ := bot_lt_iSup.mp
    (ρ.iSup_toSubmodule_centralWeightSubrepresentation.symm ▸ bot_lt_top)
  have htop := (eq_bot_or_eq_top (ρ.centralWeightSubrepresentation a)).resolve_left
    fun h => ha.ne' (h ▸ Subrepresentation.toSubmodule_bot)
  exact ⟨a, fun s z hs v => mem_centralWeightSubrepresentation.mp
    (htop ▸ Subrepresentation.mem_top) s z hs⟩

end CentralWeight

end Representation
