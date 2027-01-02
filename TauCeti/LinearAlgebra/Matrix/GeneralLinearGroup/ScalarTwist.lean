/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InvariantLine
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Twisting a matrix representation by a character

Let `ρ : G →* GL n R` be a matrix representation and `η : G →* Rˣ` a character with values in the
units of the same commutative coefficient ring. The **scalar twist** `η.scalarTwist ρ` sends `g`
to the scalar matrix `η g` times `ρ g`. It is again a homomorphism because scalar matrices are
central. In Galois-theoretic language this is the representation `η ⊗ ρ`, written in a fixed
basis; a typical use is to normalize a lift of a residual representation by a finite-order
character before imposing local deformation conditions, as in the minimal weight-one modularity
theorems of Calegari–Geraghty.

The twist is an action of the group of characters on the representations: the trivial character
acts trivially, successive twists multiply their characters, and twisting by `η⁻¹` undoes the
twist by `η`. At each `g` the trace is multiplied by `η g` and the determinant by
`η g ^ Fintype.card n`. Restriction along a homomorphism, change of coefficients, conjugation
by an invertible matrix and passage to the associated linear representation all commute with
twisting, and the projectivization is unchanged. Conversely, two representations with the same
projectivization are twists of each other. If `η` and `ρ` both have finite image then so
does the twist, with at most `|im η| * |im ρ|` elements; when the character has finite image, the
twist has finite image exactly when `ρ` does. Over a field, the twist has an invariant line exactly
when `ρ` does. Entrywise continuity is preserved when the character is continuous.

## Main definitions

* `MonoidHom.scalarTwist η ρ`: the representation `g ↦ η g • ρ g`.

## Main results

* `MonoidHom.one_scalarTwist`, `MonoidHom.scalarTwist_scalarTwist`,
  `MonoidHom.inv_scalarTwist_scalarTwist`: the character group acts by twisting.
* `MonoidHom.scalarTwist_comp`: restriction along a homomorphism commutes with twisting.
* `MonoidHom.trace_scalarTwist_apply`, `MonoidHom.det_scalarTwist_apply`: the trace and the
  determinant of a twist.
* `MonoidHom.map_comp_scalarTwist`: reduction of coefficients commutes with twisting.
* `MonoidHom.conj_comp_scalarTwist`: conjugation commutes with twisting.
* `MonoidHom.projGenLinGroupMk_comp_eq_iff`: two representations have the same projectivization
  exactly when they are twists of each other.
* `MonoidHom.ncard_range_scalarTwist_le`: the image of the twist has at most
  `|im η| * |im ρ|` elements.
* `MonoidHom.finite_range_scalarTwist_iff`: for a character with finite image, the twist has
  finite image exactly when the representation does.
* `MonoidHom.hasInvariantLine_scalarTwist_iff`: over a field, twisting does not change whether
  there is an invariant line.

## References

* F. Calegari, D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), 297–433, Corollaries 1.5 and 1.6.
-/

public section

open Matrix

namespace MonoidHom

variable {G R : Type*} {n : Type*} [Fintype n] [DecidableEq n]

section Monoid

variable [Monoid G] [CommRing R]

/-- The **scalar twist** of a matrix representation `ρ : G →* GL n R` by a character
`η : G →* Rˣ`: the representation sending `g` to the scalar matrix `η g` times `ρ g`, that is,
`η ⊗ ρ` in the given basis. It is built from the commuting pair of homomorphisms
`g ↦ scalar (η g)` and `ρ`. -/
def scalarTwist (η : G →* Rˣ) (ρ : G →* GL n R) : G →* GL n R :=
  (((GeneralLinearGroup.scalar n).comp η).noncommCoprod ρ fun _ _ =>
    GeneralLinearGroup.scalar_commute _ _).comp ((MonoidHom.id G).prod (MonoidHom.id G))

variable (η η' : G →* Rˣ) (ρ : G →* GL n R)

/-- The twist at `g` is the scalar matrix `η g` times `ρ g`. -/
@[simp]
theorem scalarTwist_apply (g : G) :
    η.scalarTwist ρ g = GeneralLinearGroup.scalar n (η g) * ρ g :=
  (rfl)

/-- The matrix of the twist at `g` is the matrix of `ρ g` scaled by `η g`. -/
theorem coe_scalarTwist_apply (g : G) :
    (η.scalarTwist ρ g : Matrix n n R) = (η g : R) • (ρ g : Matrix n n R) := by
  rw [scalarTwist_apply, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply,
    smul_eq_diagonal_mul]

/-- Twisting by the trivial character does nothing. -/
@[simp]
theorem one_scalarTwist : (1 : G →* Rˣ).scalarTwist ρ = ρ := by
  ext g : 1
  simp

/-- Successive twists multiply their characters. -/
@[simp]
theorem scalarTwist_scalarTwist :
    η.scalarTwist (η'.scalarTwist ρ) = (η * η').scalarTwist ρ := by
  ext g : 1
  simp [← mul_assoc]

/-- Restricting a twist along a homomorphism `f` twists the restriction of `ρ` by the
restriction of `η`. -/
@[simp]
theorem scalarTwist_comp {H : Type*} [Monoid H] (f : H →* G) :
    (η.scalarTwist ρ).comp f = (η.comp f).scalarTwist (ρ.comp f) := by
  ext g : 1
  simp

/-- The trace of the twist at `g` is `η g` times the trace of `ρ g`. -/
theorem trace_scalarTwist_apply (g : G) :
    (η.scalarTwist ρ g : Matrix n n R).trace = η g * (ρ g : Matrix n n R).trace := by
  rw [coe_scalarTwist_apply, trace_smul, smul_eq_mul]

/-- The determinant of the twist at `g` is `η g ^ Fintype.card n` times the determinant of
`ρ g`; for `2 × 2` matrices the character enters squared. -/
theorem det_scalarTwist_apply (g : G) :
    GeneralLinearGroup.det (η.scalarTwist ρ g) =
      η g ^ Fintype.card n * GeneralLinearGroup.det (ρ g) := by
  simp

/-- The determinant of the matrix of the twist at `g` is `η g ^ Fintype.card n` times that of
`ρ g`. -/
theorem det_coe_scalarTwist_apply (g : G) :
    (η.scalarTwist ρ g : Matrix n n R).det =
      (η g : R) ^ Fintype.card n * (ρ g : Matrix n n R).det := by
  rw [coe_scalarTwist_apply, det_smul]

/-- The determinant character of the twist is `η ^ Fintype.card n` times that of `ρ`. -/
theorem det_comp_scalarTwist :
    GeneralLinearGroup.det.comp (η.scalarTwist ρ) =
      η ^ Fintype.card n * GeneralLinearGroup.det.comp ρ := by
  ext g : 1
  simp

/-- Change of coefficients along a ring homomorphism commutes with twisting; in particular
the reduction of a twist is the twist of the reduction by the reduced character. -/
theorem map_comp_scalarTwist {S : Type*} [CommRing S] (f : R →+* S) :
    (GeneralLinearGroup.map f).comp (η.scalarTwist ρ) =
      ((Units.map f.toMonoidHom).comp η).scalarTwist ((GeneralLinearGroup.map f).comp ρ) := by
  ext g : 1
  simp [GeneralLinearGroup.map_scalar]

/-- Conjugating by an invertible matrix commutes with twisting, so conjugate representations
have conjugate twists. -/
theorem conj_comp_scalarTwist (a : GL n R) :
    (MulAut.conj a).toMonoidHom.comp (η.scalarTwist ρ) =
      η.scalarTwist ((MulAut.conj a).toMonoidHom.comp ρ) := by
  ext g : 1
  simp only [coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, scalarTwist_apply,
    MulAut.conj_apply]
  rw [← mul_assoc a, ← GeneralLinearGroup.scalar_commute (η g) a]
  simp only [mul_assoc]

/-- Twisting does not change the projectivization of a representation. -/
@[simp]
theorem projGenLinGroupMk_comp_scalarTwist :
    Matrix.ProjGenLinGroup.mk.comp (η.scalarTwist ρ) = Matrix.ProjGenLinGroup.mk.comp ρ := by
  ext g : 1
  simp [Matrix.ProjGenLinGroup.mk_scalar]

/-- **Two matrix representations have the same projectivization exactly when they are twists of each
other** by a character. -/
theorem projGenLinGroupMk_comp_eq_iff {ρ ρ' : G →* GL n R} :
    Matrix.ProjGenLinGroup.mk.comp ρ = Matrix.ProjGenLinGroup.mk.comp ρ' ↔
      ∃ η : G →* Rˣ, η.scalarTwist ρ = ρ' := by
  refine ⟨fun h ↦ ?_, fun ⟨η, hη⟩ ↦ hη ▸ (projGenLinGroupMk_comp_scalarTwist η ρ).symm⟩
  cases isEmpty_or_nonempty n
  · exact ⟨1, MonoidHom.ext fun _ ↦ Units.ext (Subsingleton.elim _ _)⟩
  choose η hη using fun g ↦ Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 (DFunLike.congr_fun h g)
  refine ⟨⟨⟨η, ?_⟩, fun g g' ↦ ?_⟩, MonoidHom.ext fun g ↦ ?_⟩
  · exact GeneralLinearGroup.scalar_injective (n := n) (by simpa using hη 1)
  · refine GeneralLinearGroup.scalar_injective (n := n) (mul_left_cancel (a := ρ (g * g')) ?_)
    rw [hη, map_mul ρ', ← hη, ← hη, map_mul ρ, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc _ (ρ g'), GeneralLinearGroup.scalar_commute, mul_assoc]
  · exact (scalarTwist_apply _ ρ g).trans
      ((GeneralLinearGroup.scalar_commute (η g) (ρ g)).trans (hη g))

/-- The linear representation associated with the twist is the character twist of the linear
representation associated with `ρ`. -/
@[simp]
theorem ofGL_scalarTwist :
    Representation.ofGL (η.scalarTwist ρ) = Representation.charTwist η (Representation.ofGL ρ) :=
  MonoidHom.ext fun g => by
    rw [Representation.charTwist_apply, Representation.ofGL_apply, Representation.ofGL_apply,
      coe_scalarTwist_apply, LinearEquiv.map_smul]

/-- The image of the twist lies in the set of products of scalar matrices from the image of the
character with matrices from the image of the representation. -/
theorem range_scalarTwist_subset :
    Set.range (η.scalarTwist ρ) ⊆
      Set.image2 (fun u x => GeneralLinearGroup.scalar n u * x) (Set.range η) (Set.range ρ) := by
  rintro _ ⟨g, rfl⟩
  exact ⟨η g, ⟨g, rfl⟩, ρ g, ⟨g, rfl⟩, (scalarTwist_apply η ρ g).symm⟩

/-- A twist of a representation with finite image by a character with finite image has finite
image. -/
theorem finite_range_scalarTwist {η : G →* Rˣ} {ρ : G →* GL n R} (hη : (Set.range η).Finite)
    (hρ : (Set.range ρ).Finite) : (Set.range (η.scalarTwist ρ)).Finite :=
  (hη.image2 _ hρ).subset (range_scalarTwist_subset η ρ)

/-- If a matrix coefficient of a representation is continuous and the character is continuous,
then the same matrix coefficient of the twist is continuous. -/
theorem continuous_scalarTwist_apply_apply [TopologicalSpace G] [TopologicalSpace R]
    [ContinuousMul R] {i j : n} (hη : Continuous fun g => (η g : R))
    (hρ : Continuous fun g => (ρ g : Matrix n n R) i j) :
    Continuous fun g => (η.scalarTwist ρ g : Matrix n n R) i j := by
  simp_rw [coe_scalarTwist_apply, Matrix.smul_apply, smul_eq_mul]
  exact hη.mul hρ

/-- Twisting by `η⁻¹` undoes the twist by `η`. -/
theorem inv_scalarTwist_scalarTwist : η⁻¹.scalarTwist (η.scalarTwist ρ) = ρ := by
  rw [scalarTwist_scalarTwist, _root_.inv_mul_cancel η, one_scalarTwist]

/-- Twisting by `η` undoes the twist by `η⁻¹`. -/
theorem scalarTwist_inv_scalarTwist : η.scalarTwist (η⁻¹.scalarTwist ρ) = ρ := by
  rw [scalarTwist_scalarTwist, _root_.mul_inv_cancel η, one_scalarTwist]

/-- Twisting by a fixed character is injective on representations. -/
theorem scalarTwist_injective : Function.Injective (η.scalarTwist (n := n)) :=
  Function.LeftInverse.injective (inv_scalarTwist_scalarTwist η)

/-- Two representations have equal twists by a character exactly when they are equal. -/
@[simp]
theorem scalarTwist_inj {ρ ρ' : G →* GL n R} : η.scalarTwist ρ = η.scalarTwist ρ' ↔ ρ = ρ' :=
  (scalarTwist_injective η).eq_iff

/-- For a character with finite image, the twist of a representation has finite image exactly
when the representation does. -/
theorem finite_range_scalarTwist_iff {η : G →* Rˣ} {ρ : G →* GL n R}
    (hη : (Set.range η).Finite) :
    (Set.range (η.scalarTwist ρ)).Finite ↔ (Set.range ρ).Finite := by
  refine ⟨fun h => ?_, finite_range_scalarTwist hη⟩
  have hη' : (Set.range (η⁻¹ : G →* Rˣ)).Finite := by
    refine (hη.image (·⁻¹)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨η g, ⟨g, rfl⟩, (inv_apply η g).symm⟩
  rw [← inv_scalarTwist_scalarTwist η ρ]
  exact finite_range_scalarTwist hη' h

/-- If the character and the representation have images with `a` and `b` elements, then the
twist has at most `a * b` elements in its image. When `ρ` has infinite image so does the twist,
and both sides are read with `Set.ncard` of an infinite set equal to `0`. -/
theorem ncard_range_scalarTwist_le {η : G →* Rˣ} (hη : (Set.range η).Finite)
    (ρ : G →* GL n R) :
    (Set.range (η.scalarTwist ρ)).ncard ≤ (Set.range η).ncard * (Set.range ρ).ncard := by
  by_cases hρ : (Set.range ρ).Finite
  · exact (Set.ncard_le_ncard (range_scalarTwist_subset η ρ) (hη.image2 _ hρ)).trans
      (Set.ncard_image2_le hη hρ)
  · rw [Set.Infinite.ncard fun h => hρ ((finite_range_scalarTwist_iff hη).mp h)]
    exact Nat.zero_le _

end Monoid

section Field

variable [Monoid G] {K : Type*} [Field K]

/-- **Twisting does not change invariant lines.** Over a field, the twist `η.scalarTwist ρ` has an
invariant line exactly when `ρ` does: each `η g • ρ g` has the same invariant subspaces as
`ρ g`. -/
@[simp]
theorem hasInvariantLine_scalarTwist_iff (η : G →* Kˣ) {ρ : G →* GL n K} :
    (η.scalarTwist ρ).HasInvariantLine ↔ ρ.HasInvariantLine := by
  -- A common eigenvector of the `ρ g` is one of the `η g • ρ g`; twisting by `η⁻¹` reverses this.
  have key (η : G →* Kˣ) (ρ : G →* GL n K) (h : ρ.HasInvariantLine) :
      (η.scalarTwist ρ).HasInvariantLine := by
    obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_eq_smul.1 h
    refine hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨v, hv, fun g ↦ ?_⟩
    obtain ⟨c, hc⟩ := hρ g
    exact ⟨η g * c, by rw [coe_scalarTwist_apply, smul_mulVec, hc, smul_smul]⟩
  refine ⟨fun h ↦ ?_, key η ρ⟩
  simpa only [inv_scalarTwist_scalarTwist] using key η⁻¹ _ h

end Field

section Group

variable [Group G] [CommRing R] (η : G →* Rˣ) (ρ : G →* GL n R)

/-- An element in the kernels of both the character and the representation lies in the kernel
of the twist; for instance, a twist of a representation unramified at a prime by a character
unramified there is again unramified there. -/
theorem ker_inf_ker_le_ker_scalarTwist : η.ker ⊓ ρ.ker ≤ (η.scalarTwist ρ).ker := by
  intro g hg
  simp [(mem_ker.mp hg.1), (mem_ker.mp hg.2)]

end Group

end MonoidHom
