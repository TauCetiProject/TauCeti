/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Equivariant homomorphisms for actions through endomorphisms with coefficients

An action of an `R`-algebra `E` on an abelian variety `A` through endomorphisms with
coefficients in `R` is an `R`-algebra homomorphism `E →ₐ[R] R ⊗[ℤ] End A`. For `R = ℚ` its
target is the rational endomorphism algebra `End0 A`, and such actions are the field actions
that define abelian varieties of `GL₂`-type. A homomorphism with coefficients between two
abelian varieties carrying actions of the same algebra is equivariant when it intertwines
them. This file develops that notion.

A rational homomorphism `f : A → B` intertwines `α ∈ End0 A` and `β ∈ End0 B` when
`f ∘ α = β ∘ f`, which in categorical order reads `α ≫ f = f ≫ β`. Intertwining is compatible
with identities, composition and inverses, and is closed under the algebra operations on both
sides, so equivariance can be checked on generators of the acting algebra.

For a native homomorphism `f`, rational intertwining is the classical condition with a common
denominator: some nonzero integer `n` makes `n • α` and `n • β` integral endomorphisms `a` and
`b`, and `a ≫ f = f ≫ b`. The condition does not depend on the denominator: for every other
choice of `n`, `a` and `b`, the integral homomorphisms `a ≫ f` and `f ≫ b` have the same rational
homomorphism, and integral homomorphisms embed into rational ones because the pointwise
homomorphism group is torsion-free in every characteristic (`AbelianVariety.Hom.hasUniqueRoots`),
so `a ≫ f = f ≫ b` for every choice.
The excluded denominator `n = 0` would make every homomorphism equivariant.

## Main declarations

* `CoefficientHom.Intertwines f α β`: the coefficient homomorphism `f` intertwines `α` and `β`.
* `CoefficientHom.IsEquivariant f ιA ιB`: `f` intertwines the two actions `ιA` and `ιB`.
* `CoefficientHom.intertwines_ofHom_iff`: rational intertwining of a native homomorphism is
  integral intertwining with a common nonzero denominator.
* `CoefficientHom.Intertwines.comp_eq`: independence of the chosen denominator.
* `CoefficientHom.IsEquivariant.comp` and `CoefficientHom.IsEquivariant.inverse`: equivariance
  is preserved by composition and by inverses of rational isomorphisms.
* `CoefficientHom.isEquivariant_of_adjoin_eq_top`: equivariance on generators suffices.
* `intertwines_iff_coefficientEndAlgEquiv_eq`: an isomorphism with coefficients in `R` intertwines
  `α` and `β` exactly when `AbelianVariety.coefficientEndAlgEquiv` takes `α` to `β`.

## References

* J. S. Milne, *Abelian Varieties*, revised 2022 version of the article in *Arithmetic Geometry*
  (Cornell–Silverman), Lemma 12.2: `Hom(A, B)` is torsion-free in every characteristic.
* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2, proof of Theorem 2.1.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v w

variable {K : Type u} [Field K]

open scoped Hom

namespace CoefficientHom

variable {R : Type v} [CommRing R] {A B C : AbelianVariety K}

/-! ### Intertwining -/

/-- A homomorphism `f : A → B` with coefficients in `R` intertwines `α` and `β`, endomorphisms
of `A` and of `B` with coefficients in `R`, when `f ∘ α = β ∘ f`. In the categorical order of
`CoefficientHom.comp` this reads `α ≫ f = f ≫ β`. -/
def Intertwines (f : CoefficientHom R A B) (α : R ⊗[ℤ] End A) (β : R ⊗[ℤ] End B) : Prop :=
  comp ((endEquiv R A).symm α) f = comp f ((endEquiv R B).symm β)

/-- Unfold intertwining to an equation of coefficient homomorphisms. -/
lemma intertwines_iff {f : CoefficientHom R A B} {α : R ⊗[ℤ] End A} {β : R ⊗[ℤ] End B} :
    Intertwines f α β ↔ comp ((endEquiv R A).symm α) f = comp f ((endEquiv R B).symm β) :=
  Iff.rfl

/-- The identity intertwines two endomorphisms exactly when they are equal. -/
@[simp] lemma intertwines_id_iff {α β : R ⊗[ℤ] End A} :
    Intertwines (id R A) α β ↔ α = β := by
  rw [intertwines_iff, id_comp, comp_id, (endEquiv R A).symm.injective.eq_iff]

/-- The identity intertwines every endomorphism with itself. -/
lemma intertwines_id (α : R ⊗[ℤ] End A) : Intertwines (id R A) α α :=
  intertwines_id_iff.mpr rfl

/-- Intertwining homomorphisms compose. -/
lemma Intertwines.comp {f : CoefficientHom R A B} {g : CoefficientHom R B C}
    {α : R ⊗[ℤ] End A} {β : R ⊗[ℤ] End B} {γ : R ⊗[ℤ] End C}
    (hf : Intertwines f α β) (hg : Intertwines g β γ) :
    Intertwines (CoefficientHom.comp f g) α γ := by
  rw [intertwines_iff] at hf hg ⊢
  rw [← comp_assoc, hf, comp_assoc, hg, comp_assoc]

/-- The inverse of an intertwining isomorphism with coefficients intertwines in the opposite
direction. -/
lemma Intertwines.inverse {f : CoefficientHom R A B} {g : CoefficientHom R B A}
    {α : R ⊗[ℤ] End A} {β : R ⊗[ℤ] End B} (h : Intertwines f α β)
    (hfg : CoefficientHom.comp f g = id R A) (hgf : CoefficientHom.comp g f = id R B) :
    Intertwines g β α := by
  rw [intertwines_iff] at h ⊢
  calc CoefficientHom.comp ((endEquiv R B).symm β) g
      = CoefficientHom.comp (CoefficientHom.comp g f)
          (CoefficientHom.comp ((endEquiv R B).symm β) g) := by rw [hgf, id_comp]
    _ = CoefficientHom.comp g
          (CoefficientHom.comp (CoefficientHom.comp f ((endEquiv R B).symm β)) g) := by
        simp only [comp_assoc]
    _ = CoefficientHom.comp g ((endEquiv R A).symm α) := by
        rw [← h, comp_assoc, hfg, comp_id]

/-- The homomorphisms intertwining two fixed endomorphisms are closed under addition. -/
lemma Intertwines.add_left {f g : CoefficientHom R A B} {α : R ⊗[ℤ] End A}
    {β : R ⊗[ℤ] End B} (hf : Intertwines f α β) (hg : Intertwines g α β) :
    Intertwines (f + g) α β := by
  rw [intertwines_iff] at hf hg ⊢
  rw [map_add, map_add, LinearMap.add_apply, hf, hg]

/-- The homomorphisms intertwining two fixed endomorphisms are closed under scalars. -/
lemma Intertwines.smul_left {f : CoefficientHom R A B} {α : R ⊗[ℤ] End A}
    {β : R ⊗[ℤ] End B} (hf : Intertwines f α β) (r : R) :
    Intertwines (r • f) α β := by
  rw [intertwines_iff] at hf ⊢
  rw [map_smul, map_smul, LinearMap.smul_apply, hf]

/-- The zero homomorphism intertwines any two endomorphisms. -/
@[simp] lemma intertwines_zero (α : R ⊗[ℤ] End A) (β : R ⊗[ℤ] End B) :
    Intertwines (0 : CoefficientHom R A B) α β := by
  simp only [intertwines_iff, map_zero, LinearMap.zero_apply]

/-- If `f` intertwines `α` with `β` and `α'` with `β'`, it intertwines their sums. -/
lemma Intertwines.add_right {f : CoefficientHom R A B} {α α' : R ⊗[ℤ] End A}
    {β β' : R ⊗[ℤ] End B} (h : Intertwines f α β) (h' : Intertwines f α' β') :
    Intertwines f (α + α') (β + β') := by
  rw [intertwines_iff] at h h' ⊢
  rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, h, h']

/-- If `f` intertwines `α` with `β` and `α'` with `β'`, it intertwines their products. -/
lemma Intertwines.mul_right {f : CoefficientHom R A B} {α α' : R ⊗[ℤ] End A}
    {β β' : R ⊗[ℤ] End B} (h : Intertwines f α β) (h' : Intertwines f α' β') :
    Intertwines f (α * α') (β * β') := by
  rw [intertwines_iff] at h h' ⊢
  rw [endEquiv_symm_mul, endEquiv_symm_mul, comp_assoc, h, ← comp_assoc, h', comp_assoc]

/-- If `f` intertwines `α` with `β`, it intertwines their multiples by the same scalar. -/
lemma Intertwines.smul_right {f : CoefficientHom R A B} {α : R ⊗[ℤ] End A}
    {β : R ⊗[ℤ] End B} (h : Intertwines f α β) (r : R) :
    Intertwines f (r • α) (r • β) := by
  rw [intertwines_iff] at h ⊢
  rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, h]

/-- Every homomorphism with coefficients intertwines the two units. -/
@[simp] lemma intertwines_one (f : CoefficientHom R A B) : Intertwines f 1 1 := by
  rw [intertwines_iff, endEquiv_symm_one, endEquiv_symm_one, id_comp, comp_id]

/-! ### Rational intertwining of native homomorphisms -/

/-- If a native homomorphism `f` rationally intertwines `α` and `β`, then for every choice of
integer `n` with `n • α` and `n • β` the images of integral endomorphisms `a` and `b`, the
composites `a ≫ f` and `f ≫ b` have the same rational homomorphism. -/
lemma Intertwines.ofHom_comp_eq {f : A ⟶ B} {α : End0 A} {β : End0 B}
    (h : Intertwines (ofHom ℚ f) α β) {n : ℤ} {a : A ⟶ A} {b : B ⟶ B}
    (ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • α) (hb : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b = n • β) :
    ofHom ℚ (a ≫ f) = ofHom ℚ (f ≫ b) := by
  rw [intertwines_iff] at h
  rw [← comp_ofHom, ← comp_ofHom, ← intCast_smul_endEquiv_symm_eq_ofHom ha,
    ← intCast_smul_endEquiv_symm_eq_ofHom hb, map_smul, map_smul, LinearMap.smul_apply, h]

/-- If a native homomorphism `f` rationally intertwines `α` and `β`, then for every integer `n`
with `n • α` and `n • β` the images of integral endomorphisms `a` and `b`, the integral
homomorphisms satisfy `a ≫ f = f ≫ b`. -/
lemma Intertwines.comp_eq {f : A ⟶ B} {α : End0 A} {β : End0 B}
    (h : Intertwines (ofHom ℚ f) α β) {n : ℤ} {a : A ⟶ A} {b : B ⟶ B}
    (ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • α) (hb : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b = n • β) :
    a ≫ f = f ≫ b :=
  ofHom_injective (h.ofHom_comp_eq ha hb)

/-- A native homomorphism `f` rationally intertwines `α` and `β` exactly when some nonzero
integer `n` makes `n • α` and `n • β` the images of integral endomorphisms `a` and `b` with
`a ≫ f = f ≫ b`. -/
theorem intertwines_ofHom_iff {f : A ⟶ B} {α : End0 A} {β : End0 B} :
    Intertwines (ofHom ℚ f) α β ↔ ∃ n : ℤ, n ≠ 0 ∧ ∃ (a : A ⟶ A) (b : B ⟶ B),
      (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • α ∧ (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b = n • β ∧
        a ≫ f = f ≫ b := by
  constructor
  · intro h
    obtain ⟨n₁, a, hn₁, ha⟩ := exists_zsmul_eq_ofHom ((endEquiv ℚ A).symm α)
    obtain ⟨n₂, b, hn₂, hb⟩ := exists_zsmul_eq_ofHom ((endEquiv ℚ B).symm β)
    have ha₀ := one_tmul_ofHom_zpow (one_tmul_ofHom_eq_zsmul_iff.mpr ha) n₂
    have hb₀ := one_tmul_ofHom_zpow (one_tmul_ofHom_eq_zsmul_iff.mpr hb) n₁
    rw [mul_comm] at hb₀
    exact ⟨_, mul_ne_zero hn₂ hn₁, a ^ n₂, b ^ n₁, ha₀, hb₀, h.comp_eq ha₀ hb₀⟩
  · rintro ⟨n, hn, a, b, ha, hb, hab⟩
    rw [intertwines_iff]
    refine (smul_right_injective _ (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).eq_iff.mp ?_
    calc (n : ℚ) • comp ((endEquiv ℚ A).symm α) (ofHom ℚ f)
        = ofHom ℚ (a ≫ f) := by
          rw [← LinearMap.smul_apply, ← map_smul, intCast_smul_endEquiv_symm_eq_ofHom ha,
            comp_ofHom]
      _ = (n : ℚ) • comp (ofHom ℚ f) ((endEquiv ℚ B).symm β) := by
          rw [hab, ← map_smul, intCast_smul_endEquiv_symm_eq_ofHom hb, comp_ofHom]

/-! ### Equivariance for algebra actions -/

variable {E : Type w} [Semiring E] [Algebra R E]

/-- A homomorphism `f : A → B` with coefficients in `R` is equivariant for actions `ιA` and `ιB`
of an `R`-algebra `E` on `A` and on `B` when it intertwines `ιA x` and `ιB x` for every
`x : E`. -/
def IsEquivariant (f : CoefficientHom R A B) (ιA : E →ₐ[R] R ⊗[ℤ] End A)
    (ιB : E →ₐ[R] R ⊗[ℤ] End B) : Prop :=
  ∀ x : E, Intertwines f (ιA x) (ιB x)

/-- Unfold equivariance to intertwining at every element of the acting algebra. -/
lemma isEquivariant_iff {f : CoefficientHom R A B} {ιA : E →ₐ[R] R ⊗[ℤ] End A}
    {ιB : E →ₐ[R] R ⊗[ℤ] End B} :
    IsEquivariant f ιA ιB ↔ ∀ x : E, Intertwines f (ιA x) (ιB x) :=
  Iff.rfl

/-- The identity is equivariant for two actions on the same abelian variety exactly when the
actions coincide. -/
@[simp] lemma isEquivariant_id_iff {ι ι' : E →ₐ[R] R ⊗[ℤ] End A} :
    IsEquivariant (id R A) ι ι' ↔ ι = ι' := by
  simp only [isEquivariant_iff, intertwines_id_iff, AlgHom.ext_iff]

/-- The identity is equivariant for the same action on both sides. -/
lemma isEquivariant_id (ι : E →ₐ[R] R ⊗[ℤ] End A) : IsEquivariant (id R A) ι ι :=
  isEquivariant_id_iff.mpr rfl

/-- Equivariant homomorphisms compose. -/
lemma IsEquivariant.comp {f : CoefficientHom R A B} {g : CoefficientHom R B C}
    {ιA : E →ₐ[R] R ⊗[ℤ] End A} {ιB : E →ₐ[R] R ⊗[ℤ] End B} {ιC : E →ₐ[R] R ⊗[ℤ] End C}
    (hf : IsEquivariant f ιA ιB) (hg : IsEquivariant g ιB ιC) :
    IsEquivariant (CoefficientHom.comp f g) ιA ιC :=
  fun x => (hf x).comp (hg x)

/-- The inverse of an equivariant isomorphism with coefficients is equivariant. With rational
coefficients this applies to the rational inverse of an equivariant isogeny. -/
lemma IsEquivariant.inverse {f : CoefficientHom R A B} {g : CoefficientHom R B A}
    {ιA : E →ₐ[R] R ⊗[ℤ] End A} {ιB : E →ₐ[R] R ⊗[ℤ] End B} (h : IsEquivariant f ιA ιB)
    (hfg : CoefficientHom.comp f g = id R A) (hgf : CoefficientHom.comp g f = id R B) :
    IsEquivariant g ιB ιA :=
  fun x => (h x).inverse hfg hgf

/-- Equivariant homomorphisms are closed under addition. -/
lemma IsEquivariant.add {f g : CoefficientHom R A B} {ιA : E →ₐ[R] R ⊗[ℤ] End A}
    {ιB : E →ₐ[R] R ⊗[ℤ] End B} (hf : IsEquivariant f ιA ιB) (hg : IsEquivariant g ιA ιB) :
    IsEquivariant (f + g) ιA ιB :=
  fun x => (hf x).add_left (hg x)

/-- Equivariant homomorphisms are closed under scalars. -/
lemma IsEquivariant.smul {f : CoefficientHom R A B} {ιA : E →ₐ[R] R ⊗[ℤ] End A}
    {ιB : E →ₐ[R] R ⊗[ℤ] End B} (hf : IsEquivariant f ιA ιB) (r : R) :
    IsEquivariant (r • f) ιA ιB :=
  fun x => (hf x).smul_left r

/-- The zero homomorphism is equivariant. -/
@[simp] lemma isEquivariant_zero (ιA : E →ₐ[R] R ⊗[ℤ] End A) (ιB : E →ₐ[R] R ⊗[ℤ] End B) :
    IsEquivariant (0 : CoefficientHom R A B) ιA ιB :=
  fun x => intertwines_zero (ιA x) (ιB x)

/-- Multiplication by an integer is equivariant for any action on both sides. -/
lemma isEquivariant_ofHom_mulBy (ι : E →ₐ[R] R ⊗[ℤ] End A) (n : ℤ) :
    IsEquivariant (ofHom R (mulBy A n)) ι ι := by
  rw [ofHom_mulBy, ← Int.cast_smul_eq_zsmul R]
  exact (isEquivariant_id ι).smul (n : R)

/-- Every homomorphism with coefficients in `R` is equivariant for the scalar actions of `R`. -/
@[simp] lemma isEquivariant_ofId (f : CoefficientHom R A B) :
    IsEquivariant f (Algebra.ofId R (R ⊗[ℤ] End A)) (Algebra.ofId R (R ⊗[ℤ] End B)) :=
  fun r => by
    rw [Algebra.ofId_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact (intertwines_one f).smul_right r

/-- Equivariance needs only be checked on a set generating the acting algebra. -/
theorem isEquivariant_of_adjoin_eq_top {f : CoefficientHom R A B}
    {ιA : E →ₐ[R] R ⊗[ℤ] End A} {ιB : E →ₐ[R] R ⊗[ℤ] End B} {s : Set E}
    (hs : Algebra.adjoin R s = ⊤) (h : ∀ x ∈ s, Intertwines f (ιA x) (ιB x)) :
    IsEquivariant f ιA ιB := by
  intro x
  induction (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact (intertwines_one f).smul_right r
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact hx.add_right hy
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul]
    exact hx.mul_right hy

/-- A native homomorphism `f` is equivariant for rational actions `ιA` and `ιB` exactly when
for every `x : E` some nonzero integer `n` makes `n • ιA x` and `n • ιB x` the images of
integral endomorphisms `a` and `b` with `a ≫ f = f ≫ b`. -/
theorem isEquivariant_ofHom_iff {E : Type w} [Semiring E] [Algebra ℚ E] {f : A ⟶ B}
    {ιA : E →ₐ[ℚ] End0 A} {ιB : E →ₐ[ℚ] End0 B} :
    IsEquivariant (ofHom ℚ f) ιA ιB ↔ ∀ x : E, ∃ n : ℤ, n ≠ 0 ∧ ∃ (a : A ⟶ A) (b : B ⟶ B),
      (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = n • ιA x ∧ (1 : ℚ) ⊗ₜ[ℤ] End.ofHom b = n • ιB x ∧
        a ≫ f = f ≫ b :=
  forall_congr' fun _ => intertwines_ofHom_iff

end CoefficientHom

/-! ### Intertwining by isomorphisms with coefficients -/

variable {A B : AbelianVariety K}

/-- An isomorphism `e` with coefficients in `R` intertwines an endomorphism `α` of its source with
`β` exactly when `β` is the image of `α` under `AbelianVariety.coefficientEndAlgEquiv`:
`coefficientEndAlgEquiv e α` is the unique `β` with `α ≫ e = e ≫ β`. For a homomorphism `f` that
becomes invertible with coefficients in `R`, take `e = AbelianVariety.coefficientIso R f`, whose
coefficient homomorphism is that of `f` (`AbelianVariety.homLinearEquiv_coefficientIso_hom`). -/
theorem intertwines_iff_coefficientEndAlgEquiv_eq {R : Type v} [CommRing R]
    (e : (⟨A⟩ : WithCoefficients R K) ≅ ⟨B⟩) {α : R ⊗[ℤ] End A} {β : R ⊗[ℤ] End B} :
    CoefficientHom.Intertwines (WithCoefficients.homLinearEquiv ⟨A⟩ ⟨B⟩ e.hom) α β ↔
      coefficientEndAlgEquiv e α = β := by
  obtain ⟨x, rfl⟩ := (WithCoefficients.endAlgEquiv (⟨A⟩ : WithCoefficients R K)).surjective α
  obtain ⟨y, rfl⟩ := (WithCoefficients.endAlgEquiv (⟨B⟩ : WithCoefficients R K)).surjective β
  have h : x.asHom ≫ e.hom = e.hom ≫ y.asHom ↔ e.conj x = y := by
    rw [← Iso.inv_comp_eq, ← Iso.conj_apply_asHom]
    exact ⟨fun h ↦ CategoryTheory.End.ext h, congrArg _⟩
  rw [coefficientEndAlgEquiv_endAlgEquiv, (WithCoefficients.endAlgEquiv _).injective.eq_iff,
    CoefficientHom.intertwines_iff, Iso.conjAlgEquiv_apply, ← h]
  -- Composition in `WithCoefficients R K` is `CoefficientHom.comp` (`homLinearEquiv_comp`).
  simpa only [WithCoefficients.homLinearEquiv_comp (A := ⟨A⟩) (C := ⟨B⟩),
    WithCoefficients.endAlgEquiv_apply ⟨A⟩, WithCoefficients.endAlgEquiv_apply ⟨B⟩,
    LinearEquiv.symm_apply_apply] using
    (WithCoefficients.homLinearEquiv (⟨A⟩ : WithCoefficients R K) ⟨B⟩).injective.eq_iff
      (a := x.asHom ≫ e.hom) (b := e.hom ≫ y.asHom)

end TauCeti.AlgebraicGeometry.AbelianVariety
