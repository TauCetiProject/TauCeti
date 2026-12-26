/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AlgebraicCocycle
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Galois

/-!
# The Kottwitz set of an affine group over an archimedean local field

Let `F` be `ℝ` or `ℂ`. The Weil group of `F` is an extension of `Gal(ℂ/F)` by `ℂˣ`. For an affine
group `G` over `F`, **Kottwitz's set** `B(F, G)` is the set of classes of algebraic 1-cocycles of
this extension in `G(ℂ)`. It is the archimedean counterpart of the set of Frobenius-twisted
conjugacy classes `TauCeti.MaxUnramifiedCompletion.KottwitzSet`.

Over `ℂ` the Newton map identifies `B(ℂ, G)` with the conjugacy classes of cocharacters of `G`. Over
`ℝ`, an algebraic 1-cocycle `(ν, x)` satisfies `x(j) · conj(x(j)) = ν(-1)`. For `G = 𝔾ₘ` the left
side is positive, so only the cocharacters `z ↦ z ^ m` with `m` even occur.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilGroupReal.extension` and
  `TauCeti.ClassFieldTheory.WeilGroupComplex.extension`: the Weil groups as extensions.
* `TauCeti.ClassFieldTheory.WeilGroupReal.KottwitzSet` and
  `TauCeti.ClassFieldTheory.WeilGroupComplex.KottwitzSet`: the sets `B(ℝ, G)` and `B(ℂ, G)`.

## Main results

* `TauCeti.ClassFieldTheory.WeilGroupReal.baseChangeEquiv_cocycle_j_mul_smul`: the relation
  `x(j) · conj(x(j)) = ν(-1)`.
* `TauCeti.ClassFieldTheory.WeilGroupComplex.kottwitzSetEquiv`: the set `B(ℂ, G)` is the set of
  conjugacy classes of cocharacters of `G`.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §2 and §10.2.
-/

public section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

open TauCeti.CommHopfAlgCat GaloisPoints

namespace WeilGroupReal

/-- The Weil group of `ℝ` as an extension `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1`. -/
noncomputable def extension : GroupExtension ℂˣ WeilGroupReal (ℂ ≃ₐ[ℝ] ℂ) where
  inl := includeComplex
  rightHom := toGalois.toMonoidHom
  inl_injective := includeComplex_injective
  range_inl_eq_ker_rightHom := ker_toGalois.symm
  rightHom_surjective := toGalois_surjective

@[simp]
theorem extension_inl (z : ℂˣ) : extension.inl z = includeComplex z :=
  (rfl)

@[simp]
theorem extension_rightHom (w : WeilGroupReal) : extension.rightHom w = toGalois w :=
  (rfl)

/-- **Kottwitz's set `B(ℝ, G)`** of the affine group `G` over `ℝ` with coordinate Hopf algebra `H`:
the classes of algebraic 1-cocycles of the Weil group of `ℝ` in `G(ℂ)`. -/
abbrev KottwitzSet (H : _root_.CommHopfAlgCat.{0} ℝ) : Type :=
  AlgebraicH1 extension H

/-- The value `x(j)` of an algebraic 1-cocycle `(ν, x)` of `W_ℝ` satisfies
`x(j) · conj(x(j)) = ν(-1)`. -/
theorem baseChangeEquiv_cocycle_j_mul_smul {H : _root_.CommHopfAlgCat.{0} ℝ}
    (b : AlgebraicCocycle extension H) :
    baseChangeEquiv ℝ ℂ H (b.cocycle j * Complex.conjAe • b.cocycle j) =
      Cocharacter.pointsHom ℂ b.cocharacter.hom (-1) := by
  rw [← b.baseChangeEquiv_cocycle_inl, extension_inl, ← j_mul_j, b.cocycle_mul, extension_rightHom,
    toGalois_j]

end WeilGroupReal

namespace WeilGroupComplex

/-- The Weil group of `ℂ` as an extension `1 → ℂˣ → W_ℂ → Gal(ℂ/ℂ) → 1`. -/
noncomputable def extension : GroupExtension ℂˣ WeilGroupComplex (ℂ ≃ₐ[ℂ] ℂ) where
  inl := MonoidHom.id _
  rightHom := 1
  inl_injective := Function.injective_id
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.ker_one]
    exact MonoidHom.range_eq_top.mpr Function.surjective_id
  rightHom_surjective _ := ⟨1, Subsingleton.elim _ _⟩

@[simp]
theorem extension_inl (z : ℂˣ) : extension.inl z = z :=
  (rfl)

/-- **Kottwitz's set `B(ℂ, G)`** of the affine group `G` over `ℂ` with coordinate Hopf algebra `H`:
the classes of algebraic 1-cocycles of the Weil group of `ℂ` in `G(ℂ)`. -/
abbrev KottwitzSet (H : _root_.CommHopfAlgCat.{0} ℂ) : Type :=
  AlgebraicH1 extension H

/-- The Newton map identifies `B(ℂ, G)` with the conjugacy classes of cocharacters of `G`. -/
noncomputable def kottwitzSetEquiv (H : _root_.CommHopfAlgCat.{0} ℂ) :
    KottwitzSet H ≃ CocharacterClass (baseChange (K := ℂ) H) :=
  Equiv.ofBijective AlgebraicH1.newton AlgebraicH1.newton_bijective

@[simp]
theorem kottwitzSetEquiv_apply {H : _root_.CommHopfAlgCat.{0} ℂ} (c : KottwitzSet H) :
    kottwitzSetEquiv H c = AlgebraicH1.newton c :=
  (rfl)

end WeilGroupComplex

end TauCeti.ClassFieldTheory
