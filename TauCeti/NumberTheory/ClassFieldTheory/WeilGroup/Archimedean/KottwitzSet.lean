/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AlgebraicCocycle
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension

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
