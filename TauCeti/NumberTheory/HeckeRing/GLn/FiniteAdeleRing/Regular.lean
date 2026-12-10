/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import TauCeti.NumberTheory.HeckeRing.Basic

/-!
# Regular elements of adelic Hecke rings

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` the finite adeles of `K` and `n` a
finite index set, and let `(H, Δ)` be a Hecke pair in `GL_n(𝔸_f)`. For a CM field `E` with
`R = 𝓞_E`, the intended instance is `H = TauCeti.similitudePrincipalLevel E n 𝔑` and
`Δ = TauCeti.unitarySimilitudesPlus E n`, whose Hecke ring is meant to model the Hecke algebra
`𝓗(𝔑)`; that identification is not made here.

An element `f` of the Hecke ring, a finitely supported function on the double cosets `H g H`
with `g ∈ Δ`, is **regular** (`HeckeRing.IsRegularHecke`) if every `y ∈ GL_n(K)` with
`f(x⁻¹ y⁻¹ x) ≠ 0` for some `x ∈ GL_n(𝔸_f)` has separable characteristic polynomial; here
`f(g) ≠ 0` means that `g` lies in a double coset on which `f` is nonzero.

Regularity only depends on the double cosets where `f` is nonzero, so the regular elements form
a submodule (`HeckeRing.regularHeckeSubmodule`), and a single-coset element `b·[D]` with nonzero
coefficient `b` (a multiple of the basis element `[D]`) is regular exactly when every rational
element with a conjugate of its inverse in `D` has separable characteristic polynomial
(`HeckeRing.isRegularHecke_single_iff`).

## Main definitions

* `HeckeRing.IsRegularHecke f`: the element `f` of the Hecke ring is regular.
* `HeckeRing.regularHeckeSubmodule Δ H S`: the submodule of regular elements.

## Main results

* `HeckeRing.IsRegularHecke.of_support_subset`: an element whose support is contained in that of a
  regular element is regular.
* `HeckeRing.isRegularHecke_single_iff`: regularity of a single-coset element with nonzero
  coefficient.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (`New.Variety.IsRegularHecke`); Apache 2.0,
  descended from https://github.com/lsernau/grh-lean. The source states regularity for the
  coset function of an element of the group ring; here it is stated for an element of Tau Ceti's
  Hecke ring of an arbitrary Hecke pair in `GL_n(𝔸_f)`, over the finite adeles of any Dedekind
  domain.
-/

public section

open IsDedekindDomain Matrix

namespace HeckeRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : Type*} [Fintype n] [DecidableEq n]
  {Δ : Submonoid (GL n (FiniteAdeleRing R K))} {H : Subgroup (GL n (FiniteAdeleRing R K))}
  {S : Type*}

/-- An element `f` of the Hecke ring of `(H, Δ)` in `GL_n(𝔸_f)` is **regular** if every
`y ∈ GL_n(K)` such that `x⁻¹ y⁻¹ x` lies in a double coset where `f` is nonzero, for some
`x ∈ GL_n(𝔸_f)`, has separable characteristic polynomial. -/
def IsRegularHecke [Zero S] (f : HeckeRing Δ H S) : Prop :=
  ∀ ⦃D : HeckeCoset Δ H H⦄ ⦃x : GL n (FiniteAdeleRing R K)⦄ ⦃y : GL n K⦄, f D ≠ 0 →
    x⁻¹ * (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y)⁻¹ * x ∈ D.toSet →
      (y : Matrix n n K).charpoly.Separable

/-- Unfolding `HeckeRing.IsRegularHecke`. -/
theorem isRegularHecke_iff [Zero S] {f : HeckeRing Δ H S} :
    IsRegularHecke f ↔ ∀ ⦃D : HeckeCoset Δ H H⦄ ⦃x : GL n (FiniteAdeleRing R K)⦄ ⦃y : GL n K⦄,
      f D ≠ 0 →
        x⁻¹ * (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y)⁻¹ * x ∈ D.toSet →
          (y : Matrix n n K).charpoly.Separable :=
  Iff.rfl

/-- **Regularity only sees the support**: if the support of `g` is contained in that of the
regular element `f`, then `g` is regular. -/
theorem IsRegularHecke.of_support_subset [Zero S] {f g : HeckeRing Δ H S}
    (hf : IsRegularHecke f) (hg : g.support ⊆ f.support) : IsRegularHecke g :=
  fun _ _ _ hD hx ↦ hf (HeckeCosetModule.mem_support_iff.1
    (hg (HeckeCosetModule.mem_support_iff.2 hD))) hx

section AddCommMonoid

variable [AddCommMonoid S]

/-- `0` is regular. -/
@[simp]
theorem isRegularHecke_zero : IsRegularHecke (0 : HeckeRing Δ H S) :=
  fun D _ _ hD ↦ absurd (HeckeCosetModule.zero_apply D) hD

/-- A sum of regular elements is regular. -/
theorem IsRegularHecke.add {f g : HeckeRing Δ H S} (hf : IsRegularHecke f)
    (hg : IsRegularHecke g) : IsRegularHecke (f + g) := by
  intro D x y hD hx
  rw [HeckeCosetModule.add_apply] at hD
  by_cases hfD : f D = 0
  · exact hg (by simpa [hfD] using hD) hx
  · exact hf hfD hx

end AddCommMonoid

section Semiring

variable [Semiring S]

/-- A scalar multiple of a regular element is regular. -/
theorem IsRegularHecke.smul {f : HeckeRing Δ H S} (hf : IsRegularHecke f) (c : S) :
    IsRegularHecke (c • f) :=
  hf.of_support_subset fun D hD ↦ by
    rw [HeckeCosetModule.mem_support_iff, HeckeCosetModule.smul_apply] at hD
    exact HeckeCosetModule.mem_support_iff.2 (right_ne_zero_of_mul hD)

variable (Δ H S) in
/-- The **regular elements** of the Hecke ring of `(H, Δ)` in `GL_n(𝔸_f)`, as a submodule. -/
def regularHeckeSubmodule : Submodule S (HeckeRing Δ H S) where
  carrier := {f | IsRegularHecke f}
  add_mem' := IsRegularHecke.add
  zero_mem' := isRegularHecke_zero
  smul_mem' c _ hf := IsRegularHecke.smul hf c

/-- Membership in `HeckeRing.regularHeckeSubmodule` is regularity. -/
@[simp]
theorem mem_regularHeckeSubmodule {f : HeckeRing Δ H S} :
    f ∈ regularHeckeSubmodule Δ H S ↔ IsRegularHecke f :=
  Iff.rfl

end Semiring

/-- **Regular single-coset elements**: for `b ≠ 0`, the single-coset element `b·[D]`, a multiple
of the basis element `[D]`, is regular if and only if every `y ∈ GL_n(K)` such that
`x⁻¹ y⁻¹ x ∈ D` for some `x ∈ GL_n(𝔸_f)` has separable characteristic polynomial. -/
theorem isRegularHecke_single_iff [Zero S] {D : HeckeCoset Δ H H} {b : S} (hb : b ≠ 0) :
    IsRegularHecke (HeckeCosetModule.single S D b) ↔
      ∀ ⦃x : GL n (FiniteAdeleRing R K)⦄ ⦃y : GL n K⦄,
        x⁻¹ * (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) y)⁻¹ * x ∈ D.toSet →
          (y : Matrix n n K).charpoly.Separable := by
  classical
  refine ⟨fun h x y hx ↦ h (by simpa using hb) hx, fun h D' x y hD' hx ↦ ?_⟩
  -- the single-coset element is nonzero only at `D`
  obtain rfl : D = D' := by
    by_contra hne
    simp [hne] at hD'
  exact h hx

end HeckeRing
