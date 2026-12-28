/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Smoothness
public import TauCeti.NumberTheory.MaassForms.Laplacian
public import TauCeti.NumberTheory.MaassForms.Petersson

/-!
# Maass forms and Maass cusp forms of level `N` with nebentypus

A **Maass form** of weight `0`, level `N`, nebentypus `χ` and Laplace eigenvalue `λ` is a function
`f : ℍ → ℂ` that is

* smooth on `ℍ` (`TauCeti.UpperHalfPlane.IsSmoothOnUpperHalfPlane`),
* automorphic: `f (γ z) = χ (d_γ) f z` for every `γ ∈ Γ₀(N)` (`TauCeti.MaassForms.IsAutomorphic`),
* an eigenfunction of the nonnegative hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`,
  `Δ f = λ f` (`TauCeti.UpperHalfPlane.hyperbolicLaplacian`), and
* square-integrable on `Γ₀(N) \ ℍ` (`TauCeti.MaassForms.IsSquareIntegrable`).

It is a **Maass cusp form** if moreover every cusp integral `∫₀^N f(σ(x + iy)) dx` vanishes
(`TauCeti.MaassForms.IsCuspidal`), which for an automorphic function is the vanishing of the
constant term at every regular cusp. These are the objects whose spectral parameters, Hecke
eigenvalues and `L`-functions the theory of Maass forms studies; this file defines the two
predicates, the complex vector spaces `M(N, χ, λ)` and `S(N, χ, λ)` they cut out, and their first
structural properties.

* **Linear structure.** Both predicates are closed under addition and complex scalars, so they
  define submodules of `ℍ → ℂ`. Smoothness supplies the continuity under which cusp integrals and
  square-integrability are additive, and the `C²` regularity under which `Δ` is linear.
* **The parity lemma.** `-I ∈ Γ₀(N)` acts trivially on `ℍ`, so for odd `χ` every automorphic
  function is `0`: `M(N, χ, λ) = 0` unless `χ (-1) = 1`.
* **Raising the level.** For `M ∣ N` with `N` positive, a Maass (cusp) form of level `M` and
  nebentypus `χ` is one of level `N` and nebentypus `χ` changed to level `N`:
  `S(M, χ, λ) ≤ S(N, χ, λ)` inside `ℍ → ℂ`. This is the inclusion through which oldforms arise.
* **Constants.** For `N` positive and trivial character, a constant is a Maass form with eigenvalue
  `0`, and a nonzero constant is not a cusp form. A nonzero Maass form has exactly one eigenvalue.

## Main definitions

* `TauCeti.MaassForms.IsMaassForm N χ λ f`: `f` is a Maass form of level `N`, nebentypus `χ` and
  eigenvalue `λ`.
* `TauCeti.MaassForms.IsMaassCuspForm N χ λ f`: `f` is moreover cuspidal.
* `TauCeti.MaassForms.maassFormSpace N χ λ`, `TauCeti.MaassForms.maassCuspSpace N χ λ`: the
  submodules `M(N, χ, λ)` and `S(N, χ, λ)` of `ℍ → ℂ`.

## Main results

* `TauCeti.MaassForms.IsMaassForm.add`, `TauCeti.MaassForms.IsMaassForm.const_smul` and their
  cuspidal counterparts: closure under the linear operations.
* `TauCeti.MaassForms.maassFormSpace_eq_bot_of_odd`,
  `TauCeti.MaassForms.maassCuspSpace_eq_bot_of_odd`: the parity lemma.
* `TauCeti.MaassForms.maassFormSpace_le_maassFormSpace_changeLevel`,
  `TauCeti.MaassForms.maassCuspSpace_le_maassCuspSpace_changeLevel`: raising the level.
* `TauCeti.MaassForms.isMaassForm_const`, `TauCeti.MaassForms.not_isMaassCuspForm_const`: for `N`
  positive, a constant lies in `M(N, 1, 0)`, and a nonzero one not in `S(N, 1, 0)`.
* `TauCeti.MaassForms.IsMaassForm.eigenvalue_eq`: a nonzero Maass form determines its eigenvalue.
* `TauCeti.MaassForms.IsMaassCuspForm.constantTerm_eq_zero`: the constant term of a cusp form
  vanishes at every regular cusp.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, §§3.1–3.2 (automorphic forms as eigenfunctions of the Laplacian, cusp forms).
* A. R. Booker, M. Lee and A. Strömbergsson, *Twist-minimal trace formulas and the Selberg
  eigenvalue conjecture*, J. London Math. Soc. **102** (2020), arXiv:1803.06016, §1.1 (Maass
  forms of level `N` with character).
-/

public section

open UpperHalfPlane CongruenceSubgroup
open TauCeti.UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {lam μ : ℝ} {f g : ℍ → ℂ}

/-! ### Maass forms -/

/-- **A Maass form** of weight `0` for `Γ₀(N)` with nebentypus `χ` and Laplace eigenvalue `lam`:
a smooth function on `ℍ`, automorphic for `Γ₀(N)` with nebentypus `χ`, satisfying `Δ f = lam f`
for the nonnegative hyperbolic Laplacian `Δ = -y² (∂ₓ² + ∂ᵧ²)`, and square-integrable on
`Γ₀(N) \ ℍ`. -/
structure IsMaassForm (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℝ) (f : ℍ → ℂ) : Prop where
  /-- A Maass form is smooth on `ℍ`. -/
  isSmooth : IsSmoothOnUpperHalfPlane f
  /-- A Maass form is automorphic for `Γ₀(N)` with nebentypus `χ`. -/
  isAutomorphic : IsAutomorphic N χ f
  /-- A Maass form is an eigenfunction of the hyperbolic Laplacian with eigenvalue `lam`. -/
  hyperbolicLaplacian_eq : ∀ z, hyperbolicLaplacian f z = lam * f z
  /-- A Maass form is square-integrable on `Γ₀(N) \ ℍ`. -/
  isSquareIntegrable : IsSquareIntegrable N f

theorem isMaassForm_iff :
    IsMaassForm N χ lam f ↔ IsSmoothOnUpperHalfPlane f ∧ IsAutomorphic N χ f ∧
      (∀ z, hyperbolicLaplacian f z = lam * f z) ∧ IsSquareIntegrable N f :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A Maass form is continuous. -/
theorem IsMaassForm.continuous (hf : IsMaassForm N χ lam f) : Continuous f :=
  hf.isSmooth.continuous

/-- The eigenvalue equation `Δ f = lam f` of a Maass form, as an equation of functions. -/
theorem IsMaassForm.hyperbolicLaplacian_eq_smul (hf : IsMaassForm N χ lam f) :
    hyperbolicLaplacian f = (lam : ℂ) • f :=
  funext hf.hyperbolicLaplacian_eq

/-- The zero function is a Maass form for every level, nebentypus and eigenvalue. -/
theorem isMaassForm_zero : IsMaassForm N χ lam 0 where
  isSmooth := Pi.zero_def (M := fun _ : ℍ ↦ ℂ) ▸ isSmoothOnUpperHalfPlane_const 0
  isAutomorphic := isAutomorphic_zero
  hyperbolicLaplacian_eq z := by
    rw [Pi.zero_def, hyperbolicLaplacian_const, Pi.zero_apply, mul_zero]
  isSquareIntegrable := isSquareIntegrable_zero

/-- Maass forms with the same level, nebentypus and eigenvalue are closed under addition. -/
theorem IsMaassForm.add (hf : IsMaassForm N χ lam f) (hg : IsMaassForm N χ lam g) :
    IsMaassForm N χ lam (f + g) where
  isSmooth := hf.isSmooth.add hg.isSmooth
  isAutomorphic := hf.isAutomorphic.add hg.isAutomorphic
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_add (hf.isSmooth.contDiffAt 2 z) (hg.isSmooth.contDiffAt 2 z),
      hf.hyperbolicLaplacian_eq, hg.hyperbolicLaplacian_eq, Pi.add_apply, mul_add]
  isSquareIntegrable := hf.isSquareIntegrable.add hg.isSquareIntegrable hf.isAutomorphic
    hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable

/-- Maass forms are closed under complex scalars. -/
theorem IsMaassForm.const_smul (hf : IsMaassForm N χ lam f) (c : ℂ) :
    IsMaassForm N χ lam (c • f) where
  isSmooth := hf.isSmooth.const_smul c
  isAutomorphic := hf.isAutomorphic.const_smul c
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_const_smul c (hf.isSmooth.contDiffAt 2 z), hf.hyperbolicLaplacian_eq,
      Pi.smul_apply, smul_eq_mul, mul_left_comm]
  isSquareIntegrable := hf.isSquareIntegrable.const_smul c

/-- **Constants are Maass forms** of eigenvalue `0` with trivial nebentypus, at every positive
level. -/
theorem isMaassForm_const [NeZero N] (c : ℂ) : IsMaassForm N 1 0 (fun _ ↦ c) where
  isSmooth := isSmoothOnUpperHalfPlane_const c
  isAutomorphic := isAutomorphic_const c
  hyperbolicLaplacian_eq z := by
    rw [hyperbolicLaplacian_const, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  isSquareIntegrable := isSquareIntegrable_const c

/-- **A nonzero Maass form has a unique eigenvalue**: if `f ≠ 0` is a Maass form with eigenvalues
`lam` and `μ`, possibly at different levels and nebentypen, then `lam = μ`, since
`(lam - μ) f = Δ f - Δ f = 0`. -/
theorem IsMaassForm.eigenvalue_eq {N' : ℕ} {χ' : DirichletCharacter ℂ N'}
    (hf : IsMaassForm N χ lam f) (hf' : IsMaassForm N' χ' μ f) (hf0 : f ≠ 0) : lam = μ := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hf0
  have h := hf.hyperbolicLaplacian_eq z
  rw [hf'.hyperbolicLaplacian_eq z] at h
  exact_mod_cast (mul_right_cancel₀ hz h).symm

/-- **The parity lemma for Maass forms.** For an odd nebentypus the only Maass form is `0`. -/
theorem IsMaassForm.eq_zero_of_odd (hf : IsMaassForm N χ lam f) (hχ : χ.Odd) : f = 0 :=
  hf.isAutomorphic.eq_zero_of_odd hχ

/-- **Raising the level of a Maass form**: a Maass form of level `M` and nebentypus `χ` is a Maass
form of level `N` and nebentypus `χ` changed to level `N`, for every positive multiple `N` of
`M`. -/
theorem IsMaassForm.changeLevel [NeZero N] {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hf : IsMaassForm M χ lam f) (h : M ∣ N) :
    IsMaassForm N (DirichletCharacter.changeLevel h χ) lam f where
  isSmooth := hf.isSmooth
  isAutomorphic := hf.isAutomorphic.changeLevel h
  hyperbolicLaplacian_eq := hf.hyperbolicLaplacian_eq
  isSquareIntegrable := hf.isSquareIntegrable.of_dvd hf.isAutomorphic h

/-! ### Maass cusp forms -/

/-- **A Maass cusp form** of weight `0` for `Γ₀(N)` with nebentypus `χ` and Laplace eigenvalue
`lam`: a Maass form all of whose cusp integrals `∫₀^N f(σ(x + iy)) dx` vanish, that is, whose
constant term vanishes at every regular cusp (`isCuspidal_iff_constantTerm_eq_zero`). -/
structure IsMaassCuspForm (N : ℕ) (χ : DirichletCharacter ℂ N) (lam : ℝ) (f : ℍ → ℂ) : Prop
    extends IsMaassForm N χ lam f where
  /-- A Maass cusp form is cuspidal. -/
  isCuspidal : IsCuspidal N f

theorem isMaassCuspForm_iff :
    IsMaassCuspForm N χ lam f ↔ IsMaassForm N χ lam f ∧ IsCuspidal N f :=
  ⟨fun h ↦ ⟨h.toIsMaassForm, h.isCuspidal⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The zero function is a Maass cusp form for every level, nebentypus and eigenvalue. -/
theorem isMaassCuspForm_zero : IsMaassCuspForm N χ lam 0 :=
  ⟨isMaassForm_zero, isCuspidal_zero⟩

/-- Maass cusp forms with the same level, nebentypus and eigenvalue are closed under addition. -/
theorem IsMaassCuspForm.add (hf : IsMaassCuspForm N χ lam f) (hg : IsMaassCuspForm N χ lam g) :
    IsMaassCuspForm N χ lam (f + g) :=
  ⟨hf.toIsMaassForm.add hg.toIsMaassForm,
    hf.isCuspidal.add hg.isCuspidal hf.toIsMaassForm.continuous hg.toIsMaassForm.continuous⟩

/-- Maass cusp forms are closed under complex scalars. -/
theorem IsMaassCuspForm.const_smul (hf : IsMaassCuspForm N χ lam f) (c : ℂ) :
    IsMaassCuspForm N χ lam (c • f) :=
  ⟨hf.toIsMaassForm.const_smul c, hf.isCuspidal.const_smul c⟩

/-- **The constant term of a Maass cusp form vanishes** at every regular cusp. -/
theorem IsMaassCuspForm.constantTerm_eq_zero (hf : IsMaassCuspForm N χ lam f) {σ : SL(2, ℤ)}
    (hσ : IsRegularCusp χ σ) {y : ℝ} (hy : 0 < y) : constantTerm N σ f y = 0 :=
  (isCuspidal_iff_constantTerm_eq_zero hf.isAutomorphic.apply_cuspGeneratorGamma0_smul).mp
    hf.isCuspidal σ hσ y hy

/-- **A nonzero constant is not a Maass cusp form** at positive level: its cusp integrals are
`N c ≠ 0`. -/
theorem not_isMaassCuspForm_const [NeZero N] {c : ℂ} (hc : c ≠ 0) :
    ¬IsMaassCuspForm N χ lam (fun _ ↦ c) :=
  fun h ↦ not_isCuspidal_const hc h.isCuspidal

/-- **Raising the level of a Maass cusp form**: a Maass cusp form of level `M` and nebentypus `χ`
is a Maass cusp form of level `N` and nebentypus `χ` changed to level `N`, for every positive
multiple `N` of `M`. -/
theorem IsMaassCuspForm.changeLevel [NeZero N] {M : ℕ} {χ : DirichletCharacter ℂ M}
    (hf : IsMaassCuspForm M χ lam f) (h : M ∣ N) :
    IsMaassCuspForm N (DirichletCharacter.changeLevel h χ) lam f :=
  ⟨hf.toIsMaassForm.changeLevel h, hf.isCuspidal.of_dvd hf.isAutomorphic h⟩

/-! ### The spaces `M(N, χ, λ)` and `S(N, χ, λ)` -/

variable (N χ lam) in
/-- **The space `M(N, χ, λ)` of Maass forms** of weight `0` for `Γ₀(N)` with nebentypus `χ` and
Laplace eigenvalue `lam`, as a complex subspace of the functions on `ℍ`. -/
def maassFormSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsMaassForm N χ lam f}
  add_mem' := IsMaassForm.add
  zero_mem' := isMaassForm_zero
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_maassFormSpace : f ∈ maassFormSpace N χ lam ↔ IsMaassForm N χ lam f :=
  Iff.rfl

variable (N χ lam) in
/-- **The space `S(N, χ, λ)` of Maass cusp forms** of weight `0` for `Γ₀(N)` with nebentypus `χ`
and Laplace eigenvalue `lam`, as a complex subspace of the functions on `ℍ`. -/
def maassCuspSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsMaassCuspForm N χ lam f}
  add_mem' := IsMaassCuspForm.add
  zero_mem' := isMaassCuspForm_zero
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_maassCuspSpace : f ∈ maassCuspSpace N χ lam ↔ IsMaassCuspForm N χ lam f :=
  Iff.rfl

variable (N χ lam) in
/-- Maass cusp forms are Maass forms: `S(N, χ, λ) ≤ M(N, χ, λ)`. -/
theorem maassCuspSpace_le_maassFormSpace : maassCuspSpace N χ lam ≤ maassFormSpace N χ lam :=
  fun _ hf ↦ hf.toIsMaassForm

variable (lam) in
/-- **The parity lemma**: for an odd nebentypus, `M(N, χ, λ) = 0`. -/
theorem maassFormSpace_eq_bot_of_odd (hχ : χ.Odd) : maassFormSpace N χ lam = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hf ↦ hf.eq_zero_of_odd hχ

variable (lam) in
/-- **The parity lemma**: for an odd nebentypus, `S(N, χ, λ) = 0`. -/
theorem maassCuspSpace_eq_bot_of_odd (hχ : χ.Odd) : maassCuspSpace N χ lam = ⊥ :=
  le_bot_iff.mp <| (maassCuspSpace_le_maassFormSpace N χ lam).trans
    (maassFormSpace_eq_bot_of_odd lam hχ).le

variable (lam) in
/-- **Raising the level**: `M(M, χ, λ) ≤ M(N, χ, λ)` inside `ℍ → ℂ` for every positive multiple
`N` of `M`, with `χ` changed to level `N`. -/
theorem maassFormSpace_le_maassFormSpace_changeLevel [NeZero N] {M : ℕ}
    (χ : DirichletCharacter ℂ M) (h : M ∣ N) :
    maassFormSpace M χ lam ≤ maassFormSpace N (DirichletCharacter.changeLevel h χ) lam :=
  fun _ hf ↦ IsMaassForm.changeLevel hf h

variable (lam) in
/-- **Raising the level**: `S(M, χ, λ) ≤ S(N, χ, λ)` inside `ℍ → ℂ` for every positive multiple
`N` of `M`, with `χ` changed to level `N`. -/
theorem maassCuspSpace_le_maassCuspSpace_changeLevel [NeZero N] {M : ℕ}
    (χ : DirichletCharacter ℂ M) (h : M ∣ N) :
    maassCuspSpace M χ lam ≤ maassCuspSpace N (DirichletCharacter.changeLevel h χ) lam :=
  fun _ hf ↦ IsMaassCuspForm.changeLevel hf h

end TauCeti.MaassForms
