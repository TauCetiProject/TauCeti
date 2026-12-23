/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.LinearAlgebra.Dual.Transfer

/-!
# Balanced bilinear forms are transfers of sesquilinear forms

Let `A` be a commutative `R`-algebra with an `R`-algebra endomorphism `σ`, let `l : A →ₗ[R] R`,
and let `V` be an `A`-module. Composition with `l` sends a `σ`-sesquilinear form
`h : V →ₛₗ[σ] V →ₗ[A] A` to the `R`-bilinear form `(x, y) ↦ l (h x y)`
(`LinearMap.compSesqForm`). This form is balanced: `b (a • x) y = b x (σ a • y)`
(`LinearMap.BilinForm.balancedSubmodule`). Composition with `l` commutes with pulling back
along an `A`-linear map (`LinearMap.compSesqForm_comp_compl₂`).

When `a ↦ l (a * ·)` is injective from `A` to its dual, the composition is injective. When
it is bijective, every balanced form arises. Then composition with `l` is an `R`-linear
equivalence from sesquilinear forms onto balanced forms (`LinearMap.compSesqFormEquiv`), and
the sesquilinear form `h` of `b` satisfies `l (a * h x y) = b x (a • y)`. For the
trace of a finite étale algebra this recovers a hermitian form from its trace form.

When `a ↦ l (a * ·)` is injective:
* for an involution `σ` with `l ∘ σ = l` and `ε : R`, `h y x = ε • σ (h x y)` holds exactly when
  `b y x = ε • b x y`; so hermitian forms match symmetric forms and skew-hermitian forms match
  skew-symmetric forms (`LinearMap.compSesqForm_swap_iff`);
* for an `A`-linear map `g : M → N`, forms `h` on `M` and `h'` on `N`, and `c : R`, the identity
  `h' (g x) (g y) = c • h x y` holds exactly when it holds for the transfers
  (`LinearMap.forall_compSesqForm_map_map_eq_smul_iff`); so `g` preserves `h` exactly when it
  preserves `b` (`LinearMap.forall_compSesqForm_map_map_iff`).

When the multiplication pairing `(a, c) ↦ l (a * c)` is only right separating, `h` is left
separating exactly when `b` is (`LinearMap.separatingLeft_compSesqForm_iff`).

Over a field and for finite-dimensional `A`, injectivity and bijectivity both mean that `l` is a
Frobenius functional (`LinearMap.isFrobeniusFunctional_iff_bijective`).

## Implementation notes

The transfer is `LinearMap.dualTransfer` applied to each functional `h x`. The inverse uses
`LinearMap.dualTransferEquiv`. The trace form `TauCeti.SignedHermitianSpace.traceForm` of a
signed hermitian space is this transfer (`TauCeti.SignedHermitianSpace.traceForm_eq_compSesqForm`,
in the file of the trace form), and the injectivity generalizes `LinearMap.compBilinForm_injective`
for bilinear forms.

## References

* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Chapter I.
* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Section 3.5.
-/

public section

open Function
open LinearMap (BilinForm)

namespace LinearMap

namespace BilinForm

variable {R A V : Type*} [CommSemiring R] [Semiring A] [AddCommMonoid V] [Module A V]
  [Module R V]

variable (R V) in
/-- The `R`-bilinear forms `b` on the `A`-module `V` that are balanced for `σ`:
`b (a • x) y = b x (σ a • y)` for all `a : A` and `x y : V`. -/
def balancedSubmodule (σ : A →+* A) : Submodule R (BilinForm R V) where
  carrier := {b | ∀ (a : A) (x y : V), b (a • x) y = b x (σ a • y)}
  add_mem' hb hb' a x y := by simp [hb a x y, hb' a x y]
  zero_mem' := by simp
  smul_mem' c b hb a x y := by simp [hb a x y]

/-- Membership in the balanced submodule is the balance identity. -/
@[simp]
theorem mem_balancedSubmodule {σ : A →+* A} {b : BilinForm R V} :
    b ∈ balancedSubmodule R V σ ↔ ∀ (a : A) (x y : V), b (a • x) y = b x (σ a • y) :=
  Iff.rfl

end BilinForm

variable {R A V : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid V]
  [Module A V] [Module R V] [IsScalarTower R A V] (l : A →ₗ[R] R) (σ : A →ₐ[R] A)

/-- Composition with `l : A →ₗ[R] R`: it sends a `σ`-sesquilinear form `h` on the `A`-module
`V` to the `R`-bilinear form `(x, y) ↦ l (h x y)`. -/
def compSesqForm : (V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) →ₗ[R] BilinForm R V where
  toFun h := l.dualTransfer ∘ₗ
    { toFun := h
      map_add' := h.map_add
      map_smul' := h.map_smul_of_tower_of_map_algebraMap σ.commutes }
  map_add' h h' := by ext; simp
  map_smul' c h := by ext; simp

/-- The transfer of `h` takes the value `l (h x y)` at `(x, y)`. -/
@[simp]
theorem compSesqForm_apply_apply (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) (x y : V) :
    compSesqForm l σ h x y = l (h x y) :=
  l.dualTransfer_apply (h x) y

/-- The transfer of a `σ`-sesquilinear form is balanced for `σ`. -/
theorem compSesqForm_mem_balancedSubmodule (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) :
    compSesqForm l σ h ∈ BilinForm.balancedSubmodule R V (σ : A →+* A) := fun a x y ↦ by
  simp

variable {M N : Type*} [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Composition with `l` commutes with pulling back along an `A`-linear map `g : M → N`: the
transfer of `(x, y) ↦ h (g x) (g y)` is `(x, y) ↦ b (g x) (g y)` for the transfer `b` of `h`. -/
theorem compSesqForm_comp_compl₂ (h : N →ₛₗ[(σ : A →+* A)] N →ₗ[A] A) (g : M →ₗ[A] N) :
    compSesqForm l σ ((h.comp g).compl₂ g) =
      (compSesqForm l σ h).compl₁₂ (g.restrictScalars R) (g.restrictScalars R) := by
  ext x y
  simp

variable {l σ}

/-- If `a ↦ l (a * ·)` is injective, composition with `l` is injective on sesquilinear forms. -/
theorem compSesqForm_injective (hl : Injective ((mul R A).compr₂ l)) :
    Injective (compSesqForm l σ (V := V)) := fun h _ (H : compSesqForm l σ h = _) ↦
  ext fun x ↦ l.dualTransfer_injective hl (DFunLike.congr_fun H x)

/-- If `a ↦ l (a * ·)` is a bijection from `A` onto its dual, the transfers of
`σ`-sesquilinear forms are exactly the bilinear forms balanced for `σ`. -/
theorem range_compSesqForm (hl : Bijective ((mul R A).compr₂ l)) :
    range (compSesqForm l σ (V := V)) = BilinForm.balancedSubmodule R V (σ : A →+* A) := by
  refine le_antisymm ?_ fun b hb ↦ ?_
  · rintro _ ⟨h, rfl⟩
    exact compSesqForm_mem_balancedSubmodule l σ h
  rw [BilinForm.mem_balancedSubmodule] at hb
  have hflip : ((mul R A).compr₂ l).flip = (mul R A).compr₂ l := ext₂ fun a c ↦ by
    simp [mul_comm]
  have : ((mul R A).compr₂ l).IsPerfPair := ⟨hl, hflip ▸ hl⟩
  refine ⟨{ toFun x := l.dualTransferEquiv.symm (b x)
            map_add' x x' := by simp
            map_smul' c x := ext fun y ↦ l.eq_of_forall_apply_mul_eq hl.1 fun a ↦ ?_ }, ?_⟩
  · rw [mul_comm, apply_mul_dualTransferEquiv_symm_apply, hb, ← mul_smul]
    rw [← apply_mul_dualTransferEquiv_symm_apply l (b x), LinearMap.smul_apply, smul_eq_mul,
      mul_right_comm]
  · ext x y
    simp

/-- If `a ↦ l (a * ·)` is a bijection from `A` onto its dual, composition with `l` is an
`R`-linear equivalence from `σ`-sesquilinear forms onto the bilinear forms balanced for `σ`. -/
noncomputable def compSesqFormEquiv (hl : Bijective ((mul R A).compr₂ l)) :
    (V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) ≃ₗ[R] BilinForm.balancedSubmodule R V (σ : A →+* A) :=
  (LinearEquiv.ofInjective _ (compSesqForm_injective hl.1)).trans
    (LinearEquiv.ofEq _ _ (range_compSesqForm hl))

/-- The equivalence `LinearMap.compSesqFormEquiv` sends `h` to its transfer. -/
@[simp]
theorem coe_compSesqFormEquiv_apply (hl : Bijective ((mul R A).compr₂ l))
    (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) :
    (compSesqFormEquiv hl h : BilinForm R V) = compSesqForm l σ h := by
  simp [compSesqFormEquiv]

/-- The sesquilinear form `h` of a balanced form `b` satisfies `l (a * h x y) = b x (a • y)`. -/
@[simp]
theorem apply_mul_compSesqFormEquiv_symm_apply (hl : Bijective ((mul R A).compr₂ l))
    (b : BilinForm.balancedSubmodule R V (σ : A →+* A)) (x y : V) (a : A) :
    l (a * (compSesqFormEquiv hl).symm b x y) = (b : BilinForm R V) x (a • y) := by
  conv_rhs => rw [← (compSesqFormEquiv hl).apply_symm_apply b, coe_compSesqFormEquiv_apply]
  simp

/-- The sesquilinear form `h` of a balanced form `b` satisfies `l (h x y) = b x y`. -/
@[simp]
theorem apply_compSesqFormEquiv_symm_apply (hl : Bijective ((mul R A).compr₂ l))
    (b : BilinForm.balancedSubmodule R V (σ : A →+* A)) (x y : V) :
    l ((compSesqFormEquiv hl).symm b x y) = (b : BilinForm R V) x y := by
  simpa only [one_mul, one_smul] using apply_mul_compSesqFormEquiv_symm_apply hl b x y 1

/-- Let `σ` be an involution with `l ∘ σ = l`, and let `a ↦ l (a * ·)` be injective. Then a
sesquilinear form `h` satisfies `h y x = ε • σ (h x y)` exactly when its transfer `b` satisfies
`b y x = ε • b x y`. For `ε = 1` this matches hermitian and symmetric forms, for `ε = -1`
skew-hermitian and skew-symmetric forms. -/
theorem compSesqForm_swap_iff (hl : Injective ((mul R A).compr₂ l)) (hσ : Involutive σ)
    (hlσ : ∀ a, l (σ a) = l a) (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) (ε : R) :
    (∀ x y, h y x = ε • σ (h x y)) ↔
      ∀ x y, compSesqForm l σ h y x = ε • compSesqForm l σ h x y := by
  refine ⟨fun H x y ↦ by simp only [compSesqForm_apply_apply, H x y, map_smul, hlσ],
    fun H x y ↦ l.eq_of_forall_apply_mul_eq hl fun a ↦ ?_⟩
  have key := H (a • x) y
  simp only [compSesqForm_apply_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul] at key
  rw [mul_comm, key, smul_mul_assoc, map_smul]
  rw [← hlσ (_ * h x y), map_mul, AlgHom.coe_toRingHom]
  simp only [hσ a, smul_eq_mul, mul_comm]

/-- If the multiplication pairing `(a, c) ↦ l (a * c)` is right separating, the transfer of `h`
is left separating exactly when `h` is. -/
theorem separatingLeft_compSesqForm_iff (hl : ((mul R A).compr₂ l).SeparatingRight)
    {h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A} :
    (compSesqForm l σ h).SeparatingLeft ↔ h.SeparatingLeft :=
  forall_congr' fun x ↦ imp_congr_left
    ⟨fun H y ↦ hl (h x y) fun a ↦ by simpa using H (a • y), fun H y ↦ by simp [H]⟩

/-- Let `a ↦ l (a * ·)` be injective, let `g : M → N` be `A`-linear and let `c : R`. Then
`h' (g x) (g y) = c • h x y` for all `x y` exactly when the transfers of `h'` and `h` satisfy the
same identity. For `c = 1` this matches isometries, otherwise similitudes with multiplier `c`. -/
theorem forall_compSesqForm_map_map_eq_smul_iff (hl : Injective ((mul R A).compr₂ l))
    {h : M →ₛₗ[(σ : A →+* A)] M →ₗ[A] A} {h' : N →ₛₗ[(σ : A →+* A)] N →ₗ[A] A}
    (g : M →ₗ[A] N) (c : R) :
    (∀ x y, compSesqForm l σ h' (g x) (g y) = c • compSesqForm l σ h x y) ↔
      ∀ x y, h' (g x) (g y) = c • h x y :=
  ⟨fun H x y ↦ l.eq_of_forall_apply_mul_eq hl fun a ↦ by
    rw [mul_comm, mul_comm (c • h x y), mul_smul_comm, map_smul]
    simpa using H x (a • y),
    fun H x y ↦ by simp [H]⟩

/-- If `a ↦ l (a * ·)` is injective, an `A`-linear map `g` preserves a sesquilinear form `h`
exactly when it preserves the transfer of `h`. -/
theorem forall_compSesqForm_map_map_iff (hl : Injective ((mul R A).compr₂ l))
    {h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A} (g : V →ₗ[A] V) :
    (∀ x y, compSesqForm l σ h (g x) (g y) = compSesqForm l σ h x y) ↔
      ∀ x y, h (g x) (g y) = h x y := by
  simpa only [one_smul] using forall_compSesqForm_map_map_eq_smul_iff hl (h := h) (h' := h) g 1

end LinearMap
