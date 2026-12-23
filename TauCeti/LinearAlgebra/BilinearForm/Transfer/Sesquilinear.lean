/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Balanced bilinear forms are transfers of sesquilinear forms

Let `A` be a commutative `R`-algebra with an `R`-algebra endomorphism `σ`, let `l : A →ₗ[R] R`,
and let `V` be an `A`-module. Composition with `l` sends a `σ`-sesquilinear form
`h : V →ₛₗ[σ] V →ₗ[A] A` to the `R`-bilinear form `(x, y) ↦ l (h x y)`
(`LinearMap.compSesqForm`). This form is balanced: `b (a • x) y = b x (σ a • y)`
(`LinearMap.BilinForm.balancedSubmodule`).

When `a ↦ l (a * ·)` is injective from `A` to its dual, the composition is injective. When
it is bijective, every balanced form arises. Then composition with `l` is an `R`-linear
equivalence from sesquilinear forms onto balanced forms (`LinearMap.compSesqFormEquiv`), and
the sesquilinear form `h` of `b` satisfies `l (a * h x y) = b x (a • y)`. For the
trace of a finite étale algebra this recovers a hermitian form from its trace form.

Under this correspondence:
* for an involution `σ` with `l ∘ σ = l` and `ε : R`, `h y x = ε • σ (h x y)` holds exactly when
  `b y x = ε • b x y`; so hermitian forms match symmetric forms and skew-hermitian forms match
  skew-symmetric forms (`LinearMap.compSesqForm_swap_iff`);
* `h` is left separating exactly when `b` is (`LinearMap.separatingLeft_compSesqForm_iff`);
* an `A`-linear map `g` preserves `h` exactly when it preserves `b`
  (`LinearMap.forall_compSesqForm_map_map_iff`).

Over a field and for finite-dimensional `A`, injectivity and bijectivity both mean that `l` is a
Frobenius functional (`LinearMap.isFrobeniusFunctional_iff_bijective`).

## References

* M.-A. Knus, *Quadratic and Hermitian Forms over Rings*, Chapter I.
* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Section 3.5.
-/

public section

open Function
open LinearMap (BilinForm)

variable {R A V : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid V] [Module A V]
  [Module R V]

namespace LinearMap

namespace BilinForm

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

variable [Algebra R A] [IsScalarTower R A V] (l : A →ₗ[R] R) (σ : A →ₐ[R] A)

/-- Composition with `l : A →ₗ[R] R`: it sends a `σ`-sesquilinear form `h` on the `A`-module
`V` to the `R`-bilinear form `(x, y) ↦ l (h x y)`. -/
def compSesqForm : (V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) →ₗ[R] BilinForm R V where
  toFun h := mk₂ R (fun x y ↦ l (h x y)) (fun x x' y ↦ by simp) (fun r x y ↦ by
      rw [← algebraMap_smul A r x, map_smulₛₗ]
      simpa [Algebra.smul_def] using l.map_smul r (h x y))
    (fun x y y' ↦ by simp) (fun r x y ↦ by simp)
  map_add' h h' := by ext; simp
  map_smul' c h := by ext; simp

/-- The transfer of `h` takes the value `l (h x y)` at `(x, y)`. -/
@[simp]
theorem compSesqForm_apply_apply (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) (x y : V) :
    compSesqForm l σ h x y = l (h x y) :=
  (rfl)

/-- The transfer of a `σ`-sesquilinear form is balanced for `σ`. -/
theorem compSesqForm_mem_balancedSubmodule (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) :
    compSesqForm l σ h ∈ BilinForm.balancedSubmodule R V (σ : A →+* A) := fun a x y ↦ by
  simp

variable {l σ}

omit [Module R V] [IsScalarTower R A V] in
/-- If `a ↦ l (a * ·)` is injective, two values of `σ`-sesquilinear forms agree exactly when `l`
agrees on all their `A`-multiples. -/
theorem apply_eq_apply_iff_of_injective (hl : Injective ((mul R A).compr₂ l))
    {h h' : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A} {x y x' y' : V} :
    h x y = h' x' y' ↔ ∀ a : A, l (h x (a • y)) = l (h' x' (a • y')) :=
  ⟨fun H a ↦ by simp [H], fun H ↦ hl <| ext fun a ↦ by
    simp only [compr₂_apply, mul_apply']
    rw [mul_comm, mul_comm (h' x' y')]
    simpa using H a⟩

/-- If `a ↦ l (a * ·)` is injective, composition with `l` is injective on sesquilinear forms. -/
theorem compSesqForm_injective (hl : Injective ((mul R A).compr₂ l)) :
    Injective (compSesqForm l σ (V := V)) := fun h h' H ↦ ext₂ fun x y ↦
  (apply_eq_apply_iff_of_injective hl).2 fun a ↦ by
    simpa using DFunLike.congr_fun (DFunLike.congr_fun H x) (a • y)

/-- If `a ↦ l (a * ·)` is a bijection from `A` onto its dual, the transfers of
`σ`-sesquilinear forms are exactly the bilinear forms balanced for `σ`. -/
theorem range_compSesqForm (hl : Bijective ((mul R A).compr₂ l)) :
    range (compSesqForm l σ (V := V)) = BilinForm.balancedSubmodule R V (σ : A →+* A) := by
  refine le_antisymm ?_ fun b hb ↦ ?_
  · rintro _ ⟨h, rfl⟩
    exact compSesqForm_mem_balancedSubmodule l σ h
  rw [BilinForm.mem_balancedSubmodule] at hb
  obtain ⟨F, key⟩ : ∃ F : V → V → A, ∀ (x y : V) (a : A), l (F x y * a) = b x (a • y) :=
    ⟨fun x y ↦ surjInv hl.2 ((b x).comp ((toSpanSingleton A V y).restrictScalars R)),
      fun x y a ↦ by
        simpa using DFunLike.congr_fun
          (surjInv_eq hl.2 ((b x).comp ((toSpanSingleton A V y).restrictScalars R))) a⟩
  have inj {c c' : A} (H : ∀ a, l (c * a) = l (c' * a)) : c = c' :=
    hl.1 <| ext fun a ↦ by simpa using H a
  refine ⟨mk₂'ₛₗ (σ : A →+* A) (RingHom.id A) F (fun x x' y ↦ ?_) (fun c x y ↦ ?_)
    (fun x y y' ↦ ?_) (fun c x y ↦ ?_), ext₂ fun x y ↦ by simpa using key x y 1⟩ <;>
    refine inj fun a ↦ ?_
  · simp [key, add_mul]
  · simp [key, hb, mul_assoc, mul_left_comm _ (F x y), mul_smul]
  · simp [key, add_mul]
  · simp [key, mul_assoc, mul_left_comm _ (F x y), mul_smul, smul_comm a c y]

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
theorem apply_mul_compSesqFormEquiv_symm_apply (hl : Bijective ((mul R A).compr₂ l))
    (b : BilinForm.balancedSubmodule R V (σ : A →+* A)) (x y : V) (a : A) :
    l (a * (compSesqFormEquiv hl).symm b x y) = (b : BilinForm R V) x (a • y) := by
  conv_rhs => rw [← (compSesqFormEquiv hl).apply_symm_apply b, coe_compSesqFormEquiv_apply]
  simp

/-- For an involution `σ` with `l ∘ σ = l`, a sesquilinear form `h` satisfies
`h y x = ε • σ (h x y)` exactly when its transfer `b` satisfies `b y x = ε • b x y`. For `ε = 1`
this matches hermitian and symmetric forms, for `ε = -1` skew-hermitian and skew-symmetric
forms. -/
theorem compSesqForm_swap_iff (hl : Injective ((mul R A).compr₂ l)) (hσ : Involutive σ)
    (hlσ : ∀ a, l (σ a) = l a) (h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A) (ε : R) :
    (∀ x y, h y x = ε • σ (h x y)) ↔
      ∀ x y, compSesqForm l σ h y x = ε • compSesqForm l σ h x y := by
  refine ⟨fun H x y ↦ by simp only [compSesqForm_apply_apply, H x y, map_smul, hlσ],
    fun H x y ↦ hl <| ext fun a ↦ ?_⟩
  have key := H (a • x) y
  simp only [compSesqForm_apply_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul] at key
  simp only [map_smul, LinearMap.smul_apply, compr₂_apply, mul_apply', smul_eq_mul]
  rw [mul_comm _ a, key, ← hlσ (_ * h x y)]
  rw [map_mul, AlgHom.coe_toRingHom, hσ a, mul_comm a]

/-- If `a ↦ l (a * ·)` is injective, the transfer of `h` is left separating exactly when `h`
is. -/
theorem separatingLeft_compSesqForm_iff (hl : Injective ((mul R A).compr₂ l))
    {h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A} :
    (compSesqForm l σ h).SeparatingLeft ↔ h.SeparatingLeft :=
  forall_congr' fun x ↦ imp_congr_left ⟨fun H y ↦ (apply_eq_apply_iff_of_injective
    (h' := 0) (x' := x) (y' := y) hl).2 fun a ↦ by simpa using H (a • y), fun H y ↦ by simp [H]⟩

/-- If `a ↦ l (a * ·)` is injective, an `A`-linear map `g` preserves a sesquilinear form `h`
exactly when it preserves the transfer of `h`. -/
theorem forall_compSesqForm_map_map_iff (hl : Injective ((mul R A).compr₂ l))
    {h : V →ₛₗ[(σ : A →+* A)] V →ₗ[A] A} (g : V →ₗ[A] V) :
    (∀ x y, compSesqForm l σ h (g x) (g y) = compSesqForm l σ h x y) ↔
      ∀ x y, h (g x) (g y) = h x y :=
  ⟨fun H x y ↦ (apply_eq_apply_iff_of_injective hl).2 fun a ↦ by simpa using H x (a • y),
    fun H x y ↦ by simp [H]⟩

end LinearMap
