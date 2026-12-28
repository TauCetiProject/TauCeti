/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Intertwining Lie algebra homomorphisms

Basic constructors, simp, and intertwining lemmas for `LieHom`, `LieEquiv`, and `LinearEquiv`:
construction of `LieEquiv` from mutually inverse `LieHom`s (`LieEquiv.ofLieHoms`), composition of
intertwining homomorphisms, and intertwining of inverse equivalences on Lie algebras and bracket
actions (`LieEquiv.symm_intertwines`, `LinearEquiv.symm_lie_eq_of_lie_eq`), the group structure
on Lie automorphisms (`LieEquiv.automorphismGroup`), the transport `e ∘ θ ∘ e⁻¹` of automorphisms
along an isomorphism as a group isomorphism (`LieEquiv.conj`), the centralizer of an automorphism as
the fixed points of conjugation by it (`LieEquiv.mem_centralizer_singleton_iff_conj_eq`), the
conjugate `φ ∘ τ ∘ φ⁻¹` of a
semilinear map by a Lie automorphism (`LieEquiv.conjSemilinear`), and the restriction of a Lie
homomorphism to Lie subalgebras or Lie ideals it maps into each other (`LieHom.restrict`,
`LieHom.restrictIdeal`).
-/

public section

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable {M N : Type*} [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]

namespace LieHom

variable {f : L →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ M} {k : N →ₗ⁅R⁆ N}

/-- Intertwining homomorphisms compose to an intertwining homomorphism. -/
theorem comp_intertwines (u : L →ₗ⁅R⁆ M) (v : M →ₗ⁅R⁆ N)
    (hu : g.comp u = u.comp f) (hv : k.comp v = v.comp g) :
    k.comp (v.comp u) = (v.comp u).comp f := by
  ext x
  exact (congr_fun hv (u x)).trans (congrArg v (congr_fun hu x))

end LieHom

namespace LieEquiv

/-- Construct a `LieEquiv` from two mutually inverse `LieHom`s. -/
def ofLieHoms (f : L →ₗ⁅R⁆ M) (g : M →ₗ⁅R⁆ L)
    (h₁ : g.comp f = LieHom.id) (h₂ : f.comp g = LieHom.id) : L ≃ₗ⁅R⁆ M where
  toLieHom := f
  invFun := g
  left_inv x := congr($h₁ x)
  right_inv x := congr($h₂ x)

@[simp]
theorem ofLieHoms_apply (f : L →ₗ⁅R⁆ M) (g : M →ₗ⁅R⁆ L) (h₁ h₂) (x : L) :
    ofLieHoms f g h₁ h₂ x = f x :=
  (rfl)

@[simp]
theorem symm_ofLieHoms (f : L →ₗ⁅R⁆ M) (g : M →ₗ⁅R⁆ L) (h₁ h₂) :
    (ofLieHoms f g h₁ h₂).symm = ofLieHoms g f h₂ h₁ := by
  ext x; rfl

/-- Forgetting the bracket commutes with taking inverses. -/
theorem toLinearEquiv_symm (e : L ≃ₗ⁅R⁆ M) : e.symm.toLinearEquiv = e.toLinearEquiv.symm :=
  LinearEquiv.ext fun x ↦ (e.toLinearEquiv.eq_symm_apply).2 (e.apply_symm_apply x)

variable {f : L →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ M} {k : N →ₗ⁅R⁆ N}

/-- The inverse of an intertwining equivalence intertwines in the opposite direction. -/
theorem symm_intertwines (e : L ≃ₗ⁅R⁆ M) (h : g.comp e.toLieHom = e.toLieHom.comp f) :
    f.comp e.symm.toLieHom = e.symm.toLieHom.comp g := by
  ext y
  apply e.injective
  simpa using (LieHom.congr_fun h (e.symm y)).symm

/-- The composite of intertwining equivalences intertwines. -/
theorem trans_intertwines (e₁ : L ≃ₗ⁅R⁆ M) (e₂ : M ≃ₗ⁅R⁆ N)
    (h₁ : g.comp e₁.toLieHom = e₁.toLieHom.comp f)
    (h₂ : k.comp e₂.toLieHom = e₂.toLieHom.comp g) :
    k.comp (e₁.trans e₂).toLieHom = (e₁.trans e₂).toLieHom.comp f :=
  LieHom.comp_intertwines e₁.toLieHom e₂.toLieHom h₁ h₂

section Automorphisms

/-- The Lie automorphisms of `L` form a group under composition, with `f * g = g.trans f` as for
Mathlib's `LinearEquiv.automorphismGroup`. -/
instance automorphismGroup : Group (L ≃ₗ⁅R⁆ L) where
  mul f g := g.trans f
  one := 1
  inv f := f.symm
  mul_assoc _ _ _ := rfl
  mul_one _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext f.left_inv

/-- The identity Lie automorphism is `LieEquiv.refl`. -/
theorem one_eq_refl : (1 : L ≃ₗ⁅R⁆ L) = refl := rfl

/-- The product `f * g` applies `g` first, then `f`. -/
theorem mul_eq_trans (f g : L ≃ₗ⁅R⁆ L) : f * g = g.trans f := rfl

/-- The inverse of a Lie automorphism is its symmetric equivalence. -/
theorem inv_eq_symm (f : L ≃ₗ⁅R⁆ L) : f⁻¹ = f.symm := rfl

/-- The inverse of a Lie automorphism applies its symmetric equivalence. -/
@[simp]
theorem coe_inv (f : L ≃ₗ⁅R⁆ L) : ⇑f⁻¹ = ⇑f.symm := rfl

instance : IsMulApplyEqComp (L ≃ₗ⁅R⁆ L) where

/-- Forgetting the bracket, as a monoid homomorphism from Lie automorphisms to linear
automorphisms. -/
def toLinearEquivMonoidHom : (L ≃ₗ⁅R⁆ L) →* (L ≃ₗ[R] L) where
  toFun e := e.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `toLinearEquivMonoidHom` forgets the bracket. -/
@[simp]
theorem toLinearEquivMonoidHom_apply (e : L ≃ₗ⁅R⁆ L) :
    toLinearEquivMonoidHom e = e.toLinearEquiv :=
  (rfl)

/-- The transport `θ ↦ e ∘ θ ∘ e⁻¹` of automorphisms of `L` along an isomorphism `e : L ≃ M`, as a
group isomorphism. -/
def conj (e : L ≃ₗ⁅R⁆ M) : (L ≃ₗ⁅R⁆ L) ≃* (M ≃ₗ⁅R⁆ M) where
  toFun θ := (e.symm.trans θ).trans e
  invFun θ := (e.trans θ).trans e.symm
  left_inv θ := ext fun x ↦ by simp
  right_inv θ := ext fun x ↦ by simp
  map_mul' θ θ' := ext fun x ↦ by simp [mul_eq_trans]

end Automorphisms

@[simp]
theorem conj_apply (e : L ≃ₗ⁅R⁆ M) (θ : L ≃ₗ⁅R⁆ L) (x : M) : e.conj θ x = e (θ (e.symm x)) :=
  (rfl)

/-- Transporting along `e` and then along `e⁻¹` gives back `θ`. -/
@[simp]
theorem symm_conj_conj (e : L ≃ₗ⁅R⁆ M) (θ : L ≃ₗ⁅R⁆ L) : e.symm.conj (e.conj θ) = θ :=
  LieEquiv.ext fun x ↦ by simp

/-- Transporting along the identity does nothing. -/
@[simp]
theorem refl_conj (θ : L ≃ₗ⁅R⁆ L) : (refl : L ≃ₗ⁅R⁆ L).conj θ = θ :=
  LieEquiv.ext fun x ↦ by simp

/-- The transport of the inverse of `θ` is the inverse of the transport of `θ`. As a `simp` lemma it
is used from right to left, so that `LieEquiv.conj_apply` applies to the inverse of a transport. -/
@[simp ←]
theorem conj_symm (e : L ≃ₗ⁅R⁆ M) (θ : L ≃ₗ⁅R⁆ L) : e.conj θ.symm = (e.conj θ).symm :=
  by simpa only [inv_eq_symm] using map_inv e.conj θ

/-- Transporting along a composite is transporting along `e₁` and then along `e₂`. -/
theorem trans_conj (e₁ : L ≃ₗ⁅R⁆ M) (e₂ : M ≃ₗ⁅R⁆ N) (θ : L ≃ₗ⁅R⁆ L) :
    (e₁.trans e₂).conj θ = e₂.conj (e₁.conj θ) :=
  LieEquiv.ext fun x ↦ by simp

/-- Conjugation by a product `φ * ψ` is conjugation by `ψ` and then by `φ`. -/
theorem mul_conj (φ ψ θ : L ≃ₗ⁅R⁆ L) : (φ * ψ).conj θ = φ.conj (ψ.conj θ) := by
  rw [mul_eq_trans, trans_conj]

/-- For an automorphism `ψ` of `L`, the transport along `ψ` is conjugation by `ψ` in the group of
automorphisms. -/
theorem conj_eq_mul_mul_inv (ψ θ : L ≃ₗ⁅R⁆ L) : ψ.conj θ = ψ * θ * ψ⁻¹ :=
  LieEquiv.ext fun x ↦ by simp

/-! ### The centralizer of an automorphism -/

section Centralizer

variable {θ φ : L ≃ₗ⁅R⁆ L}

/-- The centralizer of `θ` consists of the automorphisms fixed by conjugation by `θ`. -/
theorem mem_centralizer_singleton_iff_conj_eq :
    φ ∈ Subgroup.centralizer {θ} ↔ θ.conj φ = φ := by
  rw [Subgroup.mem_centralizer_singleton_iff, conj_eq_mul_mul_inv, mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- The elements of the centralizer of `θ` commute with `θ` pointwise. -/
theorem apply_comm_of_mem_centralizer (hφ : φ ∈ Subgroup.centralizer {θ}) (x : L) :
    θ (φ x) = φ (θ x) := by
  simpa using (DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp hφ).eq x).symm

/-- Conjugation by an automorphism commuting with `θ` fixes `θ`. -/
theorem conj_eq_of_mem_centralizer (hφ : φ ∈ Subgroup.centralizer {θ}) : φ.conj θ = θ := by
  rw [conj_eq_mul_mul_inv, (Subgroup.mem_centralizer_singleton_iff.mp hφ).eq, mul_inv_cancel_right]

end Centralizer

/-- The transport of an involution is an involution. -/
theorem involutive_conj {e : L ≃ₗ⁅R⁆ M} {θ : L ≃ₗ⁅R⁆ L} (hθ : Function.Involutive θ) :
    Function.Involutive (e.conj θ) :=
  fun x ↦ by simp [hθ (e.symm x)]

section ConjSemilinear

variable {σ : R →+* R}

/-- The conjugate `φ ∘ τ ∘ φ⁻¹` of a `σ`-semilinear map `τ` by a Lie automorphism `φ`, that is,
Mathlib's semilinear `LinearEquiv.arrowCongr` of `φ` with itself applied to `τ`. -/
def conjSemilinear (φ : M ≃ₗ⁅R⁆ M) (τ : M →ₛₗ[σ] M) : M →ₛₗ[σ] M :=
  φ.toLinearEquiv.arrowCongr φ.toLinearEquiv τ

/-- The conjugate `φ ∘ τ ∘ φ⁻¹` applied to `x` is `φ (τ (φ⁻¹ x))`. -/
@[simp]
theorem conjSemilinear_apply (φ : M ≃ₗ⁅R⁆ M) (τ : M →ₛₗ[σ] M) (x : M) :
    φ.conjSemilinear τ x = φ (τ (φ.symm x)) :=
  LinearEquiv.arrowCongr_apply _ _ τ x

end ConjSemilinear

end LieEquiv

namespace LinearEquiv

/-- If a linear equivalence `e` intertwines two bracket actions along a Lie equivalence `φ`, then
`e.symm` intertwines them along `φ.symm`. -/
theorem symm_lie_eq_of_lie_eq {L' M₀ M₀' : Type*}
    [LieRing L'] [LieAlgebra R L']
    [AddCommMonoid M₀] [Module R M₀] [Bracket L M₀]
    [AddCommMonoid M₀'] [Module R M₀'] [Bracket L' M₀']
    (e : M₀ ≃ₗ[R] M₀') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M₀), e ⁅φ x, m⁆ = ⁅x, e m⁆) (y : L) (m' : M₀') :
    e.symm ⁅φ.symm y, m'⁆ = ⁅y, e.symm m'⁆ :=
  e.injective <| by simpa using (he (φ.symm y) (e.symm m')).symm

end LinearEquiv

namespace LieHom

variable (f : L →ₗ⁅R⁆ M)

/-- The restriction of a Lie homomorphism `f` to Lie subalgebras `S` and `T` with `f(S) ⊆ T`, as
a Lie homomorphism `S → T`. Its linear map is `LinearMap.restrict`. -/
def restrict {S : LieSubalgebra R L} {T : LieSubalgebra R M} (hf : ∀ x ∈ S, f x ∈ T) :
    S →ₗ⁅R⁆ T :=
  { (f : L →ₗ[R] M).restrict (p := S.toSubmodule) (q := T.toSubmodule) hf with
    map_lie' := Subtype.ext (f.map_lie _ _) }

@[simp]
theorem coe_restrict_apply {S : LieSubalgebra R L} {T : LieSubalgebra R M}
    (hf : ∀ x ∈ S, f x ∈ T) (x : S) : (f.restrict hf x : M) = f x :=
  (rfl)

/-- The restriction of `f`, followed by the inclusion of `T`, is `f` on `S`. -/
@[simp]
theorem incl_comp_restrict {S : LieSubalgebra R L} {T : LieSubalgebra R M}
    (hf : ∀ x ∈ S, f x ∈ T) : T.incl.comp (f.restrict hf) = f.comp S.incl :=
  LieHom.ext fun _ ↦ (rfl)

/-- The restriction of a Lie homomorphism `f` to Lie ideals `J` and `J'` with `f(J) ⊆ J'`, as a Lie
homomorphism `J → J'`: `LieHom.restrict` for the underlying Lie subalgebras. -/
def restrictIdeal {J : LieIdeal R L} {J' : LieIdeal R M} (hf : ∀ x ∈ J, f x ∈ J') :
    J →ₗ⁅R⁆ J' :=
  f.restrict (S := J) (T := J') hf

@[simp]
theorem coe_restrictIdeal_apply {J : LieIdeal R L} {J' : LieIdeal R M}
    (hf : ∀ x ∈ J, f x ∈ J') (x : J) : (f.restrictIdeal hf x : M) = f x :=
  (rfl)

/-- The restriction of `f` to ideals, followed by the inclusion of `J'`, is `f` on `J`. -/
@[simp]
theorem incl_comp_restrictIdeal {J : LieIdeal R L} {J' : LieIdeal R M}
    (hf : ∀ x ∈ J, f x ∈ J') : J'.incl.comp (f.restrictIdeal hf) = f.comp J.incl :=
  LieHom.ext fun _ ↦ (rfl)

end LieHom
