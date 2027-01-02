/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.Exact

/-!
# Transfer of module duals along a perfect trace

Let `A` be an algebra over a commutative semiring `R` and let `t : A →ₗ[R] R` have
perfect multiplication pairing. Composing with `t` identifies the `A`-valued dual
of every left `A`-module with its `R`-valued dual. The pairing used here sends
`x` to `a ↦ t (a * x)`, so this works even when `A` is noncommutative.
No freeness of the module over `A` is needed.
For a module reflexive over `R`, the pairing `(f, m) ↦ t (f m)` is then perfect over `R`.
For a Gorenstein order with a chosen generator of its base-ring dual, this is the
comparison between order-valued and base-ring-valued lattice duals.

More generally, let `E` be a left `A`-module
and let `t : E →ₗ[R] F` have bijective pairing
`e ↦ (a ↦ t (a • e))` (`LinearMap.smulPairing`). Then composition with `t` identifies
`M →ₗ[A] E` with `M →ₗ[R] F` (`LinearMap.homTransferEquiv`). The dual comparison is the case
`E = A` and `F = R`.

The inverse of the dual comparison sends `f` to the unique functional `g` satisfying
`t (a * g m) = f (a • m)`. This is the explicit restriction–coinduction adjunction
composed with the perfect multiplication pairing. The comparison is natural in the
module and transports extension of functionals. When `A` is commutative it also
identifies the biduals and transports reflexivity.

If `A` is finite projective over `R` and `t : E →ₗ[R] R` has bijective pairing, then so does the
contraction `E ⊗[R] F → F`, `e ⊗ x ↦ t e • x`, for every `R`-module `F`
(`LinearMap.bijective_smulPairing_lift_lsmul_comp`). For `E = A` this identifies the `A`-linear
maps from `M` to the scalar extension `A ⊗[R] F` with the `R`-linear maps from `M` to `F`: along a
perfect trace, scalar extension is right adjoint to restriction of scalars. Its inverse sends `g` to
`m ↦ ∑ i, x i ⊗ g (y i • m)`, for finite families with `∑ i, t (a * x i) • y i = a`
(`LinearMap.homTransferEquiv_lift_lsmul_comp_symm_apply`). The contraction commutes with semilinear
maps that are compatible with the functionals (`LinearMap.lift_lsmul_comp_apply_of_apply_tmul`).

## References

* D. Burns, R. Sakamoto and T. Sano, *On the theory of higher rank Euler, Kolyvagin
  and Stark systems, II*, §4.3, for Gorenstein orders and their lattice coefficients.
-/

public section

noncomputable section

open scoped TensorProduct

namespace LinearMap

section Semiring

variable {R A M N E F : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommMonoid E] [Module A E] [Module R E] [IsScalarTower R A E]
  [AddCommMonoid F] [Module R F]

variable (A) in
/-- Transfer an `E`-valued `A`-linear map to an `F`-valued `R`-linear map by composition
with `t : E →ₗ[R] F`. -/
def homTransfer (t : E →ₗ[R] F) : (M →ₗ[A] E) →ₗ[R] (M →ₗ[R] F) :=
  compRight R t ∘ₗ restrictScalarsₗ R A M E R

/-- The transferred map is composition with `t`. -/
@[simp]
theorem homTransfer_apply (t : E →ₗ[R] F) (f : M →ₗ[A] E) (m : M) :
    t.homTransfer A f m = t (f m) := (rfl)

variable (A) in
/-- The pairing `e ↦ (a ↦ t (a • e))` of an `R`-linear map `t` on an `A`-module. -/
def smulPairing (t : E →ₗ[R] F) : E →ₗ[R] A →ₗ[R] F :=
  (Algebra.lsmul R R E (A := A)).toLinearMap.flip.compr₂ t

/-- The pairing of `t` evaluates `t` on the scalar multiple. -/
@[simp]
theorem smulPairing_apply (t : E →ₗ[R] F) (e : E) (a : A) : t.smulPairing A e a = t (a • e) :=
  (rfl)

/-- If the pairing of `t` is injective, transfer along `t` is injective. -/
theorem homTransfer_injective (t : E →ₗ[R] F)
    (ht : Function.Injective (t.smulPairing A)) :
    Function.Injective (t.homTransfer A (M := M)) := by
  intro f g h
  ext m
  apply ht
  ext a
  simpa using congrArg (fun l : M →ₗ[R] F ↦ l (a • m)) h

/-- If the pairing of `t` is bijective, every `R`-linear map `M → F` is the transfer of an
`A`-linear map `M → E`. -/
theorem homTransfer_surjective (t : E →ₗ[R] F)
    (ht : Function.Bijective (t.smulPairing A)) :
    Function.Surjective (t.homTransfer A (M := M)) := by
  let e := LinearEquiv.ofBijective _ ht
  have he (g : M →ₗ[R] F) (m : M) (a : A) : t (a • e.symm (g.smulPairing A m)) = g (a • m) := by
    rw [← smulPairing_apply, ← smulPairing_apply g]
    exact LinearMap.congr_fun (e.apply_symm_apply (g.smulPairing A m)) a
  intro g
  refine ⟨{ toFun m := e.symm (g.smulPairing A m)
            map_add' m m' := by rw [map_add, map_add]
            map_smul' c m := ht.injective <| LinearMap.ext fun a ↦ ?_ }, LinearMap.ext fun m ↦ ?_⟩
  · simp only [smulPairing_apply, he, RingHom.id_apply, smul_smul]
  · simpa using he g m 1

/-- If the pairing `e ↦ (a ↦ t (a • e))` is bijective, composition with `t` identifies the
`A`-linear maps `M → E` with the `R`-linear maps `M → F`. -/
def homTransferEquiv (t : E →ₗ[R] F) (ht : Function.Bijective (t.smulPairing A)) :
    (M →ₗ[A] E) ≃ₗ[R] (M →ₗ[R] F) :=
  LinearEquiv.ofBijective (t.homTransfer A)
    ⟨t.homTransfer_injective ht.injective,
      t.homTransfer_surjective ht⟩

/-- The comparison for a bijective pairing is composition with `t`. -/
@[simp]
theorem homTransferEquiv_apply (t : E →ₗ[R] F)
    (ht : Function.Bijective (t.smulPairing A)) (f : M →ₗ[A] E) (m : M) :
    t.homTransferEquiv ht f m = t (f m) := (rfl)

/-- The identity characterizing the inverse comparison for a bijective pairing. -/
@[simp]
theorem apply_smul_homTransferEquiv_symm_apply (t : E →ₗ[R] F)
    (ht : Function.Bijective (t.smulPairing A)) (g : M →ₗ[R] F) (m : M) (a : A) :
    t (a • (t.homTransferEquiv ht).symm g m) = g (a • m) := by
  rw [← map_smul, ← homTransferEquiv_apply t ht, LinearEquiv.apply_symm_apply]

/-- The inverse comparison for a bijective pairing composes with `t` to the given map. -/
@[simp]
theorem apply_homTransferEquiv_symm_apply (t : E →ₗ[R] F)
    (ht : Function.Bijective (t.smulPairing A)) (g : M →ₗ[R] F) (m : M) :
    t ((t.homTransferEquiv ht).symm g m) = g m := by
  simpa using t.apply_smul_homTransferEquiv_symm_apply ht g m 1

/-- Naturality of the comparison for a bijective pairing in the module, along `A`-linear maps. -/
theorem homTransferEquiv_comp (t : E →ₗ[R] F) (ht : Function.Bijective (t.smulPairing A))
    (f : N →ₗ[A] E) (g : M →ₗ[A] N) :
    t.homTransferEquiv ht (f.comp g) = (t.homTransferEquiv ht f).comp (g.restrictScalars R) := by
  ext m
  simp

/-- Naturality of the inverse comparison for a bijective pairing in the module. -/
theorem homTransferEquiv_symm_comp (t : E →ₗ[R] F) (ht : Function.Bijective (t.smulPairing A))
    (f : N →ₗ[R] F) (g : M →ₗ[A] N) :
    (t.homTransferEquiv ht).symm (f.comp (g.restrictScalars R)) =
      ((t.homTransferEquiv ht).symm f).comp g := by
  apply (t.homTransferEquiv ht).injective
  simp [homTransferEquiv_comp]

/-- If `A` is finite projective over `R` and the pairing of `t : E →ₗ[R] R` is bijective, then the
pairing of the contraction `E ⊗[R] F → F`, `e ⊗ x ↦ t e • x`, is bijective for every
`R`-module `F`. -/
theorem bijective_smulPairing_lift_lsmul_comp [Module.Finite R A] [Module.Projective R A]
    (t : E →ₗ[R] R) (ht : Function.Bijective (t.smulPairing A)) :
    Function.Bijective ((TensorProduct.lift ((lsmul R F).comp t)).smulPairing A) := by
  have h : (TensorProduct.lift ((lsmul R F).comp t)).smulPairing A =
      dualTensorHom R A F ∘ₗ (t.smulPairing A).rTensor F := by
    ext e x a
    simp [TensorProduct.smul_tmul']
  rw [h, coe_comp]
  exact dualTensorHom_bijective.comp ((LinearEquiv.ofBijective _ ht).rTensor F).bijective

/-- **Naturality of the contraction.** Let `t : E → R` and `t' : E' → R'` be linear functionals
which are intertwined by a map `τ : E → E'` and a ring homomorphism `σ : R → R'`, and let `u` be a
`σ`-semilinear map `F → F'`. Then an additive map `Φ` which sends `e ⊗ x` to `τ e ⊗ u x`
intertwines the contractions `e ⊗ x ↦ t e • x` and `e' ⊗ x' ↦ t' e' • x'` with `u`. -/
theorem lift_lsmul_comp_apply_of_apply_tmul {R E F R' E' F' G : Type*} [CommSemiring R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F] [CommSemiring R']
    [AddCommMonoid E'] [Module R' E'] [AddCommMonoid F'] [Module R' F'] {σ : R →+* R'}
    (t : E →ₗ[R] R) (t' : E' →ₗ[R'] R') {τ : E → E'} (h : ∀ e, t' (τ e) = σ (t e))
    (u : F →ₛₗ[σ] F') [FunLike G (E ⊗[R] F) (E' ⊗[R'] F')]
    [AddMonoidHomClass G (E ⊗[R] F) (E' ⊗[R'] F')] (Φ : G)
    (hΦ : ∀ e x, Φ (e ⊗ₜ x) = τ e ⊗ₜ u x) (z : E ⊗[R] F) :
    TensorProduct.lift ((lsmul R' F').comp t') (Φ z) =
      u (TensorProduct.lift ((lsmul R F).comp t) z) := by
  induction z with
  | tmul e x => simp [hΦ, h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The inverse comparison for the contraction `E ⊗[R] F → F` along `t`, in terms of finite
families with `∑ i, t (a • x i) • y i = a`, such as a basis `y` of `A` over `R` and its dual basis
`x` for the pairing of `t`. -/
theorem homTransferEquiv_lift_lsmul_comp_symm_apply [Module.Finite R A] [Module.Projective R A]
    (t : E →ₗ[R] R) (ht : Function.Bijective (t.smulPairing A)) {ι : Type*} [Fintype ι]
    (x : ι → E) (y : ι → A) (hxy : ∀ a, ∑ i, t (a • x i) • y i = a) (g : M →ₗ[R] F) (m : M) :
    ((TensorProduct.lift ((lsmul R F).comp t)).homTransferEquiv
      (t.bijective_smulPairing_lift_lsmul_comp ht)).symm g m = ∑ i, x i ⊗ₜ[R] g (y i • m) := by
  refine (t.bijective_smulPairing_lift_lsmul_comp ht).injective (LinearMap.ext fun a ↦ ?_)
  rw [smulPairing_apply, smulPairing_apply, apply_smul_homTransferEquiv_symm_apply]
  conv_lhs => rw [← hxy a, Finset.sum_smul, map_sum]
  simp [Finset.smul_sum, TensorProduct.smul_tmul']

/-- On the left regular module, the scalar multiplies the argument on the left,
so the pairing of `t` is the flipped multiplication pairing. -/
theorem smulPairing_eq_flip_mul_compr₂ (t : A →ₗ[R] F) :
    t.smulPairing A = ((mul R A).compr₂ t).flip := by
  ext x a
  simp

/-- Transfer an algebra-valued functional to a base-ring-valued functional. -/
def dualTransfer (t : A →ₗ[R] R) : (M →ₗ[A] A) →ₗ[R] (M →ₗ[R] R) :=
  t.homTransfer A

/-- The transferred functional is composition with the trace. -/
@[simp]
theorem dualTransfer_apply (t : A →ₗ[R] R) (f : M →ₗ[A] A) (m : M) :
    t.dualTransfer f m = t (f m) := (rfl)

/-- An injective multiplication pairing separates elements by their products under the trace. -/
theorem eq_of_forall_apply_mul_eq (t : A →ₗ[R] F)
    (ht : Function.Injective ((mul R A).compr₂ t)) {x y : A}
    (h : ∀ a, t (x * a) = t (y * a)) : x = y :=
  ht (LinearMap.ext fun a ↦ by simpa using h a)

variable (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

/-- A perfect multiplication pairing makes the pairing of `t` bijective. -/
theorem bijective_smulPairing_of_isPerfPair : Function.Bijective (t.smulPairing A) := by
  rw [smulPairing_eq_flip_mul_compr₂]
  exact IsPerfPair.bijective_right _

/-- Every base-ring-valued functional lifts through a perfect trace. -/
theorem dualTransfer_surjective : Function.Surjective (t.dualTransfer (M := M)) :=
  t.homTransfer_surjective t.bijective_smulPairing_of_isPerfPair

/-- Composition with a perfect trace identifies the algebra-valued and base-ring-valued
module duals. In particular this applies to modules over a Gorenstein order that are
free over the base ring, without requiring freeness over the order. -/
def dualTransferEquiv : (M →ₗ[A] A) ≃ₗ[R] (M →ₗ[R] R) :=
  t.homTransferEquiv t.bijective_smulPairing_of_isPerfPair

/-- Evaluation of the dual comparison. -/
@[simp]
theorem dualTransferEquiv_apply (f : M →ₗ[A] A) (m : M) :
    t.dualTransferEquiv f m = t (f m) := (rfl)

/-- For a module reflexive over the base ring, `(f, m) ↦ t (f m)` is a perfect pairing between
the algebra-valued dual and the module. For instance a finite projective module over a
Gorenstein order that is finite free over the base ring. -/
instance isPerfPair_dualTransfer [Module.IsReflexive R M] : (t.dualTransfer (M := M)).IsPerfPair :=
  .of_bijective _ t.dualTransferEquiv.bijective

/-- The trace identity characterizing the inverse dual comparison. -/
@[simp]
theorem apply_dualTransferEquiv_symm_apply (f : M →ₗ[R] R) (m : M) :
    t (t.dualTransferEquiv.symm f m) = f m :=
  congrArg (fun l : M →ₗ[R] R ↦ l m) (t.dualTransferEquiv.apply_symm_apply f)

/-- Naturality of the dual comparison in the module, along `A`-linear maps. -/
theorem dualTransferEquiv_comp (f : N →ₗ[A] A) (g : M →ₗ[A] N) :
    t.dualTransferEquiv (f.comp g) =
      (t.dualTransferEquiv f).comp (g.restrictScalars R) :=
  t.homTransferEquiv_comp _ f g

/-- Naturality of the inverse dual comparison in the module. -/
theorem dualTransferEquiv_symm_comp (f : N →ₗ[R] R) (g : M →ₗ[A] N) :
    t.dualTransferEquiv.symm (f.comp (g.restrictScalars R)) =
      (t.dualTransferEquiv.symm f).comp g :=
  t.homTransferEquiv_symm_comp _ f g

/-- Multiplying the input of an inverse-transferred functional multiplies its value
inside the trace. This characterizes the inverse without unfolding it. -/
@[simp]
theorem apply_mul_dualTransferEquiv_symm_apply (f : M →ₗ[R] R) (m : M) (a : A) :
    t (a * t.dualTransferEquiv.symm f m) = f (a • m) := by
  rw [← smul_eq_mul, ← map_smul, apply_dualTransferEquiv_symm_apply]

include t in
/-- A functional on a submodule extends whenever the inclusion splits over the base ring.
The retraction need not be algebra-linear. This gives the surjectivity at the right end
of the dual of a short exact sequence of base-ring lattices. -/
theorem exists_comp_eq_of_retraction_of_perfectTrace (i : M →ₗ[A] N) (r : N →ₗ[R] M)
    (hr : r.comp (i.restrictScalars R) = .id) (f : M →ₗ[A] A) :
    ∃ g : N →ₗ[A] A, g.comp i = f := by
  refine ⟨t.dualTransferEquiv.symm ((t.dualTransferEquiv f).comp r), ?_⟩
  apply t.dualTransferEquiv.injective
  rw [dualTransferEquiv_comp, LinearEquiv.apply_symm_apply, comp_assoc, hr, comp_id]

end Semiring

section CommSemiring

variable {R A M F : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid F] [Module R F]

/-- In a commutative algebra the two orders of multiplication agree. -/
theorem smulPairing_eq_mul_compr₂ (t : A →ₗ[R] F) : t.smulPairing A = (mul R A).compr₂ t := by
  ext x a
  simp [mul_comm]

/-- An injective multiplication pairing makes transfer injective on module duals. -/
theorem dualTransfer_injective (t : A →ₗ[R] R)
    (ht : Function.Injective ((mul R A).compr₂ t)) :
    Function.Injective (t.dualTransfer (M := M)) :=
  t.homTransfer_injective (by rwa [smulPairing_eq_mul_compr₂])

variable (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

/-- Compare the algebra-valued bidual and base-ring-valued bidual. -/
def dualTransferBidualEquiv :
    ((M →ₗ[A] A) →ₗ[A] A) ≃ₗ[R] ((M →ₗ[R] R) →ₗ[R] R) :=
  (t.dualTransferEquiv (M := M →ₗ[A] A)).trans
    (t.dualTransferEquiv (M := M)).symm.dualMap

/-- Evaluation of the bidual comparison. -/
@[simp]
theorem dualTransferBidualEquiv_apply (φ : (M →ₗ[A] A) →ₗ[A] A) (f : M →ₗ[R] R) :
    t.dualTransferBidualEquiv φ f = t (φ (t.dualTransferEquiv.symm f)) := (rfl)

/-- Evaluation of the inverse bidual comparison in terms of the inverse dual comparison. -/
@[simp]
theorem dualTransferBidualEquiv_symm_apply
    (φ : (M →ₗ[R] R) →ₗ[R] R) (f : M →ₗ[A] A) :
    t.dualTransferBidualEquiv.symm φ f =
      t.dualTransferEquiv.symm (φ.comp (t.dualTransferEquiv (M := M)).toLinearMap) f := (rfl)

/-- The bidual comparison intertwines the canonical evaluation maps. -/
@[simp]
theorem dualTransferBidualEquiv_eval (m : M) :
    t.dualTransferBidualEquiv (Module.Dual.eval A M m) = Module.Dual.eval R M m := by
  ext f
  simp

include t in
/-- Reflexivity over the algebra and over the base ring are equivalent when the trace
multiplication pairing is perfect. In particular every finite free base-ring lattice
is reflexive over a Gorenstein order equipped with a dual generator. -/
theorem isReflexive_iff_of_perfectTrace : Module.IsReflexive A M ↔ Module.IsReflexive R M := by
  have he : ⇑(Module.Dual.eval R M) =
      t.dualTransferBidualEquiv ∘ (Module.Dual.eval A M) := by
    funext m
    exact (t.dualTransferBidualEquiv_eval m).symm
  constructor
  · intro h
    refine ⟨?_⟩
    rw [he]
    exact t.dualTransferBidualEquiv.bijective.comp h.bijective_dual_eval'
  · intro h
    refine ⟨?_⟩
    apply (EquivLike.comp_bijective _ t.dualTransferBidualEquiv).mp
    rw [← he]
    exact h.bijective_dual_eval'

end CommSemiring

section Exact

variable {R A M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
  (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

include t in
/-- Dualizing a short exact sequence with base-ring-projective quotient is surjective
on the right. Thus order-valued duality is exact on short exact sequences of lattices
over a Gorenstein order; no module need be projective over the order. -/
theorem dualMap_surjective_of_exact_of_projective_of_perfectTrace [Module.Projective R P]
    (i : M →ₗ[A] N) (p : N →ₗ[A] P) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) :
    Function.Surjective i.dualMap := by
  -- Restriction of scalars preserves the underlying functions, including those in hi and hp.
  have hexR : Function.Exact (i.restrictScalars R) (p.restrictScalars R) := by
    simpa only [coe_restrictScalars] using hex
  obtain ⟨e, hei, -⟩ := hexR.exists_linearEquiv_prod_of_projective hi hp
  have hr : ((fst R M P).comp e.toLinearMap).comp (i.restrictScalars R) = .id := by
    rw [hei]
    ext m
    simp
  intro f
  exact t.exists_comp_eq_of_retraction_of_perfectTrace i ((fst R M P).comp e.toLinearMap) hr f

end Exact

end LinearMap
