/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Polynomial evaluation modules

`Module.AEval.conj_aeval_eq_lsmul` transports the action of a polynomial evaluation to
scalar multiplication on the associated polynomial module using `Module.AEval.of_aeval_smul`.

An endomorphism `f` of an `R`-module `M` makes `M` an `R[X]`-module `Module.AEval' f`, on which
`X` acts by `f`. The `R[X]`-linear isomorphisms `AEval' f ≃ AEval' g` are exactly the `R`-linear
isomorphisms `e : M ≃ N` intertwining `f` and `g`, that is with `e ∘ f = g ∘ e`
(`Module.AEval'.linearEquivEquivIntertwining`). In particular `AEval' f` and `AEval' g` are
isomorphic exactly when some isomorphism intertwines `f` and `g`
(`Module.AEval'.nonempty_linearEquiv_iff`), and the automorphisms of `AEval' f` are the
automorphisms of `M` commuting with `f`. In terms of the conjugation action of the units of
`Module.End R M`, the automorphism group of `AEval' f` is the stabilizer of `f`
(`Module.AEval'.stabilizerMulEquiv`), and `f` and `g` are conjugate exactly when `AEval' f` and
`AEval' g` are isomorphic (`Module.AEval'.orbitRel_iff_nonempty_linearEquiv`). So the isomorphism
classes of the modules `AEval' f` and their automorphism groups are the orbits and stabilizers of
this action. For a finite-dimensional vector space `M` and a nilpotent
`f`, `AEval' f` is a module of finite length over `R[X]` killed by a power of `X`; this is how
torsion modules over a power series ring `κ⟦t⟧` are described by nilpotent endomorphisms.
For a finite field extension `k₀ ⊆ k'` and `γ : GL n k₀`,
`Module.AEval'.nonempty_map_linearEquiv_fun` identifies the scalar restriction of
`AEval' (γ.map (algebraMap k₀ k')).mulVecLin` to `k₀[X]` with `Module.finrank k₀ k'` copies of
`AEval' γ.mulVecLin`.
-/

public section

open Module Polynomial

namespace Module.AEval

/-- Transporting the action of `aeval a p` along `AEval.of R M a` gives scalar multiplication
by `p` on `AEval R M a`. -/
@[simp]
theorem conj_aeval_eq_lsmul {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (a : A) (p : R[X]) :
    (AEval.of R M a).conj (Algebra.lsmul R R M (aeval a p)) =
      Algebra.lsmul R R (AEval R M a) p := by
  ext x
  rw [LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
    AEval.of_aeval_smul, LinearEquiv.apply_symm_apply]

end Module.AEval

namespace Module.AEval'

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (f : Module.End R M) (g : Module.End R N)

/-- **Isomorphisms of polynomial evaluation modules are intertwining isomorphisms.** The
`R[X]`-linear isomorphisms `AEval' f ≃ AEval' g` correspond to the `R`-linear isomorphisms
`e : M ≃ N` with `e (f m) = g (e m)` for all `m`, by reading an isomorphism through
`AEval'.of f` and `AEval'.of g`. -/
noncomputable def linearEquivEquivIntertwining :
    (AEval' f ≃ₗ[R[X]] AEval' g) ≃ {e : M ≃ₗ[R] N // ∀ m, e (f m) = g (e m)} where
  toFun Φ := ⟨(AEval'.of f).trans ((Φ.restrictScalars R).trans (AEval'.of g).symm), fun m ↦ by
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← AEval'.of_symm_X_smul, ← map_smul, AEval'.X_smul_of]⟩
  invFun e := LinearEquiv.ofAEval f (e.val.trans (AEval'.of g)) fun m ↦ by
    simp [Module.End.smul_def, e.property, AEval'.X_smul_of]
  left_inv Φ := by ext; simp [LinearEquiv.ofAEval, LinearMap.ofAEval]
  right_inv e := by ext; simp [LinearEquiv.ofAEval, LinearMap.ofAEval]

@[simp]
theorem coe_linearEquivEquivIntertwining_apply (Φ : AEval' f ≃ₗ[R[X]] AEval' g) (m : M) :
    (linearEquivEquivIntertwining f g Φ : M ≃ₗ[R] N) m = (AEval'.of g).symm (Φ (AEval'.of f m)) :=
  (rfl)

@[simp]
theorem linearEquivEquivIntertwining_symm_apply_of
    (e : {e : M ≃ₗ[R] N // ∀ m, e (f m) = g (e m)}) (m : M) :
    (linearEquivEquivIntertwining f g).symm e (AEval'.of f m) = AEval'.of g (e.val m) := by
  simp [linearEquivEquivIntertwining, LinearEquiv.ofAEval, LinearMap.ofAEval]

variable {f g} in
/-- **Isomorphic polynomial evaluation modules.** `AEval' f` and `AEval' g` are isomorphic as
`R[X]`-modules exactly when some `R`-linear isomorphism `e : M ≃ N` intertwines `f` and `g`. -/
theorem nonempty_linearEquiv_iff :
    Nonempty (AEval' f ≃ₗ[R[X]] AEval' g) ↔ ∃ e : M ≃ₗ[R] N, ∀ m, e (f m) = g (e m) :=
  (linearEquivEquivIntertwining f g).nonempty_congr.trans nonempty_subtype

open MulAction ConjAct LinearMap.GeneralLinearGroup in
/-- **The automorphism group of a polynomial evaluation module** is the centralizer of `f` among
the units of `Module.End R M`: the stabilizer of `f` under conjugation is isomorphic to the group
of `R[X]`-linear automorphisms of `AEval' f`, a unit `u` acting by `u` on `M`. -/
noncomputable def stabilizerMulEquiv :
    stabilizer (ConjAct (Module.End R M)ˣ) f ≃* (AEval' f ≃ₗ[R[X]] AEval' f) where
  toFun u := (linearEquivEquivIntertwining f f).symm ⟨toLinearEquiv (ofConjAct u.val), fun m ↦
    LinearMap.congr_fun ((units_smul_eq_self_iff _ f).1 (mem_stabilizer_iff.1 u.property)).eq m⟩
  invFun Φ := ⟨toConjAct (ofLinearEquiv (linearEquivEquivIntertwining f f Φ).val), by
    rw [mem_stabilizer_iff, units_smul_eq_self_iff, ofConjAct_toConjAct]
    exact LinearMap.ext (linearEquivEquivIntertwining f f Φ).property⟩
  left_inv u := Subtype.ext <| ofConjAct.injective <| Units.ext <| LinearMap.ext fun m ↦ by
    simp [ofLinearEquiv, toLinearEquiv]
  right_inv Φ := by
    ext x
    obtain ⟨m, rfl⟩ := (AEval'.of f).surjective x
    simp [ofLinearEquiv, toLinearEquiv]
  map_mul' u v := by
    ext x
    obtain ⟨m, rfl⟩ := (AEval'.of f).surjective x
    simp [toLinearEquiv]

open MulAction ConjAct in
@[simp]
theorem stabilizerMulEquiv_apply_of (u : stabilizer (ConjAct (Module.End R M)ˣ) f) (m : M) :
    stabilizerMulEquiv f u (AEval'.of f m) =
      AEval'.of f (((ofConjAct u.val : (Module.End R M)ˣ) : Module.End R M) m) := by
  simp [stabilizerMulEquiv, LinearMap.GeneralLinearGroup.toLinearEquiv]

open MulAction ConjAct LinearMap.GeneralLinearGroup in
/-- **Conjugate endomorphisms give isomorphic polynomial evaluation modules.** Two endomorphisms
`f` and `g` of `M` are conjugate under the units of `Module.End R M` exactly when `AEval' f` and
`AEval' g` are isomorphic `R[X]`-modules. -/
theorem orbitRel_iff_nonempty_linearEquiv {f g : Module.End R M} :
    orbitRel (ConjAct (Module.End R M)ˣ) (Module.End R M) f g ↔
      Nonempty (AEval' f ≃ₗ[R[X]] AEval' g) := by
  rw [orbitRel_apply, mem_orbit_iff, nonempty_linearEquiv_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨toLinearEquiv (ofConjAct u)⁻¹, fun m ↦ ?_⟩
    have h : (((ofConjAct u)⁻¹ : (Module.End R M)ˣ) : Module.End R M) * (u • g) =
        g * ((ofConjAct u)⁻¹ : (Module.End R M)ˣ) := by
      rw [units_smul_def, mul_assoc, Units.inv_mul_cancel_left]
    exact LinearMap.congr_fun h m
  · rintro ⟨e, he⟩
    refine ⟨toConjAct (ofLinearEquiv e.symm), ?_⟩
    rw [units_smul_def, ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul]
    ext m
    simpa using (congrArg e.symm (he (e.symm m))).symm

/-- Restricting scalars of the polynomial evaluation module of `γ.map (algebraMap k₀ k')` from
`k'[X]` to `k₀[X]` yields `Module.finrank k₀ k'` copies of `AEval' γ.mulVecLin`. -/
theorem nonempty_map_linearEquiv_fun {k₀ k' n : Type*} [Field k₀] [Field k'] [Algebra k₀ k']
    [Module.Finite k₀ k'] [Fintype n] [DecidableEq n] (γ : Matrix.GeneralLinearGroup n k₀) :
    Nonempty (AEval' (((γ.map (algebraMap k₀ k') : Matrix.GeneralLinearGroup n k') :
        Matrix n n k').mulVecLin.restrictScalars k₀)
      ≃ₗ[k₀[X]] (Fin (Module.finrank k₀ k') → AEval' (γ : Matrix n n k₀).mulVecLin)) := by
  let b := Module.finBasis k₀ k'
  let d := Module.finrank k₀ k'
  let coordEquiv : (n → k') ≃ₗ[k₀] (Fin d → n → k₀) :=
    { toFun := fun v j i ↦ b.equivFun (v i) j, invFun := fun w i ↦ b.equivFun.symm fun j ↦ w j i,
      map_add' := fun _ _ ↦ by ext j i; simp, map_smul' := fun _ _ ↦ by ext j i; simp,
      left_inv := fun _ ↦ by ext i; simp,
      right_inv := fun w ↦ by
        ext j i; exact congrFun (b.equivFun.apply_symm_apply fun j ↦ w j i) j }
  have hcoord (w : n → k') (j : Fin d) :
      coordEquiv (((γ.map (algebraMap k₀ k') : Matrix.GeneralLinearGroup n k') :
          Matrix n n k').mulVecLin w) j =
        (γ : Matrix n n k₀).mulVecLin (coordEquiv w j) := by
    ext i
    simp only [coordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.GeneralLinearGroup.map_apply,
      map_sum, ← Algebra.smul_def, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let ψ := (AEval'.of (((γ.map (algebraMap k₀ k') : Matrix.GeneralLinearGroup n k') :
      Matrix n n k').mulVecLin.restrictScalars k₀)).symm.trans
    (coordEquiv.trans (LinearEquiv.piCongrRight fun _ : Fin d ↦
      AEval'.of (γ : Matrix n n k₀).mulVecLin))
  have hX (w : n → k') : ψ ((Polynomial.X : k₀[X]) • AEval'.of _ w) =
      (Polynomial.X : k₀[X]) • ψ (AEval'.of _ w) := by
    ext j
    rw [AEval'.X_smul_of, Pi.smul_apply]
    simp only [ψ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.piCongrRight_apply, LinearMap.restrictScalars_apply]
    rw [AEval'.X_smul_of, hcoord w j]
  refine ⟨{
    toFun := ψ
    invFun := ψ.symm
    map_add' := ψ.map_add
    left_inv := ψ.left_inv
    right_inv := ψ.right_inv
    map_smul' := fun p x ↦ ?_ }⟩
  obtain ⟨v, rfl⟩ := (AEval'.of _).surjective x
  simp only [RingHom.id_apply]
  induction p using Polynomial.induction_on' generalizing v with
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | monomial m c =>
    induction m generalizing v with
    | zero => ext j; simp [ψ, Polynomial.monomial_zero_left]
    | succ m ih =>
      have hstep : Polynomial.monomial (m + 1) c = Polynomial.monomial m c * Polynomial.X := by
        rw [mul_comm, Polynomial.X_mul_monomial]
      rw [hstep, mul_smul, mul_smul, AEval'.X_smul_of, ih, ← AEval'.X_smul_of, hX]

end Module.AEval'
