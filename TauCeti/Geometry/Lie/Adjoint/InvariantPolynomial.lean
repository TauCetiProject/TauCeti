/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Invariant polynomials on the Lie algebra of a Lie group

Let `G` be a Lie group over `𝕜` with Lie algebra `𝔤`, realized on its model space `E`. A homogeneous
polynomial of degree `k` on `𝔤` is recorded by its polarization, a symmetric continuous `k`-linear
map `f : 𝔤 × ⋯ × 𝔤 → W`; its value at `X` is `f(X, …, X)`, with no factorial. The polynomial is
*invariant* when `f(Ad_g X₁, …, Ad_g X_k) = f(X₁, …, X_k)`. The invariant polynomials of degree `k`
form the space `TauCeti.Lie.invariantPolynomials I G W k`; for `W = ℝ` and `W = ℂ` these are the
invariant polynomials `I^k(G)` of Chern–Weil theory.

In characteristic zero, a symmetric multilinear map is determined by its diagonal values
(`TauCeti.Lie.invariantPolynomials_ext`), so its invariance may be checked on the polynomial
(`TauCeti.Lie.mem_invariantPolynomials_iff_apply_const`).

Scalar-valued invariant polynomials multiply (`TauCeti.Lie.invariantPolynomialMul`), by
symmetrizing the tensor product of the polarizations, and invariant polynomials pull back along Lie
group homomorphisms (`TauCeti.Lie.invariantPolynomialComap`). A representation
`ρ : G → A` in a normed algebra, such as the matrices, and a trace `τ` on `A` give the invariant
polynomials `X ↦ τ((dρ X)^k)` (`TauCeti.Lie.traceInvariantPolynomial`). For `k = 2` the
polarization is `(X, Y) ↦ τ(dρ X * dρ Y)`
(`TauCeti.Lie.traceInvariantPolynomial_two_apply`).

## Main definitions

* `ContinuousMultilinearMap.symmetrize`: the average of a continuous multilinear map over the
  permutations of its arguments.
* `TauCeti.Lie.invariantPolynomials I G W k`: the `Ad`-invariant symmetric continuous `k`-linear
  maps on the Lie algebra with values in `W`.
* `TauCeti.Lie.invariantPolynomialComap φ`: pullback along a homomorphism `φ`.
* `TauCeti.Lie.invariantPolynomialMul f g`: the product.
* `TauCeti.Lie.traceInvariantPolynomial ρ τ k`: the polynomial `X ↦ τ((dρ X)^k)`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Proposition 9.1 (polarization of polynomials).
-/

public section

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace ContinuousMultilinearMap

variable {𝕜 E W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {k : ℕ}

/-- The **symmetrization** of a continuous multilinear map: its average
`(k!)⁻¹ ∑ σ, f(v ∘ σ)` over the permutations of the arguments. -/
def symmetrize (f : E [×k]→L[𝕜] W) : E [×k]→L[𝕜] W :=
  (k.factorial : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f.domDomCongr σ

theorem symmetrize_apply (f : E [×k]→L[𝕜] W) (v : Fin k → E) :
    f.symmetrize v = (k.factorial : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k), f (v ∘ σ) := by
  rw [symmetrize, _root_.smul_apply, _root_.sum_apply]
  rfl

/-- The symmetrization is symmetric. -/
theorem symmetrize_apply_comp_perm (f : E [×k]→L[𝕜] W) (v : Fin k → E)
    (σ : Equiv.Perm (Fin k)) : f.symmetrize (v ∘ σ) = f.symmetrize v := by
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

/-- In characteristic zero the symmetrization has the same diagonal values. -/
@[simp]
theorem symmetrize_apply_const [CharZero 𝕜] (f : E [×k]→L[𝕜] W) (X : E) :
    f.symmetrize (fun _ ↦ X) = f fun _ ↦ X := by
  have h : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hsum : ∑ σ : Equiv.Perm (Fin k), f ((fun _ ↦ X) ∘ σ) = (k.factorial : 𝕜) • f fun _ ↦ X := by
    refine (Finset.sum_const (f fun _ ↦ X)).trans ?_
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜]
  rw [symmetrize_apply, hsum, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Symmetrization commutes with precomposition by a linear map in every argument; in particular it
preserves invariance under linear maps. -/
theorem symmetrize_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    (f : E [×k]→L[𝕜] W) (L : E' →L[𝕜] E) :
    (f.compContinuousLinearMap fun _ ↦ L).symmetrize =
      f.symmetrize.compContinuousLinearMap fun _ ↦ L := by
  ext v
  rw [compContinuousLinearMap_apply, symmetrize_apply, symmetrize_apply]
  rfl

end ContinuousMultilinearMap

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {k l : ℕ}

variable (I G W k) in
/-- The space of **invariant polynomials** of degree `k` on the Lie algebra of `G` with values in
`W`, given by their polarizations: the continuous `k`-linear maps `f` on the Lie algebra (the model
space `E`) that are symmetric and satisfy `f(Ad_g X₁, …, Ad_g X_k) = f(X₁, …, X_k)`. -/
def invariantPolynomials : Submodule 𝕜 (E [×k]→L[𝕜] W) where
  carrier := {f | (∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), f (v ∘ σ) = f v) ∧
    ∀ (g : G) (v : Fin k → E), f (fun i ↦ adjointContinuousLinearMap (I := I) g (v i)) = f v}
  add_mem' hf hf' := ⟨fun σ v ↦ by rw [add_apply, add_apply, hf.1, hf'.1],
    fun g v ↦ (congrArg₂ (· + ·) (hf.2 g v) (hf'.2 g v))⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c _ hf := ⟨fun σ v ↦ congrArg (c • ·) (hf.1 σ v), fun g v ↦ congrArg (c • ·) (hf.2 g v)⟩

theorem mem_invariantPolynomials_iff {f : E [×k]→L[𝕜] W} :
    f ∈ invariantPolynomials I G W k ↔
      (∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), f (v ∘ σ) = f v) ∧
        ∀ (g : G) (v : Fin k → E),
          f (fun i ↦ adjointContinuousLinearMap (I := I) g (v i)) = f v :=
  Iff.rfl

/-- An invariant polynomial is symmetric in its arguments. -/
theorem invariantPolynomials_apply_comp_perm (f : invariantPolynomials I G W k)
    (σ : Equiv.Perm (Fin k)) (v : Fin k → E) : f.val (v ∘ σ) = f.val v :=
  f.property.1 σ v

/-- An invariant polynomial is unchanged when `Ad_g` is applied to all arguments. -/
theorem invariantPolynomials_apply_adjoint (f : invariantPolynomials I G W k) (g : G)
    (v : Fin k → E) :
    f.val (fun i ↦ adjointContinuousLinearMap (I := I) g (v i)) = f.val v :=
  f.property.2 g v

/-- The invariance of an invariant polynomial, as an identity of multilinear maps. -/
theorem invariantPolynomials_compContinuousLinearMap_adjoint (f : invariantPolynomials I G W k)
    (g : G) :
    f.val.compContinuousLinearMap
      (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E)) = f.val :=
  ContinuousMultilinearMap.ext (f.property.2 g)

section Polarization

variable [CharZero 𝕜]

/-- Symmetric continuous multilinear maps with the same diagonal values are equal. -/
private theorem eq_of_apply_const_eq {f f' : E [×k]→L[𝕜] W}
    (hf : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), f (v ∘ σ) = f v)
    (hf' : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), f' (v ∘ σ) = f' v)
    (h : ∀ X : E, f (fun _ ↦ X) = f' fun _ ↦ X) : f = f' := by
  have : HasUniqueDiv W := .of_isTorsionFree 𝕜 W
  have h0 := MultilinearMap.eq_zero_of_apply_const_eq_zero
    (f := f.toMultilinearMap - f'.toMultilinearMap)
    (fun v σ ↦ congrArg₂ (· - ·) (hf σ v) (hf' σ v)) fun X ↦ sub_eq_zero.2 (h X)
  exact ContinuousMultilinearMap.toMultilinearMap_injective (sub_eq_zero.1 h0)

/-- **Polarization** (Dupont, Proposition 9.1): in characteristic zero an invariant polynomial `f`
is determined by its values `f(X, …, X)`. -/
theorem invariantPolynomials_ext {f f' : invariantPolynomials I G W k}
    (h : ∀ X : E, f.val (fun _ ↦ X) = f'.val fun _ ↦ X) : f = f' :=
  Subtype.ext (eq_of_apply_const_eq f.property.1 f'.property.1 h)

/-- In characteristic zero, a symmetric continuous multilinear map is an invariant polynomial
exactly when its diagonal values are invariant, `P(Ad_g X) = P(X)`. -/
theorem mem_invariantPolynomials_iff_apply_const {f : E [×k]→L[𝕜] W}
    (hf : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E), f (v ∘ σ) = f v) :
    f ∈ invariantPolynomials I G W k ↔
      ∀ (g : G) (X : E),
        f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X := by
  refine ⟨fun h g X ↦ h.2 g fun _ ↦ X, fun h ↦ ⟨hf, fun g v ↦ ?_⟩⟩
  let L : E →L[𝕜] E := adjointContinuousLinearMap (I := I) g
  exact DFunLike.congr_fun (eq_of_apply_const_eq (f := f.compContinuousLinearMap fun _ ↦ L)
    (fun σ v ↦ hf σ fun i ↦ L (v i)) hf (h g)) v

/-- The invariant polynomial with prescribed invariant diagonal values `f(X, …, X)`: the
symmetrization of a continuous multilinear map `f` whose diagonal is `Ad`-invariant. -/
def invariantPolynomialOfDiagonal (f : E [×k]→L[𝕜] W)
    (hf : ∀ (g : G) (X : E),
      f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X) :
    invariantPolynomials I G W k :=
  ⟨f.symmetrize, (mem_invariantPolynomials_iff_apply_const
    fun σ v ↦ f.symmetrize_apply_comp_perm v σ).2 fun g X ↦
      (f.symmetrize_apply_const _).trans ((hf g X).trans (f.symmetrize_apply_const X).symm)⟩

@[simp]
theorem coe_invariantPolynomialOfDiagonal (f : E [×k]→L[𝕜] W)
    (hf : ∀ (g : G) (X : E),
      f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X) :
    (invariantPolynomialOfDiagonal f hf).val = f.symmetrize := (rfl)

end Polarization

/-! ### Pullback along homomorphisms -/

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' 1 G']

/-- **Pullback of invariant polynomials** along a homomorphism `φ : G' →* G`:
`(φ^* f)(X₁, …, X_k) = f(dφ X₁, …, dφ X_k)`. It is invariant since `dφ ∘ Ad_g = Ad_{φ g} ∘ dφ`. -/
def invariantPolynomialComap (φ : G' →* G) :
    invariantPolynomials I G W k →ₗ[𝕜] invariantPolynomials I' G' W k where
  toFun f := ⟨f.val.compContinuousLinearMap fun _ ↦ (φ.groupLieAlgebraMap I' I : E' →L[𝕜] E),
    fun σ v ↦ f.property.1 σ fun i ↦ φ.groupLieAlgebraMap I' I (v i), fun g v ↦ by
      refine Eq.trans (congrArg f.val (funext fun i ↦
        φ.groupLieAlgebraMap_adjointContinuousLinearMap (I := I) (J := I') g (v i))) ?_
      exact f.property.2 (φ g) fun i ↦ φ.groupLieAlgebraMap I' I (v i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_invariantPolynomialComap (φ : G' →* G) (f : invariantPolynomials I G W k) :
    (invariantPolynomialComap (I := I) (I' := I') φ f).val =
      f.val.compContinuousLinearMap fun _ ↦ (φ.groupLieAlgebraMap I' I : E' →L[𝕜] E) := (rfl)

end Comap

/-! ### Products -/

section Mul

variable [CharZero 𝕜]

/-- The continuous multilinear map `(v, w) ↦ f(v) g(w)` in `k + l` arguments. -/
private def tensorMul (f : E [×k]→L[𝕜] 𝕜) (g : E [×l]→L[𝕜] 𝕜) : E [×(k + l)]→L[𝕜] 𝕜 :=
  (f.smulRight g).uncurrySum.domDomCongr finSumFinEquiv

omit [CharZero 𝕜] in
private theorem tensorMul_apply (f : E [×k]→L[𝕜] 𝕜) (g : E [×l]→L[𝕜] 𝕜) (v : Fin (k + l) → E) :
    tensorMul f g v = f (fun i ↦ v (Fin.castAdd l i)) * g fun j ↦ v (Fin.natAdd k j) :=
  rfl

/-- The **product of invariant polynomials**, of degree `k + l`. Its polarization is the
symmetrization of `(X, Y) ↦ f(X) g(Y)`, and its value at `X` is `f(X, …, X) g(X, …, X)`
(`TauCeti.Lie.invariantPolynomialMul_apply_const`). -/
def invariantPolynomialMul (f : invariantPolynomials I G 𝕜 k) (g : invariantPolynomials I G 𝕜 l) :
    invariantPolynomials I G 𝕜 (k + l) :=
  invariantPolynomialOfDiagonal (tensorMul f.val g.val) fun a X ↦
    congrArg₂ (· * ·) (f.property.2 a fun _ ↦ X) (g.property.2 a fun _ ↦ X)

/-- The polarization of a product of invariant polynomials is the average of
`f(v_{σ 1}, …, v_{σ k}) g(v_{σ (k + 1)}, …, v_{σ (k + l)})` over the permutations `σ`. -/
theorem invariantPolynomialMul_apply (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (v : Fin (k + l) → E) :
    (invariantPolynomialMul f g).val v = ((k + l).factorial : 𝕜)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (k + l)),
        f.val (fun i ↦ v (σ (Fin.castAdd l i))) * g.val fun j ↦ v (σ (Fin.natAdd k j)) :=
  (tensorMul f.val g.val).symmetrize_apply v

/-- The value of a product of invariant polynomials is the product of the values. -/
@[simp]
theorem invariantPolynomialMul_apply_const (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (X : E) :
    (invariantPolynomialMul f g).val (fun _ ↦ X) = f.val (fun _ ↦ X) * g.val fun _ ↦ X :=
  (tensorMul f.val g.val).symmetrize_apply_const X

end Mul

/-! ### Traces of powers -/

section Trace

variable [CharZero 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The `k`-linear map `(X₁, …, X_k) ↦ τ(dρ X₁ * ⋯ * dρ X_k)`. -/
private def traceMul (ρ : G →* A) (τ : A →L[𝕜] W) (k : ℕ) : E [×k]→L[𝕜] W :=
  τ.compContinuousMultilinearMap
    ((ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 k A).compContinuousLinearMap
      fun _ ↦ (mvfderiv I ρ 1 : E →L[𝕜] A))

omit [LieGroup I 1 G] [CharZero 𝕜] in
private theorem traceMul_apply_const (ρ : G →* A) (τ : A →L[𝕜] W) (X : E) :
    traceMul (I := I) ρ τ k (fun _ ↦ X) = τ ((mvfderiv I ρ 1 X) ^ k) := by
  refine congrArg τ ((ContinuousMultilinearMap.mkPiAlgebraFin_apply (R := 𝕜) _).trans ?_)
  rw [List.ofFn_const, List.prod_replicate]
  rfl

/-- The invariant polynomial `X ↦ τ((dρ X)^k)` of a homomorphism `ρ` from `G` to the
multiplicative monoid of a normed algebra `A` and a trace `τ` on `A`, a continuous linear map with
`τ(ab) = τ(ba)`. For `A` the `n × n` matrices, `τ` the matrix trace and `ρ` the inclusion of a
matrix group this is `X ↦ tr(X^k)`. -/
def traceInvariantPolynomial (ρ : G →* A) (τ : A →L[𝕜] W) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (k : ℕ) : invariantPolynomials I G W k :=
  invariantPolynomialOfDiagonal (traceMul (I := I) ρ τ k) fun g X ↦ by
    have hinv : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hinv' : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    let u : Aˣ := ⟨ρ g, ρ g⁻¹, hinv', hinv⟩
    refine (traceMul_apply_const ρ τ _).trans (Eq.trans ?_ (traceMul_apply_const ρ τ X).symm)
    refine (congrArg (fun a : A ↦ τ (a ^ k)) (ρ.mvfderiv_adjointContinuousLinearMap g X)).trans ?_
    refine (congrArg τ (Units.conj_pow u (mvfderiv I ρ 1 X) k)).trans ?_
    rw [hτ, ← mul_assoc, Units.inv_mul, one_mul]

/-- The polarization of `X ↦ τ((dρ X)^k)` is the average of `τ(dρ X_{σ 1} * ⋯ * dρ X_{σ k})` over
the permutations `σ`. -/
theorem traceInvariantPolynomial_apply (ρ : G →* A) (τ : A →L[𝕜] W)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (v : Fin k → E) :
    (traceInvariantPolynomial (I := I) ρ τ hτ k).val v =
      (k.factorial : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        τ (List.ofFn fun i ↦ mvfderiv I ρ 1 (v (σ i))).prod :=
  (traceMul (I := I) ρ τ k).symmetrize_apply v

/-- The value at `X` of the trace polynomial is `τ((dρ X)^k)`. -/
@[simp]
theorem traceInvariantPolynomial_apply_const (ρ : G →* A) (τ : A →L[𝕜] W)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (X : E) :
    (traceInvariantPolynomial (I := I) ρ τ hτ k).val (fun _ ↦ X) = τ ((mvfderiv I ρ 1 X) ^ k) :=
  ((traceMul (I := I) ρ τ k).symmetrize_apply_const X).trans (traceMul_apply_const ρ τ X)

/-- The polarization of `X ↦ τ((dρ X)²)` is `(X, Y) ↦ τ(dρ X * dρ Y)`. -/
theorem traceInvariantPolynomial_two_apply (ρ : G →* A) (τ : A →L[𝕜] W)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (X Y : E) :
    (traceInvariantPolynomial (I := I) ρ τ hτ 2).val ![X, Y] =
      τ (mvfderiv I ρ 1 X * mvfderiv I ρ 1 Y) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [traceInvariantPolynomial_apply, hu, sum_pair (by decide)]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.coe_one, id_eq, Fin.succ_zero_eq_one, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_two, Nat.cast_ofNat]
  rw [hτ (mvfderiv I ρ 1 Y), ← two_smul 𝕜, smul_smul, inv_mul_cancel₀ h2, one_smul]

end Trace

end TauCeti.Lie
