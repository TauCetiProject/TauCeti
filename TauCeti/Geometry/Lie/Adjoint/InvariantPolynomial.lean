/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Multilinear.SMulFinAdd
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Topology.Algebra.Module.Multilinear.Symmetrize

/-!
# Invariant polynomials on the Lie algebra of a Lie group

Let `G` be a Lie group over `𝕜` with Lie algebra `𝔤`, realized on its model space `E`. A homogeneous
polynomial of degree `k` on `𝔤` is recorded by its polarization, a symmetric continuous `k`-linear
map `f : 𝔤 × ⋯ × 𝔤 → W`; its value at `X` is `f(X, …, X)`, with no factorial. The polynomial is
*invariant* when `f(Ad_g X₁, …, Ad_g X_k) = f(X₁, …, X_k)`. The invariant polynomials of degree `k`
form the space `TauCeti.Lie.invariantPolynomials I G W k`; for `W = ℝ` and `W = ℂ` these are the
invariant polynomials `I^k(G)` of Chern–Weil theory. They are the symmetric maps
`ContinuousMultilinearMap.symmetric` that are invariant under the adjoint action.

In characteristic zero, a symmetric multilinear map is determined by its diagonal values
(`TauCeti.Lie.invariantPolynomials_ext`), so its invariance may be checked on the polynomial
(`TauCeti.Lie.mem_invariantPolynomials_iff_apply_const`).

Scalar-valued invariant polynomials multiply (`TauCeti.Lie.invariantPolynomialMul`), by
symmetrizing the tensor product of the polarizations, and invariant polynomials pull back along Lie
group homomorphisms (`TauCeti.Lie.invariantPolynomialComap`), functorially and compatibly with
products. A representation
`ρ : G → A` in a normed algebra, such as the matrices, and a trace `τ` on `A` give the invariant
polynomials `X ↦ τ((dρ X)^k)` (`TauCeti.Lie.traceInvariantPolynomial`). For `k = 2` the
polarization is `(X, Y) ↦ τ(dρ X * dρ Y)`
(`TauCeti.Lie.traceInvariantPolynomial_two_apply`).

## Main definitions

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

open Finset ContinuousMultilinearMap
open scoped Manifold ContDiff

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
  carrier := {f | f ∈ symmetric 𝕜 E W (Fin k) ∧
    ∀ (g : G) (v : Fin k → E), f (fun i ↦ adjointContinuousLinearMap (I := I) g (v i)) = f v}
  add_mem' hf hf' := ⟨add_mem hf.1 hf'.1, fun g v ↦ (congrArg₂ (· + ·) (hf.2 g v) (hf'.2 g v))⟩
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun g v ↦ congrArg (c • ·) (hf.2 g v)⟩

theorem mem_invariantPolynomials_iff {f : E [×k]→L[𝕜] W} :
    f ∈ invariantPolynomials I G W k ↔
      f ∈ symmetric 𝕜 E W (Fin k) ∧
        ∀ (g : G) (v : Fin k → E),
          f (fun i ↦ adjointContinuousLinearMap (I := I) g (v i)) = f v :=
  Iff.rfl

/-- An invariant polynomial is unchanged when `Ad_g` is applied to all arguments. -/
@[simp]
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

/-- **Polarization** (Dupont, Proposition 9.1): in characteristic zero an invariant polynomial `f`
is determined by its values `f(X, …, X)`. -/
theorem invariantPolynomials_ext {f f' : invariantPolynomials I G W k}
    (h : ∀ X : E, f.val (fun _ ↦ X) = f'.val fun _ ↦ X) : f = f' :=
  Subtype.ext (eq_of_mem_symmetric_of_apply_const_eq f.property.1 f'.property.1 h)

/-- In characteristic zero, a symmetric continuous multilinear map is an invariant polynomial
exactly when its diagonal values are invariant, `P(Ad_g X) = P(X)`. -/
theorem mem_invariantPolynomials_iff_apply_const {f : E [×k]→L[𝕜] W}
    (hf : f ∈ symmetric 𝕜 E W (Fin k)) :
    f ∈ invariantPolynomials I G W k ↔
      ∀ (g : G) (X : E),
        f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X := by
  refine ⟨fun h g X ↦ h.2 g fun _ ↦ X, fun h ↦ ⟨hf, fun g v ↦ ?_⟩⟩
  let L : E →L[𝕜] E := adjointContinuousLinearMap (I := I) g
  exact DFunLike.congr_fun (eq_of_mem_symmetric_of_apply_const_eq
    (A := f.compContinuousLinearMap fun _ ↦ L)
    (mem_symmetric.2 fun v σ ↦ mem_symmetric.1 hf (fun i ↦ L (v i)) σ) hf (h g)) v

/-- The invariant polynomial with prescribed invariant diagonal values `f(X, …, X)`: the
symmetrization of a continuous multilinear map `f` whose diagonal is `Ad`-invariant. -/
def invariantPolynomialOfDiagonal (f : E [×k]→L[𝕜] W)
    (hf : ∀ (g : G) (X : E),
      f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X) :
    invariantPolynomials I G W k :=
  ⟨symmetrize 𝕜 (Fin k) E W f, (mem_invariantPolynomials_iff_apply_const
    (symmetrize_mem_symmetric f)).2 fun g X ↦
      (symmetrize_apply_const f _).trans ((hf g X).trans (symmetrize_apply_const f X).symm)⟩

@[simp]
theorem coe_invariantPolynomialOfDiagonal (f : E [×k]→L[𝕜] W)
    (hf : ∀ (g : G) (X : E),
      f (fun _ ↦ (adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) = f fun _ ↦ X) :
    (invariantPolynomialOfDiagonal f hf).val = symmetrize 𝕜 (Fin k) E W f := (rfl)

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
    mem_symmetric.2 fun v σ ↦ mem_symmetric.1 f.property.1 (fun i ↦ φ.groupLieAlgebraMap I' I (v i))
      σ, fun g v ↦ by
      refine Eq.trans (congrArg f.val (funext fun i ↦
        φ.groupLieAlgebraMap_adjointContinuousLinearMap (I := I) (J := I') g (v i))) ?_
      exact f.property.2 (φ g) fun i ↦ φ.groupLieAlgebraMap I' I (v i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_invariantPolynomialComap (φ : G' →* G) (f : invariantPolynomials I G W k) :
    (invariantPolynomialComap (I := I) (I' := I') φ f).val =
      f.val.compContinuousLinearMap fun _ ↦ (φ.groupLieAlgebraMap I' I : E' →L[𝕜] E) := (rfl)

/-- The pullback `φ^* f` evaluates `f` on the images under `dφ`. -/
theorem invariantPolynomialComap_apply (φ : G' →* G) (f : invariantPolynomials I G W k)
    (v : Fin k → E') :
    (invariantPolynomialComap (I := I) (I' := I') φ f).val v =
      f.val fun i ↦ φ.groupLieAlgebraMap I' I (v i) := (rfl)

/-- Pullback along the identity is the identity. -/
@[simp]
theorem invariantPolynomialComap_id :
    invariantPolynomialComap (I := I) (I' := I) (W := W) (k := k) (MonoidHom.id G) =
      LinearMap.id :=
  LinearMap.ext fun f ↦ Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦
    (invariantPolynomialComap_apply _ f v).trans <| congrArg f.val <| funext fun i ↦
      DFunLike.congr_fun MonoidHom.groupLieAlgebraMap_id (v i)

/-- **Functoriality of the pullback**: pulling back along `ψ ∘ φ` is pulling back along `ψ`, then
along `φ`, for homomorphisms differentiable at the identity. -/
theorem invariantPolynomialComap_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''} {G'' : Type*}
    [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' 1 G''] (ψ : G' →* G)
    (φ : G'' →* G') (hψ : MDifferentiableAt I' I ψ 1) (hφ : MDifferentiableAt I'' I' φ 1) :
    invariantPolynomialComap (I := I) (I' := I'') (W := W) (k := k) (ψ.comp φ) =
      (invariantPolynomialComap (I' := I'') φ).comp (invariantPolynomialComap (I' := I') ψ) :=
  LinearMap.ext fun f ↦ Subtype.ext <| ContinuousMultilinearMap.ext fun v ↦
    (invariantPolynomialComap_apply _ f v).trans <| congrArg f.val <| funext fun i ↦
      DFunLike.congr_fun (MonoidHom.groupLieAlgebraMap_comp ψ φ hψ hφ) (v i)

end Comap

/-! ### Products -/

section Mul

variable [CharZero 𝕜]

/-- The **product of invariant polynomials**, of degree `k + l`. Its polarization is the
symmetrization of `(X, Y) ↦ f(X) g(Y)`, and its value at `X` is `f(X, …, X) g(X, …, X)`
(`TauCeti.Lie.invariantPolynomialMul_apply_const`). -/
def invariantPolynomialMul (f : invariantPolynomials I G 𝕜 k) (g : invariantPolynomials I G 𝕜 l) :
    invariantPolynomials I G 𝕜 (k + l) :=
  invariantPolynomialOfDiagonal (f.val.smulFinAdd g.val) fun a X ↦
    (smulFinAdd_apply f.val g.val _).trans <| (congrArg₂ (· • ·) (f.property.2 a fun _ ↦ X)
      (g.property.2 a fun _ ↦ X)).trans (smulFinAdd_apply f.val g.val fun _ ↦ X).symm

/-- The polarization of a product of invariant polynomials is the average of
`f(v_{σ 1}, …, v_{σ k}) g(v_{σ (k + 1)}, …, v_{σ (k + l)})` over the permutations `σ`. -/
theorem invariantPolynomialMul_apply (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (v : Fin (k + l) → E) :
    (invariantPolynomialMul f g).val v = ((k + l).factorial : 𝕜)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (k + l)),
        f.val (fun i ↦ v (σ (Fin.castAdd l i))) * g.val fun j ↦ v (σ (Fin.natAdd k j)) := by
  rw [invariantPolynomialMul, coe_invariantPolynomialOfDiagonal, symmetrize_apply,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  simp only [Function.comp_apply, smulFinAdd_apply, smul_eq_mul]

/-- The value of a product of invariant polynomials is the product of the values. -/
@[simp]
theorem invariantPolynomialMul_apply_const (f : invariantPolynomials I G 𝕜 k)
    (g : invariantPolynomials I G 𝕜 l) (X : E) :
    (invariantPolynomialMul f g).val (fun _ ↦ X) = f.val (fun _ ↦ X) * g.val fun _ ↦ X := by
  rw [invariantPolynomialMul, coe_invariantPolynomialOfDiagonal, symmetrize_apply_const,
    smulFinAdd_apply, smul_eq_mul]

/-- Pullback along a homomorphism is compatible with products of invariant polynomials. -/
theorem invariantPolynomialComap_invariantPolynomialMul {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    (φ : G' →* G) (f : invariantPolynomials I G 𝕜 k) (g : invariantPolynomials I G 𝕜 l) :
    invariantPolynomialComap (I' := I') φ (invariantPolynomialMul f g) =
      invariantPolynomialMul (invariantPolynomialComap φ f) (invariantPolynomialComap φ g) :=
  invariantPolynomials_ext fun X ↦ by
    simp only [invariantPolynomialMul_apply_const, invariantPolynomialComap_apply]
    -- The values `dφ X` lie in the Lie algebra `GroupLieAlgebra I G`, a synonym of `E`.
    exact invariantPolynomialMul_apply_const f g _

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
/-- The defining equation of `traceMul`. (`simp` cannot apply `compContinuousLinearMap_apply` here,
since `dρ` is typed on the tangent space at `1`, a synonym of `E`.) -/
private theorem traceMul_apply (ρ : G →* A) (τ : A →L[𝕜] W) (v : Fin k → E) :
    traceMul (I := I) ρ τ k v =
      τ (MultilinearMap.mkPiAlgebraFin 𝕜 k A fun i ↦ mvfderiv I ρ 1 (v i)) :=
  (rfl)

omit [LieGroup I 1 G] [CharZero 𝕜] in
private theorem traceMul_apply_const (ρ : G →* A) (τ : A →L[𝕜] W) (X : E) :
    traceMul (I := I) ρ τ k (fun _ ↦ X) = τ ((mvfderiv I ρ 1 X) ^ k) := by
  rw [traceMul_apply, MultilinearMap.mkPiAlgebraFin_apply_const]

/-- The invariant polynomial `X ↦ τ((dρ X)^k)` of a homomorphism `ρ` from `G` to the
multiplicative monoid of a normed algebra `A` and a trace `τ` on `A`, a continuous linear map with
`τ(ab) = τ(ba)`. For `A` the `n × n` matrices, `τ` the matrix trace and `ρ` the inclusion of a
matrix group this is `X ↦ tr(X^k)`. -/
def traceInvariantPolynomial (ρ : G →* A) (τ : A →L[𝕜] W) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (k : ℕ) : invariantPolynomials I G W k :=
  invariantPolynomialOfDiagonal (traceMul (I := I) ρ τ k) fun g X ↦ by
    refine (traceMul_apply_const ρ τ _).trans (Eq.trans ?_ (traceMul_apply_const ρ τ X).symm)
    refine (congrArg (fun a : A ↦ τ (a ^ k)) (ρ.mvfderiv_adjointContinuousLinearMap g X)).trans ?_
    rw [← MonoidHom.coe_toHomUnits ρ g, ← MonoidHom.coe_toHomUnits ρ g⁻¹, map_inv, Units.conj_pow,
      hτ, ← mul_assoc, Units.inv_mul, one_mul]

/-- The polarization of `X ↦ τ((dρ X)^k)` is the average of `τ(dρ X_{σ 1} * ⋯ * dρ X_{σ k})` over
the permutations `σ`. -/
theorem traceInvariantPolynomial_apply (ρ : G →* A) (τ : A →L[𝕜] W)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (v : Fin k → E) :
    (traceInvariantPolynomial (I := I) ρ τ hτ k).val v =
      (k.factorial : 𝕜)⁻¹ • ∑ σ : Equiv.Perm (Fin k),
        τ (List.ofFn fun i ↦ mvfderiv I ρ 1 (v (σ i))).prod := by
  rw [traceInvariantPolynomial, coe_invariantPolynomialOfDiagonal, symmetrize_apply,
    Fintype.card_perm, Fintype.card_fin]
  simp only [Function.comp_apply, traceMul_apply, MultilinearMap.mkPiAlgebraFin_apply]

/-- The value at `X` of the trace polynomial is `τ((dρ X)^k)`. -/
@[simp]
theorem traceInvariantPolynomial_apply_const (ρ : G →* A) (τ : A →L[𝕜] W)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (X : E) :
    (traceInvariantPolynomial (I := I) ρ τ hτ k).val (fun _ ↦ X) = τ ((mvfderiv I ρ 1 X) ^ k) :=
  (symmetrize_apply_const (traceMul (I := I) ρ τ k) X).trans (traceMul_apply_const ρ τ X)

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
